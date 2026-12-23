import Std.Data.HashSet
import LLVM2Lean.IR.Memory.DataLayout
import LLVM2Lean.Frontend.Elab.Consts
import LLVM2Lean.Frontend.Elab.Attrs
import LLVM2Lean.Frontend.Elab.AliasMd
import LLVM2Lean.Frontend.Elab.Cfg
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Syntax.Call
import LLVM2Lean.IR.Syntax.Builtin
import LLVM2Lean.IR.Syntax.Loop

/-!
# Elaboration of function bodies

(docs: reading a module, "Phis as block parameters"; reading a module, "Dominator-scoped
environments"; semantics, "The LLVM frame"; reading a module, "Elaboration")

One pass over the reachable blocks in reverse post-order (`Elab.Cfg`), so that a block's
immediate dominator is elaborated before it. The conventions of `IR.Syntax.Ast` are produced as
follows.

* **Levels.** A block's scope is its idom's final scope (`inherit` = its length), then its
  parameters, then one slot per instruction (also `void` ones). A name's level is therefore fixed
  for the whole function: every block it dominates sees it at the same level. The elaborator keeps
  one map name ↦ (defining block, level, type) and resolves a use in block `u` at scope size `k`
  iff the defining block dominates `u` (in the computed tree) and the level is `< k`; this is
  exactly LLVM's dominance rule for SSA uses, and the checker re-verifies it.
* **Phis are parameters.** A block's parameters are the landing-pad payload (if it starts with
  `landingpad`, after its phis in the text), then its phis in order. Each edge `p → t` carries,
  for every phi of `t`, the incoming value for `p`, resolved in `p`'s final scope (phi parallelism
  holds by construction). Incoming entries for unreachable predecessors are ignored.
* **`invoke`.** The normal edge reads its arguments in the source scope extended by the call
  result at level `k` (= the source scope length). LLVM lets the result be used in every block the
  normal edge dominates; such blocks see it through an extra parameter of the normal destination
  `n`, added (after the phis) when the edge dominates `n`, i.e. every other predecessor of `n` is
  dominated by `n` (a loop entered through the edge). The invoke edge passes `loc k` for it; the
  other edges pass the parameter itself (they are dominated by `n`). If the edge does not dominate
  `n`, the result can only flow through a phi of `n`. The unwind edge goes to a landing pad, whose
  first parameter is the payload pushed by the semantics.
* **Types.** Every instruction carries the operand types its raw form writes; constants are
  elaborated at the type the context gives them; a local whose type differs from its use is
  rejected here, with a message, rather than left to the checker.
* **Defaults.** A missing `align` on `load`/`store` is the ABI alignment of the type, on `alloca`
  the preferred one (`LLParser::parseLoad`/`parseStore`: `getABITypeAlign`; `parseAlloc`:
  `getPrefTypeAlign`); a missing `alloca` count is `i32 1`.
-/

namespace LLVM2Lean.Frontend.Elab

open LLVM2Lean FVM

/-- What a local name is bound to. -/
inductive Binding where
  /-- A value at level `lvl`, defined in block `blk`. -/
  | val (blk lvl : Nat) (ty : IR.Ty)
  /-- The result of the `invoke` ending block `src`, visible only on its normal edge. -/
  | invokeResult (src : Nat)

/-- The parts of a reachable block that the edges into it need. -/
structure Shape where
  raw : Raw.Block
  /-- Phis: result name, type, incoming (value, predecessor). -/
  phis : List (Raw.Name × IR.Ty × List (Raw.Value × Raw.Name))
  /-- The `landingpad` statement, when the block starts with one. -/
  landing : Option (Raw.Stmt Raw.Inst)
  /-- The other instructions. -/
  body : List (Raw.Stmt Raw.Inst)
  /-- The extra parameter carrying the result (name, type) of the `invoke` ending block `src`. -/
  invokeParam : Option (Raw.Name × IR.Ty × Nat) := none
  deriving Inhabited

/-- The read-only context of a function's elaboration. -/
structure FnCtx where
  mc : ModCtx
  ix : Raw.MdIndex
  name : Raw.Name
  cfg : Cfg
  shapes : Array Shape
  /-- Raw label → new label, for reachable blocks. -/
  labelOf : Std.HashMap Raw.Name Nat
  /-- Every local name defined somewhere in the function (for messages). -/
  allNames : Std.HashSet Raw.Name
  params : List (Raw.Name × IR.Ty)
  /-- The names passed to `llvm.lifetime.start` somewhere in the function: the `alloca`s that
  start dead (`IR.Inst.alloca`'s `startsDead`, LangRef `llvm.lifetime.start`). -/
  deadAllocas : Std.HashSet Raw.Name := {}
  /-- The defining instruction of each local name of the function's reachable blocks, its phis
  included, for the patterns `contract` lets the semantics fuse (`contractions`). -/
  rawDefs : Std.HashMap Raw.Name Raw.Inst := {}
  /-- For a phi a contraction may pass through and a predecessor whose incoming value is a product,
  the `i1` parameter of the phi's block that says the block was entered from that predecessor
  (`phiGuardsOf`): the guard of the contractions through that incoming value. -/
  phiGuards : Std.HashMap (Raw.Name × Raw.Name) Raw.Name := {}
  /-- The search of the phis a contraction may pass through (`phiGuardsOf`): `products` records a
  phi it reaches before any guard (`FnState.probed`) instead of looking through it. -/
  phiProbe : Bool := false
  /-- The function's floating-point environment may not be the default one (`fpEnvAttr`), which
  its calls that may reach a built-in carry (`IR.FnAttrs.fpEnvNonDefault`). -/
  fpEnvNonDefault : Bool := false
  /-- A product of the module may reach another instruction through memory or a call
  (`Elab.contractCrosses`): an operand of an `fadd`/`fsub` with `contract` read from memory, a call
  or a parameter is a refused product (`opaqueLeaf`). -/
  crossProduct : Bool := false
  /-- A sum of the distributive form may reach another instruction through memory or a call
  (`Elab.contractCrosses`): such an operand of an `fmul` with `contract` is a refused sum. -/
  crossSum : Bool := false

structure FnState where
  defs : Std.HashMap Raw.Name Binding := {}
  /-- New label → length of its final scope (set when the block is elaborated). -/
  endSize : Array Nat
  /-- The alias attachments of the statements emitted, at their IR positions (`AARaw`), for the
  module's alias table (`Elab.aliasTable`). -/
  aaRaw : Array AARaw := #[]
  /-- The phis `products` reached under `FnCtx.phiProbe`. -/
  probed : Array Raw.Name := #[]

abbrev FM := ReaderT FnCtx (StateT FnState M)

/-- Where an operand is read: the block, the scope size, and on an `invoke`'s normal edge the
call result (name, level, type). -/
structure Pos where
  blk : Nat
  scope : Nat
  result : Option (Raw.Name × Nat × IR.Ty) := none

def local? (n : Raw.Name) : String := showName "%" n

def FM.ty (t : Raw.Ty) : FM IR.Ty := do (← read).mc.ty t

/-- The label of a block, as written. -/
def FnCtx.blockName (ctx : FnCtx) (l : Nat) : String :=
  showName "%" (ctx.shapes[l]?.map (·.raw.label) |>.getD (.num l))

/-- Bind a name to a value of block `blk` at level `lvl`. -/
def bind (n : Raw.Name) (blk lvl : Nat) (t : IR.Ty) : FM Unit := do
  match (← get).defs.get? n with
  | some (.val ..) => throw s!"{local? n} is defined twice"
  | _ => modify fun s => { s with defs := s.defs.insert n (.val blk lvl t) }

/-- Resolve a local name used at type `t`. -/
def lookupLocal (p : Pos) (t : IR.Ty) (n : Raw.Name) : FM IR.Opd := do
  if let some (r, lvl, rt) := p.result then
    if r == n then
      unless rt == t do
        throw s!"{local? n} has type {showIRTy rt}, used as {showIRTy t}"
      return .loc lvl
  let ctx ← read
  match (← get).defs.get? n with
  | some (.val blk lvl ty) =>
    unless ctx.cfg.dominates blk p.blk && lvl < p.scope do
      throw s!"{local? n} (defined in {ctx.blockName blk}) does not dominate its use in \
        {ctx.blockName p.blk}"
    unless ty == t do
      throw s!"{local? n} has type {showIRTy ty}, used as {showIRTy t}"
    return .loc lvl
  | some (.invokeResult src) =>
    throw s!"{local? n}, the result of the invoke ending {ctx.blockName src}, is used where \
      its normal edge does not dominate"
  | none =>
    if ctx.allNames.contains n then
      throw s!"{local? n} does not dominate its use in {ctx.blockName p.blk}"
    else throw s!"undefined value {local? n}"

/-- An operand of type `t`: a local or a constant. -/
def opd (p : Pos) (t : IR.Ty) : Raw.Value → FM IR.Opd
  | .local n => lookupLocal p t n
  | v => do return .const (← elabConst (← read).mc t v)

/-- A typed operand at its written type, with that type. -/
def topd (p : Pos) (v : Raw.TValue) : FM (IR.Ty × IR.Opd) := do
  let t ← FM.ty v.ty
  return (t, ← opd p t v.val)

/-- A constant integer (switch cases): its bits at width `w`. -/
def constBits (c : ModCtx) (w : Nat) (v : Raw.Value) : M (BitVec w) := do
  match ← elabConst c (.int w) v with
  | .int _ k => pure (BitVec.ofNat w k.toNat)
  | _ => throw s!"switch case {valueKind v} is not an integer literal"

/-! ## Edges -/

/-- The jump from block `p.blk` to the block labelled `tgt`. `resultLvl` is the level of the call
result on an `invoke`'s normal edge. -/
def jump (p : Pos) (tgt : Raw.Name) (unwind : Bool) (resultLvl : Option Nat := none) :
    FM IR.Jump := do
  let ctx ← read
  let some l := ctx.labelOf.get? tgt | throw s!"branch to undefined block {local? tgt}"
  let sh := ctx.shapes[l]!
  if l == 0 then throw "branch to the entry block"
  if unwind && sh.landing.isNone then
    throw s!"unwind destination {local? tgt} does not start with landingpad"
  if !unwind && sh.landing.isSome then
    throw s!"landing pad {local? tgt} is reached by a normal edge"
  let src := (ctx.shapes[p.blk]!).raw.label
  let args ← sh.phis.mapM fun (pn, t, inc) => do
    match inc.find? (·.2 == src) with
    | some (v, _) => withCtx' s!"phi {local? pn}" (opd p t v)
    | none => throw s!"phi {local? pn} in {local? tgt} has no incoming value for \
        predecessor {local? src}"
  -- The extra parameter: the call result on the carrying invoke's own normal edge; on the other
  -- edges (all dominated by the target) the parameter itself.
  let extra ← match sh.invokeParam, resultLvl with
    | some (_, _, s), some lvl => if s == p.blk then pure [IR.Opd.loc lvl] else
        pure [← lookupLocal p (sh.invokeParam.map (·.2.1) |>.getD .void)
          (sh.invokeParam.map (·.1) |>.getD (.num 0))]
    | some (n, t, _), none => do pure [← lookupLocal p t n]
    | none, _ => pure []
  return ⟨l, args ++ extra⟩
where
  withCtx' {α : Type} (c : String) (x : FM α) : FM α :=
    tryCatch x fun e => throw s!"{c}: {e}"

/-! ## Calls -/

/-- Operand bundles without semantics, accepted on `llvm.assume` (LangRef "Assume Operand
Bundles": `ignore` operands are ignored; `cold` is a hint). `align` and `nonnull` on `assume`
become calls of `IR.Intrinsic.assumeAlign` and `IR.Intrinsic.assumeNonnull` (`assumeBundleCalls`).
Every other bundle (`dereferenceable`, … on `assume`: UB if violated; `deopt`, `funclet`, …) is
rejected: `IR.Call` has no field for them. -/
def bundleOk (callee : IR.Callee) (b : Raw.Bundle) : Bool :=
  (callee matches .intrinsic .assume) && (b.tag == "ignore" || b.tag == "cold")

/-- The calling-convention keywords of LLVM 23 and their numbers (`CallingConv::ID`), as
`llvm-as`/`llvm-dis` 23.1.3 map them (`ccc` is 0, `cc N` is N; `riscv_vls_cc(N)` is rejected by the
parser). -/
def callConvNums : List (String × IR.CallConv) :=
  [("fastcc", 8), ("coldcc", 9), ("ghccc", 10), ("anyregcc", 13), ("preserve_mostcc", 14),
   ("preserve_allcc", 15), ("swiftcc", 16), ("cxx_fast_tlscc", 17), ("tailcc", 18),
   ("cfguard_checkcc", 19), ("swifttailcc", 20), ("preserve_nonecc", 21), ("x86_stdcallcc",
   64), ("x86_fastcallcc", 65), ("arm_apcscc", 66), ("arm_aapcscc", 67), ("arm_aapcs_vfpcc",
   68), ("msp430_intrcc", 69), ("x86_thiscallcc", 70), ("ptx_kernel", 71), ("ptx_device", 72),
   ("spir_func", 75), ("spir_kernel", 76), ("intel_ocl_bicc", 77), ("x86_64_sysvcc", 78),
   ("win64cc", 79), ("x86_vectorcallcc", 80), ("hhvmcc", 81), ("hhvm_ccc", 82), ("x86_intrcc",
   83), ("avr_intrcc", 84), ("avr_signalcc", 85), ("amdgpu_vs", 87), ("amdgpu_gs", 88),
   ("amdgpu_ps", 89), ("amdgpu_cs", 90), ("amdgpu_kernel", 91), ("x86_regcallcc", 92),
   ("amdgpu_hs", 93), ("amdgpu_ls", 95), ("amdgpu_es", 96), ("aarch64_vector_pcs", 97),
   ("aarch64_sve_vector_pcs", 98), ("amdgpu_gfx", 100), ("aarch64_sme_preservemost_from_x0",
   102), ("aarch64_sme_preservemost_from_x2", 103), ("amdgpu_cs_chain", 104),
   ("amdgpu_cs_chain_preserve", 105), ("m68k_rtdcc", 106), ("graalcc", 107),
   ("riscv_vector_cc", 110), ("aarch64_sme_preservemost_from_x1", 111),
   ("amdgpu_gfx_whole_wave", 124), ("cheriot_compartmentcallcc", 125),
   ("cheriot_compartmentcalleecc", 126), ("cheriot_librarycallcc", 127)]

/-- The calling convention as its number, with the C one (`ccc`, `cc 0`) as `none`. -/
def elabCC : Option Raw.CallConv → M (Option IR.CallConv)
  | none | some (.named "ccc") | some (.num 0) => pure none
  | some (.num n) => pure (some n)
  | some (.named k) => match callConvNums.find? (·.1 == k) with
    | some (_, n) => pure (some n)
    | none => throw s!"unknown calling convention {k}"

/-- The conventions of GPU kernels: `ptx_kernel` (71), `spir_kernel` (76), `amdgpu_kernel` (91). A
kernel is entered once per thread of a launch. In the GPU mode a definition of convention
`ptx_kernel` on the `nvptx64` target is a kernel (`IR.Module.kernels`); every other use of these
conventions is refused (`elabDecl`). -/
def kernelCC (n : IR.CallConv) : Bool := n == 71 || n == 76 || n == 91

/-- The extents `x[,y[,z]]` of a launch annotation (`IR.LaunchBounds`): one to three positive
decimal numbers, each trimmed of spaces as `AutoUpgrade.cpp:6104-6112` reads them. -/
def parseExtents (k v : String) : M (List Nat) := do
  let es ← (v.splitOn ",").mapM fun e => match e.trimAscii.toString.toNat? with
    | some n => pure n
    | none => throw s!"unsupported attribute \"{k}\"=\"{v}\": not extents x[,y[,z]]"
  unless IR.extentsOk es do throw s!"unsupported attribute \"{k}\"=\"{v}\": not one to three \
    positive extents"
  return es

/-- **The NVPTX function attributes of the GPU mode** (`NVPTXUsage.rst:76-112` at
`llvmorg-23.1.3`), read from a function's attribute list into its launch annotations:
* `"nvvm.reqntid"` and `"nvvm.maxntid"` on a kernel (`kernel`) are its `IR.LaunchBounds`; on
  another function they are refused (a launch reads them from a kernel only);
* `"nvvm.minctasm"` and `"nvvm.maxnreg"`, occupancy and register hints to the code generator,
  are dropped;
* the cluster annotations (`"nvvm.maxclusterrank"`, `"nvvm.cluster_dim"`,
  `"nvvm.blocksareclusters"`) and every other `"nvvm.*"` attribute are refused: thread-block
  clusters are not modelled.
Outside the GPU mode the elaborator drops string attributes, these included (`Elab.Attrs`). -/
def launchBounds (as : List Raw.Attr) (kernel : Bool) : M IR.LaunchBounds :=
  as.foldlM (init := {}) fun b a => match a with
    | .str k v =>
      if !k.startsWith "nvvm." then pure b
      else if k == "nvvm.minctasm" || k == "nvvm.maxnreg" then pure b
      else if k == "nvvm.reqntid" || k == "nvvm.maxntid" then do
        unless kernel do
          throw s!"unsupported attribute \"{k}\" on a function that is not a kernel"
        let es ← parseExtents k (v.getD "")
        pure (if k == "nvvm.reqntid" then { b with reqntid := some es }
          else { b with maxntid := some es })
      else throw s!"unsupported attribute \"{k}\": thread-block clusters and the other NVVM \
        annotations are not modelled"
    | _ => pure b

/-- The signature is an old form of the intrinsic, which LLVM 23 upgrades while reading the module
(`UpgradeIntrinsicFunction`, `UpgradeIntrinsicCall` in `llvm/lib/IR/AutoUpgrade.cpp`; an unused
declaration is erased): `lifetime.start/end` with a size before the pointer (before LLVM 22),
`memcpy`/`memmove`/`memset` with an alignment argument (before LLVM 7), `objectsize` with two or
three arguments, `ctlz`/`cttz` without the `is_zero_poison` flag. The shapes are those `llvm-as`
23.1.3 upgrades, by the number of arguments and the types the new signature takes from them. -/
def _root_.LLVM2Lean.IR.Intrinsic.upgradedSig (i : IR.Intrinsic) (s : IR.FnTy) : Bool :=
  !s.varargs && match i, s.params with
  | .lifetimeStart, [_, .ptr] | .lifetimeEnd, [_, .ptr] => true
  | .memcpy, [.ptr, .ptr, .int w, _, _] | .memmove, [.ptr, .ptr, .int w, _, _]
  | .memset, [.ptr, _, .int w, _, _] => 0 < w
  | .objectsize, [.ptr, _] | .objectsize, [.ptr, _, _] => (s.ret matches .int _)
  | .ctlz, [t] | .cttz, [t] => t.isIntLike
  | _, _ => false

/-- A signature LLVM gives the intrinsic that the semantics does not model: `fma` and `fmuladd` on
a vector of a format (`llvm_anyfloat_ty`, `Intrinsics.td:1208-1213` at `llvmorg-23.1.3`). Its
declaration is valid IR and is accepted (`elabModuleReport`); a call at it is refused
(`elabCall`). -/
def _root_.LLVM2Lean.IR.Intrinsic.unmodelledSig (i : IR.Intrinsic) (s : IR.FnTy) : Bool :=
  !s.varargs && (i matches .fma | .fmuladd) && (s.ret matches .vec _ (.fp _)) && s.ret.isFpLike &&
    s.params == [s.ret, s.ret, s.ret]

/-- **`llvm.prefetch(ptr %address, i32 %rw, i32 %locality, i32 %cache)`**, a call that is dropped
("Prefetches have no effect on the behavior of the program", LangRef "`llvm.prefetch`"), checked
as LLVM's verifier checks it first: a pointer, then three `i32` operands that are `immarg`, so
literals (`Intrinsics.td` at `llvmorg-23.1.3`). Nothing for another callee. -/
def checkPrefetchArgs (c : Raw.Call) : FM Unit := do
  let .global (.named n) := c.callee | return
  unless n == "llvm.prefetch" || n.startsWith "llvm.prefetch." do return
  let [a, rw, loc, cache] := c.args
    | throw "malformed llvm.prefetch: expected (ptr, i32, i32, i32)"
  unless a.ty matches .ptr _ do throw "malformed llvm.prefetch: the address is not a pointer"
  for x in [rw, loc, cache] do
    unless x.ty matches .int 32 do throw "malformed llvm.prefetch: an operand is not i32"
    unless x.val matches .int _ do
      throw "llvm.prefetch with an operand that is not a literal (LLVM: immarg operand has \
        non-immediate parameter)"

/-- What a call invokes, or `none` for a call to a no-op intrinsic, which is dropped. -/
def callee (p : Pos) : Raw.Value → FM (Option IR.Callee)
  | .global n => do
    let c := (← read).mc
    match ← c.sym n with
    | .func f => pure (some (.defined f))
    | .decl d => pure (some (.external d))
    | .intrinsic i => pure (some (.intrinsic i))
    | .noop => pure none
    | .unsupported msg => throw msg
    | .global g => pure (some (.indirect (.const (.global g))))
  | .inlineAsm .. => throw "unsupported call to inline assembly"
  | v => do return some (.indirect (← opd p .ptr v))

/-- The function type of a direct callee, when it is a definition or a declaration. -/
def calleeTy? (cal : IR.Callee) : FM (Option IR.FnTy) := do
  let c := (← read).mc
  return match cal with
    | .defined f => c.fnTys[f]?
    | .external d => c.declTys[d]?
    | _ => none

/-- **An empty inline-assembly barrier**, `call void asm sideeffect "", "~{memory}"()` (GCC's
`asm volatile ("" ::: "memory")`, in about 100 modules of the GCC torture suite): an empty
template, no operand, no result, and constraints that are only clobbers (`~{…}`, or none). The
empty template executes no instruction, so the call does nothing (llubi runs it as a no-op); its
clobbers only stop the optimizer from moving memory accesses across it. Whether it is `sideeffect`,
the `some` result, decides its step (`elabCall`). Every other inline assembly is rejected (out of
scope; docs: limits, "Constructs out of scope"), the empty template with operands included
(`asm ("" : "=r"(x) : "0"(x))`, in about as many torture modules). The templates of the
recogniser's table (`Asm.rows`) never reach this point: `Asm.recognise` rewrote their calls into
direct calls before the module was read (`elabModuleFull`). -/
def asmBarrier? (c : Raw.Call) : Option Bool :=
  match c.callee with
  | .inlineAsm sideEffect _ _ _ "" cons =>
    let clobber (k : String) := k.startsWith "~{" && k.endsWith "}"
    if c.args.isEmpty && c.returnsVoid && c.bundles.isEmpty &&
        (cons.isEmpty || (cons.splitOn ",").all clobber) then
      some sideEffect
    else none
  | _ => none

/-- The value metadata kinds LLVM's verifier rejects on a call, with its messages. -/
def callMdInvalid : List (String × String) :=
  [("nonnull", "nonnull applies only to load instructions, use attributes for calls or invokes"),
   ("noundef", "noundef applies only to load instructions"),
   ("align", "align applies only to load instructions, use attributes for calls or invokes"),
   ("nofpclass", "nofpclass is only for loads")]

/-- A lowered no-op returns normally, so `noreturn` would be UB. It has no retained call site
at which to check that obligation; reject it rather than silently dropping it. Elaborate the
function attributes first so unsupported attributes also cannot bypass validation. -/
def checkNoopCallAttrs (c : Raw.Call) : M Unit := do
  let a ← elabFnAttrs .env c.fnAttrs
  if a.noreturn then
    throw "unsupported noreturn on a no-op intrinsic or empty inline-assembly call"

/-- Elaborate a call (also the call part of `invoke`); `none` when it is dropped. An empty
inline-assembly barrier (`asmBarrier?`) does nothing; with `sideeffect`, which LLVM reads as
effects it cannot see (it neither deletes nor merges the call, so a loop around it is not empty),
it is the `llvm.sideeffect` step, whose event keeps a loop around it from being a silent cycle
under `mustprogress` (docs: termination and progress, "What counts as progress"); without, it is
dropped. -/
def elabCall (p : Pos) (c : Raw.Call) (md : List (String × Raw.Md)) (tk : Raw.TailKind)
    (calleeName : Option Raw.Name := none) : FM (Option IR.Call) := do
  let ctx ← read
  if c.addrSpace.any (· != 0) then throw "unsupported call in a non-zero address space"
  if c.varArgDots then throw "unsupported forwarding of varargs (`...`) in a musttail call"
  if let some sideEffect := asmBarrier? c then
    checkNoopCallAttrs c
    checkMdKinds ctx.ix md false
    return if sideEffect then
      some { callee := .intrinsic .sideeffect, fty := { params := [], ret := .void }, args := [] }
    else none
  let some cal ← callee p c.callee | do
    unless c.returnsVoid do throw "a no-op intrinsic returns a value"
    checkNoopCallAttrs c
    checkPrefetchArgs c
    -- Operand bundles are part of the call: "dropping them is incorrect and will change program
    -- semantics", and one LLVM does not know gives the call unknown reads and writes and
    -- escapes its operands (`LangRef c46feed:3156-3192`). A call that is dropped cannot keep
    -- them.
    if let some b := c.bundles.head? then
      throw s!"unsupported operand bundle \"{b.tag}\" on a call of a no-op intrinsic, which is \
        dropped"
    return none
  for b in c.bundles do
    unless bundleOk cal b ||
        ((b.tag == "align" || b.tag == "nonnull") && cal matches .intrinsic .assume) do
      throw s!"unsupported operand bundle \"{b.tag}\": IR.Call has no field for bundles"
    -- `Verifier::visitIntrinsicCall`, `Intrinsic::assume` (`Verifier.cpp:6003-6005` at
    -- `llvmorg-23.1.3`).
    if b.tag == "cold" && !b.inputs.isEmpty then
      throw "\"cold\" bundle with operands (LLVM: cold assumptions should have no arguments)"
  -- Calling conventions: a mismatch with the callee is UB (LangRef `call`). The convention is
  -- kept on the call and on the callee (`IR.Call.cc`, `IR.Decl.cc`) and `Call.shapeOk` requires
  -- them equal on a direct call, so a mismatching direct call is rejected here (UB on every
  -- execution that reaches it would also be sound, but the syntax has no such call). The
  -- address of a non-C function cannot be taken (`ModCtx.addr`), so an indirect call must use
  -- the C convention.
  let callCC ← elabCC c.cc
  match cal, c.callee with
  | .defined _, .global n | .external _, .global n =>
    if callCC != ctx.mc.ccs.get? n then
      throw s!"calling convention of the call differs from {showName "@" n}'s (UB)"
  | .intrinsic _, _ => if callCC.isSome then throw "calling convention on an intrinsic call"
  | _, _ => if callCC.isSome then throw "unsupported calling convention on an indirect call"
  -- `convergent` at a call site (`Elab.applyFnAttr`, `convergent`): LangRef makes the call one to
  -- a convergent function, which may synchronize. In the GPU mode it is kept on a call to a
  -- definition, whose body the semantics runs, and on a call of a GPU intrinsic
  -- (`IR.FnAttrs.convergent`); otherwise it is rejected.
  let convSite := c.fnAttrs.any (· == .enum "convergent")
  if convSite && !(ctx.mc.gpu && (cal matches .defined _ | .intrinsic (.gpu _))) then
    throw "unsupported attribute convergent on a call: a convergent call may synchronize with \
      another thread, which the semantics does not model"
  let site : AttrSite := match cal with
    | .external _ | .intrinsic _ => .env
    | _ => AttrSite.forDefinition ctx.mc.opts
  let dropMd := cal matches .intrinsic .noaliasScopeDecl
  let args ← c.args.filterMapM fun a => do
    if a.ty matches .metadata then
      if dropMd then return none
      throw s!"unsupported metadata argument to {match calleeName with
        | some n => showName "@" n | none => "a call"}"
    let t ← FM.ty a.ty
    -- `noalias` on a call's pointer argument: a UB condition on the whole call (LangRef
    -- c46feed:1509-1519; a call site's optimisation attributes meet the callee's, :1324-1327)
    -- that the semantics would drop: `IR.bindRoots` reads the callee's parameter attributes
    -- only, and an environment callee is not checked. The return value's `noalias` (`malloc`)
    -- is a separate attribute and is kept. On a non-pointer it is invalid IR, left to
    -- `Module.wf`.
    if t matches .ptr _ | .vec _ (.ptr _) then
      if a.attrs.any (·.kind == "noalias") then
        throw "unsupported noalias on a call argument: the semantics does not check a call \
          site's noalias (a violation is UB)"
    let attrs ← elabParamAttrs ctx.mc.types site t a.attrs
    return some { ty := t, val := ← opd p t a.val, attrs : IR.Arg }
  -- An intrinsic's immediate argument written `iN zeroinitializer` is the literal `iN 0` (LLVM's
  -- null value of `iN` is the `ConstantInt` 0, `normInt`), the form `Module.wf` and the semantics
  -- read an immediate in (`i1 zeroinitializer` as a copy's `isvolatile` is false).
  let args := match cal with
    | .intrinsic i => args.mapIdx fun k a =>
      if i.immArgs.contains k then
        match a.val with
        | .const c => { a with val := .const (normInt c) }
        | _ => a
      else a
    | _ => args
  let fty : IR.FnTy ← match c.ty with
    | .fn r ps va => do
      pure { params := ← ps.mapM FM.ty, ret := ← FM.ty r, varargs := va }
    | r => do pure { params := args.map (·.ty), ret := ← FM.ty r }
  -- A variadic callee's areas hold its extra arguments in the argument registers and the stack
  -- (`IR/Sem/VaList.lean`); `nest`, `swiftself` and `swiftasync` pass one in `R10`, `R13` or `R14`
  -- (`CC_X86_64_C`). A static refusal: the callee may be a declaration.
  if fty.varargs && (args.drop fty.params.length).any fun a =>
      a.attrs.abi.nest || a.attrs.abi.swiftself || a.attrs.abi.swiftasync then
    throw "unsupported nest, swiftself or swiftasync on a variable argument: a variadic \
      definition's areas would not hold it"
  -- A declared intrinsic is called at its declaration's type, which its name mangles
  -- (`checkIntrinsicCall`). Checked before the call's `unsupported` cases: one of them would let
  -- an unreachable call LLVM rejects be skipped (`orSkip`).
  if let .intrinsic i := cal then
    if let .global n := c.callee then
      match ctx.mc.intrinsicDecls[n]? with
      | some (.ok d) =>
        let oldForm := !i.sigOk d && i.upgradedSig d
        if let .error e := checkIntrinsicCall (nameStr n) d oldForm i fty then throw e
      | some (.error e) => throw s!"declaration {showName "@" n}: {e}"
      | none => pure ()
  -- `llvm.fma`/`llvm.fmuladd` on a vector or `x86_fp80`: their arithmetic is not modelled.
  if let .intrinsic i := cal then
    if i matches .fma | .fmuladd then
      match fty.ret with
      | .fp f => unless f.arith do
          throw s!"unsupported call of {(calleeName.map (showName "@")).getD "an intrinsic"} \
            on x86_fp80 (its arithmetic is not modelled)"
      | .vec _ (.fp _) => throw s!"unsupported call of \
          {(calleeName.map (showName "@")).getD "an intrinsic"} on vectors (vectors are out of \
          scope)"
      | _ => pure ()
  if let .intrinsic i := cal then
    if !i.sigOk fty && i.upgradedSig fty then
      throw s!"unsupported call of {(calleeName.map (showName "@")).getD "an intrinsic"} at the \
        type of its old form, which LLVM upgrades (AutoUpgrade) and the semantics does not"
  -- A direct call at a type other than the callee's is valid IR whose behaviour LangRef leaves
  -- to the target ("If the signature of the call does not match the signature of the called
  -- function, the behavior is target-specific. For a significant mismatch, this likely results
  -- in undefined behavior", `call`). On x86-64 SysV the two K&R shapes Clang emits for a call
  -- through an unprototyped C declaration behave as a call at the callee's type
  -- (`FnTy.knrCompatible`), so the call is kept direct at that type, at a call site that defines
  -- them (`FnTy.knrCallOk`: the C convention, here the callee's too; x86-64; not `musttail`; the
  -- call well formed at its own type, checked here because the rewrite replaces that type:
  -- otherwise an ill-formed call, as `call i32 (i32, i32, ...) @q(i32 1)` of
  -- `declare i32 @q(i32, ...)`, would pass the checker at the callee's type; it then becomes an
  -- indirect call, which the checker rejects). Any other mismatch becomes an indirect call through
  -- the function's address, which the semantics answers `unsupported`, the mismatch being
  -- target-specific (`IR.Callee.resolve`, the K&R shapes through a pointer excepted
  -- by the same rule, `IR.Call.knrOk`; docs: calls, "Calls at another type"): the syntax requires a
  -- direct call to have the callee's type. A K&R shape into a built-in library function
  -- (`IR.Decl.builtin?`) is not kept: LangRef's library rule (`LangRef c46feed:14373-14377`) reads
  -- two ways for it, so it becomes an indirect call, `unsupported` in the semantics
  -- (`IR.Code.isBuiltin`).
  let tk : IR.TailKind := match tk with
    | .none => .none | .tail => .tail | .musttail => .musttail | .notail => .notail
  let knr (t : IR.FnTy) : Bool :=
    IR.FnTy.knrCallOk ctx.mc.types.target tk callCC fty (args.map (·.ty)) t
  let builtin (t : IR.FnTy) : Bool := match c.callee with
    | .global n => (IR.Decl.builtin? { name := nameStr n, ty := t }).isSome
    | _ => false
  let (cal, fty) ← match ← calleeTy? cal, cal with
    | some t, .defined f =>
      pure (if t == fty then (cal, fty) else if knr t then (cal, t)
        else (.indirect (.const (.func f)), fty))
    | some t, .external d =>
      pure (if t == fty then (cal, fty) else if knr t && !builtin t then (cal, t)
        else (.indirect (.const (.extern d)), fty))
    | _, _ => pure (cal, fty)
  -- An indirect call, including a direct call at another type turned into one just above, must use
  -- the C convention: the front end makes no other indirect call (the semantics checks an indirect
  -- call's convention against its callee's, UB on a mismatch, `IR.Callee.resolve`).
  if cal matches .indirect _ then
    if convSite then
      throw "unsupported convergent call at a type other than the callee's (an indirect call)"
    if let some cc := callCC then
      throw s!"unsupported calling convention cc {cc} on a call at a type other than the \
        callee's (an indirect call): the front end makes indirect calls at the C convention only"
  checkMdKinds ctx.ix md true
  -- Of the value metadata, only `!range` may annotate a call or invoke result; `!nonnull`,
  -- `!noundef` and `!align` are for loads (`Verifier::visitInstruction`, `Verifier.cpp:5795-5797`,
  -- 5826-5867 at `llvmorg-23.1.3`; LangRef `load`). The call's `IR.ValMd` carries `!range` only.
  for (k, msg) in callMdInvalid do
    if (attachment? md k).isSome then throw s!"!{k} on a call (LLVM: {msg})"
  -- `llvm.assume` with operand bundles: its condition is `i1 true` (`Verifier.cpp:5968-5972`).
  if cal matches .intrinsic .assume then
    let condTrue := match args.head? with
      | some { val := .const (.int _ k), .. } => k.toNat == 1
      | _ => false
    unless c.bundles.isEmpty || condTrue do
      throw "llvm.assume with operand bundles and a condition other than true (LLVM: assume \
        with operand bundles must have i1 true condition)"
  let vmd ← elabValMd ctx.ix fty.ret md
  -- A convergent GPU intrinsic's call is convergent, as LLVM's table makes it
  -- (`IR.GpuIntrinsic.convergent`).
  let convergent := convSite || match cal with
    | .intrinsic (.gpu g) => g.convergent
    | _ => false
  -- A call that may reach a built-in carries the calling function's floating-point environment,
  -- which a `<math.h>` built-in reads when it runs (`IR.FnAttrs.fpEnvNonDefault`).
  let fpEnvNonDefault := ctx.fpEnvNonDefault && (cal matches .external _ | .indirect _)
  return some { callee := cal, fty, args
                attrs := { (← elabFnAttrs site (c.fnAttrs.filter (· != .enum "convergent")))
                           with convergent, fpEnvNonDefault }
                retAttrs := ← elabParamAttrs ctx.mc.types site fty.ret c.retAttrs
                tail := tk, md := vmd, cc := callCC }

/-- **The checked bundles of an `llvm.assume` call**, in order, as calls (LangRef "Assume Operand
Bundles": a violated guarantee is UB): `"align"(ptr %p, iA %align[, iO %offset])` as a call of
`IR.Intrinsic.assumeAlign` (`%offset` defaults to `i64 0`), `"nonnull"(ptr %p)` as a call of
`IR.Intrinsic.assumeNonnull`, each UB when its guarantee is violated, also by some value of a
poison operand (`IR.alignVerdict`, `IR.nonnullVerdict`); then, for each, a call of
`IR.Intrinsic.assumeKnown` with the same operands, which answers `unsupported` where the verdict
depends on a reading LangRef leaves open, after every bundle's decided UB. Never dropped: that
would make the program more defined (docs: reading a module, "What the front end refuses"). -/
def assumeBundleCalls (p : Pos) (c : Raw.Call) : FM (List IR.Call) := do
  let ptrOpd (what : String) (pv : Raw.TValue) : FM IR.Arg := do
    let (pt, po) ← topd p pv
    unless pt matches .ptr _ do throw s!"\"{what}\" bundle on a non-pointer"
    unless pt == .ptr do
      throw s!"unsupported \"{what}\" bundle on {showIRTy pt} (llvm.assume's {what} of a pointer \
        of an address space other than 0)"
    return ⟨.ptr, po, {}⟩
  let checked := c.bundles.filter fun b => b.tag == "align" || b.tag == "nonnull"
  let calls ← checked.mapM fun b => do
    if b.tag == "nonnull" then
      -- `Verifier.cpp` at `llvmorg-23.1.3`: an attribute bundle without a value takes one operand.
      let [pv] := b.inputs | throw "malformed \"nonnull\" bundle: expected (ptr)"
      let pa ← ptrOpd "nonnull" pv
      return ({ callee := .intrinsic .assumeNonnull
                fty := { params := [.ptr], ret := .void }, args := [pa] } : IR.Call)
    let (pv, av, ov) ← match b.inputs with
      | [pv, av] => pure (pv, av, (⟨.int 64, .int 0⟩ : Raw.TValue))
      | [pv, av, ov] => pure (pv, av, ov)
      | _ => throw "malformed \"align\" bundle: expected (ptr, align[, offset])"
    let pa ← ptrOpd "align" pv
    let (at_, ao) ← topd p av
    let (ot, oo) ← topd p ov
    -- `Verifier.cpp:5986-6002` at `llvmorg-23.1.3`: integers of at most 64 bits.
    let .int aw := at_ | throw "\"align\" bundle alignment is not an integer"
    if aw > 64 then
      throw s!"\"align\" bundle alignment of type i{aw} (LLVM: second argument should be an \
        integer with a maximum width of 64 bits)"
    let .int ow := ot | throw "\"align\" bundle offset is not an integer"
    if ow > 64 then
      throw s!"\"align\" bundle offset of type i{ow} (LLVM: third argument should be an integer \
        with a maximum width of 64 bits if present)"
    return { callee := .intrinsic .assumeAlign
             fty := { params := [.ptr, at_, ot], ret := .void }
             args := [pa, ⟨at_, ao, {}⟩, ⟨ot, oo, {}⟩] }
  return calls ++ calls.map fun c => { c with callee := .intrinsic .assumeKnown }

/-! ## Instructions -/

/-- **What LLVM folds `llvm.is.constant` of to**: `some true` for a manifest constant
(`isManifestConstant` in `LowerConstantIntrinsics.cpp` at `llvmorg-23.1.3`): a literal, or an
aggregate or constant expression of literals; `some false` for a global, an aggregate that holds
one, and a cast or `getelementptr` of literals and globals: "if the argument is a constant
expression which refers to a global (the address of which _is_ a constant, but not manifest during
the compile), then the intrinsic evaluates to false" (`LangRef c46feed:27909-27912`). `none`
(either) for a value that is not a constant (a local), and for a constant expression that names a
global which LLVM's constant folding may reduce to a literal before the intrinsic is lowered ("the
result also intentionally depends on the result of optimization passes", `:27914`): the difference
of two addresses at constant offsets from one global (`sub (ptrtoint (gep @g, 4), ptrtoint @g)`,
`SymbolicallyEvaluateBinop` in `ConstantFolding.cpp`), and an expression with such a difference as
an operand. An `add`, `sub` or `xor` of the addresses of different globals, or of one with a
literal, folds to no literal: `false`. An `extractelement`, `insertelement` or `shufflevector` that
names a global folds to the elements it selects (`ConstantFoldExtractElementInstruction` and its
siblings: an index out of range, or `undef`, selects poison), so its answer is theirs (`lanes?`);
one the front end cannot evaluate (a scalable vector, an index that is not a literal) is an error,
which `isConstantInst` refuses, since LangRef makes it false if it does not fold and
the semantics cannot tell whether it does. -/
partial def manifestConst? : Raw.Value → Except String (Option Bool)
  | .local _ => .ok none
  | .global _ | .blockAddress .. | .dsoLocalEquivalent _ | .noCfi _ | .inlineAsm .. | .md _ =>
    .ok (some false)
  | .int _ | .float _ | .bool _ | .null | .none | .undef | .poison | .zeroinitializer
  | .cstring _ => .ok (some true)
  | .struct _ es | .array es | .vector es => all (es.map (·.val))
  | .splat v => manifestConst? v.val
  | .cast _ v _ => all [v.val]
  | .gep _ _ _ b is => all (b.val :: is.map (·.val))
  | .bin op _ a b =>
    if op == .sub && (offsetBase? a.val).isSome && offsetBase? a.val == offsetBase? b.val then
      .ok none
    else all [a.val, b.val]
  | .extractelement a b => do
    if (← all [a.val, b.val]) == some true then return some true
    let some es := lanes? a | throw "extractelement of a vector the front end cannot evaluate"
    match index? b with
    | some (some k) => match es[k]? with
      | some e => manifestConst? e.val
      | none => return some true  -- out of range: poison
    | some none => return some true  -- an `undef` or poison index: poison
    | none => throw "extractelement at an index that is not a literal"
  | v@(.insertelement a b c) | v@(.shufflevector a b c) => do
    if (← all [a.val, b.val, c.val]) == some true then return some true
    -- The vector's type is the first operand's (`insertelement`) or has the mask's length.
    let ty : Raw.Ty := match v, a.ty, c.ty with
      | .shufflevector .., .vec sc _ e, .vec _ n _ => .vec sc n e
      | _, t, _ => t
    let some es := lanes? ⟨ty, v⟩ | throw "a vector operation the front end cannot evaluate"
    all (es.map (·.val))
where
  /-- `some b` when every value folds to a known answer, `b` their conjunction; `none` (either)
  when one may fold either way; an error when one cannot be told. -/
  all (vs : List Raw.Value) : Except String (Option Bool) :=
    vs.foldlM (fun acc v => do
      match acc, ← manifestConst? v with
      | some a, some b => return some (a && b)
      | _, _ => return none) (some true)
  /-- A vector index operand: `some (some k)` for the literal `k` (read unsigned at its width, as
  LLVM reads it), `some none` for `undef` or `poison`, `none` for anything else. -/
  index? (i : Raw.TValue) : Option (Option Nat) :=
    match i.ty, i.val with
    | .int w, .int k => some (some (k % (2 ^ w : Int)).toNat)
    | _, .undef | _, .poison => some none
    | _, _ => none
  /-- The elements of a fixed vector constant of `tv.ty`, as LLVM's constant folding selects them
  (`ConstantFold.cpp`): a vector literal, a splat, `zeroinitializer`, `undef` and `poison` (each
  element so), an `insertelement` at a literal index (poison out of range or at an `undef` index),
  a `shufflevector` with a literal mask (poison lanes poison); `none` for anything else. -/
  lanes? (tv : Raw.TValue) : Option (List Raw.TValue) :=
    match tv.ty, tv.val with
    | .vec false n _, .vector es => if es.length = n then some es else none
    | .vec false n _, .splat v => some (List.replicate n v)
    | .vec false n e, .zeroinitializer => some (List.replicate n ⟨e, .zeroinitializer⟩)
    | .vec false n e, .undef => some (List.replicate n ⟨e, .undef⟩)
    | .vec false n e, .poison => some (List.replicate n ⟨e, .poison⟩)
    | .vec false n e, .insertelement v x i => do
      let es ← lanes? v
      guard (es.length = n)
      match ← index? i with
      | some k => if k < n then some (es.set k x) else some (List.replicate n ⟨e, .poison⟩)
      | none => some (List.replicate n ⟨e, .poison⟩)
    | .vec false n e, .shufflevector a b m => do
      let as ← lanes? a
      let bs ← lanes? b
      let ms ← lanes? m
      guard (ms.length = n)
      let pick (l : Raw.TValue) : Option Raw.TValue := do
        match ← index? l with
        | some j => some (((as ++ bs)[j]?).getD ⟨e, .poison⟩)
        | none => some ⟨e, .poison⟩
      ms.mapM pick
    | _, _ => none
  /-- The global a constant is at a constant offset from (`IsConstantOffsetFromGlobal` in
  `ConstantFolding.cpp`: through `ptrtoint`, `ptrtoaddr`, `bitcast` and a `getelementptr` of
  literal indices). -/
  offsetBase? : Raw.Value → Option Raw.Name
    | .global g => some g
    | .cast op v _ =>
      if op == .ptrtoint || op == .ptrtoaddr || op == .bitcast then offsetBase? v.val else none
    | .gep _ _ _ b is => if is.all (·.val matches .int _) then offsetBase? b.val else none
    | _ => none

/-- **`llvm.is.constant(T %v)`** (`LangRef`, "`llvm.is.constant`"): "true if the argument is known
to be a manifest compile-time constant", folded before code generation, and "the result also
intentionally depends on the result of optimization passes". LLVM folds a manifest constant
(`manifestConst?`) to `true`, another constant to `false`, and a value that is not a constant to
`false` unless optimization made it one (after inlining, `%param` may fold to `true`). So the call
is elaborated as `freeze i1` of its answer, or of `poison` for a local: either result, the internal
choice of `freeze`, which the safety judgement quantifies over. A vector operation on a global that
the front end cannot evaluate is refused (`manifestConst?`). -/
def isConstantInst (c : Raw.Call) : FM IR.Inst := do
  unless c.ty matches .int 1 do throw "llvm.is.constant: the result is not i1"
  let [a] := c.args | throw "llvm.is.constant: expected one argument"
  let k : IR.Const ← match manifestConst? a.val with
    | .ok (some b) => pure (.int 1 (if b then 1 else 0))
    | .ok none => pure (.poison (.int 1))
    | .error why => throw s!"unsupported llvm.is.constant: {why}: whether LLVM folds it to its \
        elements is not modelled"
  return .freeze (.int 1) (.const k)

def noFmf (what : String) (f : Raw.FastMath) : FM Unit :=
  if f == {} then pure () else throw s!"unsupported fast-math flags on {what}"

/-- The flags of a `phi`, `select` or `call` (`what`): `contract` alone, which is accepted. On these
instructions it only marks them as part of an expression LLVM may contract
(`LangRef c46feed:4495-4500`): a contraction through a `phi` is offered only when the phi carries
it (`products`), the one through a `select` is refused without it, and none looks through a call
(`contractions`). The value flags are rejected, as before: they would make the result poison,
which is not modelled on these instructions. -/
def noFmfButContract (what : String) (f : Raw.FastMath) : FM Unit :=
  noFmf what { f with contract := false }

/-- The shuffle mask as lane indices (`none` = a poison lane). -/
def shuffleMask (m : Raw.TValue) : FM (List (Option Nat)) := do
  let n ← match m.ty with
    | .vec false n _ => pure n
    | _ => throw "shufflevector mask is not a fixed vector"
  let lane : Raw.Value → FM (Option Nat)
    | .int k => if k ≥ 0 then pure (some k.toNat) else throw "negative shufflevector mask lane"
    | .undef | .poison => pure none
    | v => throw s!"unsupported shufflevector mask lane {valueKind v}"
  match m.val with
  | .vector es => es.mapM (lane ·.val)
  | .zeroinitializer => pure (List.replicate n (some 0))
  | .undef | .poison => pure (List.replicate n none)
  | .splat v => do return List.replicate n (← lane v.val)
  | v => throw s!"unsupported shufflevector mask {valueKind v}"

/-! ## Floating point (docs: floating point, "Fast math flags") -/

/-- The value flags of a floating-point instruction (`what`). `contract` is accepted: the
contractions it allows are recorded by `contractions` on `fadd`, `fsub` and `fmul`; on the other
instructions it has no effect of its own (docs: floating point, "Fast math flags"). The other
rewrite flags (`reassoc`, `arcp`, `afn`) and `fast` are rejected: they have no per-instruction set
of results. -/
def elabFmf (what : String) (f : Raw.FastMath) : FM IR.FFlags := do
  if f.fast then throw s!"unsupported fast-math flag fast on {what}"
  for (b, n) in [(f.reassoc, "reassoc"), (f.arcp, "arcp"), (f.afn, "afn")] do
    if b then throw s!"unsupported fast-math flag {n} on {what}"
  return { nnan := f.nnan, ninf := f.ninf, nsz := f.nsz }

/-- The flags of an `fcmp`: "the only flags that have any effect on its semantics are … `nnan`,
`ninf`, and `reassoc`" (`LangRef c46feed:13971-13974`), so `nsz`, `contract`, `arcp` and `afn` are
accepted and have no effect; `reassoc`, and `fast`, which includes it, have an effect that LangRef
does not give, and are rejected. -/
def elabFcmpFmf (f : Raw.FastMath) : FM IR.FFlags := do
  if f.fast || f.reassoc then
    throw s!"unsupported fast-math flag {if f.fast then "fast" else "reassoc"} on fcmp"
  return { nnan := f.nnan, ninf := f.ninf }

/-- The format of a floating-point instruction's (`what`) operands: a scalar format other than
`x86_fp80`, whose arithmetic is not modelled (`FTy.arith`); vectors are out of scope. -/
def fpFormat (what : String) (t : IR.Ty) : FM IR.FTy :=
  match t with
  | .fp f => if f.arith then pure f else throw s!"unsupported {what} on x86_fp80"
  | .vec _ (.fp _) => throw s!"unsupported {what} on {showIRTy t} (vectors are out of scope)"
  | _ => throw s!"{what} on {showIRTy t} (LLVM: invalid operand type for instruction)"

def elabFBinOp : Raw.FBinOp → IR.FBinOp
  | .fadd => .fadd | .fsub => .fsub | .fmul => .fmul | .fdiv => .fdiv | .frem => .frem

def elabFCmpPred : Raw.FCmpPred → IR.FCmpPred
  | .ffalse => .false | .oeq => .oeq | .ogt => .ogt | .oge => .oge | .olt => .olt | .ole => .ole
  | .one => .one | .ord => .ord | .ueq => .ueq | .ugt => .ugt | .uge => .uge | .ult => .ult
  | .ule => .ule | .une => .une | .uno => .uno | .ftrue => .true

/-- The FP conversion a raw conversion is, if any. -/
def fpCastOp? : Raw.CastOp → Option IR.FCastOp
  | .fptrunc => some .fptrunc | .fpext => some .fpext | .fptoui => some .fptoui
  | .fptosi => some .fptosi | .uitofp => some .uitofp | .sitofp => some .sitofp
  | _ => none

/-- An FP conversion `op` of `v` to `dst`. Fast-math flags only on `fptrunc`, `fpext`, `uitofp`
and `sitofp` (`LangRef c46feed:4456-4461`), `nneg` only on `uitofp` (`LangRef c46feed:13402`);
vectors and `x86_fp80` are refused. -/
def elabFCast (p : Pos) (op : IR.FCastOp) (fl : IR.CastFlags) (fmf : Raw.FastMath)
    (v : Raw.TValue) (dst : Raw.Ty) : FM IR.Inst := do
  let name := match op with
    | .fptrunc => "fptrunc" | .fpext => "fpext" | .fptoui => "fptoui" | .fptosi => "fptosi"
    | .uitofp => "uitofp" | .sitofp => "sitofp"
  let (src, a) ← topd p v
  let dst ← FM.ty dst
  -- `fptrunc contract`: LLVM drops the inner rounding of two (`fptrunc (fptrunc x)`) and of a
  -- narrowing then widening pair (`DAGCombiner.cpp` at the pin, `visitFP_ROUND`:21109-21114,
  -- `visitFP_EXTEND`:21167), both keyed on the `fptrunc`'s `contract`; not modelled.
  if op matches .fptrunc && fmf.contract then
    throw "unsupported fast-math flag contract on fptrunc (LLVM may drop its rounding)"
  let fmf ← if op matches .fptoui | .fptosi then do noFmf name fmf; pure {}
    else elabFmf name fmf
  if fl.nuw || fl.nsw || (fl.nneg && !(op matches .uitofp)) then
    throw s!"invalid flags on {name}"
  if src.isVec || dst.isVec then
    throw s!"unsupported {name} on vectors (vectors are out of scope)"
  if src == .fp .x86_fp80 || dst == .fp .x86_fp80 then
    throw s!"unsupported {name} of x86_fp80 (its arithmetic is not modelled)"
  unless op.ok fmf fl.nneg src dst do
    throw s!"invalid cast opcode for cast from {showIRTy src} to {showIRTy dst} (LLVM: {name})"
  return .fcast op fmf fl.nneg src dst a

/-! ## Atomics (docs: memory model and atomic orderings, "Which atomic accesses are modelled") -/

/-! ## Contraction (`contract`, docs: floating point, "Contractions")

`contract` lets LLVM compute a multiply-add with one rounding instead of two (LangRef "Fast-Math
Flags", `LangRef c46feed:4539-4543`). The flag is a permission, so the semantics offers the fused
result next to the separately rounded one (`IR.fbinCVal`), for each pattern LLVM may fuse. The front
end finds the patterns on the SSA names and records them on the instruction (`IR.Contraction`).
The set, checked against llvm-project at the pin (`c46feed91da4`):

* `fadd contract` of a product and an addend, either order: `fma(x, y, z)` (`DAGCombiner.cpp`,
  `visitFADDForFMACombine`:18963, :18970); `fsub contract`: `fma(x, y, -z)` and `fma(-x, y, z)`
  (`visitFSUBForFMACombine`:19178-19192).
* A product is an `fmul contract` of the instruction's format, or an `fdiv contract x, C` whose
  literal `C` has an exact, normal inverse (`recipBits?`): InstCombine turns it into
  `fmul contract x, 1/C` with the `fdiv`'s flags (`foldFDivConstantDivisor`,
  `InstCombineMulDivRem.cpp:1995-2011` at `llvmorg-23.1.6`; the `arcp` branch is out, `arcp` is
  rejected), a product of `(x, 1/C)`. It is seen through exact steps: a negation
  (`fneg`, `fsub ±0.0, m`, `fmul m, -1.0`: :19217-19224, :19790, :20006, which DAGCombiner turns
  into `fneg`, and `fadd` of an `fneg` canonicalised to `fsub`), a widening `fpext` (:19014-19036,
  :19232-19292; LangRef-compatible, though only formed where `isFPExtFoldable`, not on x86-64 or
  nvptx64, so a widening without `contract` ends the pattern, as both LangRef and the backend
  read it), and an arm of a `select` with an `i1` condition, the contraction then guarded by the
  condition (`foldSelectOfBinops`:31604-31650 makes one `fmul` of two; the `select`'s own flags are
  not read). LLVM reads no flag on the `fneg` and `select`; LangRef's letter asks `contract` of
  every instruction of the expression (`LangRef c46feed:4498-4500`), so a pattern through one
  without it is recorded refused (`IR.Contraction.refused`; the letter against the backends): the
  step that would offer it is `unsupported` where its guard holds, the module elaborates.
* `fmul contract` of `fadd x, ±1.0`, `fsub ±1.0, x` or `fsub x, ±1.0` and `y`: `fma(±x, y, ±y)`
  (`visitFMULForFMADistributiveCombine`:19479-19523). LLVM reads neither the `fadd`'s nor the
  `fsub`'s `contract`; it requires `ninf` on the multiply's first operand when that is an `fadd`,
  else on its second (:19454-19456), which need not be the one fused. LangRef's letter asks
  `contract` of the `fadd`/`fsub` too: without it, refused (`IR.Contraction.refused`).

* Through a `phi`, which LLVM forms after a middle-end pass moves the instructions together
  (`foldPHIArgBinOpIntoPHI`, tail duplication): on the edge from a predecessor whose incoming value
  is a product, guarded by a new `i1` parameter of the phi's block, true on that edge
  (`phiGuardNeeds`, `addPhiGuards`, `FnCtx.phiGuards`). Offered when the phi carries `contract`
  (LangRef's letter) and the product's operands are defined in a block that strictly dominates the
  phi's, so that they hold at the instruction the values they had on that edge
  (`Product.available`); refused otherwise (`IR.Contraction.refused`).
* A contraction has one guard: a product already guarded (through a `phi` or on a `select` arm)
  that passes through a second `phi` or `select` arm is refused, guarded by the outer one
  (`Product.ok`).
* The search reads any number of exact steps (`products`). Below a guard, a second `select` or phi
  is only asked whether a product lies behind it (`secondGuard`, `anyProduct`), each local read
  once, since what lies there is refused whatever it is: the search ends, also on a cycle through
  phis, in time linear in the function, even where the arms of `select`s share values.

Not offered: the forms that also need `reassoc` (rejected) or reassociate an existing `fma`
(:18983-19005, :19054-19126, :19314-19409; the last group fires without `reassoc` on nvptx64, but
only through `fpext` of a format `isFPExtFoldable` accepts, which nvptx64 does not).

Refused: contractions through memory or a call, which LLVM forms after a middle-end pass has moved
the instructions together (GVN, EarlyCSE or InstCombine forward a stored value to its load; the
inliner joins a callee and its caller). The search does not follow a value through memory or a
call, so where a product of the module may cross one (`Elab.contractCrosses`), each operand read
from memory, a call or a parameter is a refused product (`opaqueLeaf`), and the step is
`unsupported` where it is reached: more than LLVM may fuse, never less (docs: floating point,
"Floating-point contraction across passes"). -/

/-- The value flags among a raw instruction's fast-math flags. -/
def valueFlags (f : Raw.FastMath) : IR.FFlags :=
  { nnan := f.nnan || f.fast, ninf := f.ninf || f.fast, nsz := f.nsz || f.fast }

/-- The join of two sets of value flags: every flag of either. -/
def joinFlags (a b : IR.FFlags) : IR.FFlags :=
  { nnan := a.nnan || b.nnan, ninf := a.ninf || b.ninf, nsz := a.nsz || b.nsz }

/-- A floating-point literal of format `f` (`1.0`, `0x3FF0000000000000`), as bits; `none` for
any other value. -/
def fpLit? (f : IR.FTy) (v : Raw.Value) : FM (Option (BitVec f.width)) := do
  let .float s := v | return none
  match FpLit.bits f s with
  | .ok b => return some (BitVec.ofNat f.width b)
  | .error _ => return none

/-- `v` is the literal `±1.0` (`one`) or `±0.0` (not `one`) of format `f`; `some true` for the
negative one. -/
def fpUnit? (f : IR.FTy) (one : Bool) (v : Raw.Value) : FM (Option Bool) := do
  let some x ← fpLit? f v | return none
  if one then
    if x == IR.FP.itofp true f (1 : BitVec 2) then return some false
    if x == IR.FP.itofp true f (-1 : BitVec 2) then return some true
    return none
  else return if IR.FP.isZero f x then some (x.msb) else none

/-- **The bits of `1/C`, when it is exact and normal**, for `C` the bits of format `f`: a normal
power of two whose inverse is normal (an exponent field `e` with `1 ≤ e ≤ 2^k - 3`, `k` the
exponent bits; the inverse's is `2^k - 2 - e`), the sign kept. LLVM's test for turning `fdiv x, C`
into `fmul x, 1/C` without `arcp`: `C` has an exact inverse (`APFloat::getExactInverse`: a power
of two, not a denormal) and `1/C` is normal (`foldFDivConstantDivisor`,
`InstCombineMulDivRem.cpp:1995-2011` at `llvmorg-23.1.6`). `none` for `x86_fp80`, whose arithmetic
is not modelled. -/
def recipBits? (f : IR.FTy) (c : Nat) : Option Nat :=
  let m := f.fracBits
  let k := f.expBits
  let e := c / 2 ^ m % 2 ^ k
  if f.arith && c % 2 ^ m == 0 && 1 ≤ e && e + 3 ≤ 2 ^ k then
    some (c / 2 ^ (f.width - 1) * 2 ^ (f.width - 1) + (2 ^ k - 2 - e) * 2 ^ m)
  else none

/-- The literal `f0x…` of format `f` with bits `b` (`FpLit.bits`: as many digits as the format has
bits / 4). -/
def fpBitsLit (f : IR.FTy) (b : Nat) : Raw.Value :=
  let ds := Nat.toDigits 16 b
  .float ("f0x" ++ String.ofList (List.replicate (f.width / 4 - ds.length) '0' ++ ds))

/-- **The reciprocal literal of an `fdiv contract x, C`**: `1/C` as a literal of format `f`, when
`C` is a literal of format `f` whose inverse is exact and normal (`recipBits?`); `none` otherwise.
InstCombine makes the `fdiv` the product `x * (1/C)` with the `fdiv`'s flags. -/
def recipLit? (f : IR.FTy) (c : Raw.Value) : Option Raw.Value :=
  match c with
  | .float s =>
    match FpLit.bits f s with
    | .ok b => (recipBits? f b).map (fpBitsLit f)
    | .error _ => none
  | _ => none

/-- A product `contractions` may fuse: `fmul contract x, y`, or `fdiv contract x, C` as `(x, 1/C)`
(`recipLit?`), at format `src.getD f` (the format of
the instruction that reads it, `f`, unless widened from `src`), negated when `neg`, under the value
flags `fl` of the instructions on the way, on the arm `guard` of a `select`. -/
structure Product where
  /-- The multiplicand, as written. -/
  x : Raw.Value
  /-- The multiplier, as written. -/
  y : Raw.Value
  /-- The format of the `fmul` when an `fpext` widens it; `none`: the reader's format. -/
  src : Option IR.FTy := none
  /-- An odd number of negations on the way. -/
  neg : Bool := false
  /-- The value flags of the instructions on the way, joined. -/
  fl : IR.FFlags := {}
  /-- The condition of the `select` whose arm the product is, and the arm (`true`: the first). -/
  guard : Option (Raw.Value × Bool) := none
  /-- Every instruction on the way carries `contract`, as LangRef's letter asks of an expression
  that is contracted ("all of the instructions have the necessary rewrite-based flag present on
  them", `LangRef c46feed:4498-4500`). -/
  letter : Bool := true
  /-- The semantics can offer it: `false` for the products behind a second guard, a `phi` or a
  `select` arm below another (`secondGuard`). A contraction has one guard, so they are refused,
  guarded by the outer one. -/
  ok : Bool := true
  /-- The block of the `phi` the product flows through: its multiplicand and multiplier must be
  defined in a block that strictly dominates it to be read where the instruction is
  (`Product.available`). -/
  phiBlk : Option Nat := none

/-- `q` negated by an instruction with fast-math flags `fmf`. -/
def Product.negate (fmf : Raw.FastMath) (q : Product) : Product :=
  { q with neg := !q.neg, fl := joinFlags q.fl (valueFlags fmf),
           letter := q.letter && (fmf.contract || fmf.fast) }

/-- **A value whose producer the search cannot see**: read from memory (`load`, `va_arg`, an
`atomicrmw`'s old value), returned by a call, or taken out of an aggregate or a vector, or
reinterpreted (`bitcast`, `freeze`). A parameter or an `invoke` result, which `FnCtx.rawDefs` does
not hold, is one too. -/
def opaqueDef : Raw.Inst → Bool
  | .load .. | .vaArg .. | .atomicrmw .. | .call .. | .extractvalue .. | .extractelement ..
  | .shufflevector .. | .freeze .. => true
  | .cast op .. => op == .bitcast
  | _ => false

/-- **A refused product at an opaque leaf** `n` (`opaqueDef`, or no definition in `FnCtx.rawDefs`)
when `on`: a product of the module may reach it through memory or a call (`FnCtx.crossProduct`,
`FnCtx.crossSum`), which LLVM may fuse once a middle-end pass has moved the instructions together
(GVN, EarlyCSE or InstCombine forward a stored value to its load; the inliner joins a callee and
its caller), after which DAGCombiner reads the product as an operand (`visitFADDForFMACombine`,
`DAGCombiner.cpp:18458-18500` at `llvmorg-23.1.6`). The semantics does not follow a value's
producer through memory or a call, so it refuses them all. -/
def opaqueLeaf (on : Bool) (n : Raw.Name) (d : Option Raw.Inst) : List Product :=
  if on && d.all opaqueDef then [{ x := .local n, y := .local n, ok := false }] else []

/-- **Whether a product lies behind `v` at format `f`**, through any number of `products`' steps,
the arms of a `select` and the incoming values of a phi included, without guards: asked at a second
guard, behind which every product is refused (`secondGuard`). `seen`, threaded through the search,
holds the locals already read: each is read once, so the search ends, also on a cycle through
phis, in time linear in the function. `fuel`, the number of locals plus one, does not run out: a
path reads distinct locals of `FnCtx.rawDefs`. -/
def anyProduct : Nat → IR.FTy → Raw.Value → Std.HashSet Raw.Name →
    FM (Bool × Std.HashSet Raw.Name)
  | fuel + 1, f, .local n, seen => do
    if seen.contains n then return (false, seen)
    let seen := seen.insert n
    let ctx ← read
    let some d := ctx.rawDefs.get? n | return (!(opaqueLeaf ctx.crossProduct n none).isEmpty, seen)
    if !(opaqueLeaf ctx.crossProduct n (some d)).isEmpty then return (true, seen)
    let mut next : List (IR.FTy × Raw.Value) := []
    match d with
    | .fbin .fmul fmf t x y =>
      unless (← FM.ty t) == .fp f do return (false, seen)
      if fmf.contract then return (true, seen)
      for (m, c) in [(x, y), (y, x)] do
        if (← fpUnit? f true c) == some true then next := next ++ [(f, m)]
    | .fbin .fdiv fmf t _ y =>
      unless (← FM.ty t) == .fp f do return (false, seen)
      if fmf.contract && (recipLit? f y).isSome then return (true, seen)
    | .fbin .fsub _ t c m =>
      unless (← FM.ty t) == .fp f do return (false, seen)
      if (← fpUnit? f false c).isSome then next := [(f, m)]
    | .fneg _ m =>
      unless (← FM.ty m.ty) == .fp f do return (false, seen)
      next := [(f, m.val)]
    | .cast .fpext _ fmf m dst =>
      unless (← FM.ty dst) == .fp f do return (false, seen)
      let .fp g ← FM.ty m.ty | return (false, seen)
      if fmf.contract || fmf.fast then next := [(g, m.val)]
    | .select _ c u w =>
      unless (← FM.ty c.ty) == .int 1 do return (false, seen)
      next := [(f, u.val), (f, w.val)]
    | .phi _ t inc =>
      unless (← FM.ty t) == .fp f do return (false, seen)
      next := inc.map fun (v, _) => (f, v)
    | _ => pure ()
    let mut seen := seen
    for (g, m) in next do
      let (b, s) ← anyProduct fuel g m seen
      if b then return (true, s)
      seen := s
    return (false, seen)
  | 0, _, .local n, seen => return ((← read).rawDefs.contains n && !seen.contains n, seen)
  | _, _, _, seen => return (false, seen)

/-- **A second guard**: below a guard, the `select` or phi `v` would guard its products again. A
contraction has one guard, so they are refused, guarded by the outer one (`Product.ok`), whatever
they are: one refused product stands for them when there is one (`anyProduct`), none otherwise. -/
def secondGuard (f : IR.FTy) (v : Raw.Value) : FM (List Product) := do
  let (b, _) ← anyProduct ((← read).rawDefs.size + 1) f v {}
  return if b then [{ x := v, y := v, ok := false }] else []

/-- The fuel of `products`, more than the length of any path of its search: a path reads each
local at most once before the first guard and once between the two (only a phi closes a cycle, and
a phi is a guard), and stops at the second guard. -/
def productFuel : FM Nat := return 2 * (← read).rawDefs.size + 2

/-- The products `v` is at format `f` (see the module section above): the `fmul contract` itself,
an `fdiv contract` by a literal with an exact normal inverse (`recipLit?`), their negations,
`fpext`, the arms of a `select` and the edges of a phi, through any number of exact
steps (`fuel`, from `productFuel`, does not run out; if it did, the product would be refused, never
dropped). `guarded`: `v` is below a guard (a `select` arm or a phi edge), where a `select` or a phi
is a second guard (`secondGuard`). -/
def products : Nat → Bool → IR.FTy → Raw.Value → FM (List Product)
  | fuel + 1, guarded, f, .local n => do
    let ctx ← read
    let some d := ctx.rawDefs.get? n | return opaqueLeaf ctx.crossProduct n none
    match d with
    | .fbin .fmul fmf t x y => do
      unless (← FM.ty t) == .fp f do return []
      let mut out : List Product :=
        if fmf.contract then [{ x, y, fl := valueFlags fmf }] else []
      for (m, c) in [(x, y), (y, x)] do
        if (← fpUnit? f true c) == some true then
          out := out ++ (← products fuel guarded f m).map (·.negate fmf)
      return out
    | .fbin .fdiv fmf t x y => do
      unless (← FM.ty t) == .fp f do return []
      let some r := recipLit? f y | return []
      return if fmf.contract then [{ x, y := r, fl := valueFlags fmf }] else []
    | .fbin .fsub fmf t c m => do
      unless (← FM.ty t) == .fp f do return []
      if (← fpUnit? f false c).isSome then
        return (← products fuel guarded f m).map (·.negate fmf)
      return []
    | .fneg fmf m => do
      unless (← FM.ty m.ty) == .fp f do return []
      return (← products fuel guarded f m.val).map (·.negate fmf)
    | .cast .fpext _ fmf m dst => do
      unless (← FM.ty dst) == .fp f do return []
      let .fp g ← FM.ty m.ty | return []
      -- Without `contract` the `fpext` ends the pattern: on the supported targets DAGCombiner does
      -- not fold through it (`isFPExtFoldable`), so the letter and the backend agree on the
      -- separately rounded result.
      if !(fmf.contract || fmf.fast) then return []
      return (← products fuel guarded g m.val).map fun q =>
        { q with src := some (q.src.getD g), fl := joinFlags q.fl (valueFlags fmf) }
    | .select sfmf c u w => do
      unless (← FM.ty c.ty) == .int 1 do return []
      if guarded then return (← secondGuard f (.local n))
      let arm (b : Bool) (v : Raw.Value) : FM (List Product) := do
        return (← products fuel true f v).map fun q =>
          { q with guard := some (c.val, b), letter := q.letter && (sfmf.contract || sfmf.fast) }
      return (← arm true u.val) ++ (← arm false w.val)
    | .phi fmf t inc => do
      -- LLVM forms a contraction through a phi after a middle-end pass moves the instructions
      -- together (`foldPHIArgBinOpIntoPHI`, tail duplication): on the edge from a predecessor whose
      -- incoming value is a product, guarded by the block's parameter for that edge
      -- (`FnCtx.phiGuards`). LangRef's letter asks `contract` of the phi too.
      unless (← FM.ty t) == .fp f do return []
      if guarded then return (← secondGuard f (.local n))
      let ctx ← read
      if ctx.phiProbe then
        modify fun st => { st with probed := st.probed.push n }
        return []
      let some J := ctx.shapes.findIdx? (·.phis.any (·.1 == n)) | return []
      let mut out : List Product := []
      for (v, pred) in inc do
        let some g := ctx.phiGuards.get? (n, pred) | continue
        for q in ← products fuel true f v do
          out := out ++ [{ q with guard := some (.local g, true),
                                  letter := q.letter && (fmf.contract || fmf.fast),
                                  phiBlk := some J }]
      return out
    | d => return opaqueLeaf ctx.crossProduct n (some d)
  | 0, _, _, .local n => do
    if (← read).rawDefs.contains n then return [{ x := .local n, y := .local n, ok := false }]
    return []
  | _, _, _, _ => return []

/-- An operand of a contraction read at `p`: `v` at format `src.getD f`, widened from `src`,
negated when `neg`. -/
def fmaOpd (p : Pos) (f : IR.FTy) (v : Raw.Value) (src : Option IR.FTy) (neg : Bool) :
    FM IR.FmaOpd := do
  return { o := ← opd p (.fp (src.getD f)) v, src, neg }

/-- The contraction of product `q`, negated when `negP`, with the addend `z`, under the
instruction's value flags `fl`. -/
def Product.contraction (p : Pos) (f : IR.FTy) (fl : IR.FFlags) (negP : Bool) (z : IR.FmaOpd)
    (q : Product) : FM IR.Contraction := do
  let guard ← q.guard.mapM fun (c, b) => do return (← opd p (.int 1) c, b)
  return { a := ← fmaOpd p f q.x q.src (q.neg != negP), b := ← fmaOpd p f q.y q.src false, c := z,
           fl := joinFlags fl q.fl, guard }

/-- `v` is defined in a block that strictly dominates block `J` (or is no local): read where an
instruction `J` dominates is, it has the value it had on the edge into `J` (no path from that edge
re-enters its defining block before leaving `J` again). -/
def availOutside (J : Nat) (v : Raw.Value) : FM Bool := do
  match v with
  | .local n =>
    match (← get).defs.get? n with
    | some (.val blk _ _) => return blk != J && (← read).cfg.dominates blk J
    | _ => return false
  | _ => return true

/-- **The product's operands can be read where the instruction is**: always without a phi; through
a phi of block `J`, when both are defined outside `J`, in a block that dominates it
(`availOutside`). -/
def Product.available (q : Product) : FM Bool := do
  match q.phiBlk with
  | none => return true
  | some J => return (← availOutside J q.x) && (← availOutside J q.y)

/-- **A refused contraction** (`IR.Contraction.refused`) on the arm `guard` of a `select` or a
`phi`, read at `p`: LLVM may form it, the semantics makes no claim on it. Its operands are not
read; the addend `z`, which the instruction reads anyway, fills them. -/
def refusedContraction (p : Pos) (z : IR.FmaOpd) (guard : Option (Raw.Value × Bool)) :
    FM IR.Contraction := do
  let guard ← guard.mapM fun (c, b) => do return (← opd p (.int 1) c, b)
  return { a := z, b := z, c := z, guard, refused := true }

/-- The contractions of `op a, b` with flags `fl` at format `f`, carrying `contract`, read at `p`
(the set above); refused (`refusedContraction`) where one would pass through an instruction
without `contract`. -/
def contractions (p : Pos) (op : Raw.FBinOp) (fl : IR.FFlags) (f : IR.FTy) (a b : Raw.Value) :
    FM (List IR.Contraction) := do
  let fuse (m : Raw.Value) (negP : Bool) (z : IR.FmaOpd) : FM (List IR.Contraction) := do
    let qs ← products (← productFuel) false f m
    qs.mapM fun q => do
      if q.letter && q.ok && (← q.available) then q.contraction p f fl negP z
      else refusedContraction p z q.guard
  match op with
  | .fadd =>
    return (← fuse a false (← fmaOpd p f b none false)) ++ (← fuse b false (← fmaOpd p f a none false))
  | .fsub =>
    return (← fuse a false (← fmaOpd p f b none true)) ++ (← fuse b true (← fmaOpd p f a none false))
  | .fmul =>
    -- `(x + c) * y`, `(c - x) * y`, `(x - c) * y` with `c = ±1.0`: `fma(±x, y, ±y)`.
    let mut out := #[]
    for (s, y) in [(a, b), (b, a)] do
      let .local n := s | continue
      let ctx ← read
      let d? := ctx.rawDefs.get? n
      if !(opaqueLeaf ctx.crossSum n d?).isEmpty then
        out := out.push (← refusedContraction p (← fmaOpd p f y none false) none)
        continue
      let some d := d? | continue
      let form : Option (Raw.Value × Bool × Bool × Raw.FastMath) ← match d with
        | .fbin .fadd fmf t u v => do
          if (← FM.ty t) != .fp f then pure none else
          match ← fpUnit? f true v, ← fpUnit? f true u with
          | some cn, _ => pure (some (u, false, cn, fmf))
          | none, some cn => pure (some (v, false, cn, fmf))
          | none, none => pure none
        | .fbin .fsub fmf t u v => do
          if (← FM.ty t) != .fp f then pure none else
          match ← fpUnit? f true u, ← fpUnit? f true v with
          | some cn, _ => pure (some (v, true, cn, fmf))
          | none, some cn => pure (some (u, false, !cn, fmf))
          | none, none => pure none
        | _ => pure none
      let some (x, nx, nc, fmf) := form | continue
      unless fmf.contract || fmf.fast do
        out := out.push (← refusedContraction p (← fmaOpd p f y none false) none)
        continue
      out := out.push
        { a := ← fmaOpd p f x none nx, b := ← fmaOpd p f y none false,
          c := ← fmaOpd p f y none nc, fl := joinFlags fl (valueFlags fmf) }
    return out.toList
  | _ => return []

/-- **The phis a contraction may pass through, and their predecessors whose incoming value is a
product** (block, phi, predecessor): from each operand of an `fadd` or `fsub` with `contract`, the
phis `products` reaches before any guard (`FnCtx.phiProbe`), then, for each, the incoming values
that give `products` a product below that guard, a refused one behind a second guard included.
Each such pair gets a guard (`addPhiGuards`). A phi below a guard needs none: it is a second guard
(`secondGuard`). -/
def phiGuardNeeds : FM (List (Nat × Raw.Name × Raw.Name)) := do
  let ctx ← read
  let fuel ← productFuel
  for sh in ctx.shapes do
    for st in sh.body do
      match st.op with
      | .fbin op fmf t a b =>
        if (op matches .fadd | .fsub) && (fmf.contract || fmf.fast) then
          tryCatch (do
            if let .fp ff ← FM.ty t then
              discard <| products fuel false ff a
              discard <| products fuel false ff b) fun _ => pure ()
      | _ => pure ()
  let mut out : List (Nat × Raw.Name × Raw.Name) := []
  for pn in (← get).probed.toList.eraseDups do
    let some J := ctx.shapes.findIdx? (·.phis.any (·.1 == pn)) | continue
    let some (_, t, inc) := ctx.shapes[J]!.phis.find? (·.1 == pn) | continue
    let .fp ff := t | continue
    for (v, pred) in inc do
      let qs ← tryCatch (products fuel true ff v) fun _ => pure []
      unless qs.isEmpty do out := out ++ [(J, pn, pred)]
  return out.eraseDups

/-- **The guard parameters of the contractions through a phi**: for each (block `J`, phi, predecessor)
of `needs`, a new `i1` parameter of `J`, after its phis, `true` on the edges from that predecessor
and `false` on the others, under a name no local of the function has (`allNames`); and the map
from (phi, predecessor) to it (`FnCtx.phiGuards`). -/
def addPhiGuards (allNames : Std.HashSet Raw.Name) (shapes : Array Shape)
    (needs : List (Nat × Raw.Name × Raw.Name)) :
    Array Shape × Std.HashMap (Raw.Name × Raw.Name) Raw.Name := Id.run do
  let mut shapes := shapes
  let mut guards : Std.HashMap (Raw.Name × Raw.Name) Raw.Name := {}
  let mut k := 0
  for (J, pn, pred) in needs do
    let fresh := (List.range (allNames.size + 1)).find? fun i =>
      !allNames.contains (.named s!"contract.guard.{k + i}")
    let i := fresh.getD 0
    let nm : Raw.Name := .named s!"contract.guard.{k + i}"
    k := k + i + 1
    let some (_, _, inc) := (shapes[J]?.map (·.phis)).getD [] |>.find? (·.1 == pn) | continue
    let gp := (nm, IR.Ty.int 1, inc.map fun (_, pr) => (Raw.Value.bool (pr == pred), pr))
    shapes := shapes.modify J fun sh => { sh with phis := sh.phis ++ [gp] }
    guards := guards.insert (pn, pred) nm
  return (shapes, guards)

/-- An atomic ordering. -/
def elabOrd : Raw.AtomicOrdering → IR.AtomicOrd
  | .unordered => .unordered | .monotonic => .monotonic | .acquire => .acquire
  | .release => .release | .acq_rel => .acqRel | .seq_cst => .seqCst

/-- `syncscope("…")` (`LangRef c46feed:4292-4312`): none is the system scope, `"singlethread"`
the thread's own. A target-specific scope is refused: x86-64 defines none, and on another
target its meaning is the target's (docs: memory model and atomic orderings, "Synchronisation scopes
and unordered"). -/
def elabScope : Option String → FM IR.SyncScope
  | none => pure .system
  | some "singlethread" => pure .singleThread
  | some s => do
    if (← read).mc.gpu then
      throw s!"unsupported syncscope(\"{s}\"): the synchronization scopes of nvptx64 (block, \
        cluster, device) are not in the semantics"
    throw s!"unsupported syncscope(\"{s}\"): x86-64 defines no target synchronization scope"

/-- `elementwise` on a type that is not a vector is invalid IR (`LangRef c46feed:4317-4319`; llvm-as:
"atomicrmw elementwise operand must be a fixed vector type"). Checked before the refusal of
`elementwise` atomics: an unsupported statement in an unreachable block is skipped
(`Elab.Dead`), an invalid one rejects the module, as LLVM does. -/
def elementwiseTy (what : String) (t : IR.Ty) (elementwise : Bool) : FM Unit := do
  if elementwise && !t.isVec then
    throw s!"{what} elementwise operand must be a fixed vector type (LLVM: {showIRTy t})"

/-- The type of an atomic access (`what` names it): `elementwise` on a scalar is invalid
(`elementwiseTy`); vector and `elementwise` atomics are refused (the accesses
of the instance are scalar; docs: memory model and atomic orderings, "Which atomic accesses are
modelled"); otherwise the type must pass LLVM's verifier rule (`Ty.atomicOk`;
`Verifier::checkAtomicMemAccessSize`). -/
def atomicTy (what : String) (t : IR.Ty) (elementwise : Bool) : FM Unit := do
  elementwiseTy what t elementwise
  if elementwise then throw s!"unsupported {what} elementwise (elementwise atomics are out of scope)"
  if t.isVec then throw s!"unsupported {what} of {showIRTy t} (vector atomics are out of scope)"
  if t.ptrSpace != 0 then
    throw s!"unsupported {what} of {showIRTy t} (atomics in address spaces other than 0 are out \
      of scope)"
  unless t matches .int _ | .ptr | .fp _ do
    throw s!"{what} operand must have integer, pointer, or floating point type (LLVM: {showIRTy t})"
  unless t.atomicOk do
    throw s!"atomic memory access' operand must have a power-of-two size of at least a byte \
      (LLVM: {showIRTy t})"

/-- The atomic part of a `load atomic` or `store atomic`. -/
def elabAtomic (what : String) (t : IR.Ty) (a : Raw.Atomic) : FM IR.Atomic := do
  atomicTy what t a.elementwise
  return { ord := elabOrd a.ordering, scope := ← elabScope a.scope }

/-- An `atomicrmw` operation at operand type `t` (`LangRef c46feed:12779-12781`; LLVM's
`Verifier::visitAtomicRMWInst`). The floating-point operations other than `fadd` and `fsub` are
refused: they are the `llvm.maxnum` family's, which the semantics runs as intrinsics
(`IR.FP.minMax`), not as atomic operations. -/
def elabRmwOp (op : Raw.RMWOp) (t : IR.Ty) : FM IR.RmwOp := do
  let name := match op with
    | .xchg => "xchg" | .add => "add" | .sub => "sub" | .and => "and" | .nand => "nand"
    | .or => "or" | .xor => "xor" | .max => "max" | .min => "min" | .umax => "umax"
    | .umin => "umin" | .uinc_wrap => "uinc_wrap" | .udec_wrap => "udec_wrap"
    | .usub_cond => "usub_cond" | .usub_sat => "usub_sat" | .fadd => "fadd" | .fsub => "fsub"
    | .fmax => "fmax" | .fmin => "fmin" | .fmaximum => "fmaximum" | .fminimum => "fminimum"
    | .fmaximumnum => "fmaximumnum" | .fminimumnum => "fminimumnum"
  let int (o : IR.RmwOp) : FM IR.RmwOp := do
    unless t matches .int _ do throw s!"atomicrmw {name} operand must have an integer type"
    pure o
  let fpOnly : FM Unit := do
    unless t matches .fp _ do throw s!"atomicrmw {name} operand must have a floating-point type"
  match op with
  | .xchg =>
    unless t matches .int _ | .fp _ | .ptr _ do
      throw "atomicrmw xchg operand must have an integer, floating point, or pointer type"
    pure .xchg
  | .add => int .add | .sub => int .sub | .and => int .and | .nand => int .nand
  | .or => int .or | .xor => int .xor | .max => int .max | .min => int .min
  | .umax => int .umax | .umin => int .umin | .uinc_wrap => int .uincWrap
  | .udec_wrap => int .udecWrap | .usub_cond => int .usubCond | .usub_sat => int .usubSat
  | .fadd => do fpOnly; pure .fadd
  | .fsub => do fpOnly; pure .fsub
  | .fmax | .fmin | .fmaximum | .fminimum | .fmaximumnum | .fminimumnum => do
    fpOnly
    throw s!"unsupported atomicrmw {name} (the semantics models the llvm.maxnum family as \
      intrinsics, not as atomicrmw operations)"

/-- Elaborate a non-phi, non-landingpad instruction; `none` when it is dropped. -/
def elabInst (p : Pos) (s : Raw.Stmt Raw.Inst) : FM (Option IR.Inst) := do
  let ctx ← read
  let types := ctx.mc.types
  let plainMd := checkMdKinds ctx.ix s.md false
  match s.op with
  | .bin op fl t a b => do
    plainMd
    match ← FM.ty t with
    | .int w => return some (.bin op fl w (← opd p (.int w) a) (← opd p (.int w) b))
    -- Lane-wise on a vector of integers, UB when a lane is (`Val.binOp`, `IBinOp.runLanes`).
    | t@(.vec n (.int w)) => return some (.bin op fl w (← opd p t a) (← opd p t b) (some n))
    -- Its operands are integers or vectors of integers (`LangRef c46feed:11183-11185`).
    | t => throw s!"integer arithmetic on {showIRTy t} (LLVM: invalid operand type for instruction)"
  | .fbin op fmf t a b => do
    plainMd
    let f ← fpFormat "floating-point arithmetic" (← FM.ty t)
    let fl ← elabFmf "floating-point arithmetic" fmf
    let x ← opd p (.fp f) a
    let y ← opd p (.fp f) b
    let cs ← if fmf.contract then contractions p op fl f a b else pure []
    return some (.fbin (elabFBinOp op) fl f x y cs)
  | .fneg fmf a => do
    plainMd
    let fl ← elabFmf "fneg" fmf
    let (t, v) ← topd p a
    -- A bit operation (`LangRef c46feed:4367-4370`): on `x86_fp80` too, without flags.
    match t with
    | .fp f =>
      if !f.arith && fl != {} then throw "unsupported fast-math flags on fneg of x86_fp80"
      return some (.fneg fl f v)
    | .vec _ (.fp _) => throw s!"unsupported fneg on {showIRTy t} (vectors are out of scope)"
    | _ => throw s!"fneg on {showIRTy t} (LLVM: invalid operand type for instruction)"
  | .fcmp fmf pred t a b => do
    plainMd
    let f ← fpFormat "fcmp" (← FM.ty t)
    let fl ← elabFcmpFmf fmf
    return some (.fcmp (elabFCmpPred pred) fl f (← opd p (.fp f) a) (← opd p (.fp f) b))
  | .icmp ss pred t a b => do
    plainMd
    let t ← FM.ty t
    addrSpaceZero "icmp" t
    return some (.icmp pred ss t (← opd p t a) (← opd p t b))
  | .cast op fl fmf v dst => do
    plainMd
    if let some fop := fpCastOp? op then return some (← elabFCast p fop fl fmf v dst)
    let op ← elabCastOp op
    noFmf "a conversion" fmf
    let (src, a) ← topd p v
    if op == .ptrtoint || op == .ptrtoaddr then addrSpaceZero "ptrtoint/ptrtoaddr" src
    return some (.cast op fl src (← FM.ty dst) a)
  | .select fmf c a b => do
    plainMd
    noFmfButContract "select" fmf
    let (ct, c) ← topd p c
    let (t, a) ← topd p a
    let (t', b) ← topd p b
    unless t == t' do throw "select operands of different types"
    return some (.select ct t c a b)
  | .phi .. => throw "phi after a non-phi instruction"
  | .landingpad .. => throw "landingpad is not the first non-phi instruction of its block"
  | .freeze v => do
    plainMd
    let (t, a) ← topd p v
    return some (.freeze t a)
  | .alloca inalloca swifterror t count align as => do
    plainMd
    if inalloca then throw "unsupported alloca inalloca"
    if swifterror then throw "unsupported alloca swifterror"
    if as.any (· != 0) then throw "unsupported alloca in a non-zero address space"
    let t ← FM.ty t
    let (ct, c) ← match count with
      | some v => topd p v
      | none => pure (.int 32, .const (.int 32 1))
    let .int cw := ct | throw "alloca count is not an integer"
    return some (.alloca t cw c (align.getD t.prefAlign) (s.result.any ctx.deadAllocas.contains))
  | .load vol t ptr atomic align => do
    checkMdKinds ctx.ix s.md true true
    let t ← FM.ty t
    let (pt, pv) ← topd p ptr
    let .ptr via := pt | throw "load from a non-pointer"
    let sp : IR.AccSpace := { via, noalias := ← elabNoaliasAS ctx.ix s.md }
    if via != 0 && atomic.isSome then
      throw s!"unsupported atomic load through {showIRTy pt} (atomics in address spaces other \
        than 0 are out of scope)"
    let ao ← atomic.mapM (elabAtomic "atomic load" t)
    return some (.load t pv (align.getD (ctx.mc.types.abiAlign t)) vol (← elabValMd ctx.ix t s.md) ao sp)
  | .store vol v ptr atomic align => do
    checkMdKinds ctx.ix s.md false true
    let (t, vv) ← topd p v
    let (pt, pv) ← topd p ptr
    let .ptr via := pt | throw "store to a non-pointer"
    let sp : IR.AccSpace := { via, noalias := ← elabNoaliasAS ctx.ix s.md }
    if via != 0 && atomic.isSome then
      throw s!"unsupported atomic store through {showIRTy pt} (atomics in address spaces other \
        than 0 are out of scope)"
    let ao ← atomic.mapM (elabAtomic "atomic store" t)
    return some (.store t vv pv (align.getD (ctx.mc.types.abiAlign t)) vol ao sp)
  | .cmpxchg weak vol ptr cmp new scope succ fail align => do
    checkMdKinds ctx.ix s.md false true
    let (pt, pv) ← topd p ptr
    if pt matches .ptr (_ + 1) then
      throw s!"unsupported cmpxchg through {showIRTy pt} (atomics in address spaces other than 0 \
        are out of scope)"
    unless pt == .ptr do throw "cmpxchg on a non-pointer"
    let (t, c) ← topd p cmp
    let (t', n) ← topd p new
    unless t == t' do throw "cmpxchg operands of different types"
    if t.isVec then throw s!"cmpxchg operand must have integer or pointer type (LLVM: {showIRTy t})"
    -- A pointer of any space is LLVM's "pointer type"; `atomicTy` refuses one of a space other
    -- than 0.
    unless t matches .int _ | .ptr _ do
      throw s!"cmpxchg operand must have integer or pointer type (LLVM: {showIRTy t})"
    atomicTy "cmpxchg" t false
    -- The default alignment of a read-modify-write is the operand's size (`LangRef c46feed:12689-12691`).
    -- `!noalias.addrspace` as on a load (`LangRef c46feed:9263-9267`), through space 0.
    return some (.cmpxchg t pv c n (align.getD t.storeSize) weak vol (elabOrd succ) (elabOrd fail)
      (← elabScope scope) { noalias := ← elabNoaliasAS ctx.ix s.md })
  | .atomicrmw vol elementwise op ptr v a align => do
    checkMdKinds ctx.ix s.md false true
    let (pt, pv) ← topd p ptr
    if pt matches .ptr (_ + 1) then
      throw s!"unsupported atomicrmw through {showIRTy pt} (atomics in address spaces other than \
        0 are out of scope)"
    unless pt == .ptr do throw "atomicrmw on a non-pointer"
    let (t, x) ← topd p v
    elementwiseTy "atomicrmw" t elementwise
    if elementwise then throw "unsupported atomicrmw elementwise (elementwise atomics are out of scope)"
    if t.isVec then throw s!"unsupported atomicrmw of {showIRTy t} (vector atomics are out of scope)"
    let op ← elabRmwOp op t
    atomicTy "atomicrmw" t false
    return some (.atomicrmw op t pv x (align.getD t.storeSize) vol
      { ord := elabOrd a.ordering, scope := ← elabScope a.scope }
      { noalias := ← elabNoaliasAS ctx.ix s.md })
  | .fence a => do
    plainMd
    return some (.fence { ord := elabOrd a.ordering, scope := ← elabScope a.scope })
  | .gep fl srcTy base idxs => do
    plainMd
    let (bt, b) ← topd p base
    let .ptr as := bt | throw "unsupported vector getelementptr"
    -- `i32 zeroinitializer` is LLVM's `i32 0` (`Constant::getNullValue`), a valid structure
    -- index, which the checker reads from an integer literal only (`Const.fieldIdx?`).
    let is ← idxs.mapM fun i => do
      match ← topd p i with
      | (.int w, .const (.zero (.int _))) => pure (w, .const (.int w 0))
      | (.int w, o) => pure (w, o)
      | _ => throw "unsupported vector getelementptr index"
    return some (.gep fl (← elabTy types srcTy) b is as)
  | .extractvalue agg is => do
    plainMd
    let (t, a) ← topd p agg
    return some (.extractValue t a is)
  | .insertvalue agg v is => do
    plainMd
    let (t, a) ← topd p agg
    let (et, e) ← topd p v
    return some (.insertValue t a et e is)
  | .extractelement v i => do
    plainMd
    let (t, a) ← topd p v
    let (it, ix) ← topd p i
    let .int iw := it | throw "extractelement index is not an integer"
    return some (.extractElement t a iw ix)
  | .insertelement v e i => do
    plainMd
    let (t, a) ← topd p v
    let (_, x) ← topd p e
    let (it, ix) ← topd p i
    let .int iw := it | throw "insertelement index is not an integer"
    return some (.insertElement t a x iw ix)
  | .shufflevector a b m => do
    plainMd
    let (t, x) ← topd p a
    let (_, y) ← topd p b
    return some (.shuffleVector t x y (← shuffleMask m))
  | .bitextract t src off => do
    plainMd
    let t ← FM.ty t
    let (bt, s) ← topd p src
    unless bt matches .byte _ do
      throw s!"bitextract of a value of type {showIRTy bt} (LLVM: the source must be a byte type)"
    unless t matches .int _ | .fp _ | .ptr _ | .byte _ do
      throw s!"unsupported bitextract to {showIRTy t} (vectors are out of scope)"
    return some (.bitextract t bt s (← opd p (.int 32) off.val))
  | .bitinsert base v off => do
    plainMd
    let (bt, b) ← topd p base
    let (t, x) ← topd p v
    unless bt matches .byte _ do
      throw s!"bitinsert into a value of type {showIRTy bt} (LLVM: the base must be a byte type)"
    unless t matches .int _ | .fp _ | .ptr _ | .byte _ do
      throw s!"unsupported bitinsert of {showIRTy t} (vectors are out of scope)"
    return some (.bitinsert bt t b x (← opd p (.int 32) off.val))
  | .vaArg .. =>
    throw "unsupported va_arg instruction (Clang lowers va_arg to loads through the va_list tag)"
  | .call kind fmf c => do
    noFmfButContract "a call" fmf
    let name := match c.callee with | .global n => some n | _ => none
    if let some (.named n) := name then
      if n.startsWith "llvm.is.constant." && c.bundles.isEmpty then
        return some (← isConstantInst c)
    return (← elabCall p c s.md kind name).map .call

/-! ## Terminators -/

/-- Metadata on a terminator. `!llvm.loop` with `llvm.loop.mustprogress` makes the block a flagged
latch (`mpLatchLabels`, `IR.Module.mpLatches`); the other loop properties (unrolling,
vectorisation hints) have no semantics. -/
def checkTermMd (md : List (String × Raw.Md)) : FM Unit := do
  checkMdKinds (← read).ix md false

def elabTerm (p : Pos) (s : Raw.Stmt Raw.Term) : FM IR.Term := do
  let ctx ← read
  match s.op with
  | .ret none => do checkTermMd s.md; return .ret none
  | .ret (some v) => do checkTermMd s.md; return .ret (some (← topd p v).2)
  | .br t => do checkTermMd s.md; return .br (← jump p t false)
  | .condBr c t f => do
    checkTermMd s.md
    return .condBr (← opd p (.int 1) c) (← jump p t false) (← jump p f false)
  | .switch c d cs => do
    checkTermMd s.md
    let (ct, cv) ← topd p c
    let .int w := ct | throw "switch on a non-integer"
    let cases ← cs.mapM fun (k, l) => do
      -- `Verifier::visitSwitchInst`: "Switch constants must all be same type as switch value!"
      let kt ← FM.ty k.ty
      unless kt == ct do
        throw s!"switch case of type {showIRTy kt} on a switch over {showIRTy ct}"
      return (← constBits ctx.mc w k.val, ← jump p l false)
    return .switch w cv (← jump p d false) cases
  | .indirectBr a ds => do
    checkTermMd s.md
    let (at_, av) ← topd p a
    unless at_ matches .ptr _ do throw "indirectbr address is not a pointer"
    unless at_ == .ptr do
      throw s!"unsupported indirectbr through {showIRTy at_} (label addresses are of address space 0)"
    return .indirectbr av (← ds.mapM (jump p · false))
  | .invoke c n u => do
    let name := match c.callee with | .global n => some n | _ => none
    if (asmBarrier? c).isSome then throw "unsupported invoke of inline assembly"
    let some call ← elabCall p c s.md .none name | throw "invoke of a no-op intrinsic"
    let normal ← jump { p with result := s.result.map (·, p.scope, call.fty.ret) } n false
      (some p.scope)
    let unwind ← jump p u true
    -- Without the extra parameter, the result is visible only on the normal edge.
    if let some r := s.result then
      let tgt := ctx.labelOf.get? n
      let carried := tgt.any fun l => (ctx.shapes[l]!.invokeParam.map (·.2.2)) == some p.blk
      unless carried do modify fun st => { st with defs := st.defs.insert r (.invokeResult p.blk) }
    return .invoke call normal unwind
  | .callBr .. => throw "unsupported callbr (asm goto)"
  | .resume v => do
    checkTermMd s.md
    return .resume (← opd p IR.Ty.lpad v.val)
  | .unreachable => do checkTermMd s.md; return .unreachable

/-! ## Blocks -/

/-- Elaborate the landing pad of a block: its payload type must be `{ ptr, i32 }` (the only
personality, docs: modules and global values, "The two targets"), and its clauses `catch ptr null`
or `catch ptr @typeinfo`. -/
def elabLandingPad (s : Raw.Stmt Raw.Inst) : FM IR.LandingPad := do
  let .landingpad t cleanup clauses := s.op | throw "internal: not a landingpad"
  checkMdKinds (← read).ix s.md false
  unless (← FM.ty t) == IR.Ty.lpad do
    throw s!"unsupported landingpad type {showTy t}: only \{ ptr, i32 } (the Itanium ABI)"
  let catches ← clauses.mapM fun
    | .catch ⟨_, .null⟩ => pure IR.CatchClause.all
    | .catch ⟨_, .global n⟩ => do
      match ← (← read).mc.sym n with
      | .global g => pure (.typeinfo g)
      | _ => throw s!"catch clause {showName "@" n} is not a global variable"
    | .catch v =>
      -- `Verifier::visitLandingPadInst`: a rule on the clause's type, before its value.
      if v.ty matches .ptr _ then throw s!"unsupported catch clause {valueKind v.val}"
      else throw s!"catch clause of type {showTy v.ty} (LLVM: Catch operand does not have pointer \
        type!)"
    | .filter v =>
      if v.val matches .array _ | .zeroinitializer then throw "unsupported landingpad filter clause"
      else throw s!"filter clause {valueKind v.val} (LLVM: Filter operand is not an array of \
        constants!)"
  return { cleanup, catches }

def elabBlock (l : Nat) : FM IR.Block := do
  let ctx ← read
  let sh := ctx.shapes[l]!
  let idom := if l == 0 then none else some ctx.cfg.idom[l]!
  let ends := (← get).endSize
  let inherit := match idom with
    | some d => ends[d]!
    | none => 0
  let mut scope := inherit
  let mut params : Array IR.Ty := #[]
  if l == 0 then
    for (n, t) in ctx.params do
      bind n l scope t
      params := params.push t
      scope := scope + 1
  let mut landing := none
  if let some lp := sh.landing then
    landing := some (← elabLandingPad lp)
    if let some n := lp.result then bind n l scope IR.Ty.lpad
    params := params.push IR.Ty.lpad
    scope := scope + 1
  for (n, t, _) in sh.phis do
    bind n l scope t
    params := params.push t
    scope := scope + 1
  if let some (n, t, _) := sh.invokeParam then
    modify fun st => { st with defs := st.defs.insert n (.val l scope t) }
    params := params.push t
    scope := scope + 1
  let mut insts : Array IR.Inst := #[]
  for s in sh.body do
    let pos := match s.result with
      | some n => s!"instruction {local? n}"
      | none => s!"instruction {insts.size}"
    let r ← tryCatch (elabInst ⟨l, scope, none⟩ s) fun e => throw s!"{pos}: {e}"
    if let some i := r then
      if let some n := s.result then bind n l scope i.resultTy
      -- The statement's alias attachments, at its IR position (`IR.StmtPos`).
      if hasAliasMd s.md then
        modify fun st => { st with aaRaw := st.aaRaw.push (l, insts.size, s.md) }
      insts := insts.push i
      scope := scope + 1
      -- The checked bundles of an `llvm.assume`, after it (each a `void` slot).
      if let .call _ _ c := s.op then
        if i matches .call { callee := .intrinsic .assume, .. } then
          let extra ← tryCatch (assumeBundleCalls ⟨l, scope, none⟩ c) fun e => throw s!"{pos}: {e}"
          for ac in extra do
            insts := insts.push (.call ac)
            scope := scope + 1
  let term ← tryCatch (elabTerm ⟨l, scope, none⟩ sh.raw.term) fun e => throw s!"terminator: {e}"
  if hasAliasMd sh.raw.term.md then
    modify fun st => { st with aaRaw := st.aaRaw.push (l, insts.size, sh.raw.term.md) }
  modify fun st => { st with endSize := st.endSize.set! l scope }
  return { idom, inherit, params := params.toList, insts := insts.toList, term, landing }

/-! ## Functions -/

/-- Split a raw block into phis, an optional leading `landingpad`, and the rest. -/
def splitBlock (mc : ModCtx) (ix : Raw.MdIndex) (b : Raw.Block) : M Shape := do
  let (phis, rest) := b.insts.span fun s => s.op matches .phi ..
  let phis ← phis.mapM fun s => do
    let .phi fmf t inc := s.op | throw "internal: not a phi"
    -- `contract` alone is accepted and dropped, as on `select` and calls (`noFmfButContract`).
    unless { fmf with contract := false } == {} do throw "unsupported fast-math flags on a phi"
    checkMdKinds ix s.md false
    let some n := s.result | throw "phi without a name"
    return (n, ← mc.ty t, inc)
  let (landing, body) := match rest with
    | s :: rest' => if s.op matches .landingpad .. then (some s, rest') else (none, rest)
    | [] => (none, [])
  return { raw := b, phis, landing, body }

-- Equality of constants, for `canonConst`'s results.
deriving instance BEq for IR.Const

/-- A fixed spelling of an elaborated constant, so that two constants are the same LLVM `Value` iff
their canonical forms are equal (`==`). LLVM uniques constants (`Constants.cpp` at
`llvmorg-23.1.3`): `zeroinitializer` of a scalar type is its zero (`Constant::getNullValue`); an
aggregate whose elements are all null is `zeroinitializer`, all `poison` is `poison`, all `undef`
(none `poison`) is `undef` (`ConstantArray::getImpl` 1438-1460, `ConstantStruct::get` 1499-1529,
`ConstantVector::getImpl` 1549-1581); an empty array or struct is `zeroinitializer`, while the
spelling `[]` is `poison` (`elabConst`, as `LLParser` reads it). Integer literals are already
reduced to their width (`elabConst`), so `i8 255` and `i8 -1`, `i1 true` and `i1 1` elaborate
alike, and the constant expressions are already folded as `LLParser` folds them (`foldBin`:
`add (i32 1, i32 2)` is `i32 3`; `foldCast`: `ptrtoint (ptr null to i64)` is `i64 0`; `foldGep`:
`getelementptr (i8, ptr @g, i64 0)` is `@g`), so two spellings LLVM folds alike are equal here.
An expression the folds leave is compared as written; LLVM uniques it by its operands too. -/
partial def canonConst (c : IR.Const) : IR.Const :=
  match c with
  | .zero (.int w) => .int w 0
  | .zero (.ptr a) => .null a
  | .zero (.fp f) => .cast .bitcast {} (.int f.width) (.fp f) (.int f.width 0)
  | .vec e cs => agg (.vec e (cs.map canonConst))
  | .arr e cs => agg (.arr e (cs.map canonConst))
  | .struct p cs => agg (.struct p (cs.map canonConst))
  | .bin op fl w a b => .bin op fl w (canonConst a) (canonConst b)
  | .cast op fl src dst a => .cast op fl src dst (canonConst a)
  | .gep fl t b is => .gep fl t (canonConst b) (is.map canonConst)
  | c => c
where
  /-- An aggregate of canonical elements. -/
  agg (c : IR.Const) : IR.Const :=
    let cs := match c with | .vec _ cs | .arr _ cs | .struct _ cs => cs | _ => []
    if cs.all isNullValue then .zero c.ty
    else if cs.all (· matches .poison _) then .poison c.ty
    else if cs.all (· matches .undef _) then .undef c.ty
    else c

/-- **LLVM's rule for the entry block** (`Verifier::visitFunction`): "Entry block to function must
not have predecessors!". Checked on the whole body: after numbering (`Cfg.build`) only the
reachable blocks remain, and an unreachable block may branch to the entry block. -/
def checkEntry (body : List Raw.Block) : M Unit := do
  let some e := body.head? | return
  if let some b := body.find? (·.term.op.successors.contains e.label) then
    throw s!"the entry block {local? e.label} has a predecessor, {local? b.label} (LLVM: Entry \
      block to function must not have predecessors!)"

/-- **LLVM's rule for phis** (`Verifier::visitBasicBlock`, `Verifier.cpp:3375-3413` at
`llvmorg-23.1.3`): a phi has one entry per predecessor edge of its block ("PHINode should have one
entry for each predecessor of its parent basic block!"; a block that branches to it twice is two
predecessors, and unreachable blocks count), its entries' blocks are the predecessors ("PHI node
entries do not match predecessors!"), and the entries for one block carry the same value ("PHI
node has multiple entries for the same basic block with different incoming values!"). LLVM compares
`Value`s: two locals by name, two global values by name (an alias is not its aliasee), two
constants by their elaborated value at the phi's type, so that
`true` and `1`, `i8 255` and `i8 -1`, `null` and `zeroinitializer` agree (`canonConst`). Checked
on the whole body: the phis become jump arguments read from the first entry for each predecessor
(`jump`), so a module that breaks the rule would run with one of its values. -/
def checkPhis (mc : ModCtx) (body : List Raw.Block) : M Unit := do
  let preds : Std.HashMap Raw.Name (List Raw.Name) := body.foldl (init := {}) fun m b =>
    b.term.op.successors.foldl (fun m t => m.insert t (b.label :: m.getD t [])) m
  for b in body do
    let ps := preds.getD b.label []
    for s in b.insts do
      if let .phi _ t inc := s.op then
        let what := s!"phi {(s.result.map (local? ·)).getD "?"} in block {local? b.label}"
        unless inc.length == ps.length do
          throw s!"{what}: one entry per predecessor is required (LLVM: PHINode should have one \
            entry for each predecessor of its parent basic block!)"
        -- Two entries for one block: the same local, or constants of the same canonical value.
        let same (v v' : Raw.Value) : M Bool := do
          match v, v' with
          | .local n, .local n' => return n == n'
          | .local _, _ | _, .local _ => return false
          -- Every global value is its own `Value`, an alias too (not its aliasee).
          | .global n, .global n' => return n == n'
          | _, _ =>
            if v == v' then return true
            let ty ← mc.ty t
            return canonConst (← elabConst mc ty v) == canonConst (← elabConst mc ty v')
        for (v, l) in inc do
          for (v', l') in inc do
            if l == l' && !(← same v v') then
              throw s!"{what}: entries for the same block with different values (LLVM: PHI node \
                has multiple entries for the same basic block with different incoming values!)"
        unless (inc.map (·.2)).isPerm ps do
          throw s!"{what}: the entries' blocks are not the predecessors (LLVM: PHI node entries \
            do not match predecessors!)"

/-- The control-flow graph of a body: raw successors by raw index. -/
def rawSuccs (body : Array Raw.Block) : M (Array (List Nat)) := do
  let idx : Std.HashMap Raw.Name Nat := body.zipIdx.foldl (fun m (b, i) => m.insert b.label i) {}
  if idx.size != body.size then throw "two blocks have the same label"
  body.mapM fun b => b.term.op.successors.mapM fun n =>
    match idx.get? n with
    | some i => pure i
    | none => throw s!"branch to undefined block {showName "%" n}"

/-- The reverse post-order numbering of a function body, for `blockaddress` and elaboration. -/
def bodyCfg (body : List Raw.Block) : M Cfg := do
  if body.isEmpty then throw "function without blocks"
  return Cfg.build (← rawSuccs body.toArray)

/-- The labels of the reachable blocks, by their new number. -/
def Cfg.labels (g : Cfg) (body : List Raw.Block) : Std.HashMap Raw.Name IR.Label :=
  let arr := body.toArray
  g.order.zipIdx.foldl (fun m (raw, l) => m.insert arr[raw]!.label l) {}

/-- The labels of the blocks that have an address, for `blockaddress`: the reachable blocks by
their number, then the unreachable ones whose address is `taken`, numbered after them in source
order (`IR.Func.deadLabels`). -/
def Cfg.addrLabels (g : Cfg) (body : List Raw.Block) (taken : Raw.Name → Bool) :
    Std.HashMap Raw.Name IR.Label :=
  let dead := body.zipIdx.filter fun (b, i) => (g.labelOf[i]?.join).isNone && taken b.label
  dead.zipIdx.foldl (fun m ((b, _), k) => m.insert b.label (g.order.size + k))
    (Cfg.labels g body)

/-- The type of an invoke's result, when it is named. -/
def invokeResult? (mc : ModCtx) (s : Raw.Stmt Raw.Term) : M (Option (Raw.Name × Raw.Name × IR.Ty)) := do
  match s.op, s.result with
  | .invoke c n _, some r =>
    let rt := match c.ty with | .fn r .. => r | t => t
    return some (r, n, ← mc.ty rt)
  | _, _ => return none

/-- Mark the normal destinations that receive an invoke result as an extra parameter: those the
normal edge dominates (every other predecessor is dominated by the destination). -/
def addInvokeParams (mc : ModCtx) (g : Cfg) (labels : Std.HashMap Raw.Name IR.Label)
    (shapes : Array Shape) : M (Array Shape) := do
  let mut shapes := shapes
  for b in [0:shapes.size] do
    if let some (r, n, t) ← invokeResult? mc shapes[b]!.raw.term then
      if let some l := labels.get? n then
        let others := (g.preds[l]?.getD []).filter (· != b)
        if l != 0 && others.all (g.dominates l ·) && !(t matches .void) then
          shapes := shapes.modify l fun s => { s with invokeParam := some (r, t, b) }
  return shapes

/-- The function type of a definition or declaration. Its result may have no size
(`elabTyUnsized`). -/
def fnTy (mc : ModCtx) (f : Raw.Function) : M IR.FnTy := do
  return { params := ← f.params.mapM (mc.ty ·.ty), ret := ← elabTyUnsized mc.types f.retTy,
           varargs := f.varArgs }

/-- **LLVM infers no attribute for the function** (`IR.FnAttrs.noInfer`), from its attributes
`as`: `optnone`, which FunctionAttrs skips; on a declaration (`decl`) also `nobuiltin`,
`"no-builtins"` and `"no-builtin-<name>"` (any such string), under which InferFunctionAttrs gives
it none of a C library name's attributes. Not an inexact definition's linkage (`Elab.elabModule`). -/
def noInferOf (decl : Bool) (as : List Raw.Attr) : Bool :=
  as.contains (.enum "optnone") ||
    decl && (as.contains (.enum "nobuiltin") || as.any fun
      | .str k _ => k == "no-builtins" || k.startsWith "no-builtin-"
      | _ => false)

/-- The declaration part (contract) of a function: type and attributes; `defn` for a definition.

**GPU mode** (`ModCtx.gpu`): a definition of convention `ptx_kernel` that returns `void` is a
kernel (its annotations are read by `launchBounds`, the module lists it in `IR.Module.kernels`);
`convergent` on a definition is kept (`IR.FnAttrs.convergent`) instead of dropped; the
`"nvvm.grid_constant"` parameter attribute is refused, since a write to such a parameter is
UB (`NVPTXUsage.rst:64-71`) that the semantics does not check. Every other kernel convention, a
kernel declaration, and every kernel outside the GPU mode are refused. -/
def elabDecl (mc : ModCtx) (site : AttrSite) (f : Raw.Function) (defn : Bool := false) :
    M IR.Decl := do
  if f.addrSpace.any (· != 0) then throw "unsupported function in a non-zero address space"
  if f.gc.isSome then throw "unsupported garbage-collector strategy"
  if f.pre.isSome || f.prologue.isSome then throw "unsupported prefix or prologue data"
  let cc ← elabCC f.cc
  let kernel := mc.gpu && defn && cc == some IR.ptxKernelCC
  if cc.any kernelCC && !kernel then
    throw (if mc.gpu then
      s!"unsupported GPU kernel (calling convention cc {cc.getD 0}): only a definition of \
        convention ptx_kernel is a kernel of nvptx64"
    else
      s!"unsupported GPU kernel (calling convention cc {cc.getD 0}): kernels need the GPU mode \
        and the nvptx64 target (Elab.Options.gpu)")
  if kernel && !(f.retTy matches .void) then
    throw "unsupported GPU kernel with a result: a launch returns none"
  if mc.gpu then
    if f.params.any (·.attrs.any (· matches .str "nvvm.grid_constant" _)) then
      throw "unsupported parameter attribute \"nvvm.grid_constant\": a write to the parameter is UB, \
        which the semantics does not check"
    discard <| launchBounds f.fnAttrs kernel
  let conv := mc.gpu && defn && f.fnAttrs.any (· == .enum "convergent")
  let fnAttrs := if conv then f.fnAttrs.filter (· != .enum "convergent") else f.fnAttrs
  return { name := nameStr f.name, ty := ← fnTy mc f
           paramAttrs := ← f.params.mapM fun p => do
             elabParamAttrs mc.types site (← mc.ty p.ty) p.attrs
           retAttrs :=
             ← elabParamAttrs mc.types site (← elabTyUnsized mc.types f.retTy) f.retAttrs
           attrs := { (← elabFnAttrs site fnAttrs) with
                      convergent := conv
                      capturesRetJoined :=
                        if site == .env then capturesRetJoined (f.params.map (·.attrs)) else []
                      noInfer := noInferOf (site == .env) fnAttrs
                      optnone := fnAttrs.contains (.enum "optnone") }
           cc }

/-- The one supported personality (docs: modules and global values, "The two targets"): the Itanium
C++ ABI's, whose landing-pad payload is `{ ptr, i32 }`. -/
def personalityName : String := "__gxx_personality_v0"

/-- A floating-point math instruction: the arithmetic, `fcmp`, the conversions, `llvm.fma`,
`llvm.fmuladd`, `llvm.sqrt`, the round-to-integral intrinsics (`IR.Intrinsic.fround`: their
results on subnormal operands and, for `llvm.rint`/`llvm.nearbyint`, their rounding mode are the
environment's), the minimum and maximum intrinsics (`IR.Intrinsic.fminmax`: a subnormal operand
may be flushed), and `atomicrmw fadd` and `fsub`, which compute `*ptr + val` and `*ptr - val`
"using floating point arithmetic" (`LangRef c46feed:12821-12822`), so that the function's denormal
mode and floating-point environment act on them as on `fadd` and `fsub`. `fneg`, `fabs` and
`copysign` are bit operations (`LangRef c46feed:4367-4370`), and `atomicrmw xchg` of a
floating-point value stores its operand's bits. The other floating-point `atomicrmw` operations
(`fmax` and its family) have no `IR.RmwOp`: the front end rejects them (`elabRmwOp`). A terminator
does no floating-point math: an `invoke` of an intrinsic is ill-formed (`Term.shapeOk`). -/
def instFpMath : IR.Inst → Bool
  | .fbin .. | .fcmp .. | .fcast .. | .atomicrmw .fadd .. | .atomicrmw .fsub .. => true
  | .call c =>
    (c.callee matches .intrinsic .fma | .intrinsic .fmuladd | .intrinsic .sqrt
      | .intrinsic (.fround _) | .intrinsic (.fminmax _))
  | _ => false

/-- A direct call of a `<math.h>` built-in (`IR.LibmFn`, by its name: `floor`, `sqrtf`, …) in a
raw block. Its result is the one of the matching intrinsic (`IR/Sem/Libc.lean`), which LLVM may put
in its place, so it acts as that intrinsic for the function's floating-point scope
(`checkFpScope`). A call through a pointer may reach a built-in too: the built-in then checks the
calling function's environment when it runs (`fpEnvAttr`, `IR.FnAttrs.fpEnvNonDefault`,
`IR.Libc.prelude`); this check rejects the direct calls before the run. -/
def callsLibm (b : Raw.Block) : Bool :=
  let libm (v : Raw.Value) : Bool := match v with
    | .global g => (IR.LibmFn.ofName? (nameStr g)).isSome
    | _ => false
  (b.insts.any fun i => match i.op with
    | .call _ _ c => libm c.callee
    | _ => false) ||
  (match b.term.op with
    | .invoke c .. => libm c.callee
    | _ => false)

/-- `denormal_fpenv(spec)` says IEEE for every format: each mode `ieee` (LangRef `denormal_fpenv`,
`LangRef c46feed:2879-2890`; the spec as the parser keeps it, `ieee|ieee, float: ieee`). -/
def denormalIEEE (spec : String) : Bool :=
  ((spec.split fun c => c == '|' || c == ',' || c == ':' || c == ' ').map (·.toString)).all
    fun w => w.isEmpty || w == "float" || w == "ieee"

/-- The string attributes `"denormal-fp-math"` and `"denormal-fp-math-f32"`, the spelling of the
denormal mode before `denormal_fpenv`. -/
def denormalStrKeys : List String := ["denormal-fp-math", "denormal-fp-math-f32"]

/-- A `"denormal-fp-math"` value that says IEEE: each comma-separated mode `ieee` (`"ieee,ieee"`,
or `"ieee"` for both). An absent or empty value is not IEEE. -/
def denormalStrIEEE (v : Option String) : Bool :=
  v.any fun s => ((s.split fun c => c == ',').map (·.toString)).all (· == "ieee")

/-- The function attributes under which in-order IEEE arithmetic is not LLVM's, rejected in a
function with floating-point math (`instFpMath`, or a call of a `<math.h>` built-in, `callsLibm`:
`libm`); a function without it keeps them, since they do
not act there (`opt -passes=cgscc(inline)` does not inline a callee with floating-point math into
a caller of another denormal mode):
* `denormal_fpenv` other than IEEE: outputs may be flushed and inputs treated as zero
  (`LangRef c46feed:2893-2896`, `:2908-2912`);
* the string attributes `"denormal-fp-math"` and `"denormal-fp-math-f32"` other than IEEE
  (`denormalStrKeys`): LLVM 23's text parser keeps them as strings, and `opt
  -passes=instcombine` on the text folds a denormal sum as IEEE under
  `"preserve-sign,preserve-sign"`, but through bitcode (`llvm-as`, then `opt`) they become
  `denormal_fpenv` and the same sum is flushed to zero: the module has no single meaning;
* `strictfp`: the floating-point environment need not be the default one.

Another such construct, a loop whose hints let LLVM reorder floating-point reductions, is a rule
of the module (`checkFpHints`). -/
def checkFpScope (f : Raw.Function) (blocks : Array IR.Block) (libm : Bool) : M Unit := do
  unless libm || blocks.any (·.insts.any instFpMath) do return
  for a in f.fnAttrs do
    match a with
    | .denormalFPEnv spec =>
      unless denormalIEEE spec do
        throw s!"unsupported denormal_fpenv({spec}) in a function with floating-point arithmetic"
    | .str k v =>
      if denormalStrKeys.contains k && !denormalStrIEEE v then
        throw s!"unsupported \"{k}\"=\"{v.getD ""}\" in a function with floating-point \
          arithmetic (LLVM upgrades it to denormal_fpenv through bitcode only)"
    | .enum "strictfp" => throw "unsupported strictfp in a function with floating-point arithmetic"
    | _ => pure ()

/-- A function attribute `checkFpScope` rejects in a function with floating-point math: the
function's floating-point environment may not be the default one. A function without such math
keeps it, and passes it on to its calls that may reach a `<math.h>` built-in (`FnCtx`,
`IR.FnAttrs.fpEnvNonDefault`), which is `unsupported` there when it runs (`IR.Libc.prelude`). -/
def fpEnvAttr : Raw.Attr → Bool
  | .denormalFPEnv spec => !denormalIEEE spec
  | .str k v => denormalStrKeys.contains k && !denormalStrIEEE v
  | .enum "strictfp" => true
  | _ => false

/-- A loop whose hints let LLVM's vectorizer reorder floating-point reductions
(`MdIndex.loopReorders`, followups included) is rejected, until the semantics settles LangRef's
letter against the backends (docs: metadata, "Loops with vectorize hints"), in a module with
floating-point math (`fpMath`: some defined function has an `instFpMath` instruction). The
module, not the loop's function: LLVM's inliner brings a callee's floating-point math into the
hinted loop, which the vectorizer then reorders (`opt -passes='default<O2>'` on a loop whose
`fadd` is in an `internal` callee). A module without floating-point math has none to bring, since
an external function is the environment's (docs: calls, "External calls are environment frames").
The whole module is rejected (in a coverage report, the loop's function is replaced by a stub), not
only the loop, so the rule over-rejects; it also counts an `atomicrmw fadd` or `fsub`, `llvm.sqrt`,
the round-to-integral intrinsics and the minimum and maximum ones (`instFpMath`) as floating-point
math, though the first three are no reduction the vectorizer reorders: a module whose only
floating-point math is one of them is rejected too, which is sound. -/
def checkFpHints (ix : Raw.MdIndex) (fpMath : Bool) (body : List Raw.Block) : M Unit := do
  if fpMath && body.any fun b => (attachment? b.term.md "llvm.loop").any ix.loopReorders then
    throw "unsupported loop whose hints (llvm.loop.vectorize.enable or llvm.loop.vectorize.width, \
      directly or in a followup) let LLVM reorder floating-point reductions, in a module with \
      floating-point arithmetic"

/-- The flagged latches of a definition whose body has numbering `g`: the new labels of the
reachable blocks whose terminator carries `!llvm.loop` with `llvm.loop.mustprogress`
(`IR.Module.mpLatches`). Whether the block ends a back edge, and so whether a loop owes progress,
is the IR's to decide (`IR.Module.mpLoop`): a flag on another branch makes nothing owe. -/
def mpLatchLabels (ix : Raw.MdIndex) (body : List Raw.Block) (g : Cfg) : List IR.Label :=
  let arr := body.toArray
  (List.range g.order.size).filter fun l => (g.order[l]?.bind (arr[·]?)).any fun b =>
    (attachment? b.term.md "llvm.loop").any fun md =>
      (ix.loopProps md).contains "llvm.loop.mustprogress"

/-- **One loop identifier per flagged loop**: `!llvm.loop` attachments are the same node, a
reference to one numbered node. -/
def sameLoopId : Option Raw.Md → Option Raw.Md → Bool
  | some (.ref a), some (.ref b) => a == b
  | _, _ => false

/-- **A loop identifier refers to itself**: `!llvm.loop !N` whose node's first operand is `!N`
("For legacy reasons, the first item of a loop metadata node must be a reference to itself",
`LangRef c46feed:8212-8213`), as `Loop::getLoopID` requires of the node it returns. -/
def selfRefLoopId (ix : Raw.MdIndex) : Option Raw.Md → Bool
  | some (.ref n) =>
    match ix.tuple? (.ref n) with
    | some (.ref m :: _) => m == n
    | _ => false
  | _ => false

/-- **The loops whose loop identifier LLVM does not find**, by header. LLVM reads a loop's
properties, `llvm.loop.mustprogress` included, from its loop identifier, the `!llvm.loop` node
every latch carries, and finds none when the latches carry different nodes or one carries none, or
when the node does not refer to itself (`Loop::getLoopID` at `llvmorg-23.1.3`); LangRef attaches
the property to a branch (`LangRef c46feed:8196-8198`) and leaves such a loop open. So in a
function without `mustprogress` (where every loop owes progress anyway), a header with a flagged
latch (`mpLatchLabels`) whose node does not refer to itself, or whose latches (`IR.Func.latches`,
by the back edges of `fn`) do not all carry the flagged latch's node, is open
(`IR.Module.mpOpen`): it owes progress under the reading with more UB only, and a run its
judgement blames is one the readings do not decide. The others owe progress
(`IR.Module.mpLoop`). -/
def openLoopHeaders (ix : Raw.MdIndex) (body : List Raw.Block) (g : Cfg) (fn : IR.Func) :
    List IR.Label :=
  if fn.attrs.mustprogress then [] else
  let arr := body.toArray
  let loopMd (l : IR.Label) : Option Raw.Md :=
    (g.order[l]?.bind (arr[·]?)).bind fun b => attachment? b.term.md "llvm.loop"
  ((mpLatchLabels ix body g).flatMap fun l =>
    ((fn.succs l).filter (fn.backEdge l ·)).filter fun h =>
      !selfRefLoopId ix (loopMd l) || !(fn.latches h).all fun l' => sameLoopId (loopMd l) (loopMd l')
    ).eraseDups

/-- Elaborate a function definition whose body has numbering `g`; also the type of every local
name of the reachable blocks (parameters included; not an `invoke` result its normal edge does not
pass on), for the checks of the unreachable ones (`Elab.Dead`), and the alias attachments of the
statements emitted, at their IR positions (`AARaw`, for `Elab.aliasTable`). -/
def elabFuncAA (mc : ModCtx) (ix : Raw.MdIndex) (f : Raw.Function) (body : List Raw.Block)
    (g : Cfg) (cross : Bool × Bool := (false, false)) :
    M (IR.Func × Std.HashMap Raw.Name IR.Ty × List AARaw) := do
  -- A variadic definition's areas are the x86-64 ABI's (`IR/Sem/VaList.lean`).
  if f.varArgs && mc.gpu then throw "unsupported definition of a variadic function in the GPU mode"
  let decl ← elabDecl mc (AttrSite.forDefinition mc.opts) f (defn := true)
  let personality ← match f.personality with
    | none => pure none
    | some ⟨_, .global (.named n)⟩ =>
      if n == personalityName then some <$> elabConst mc .ptr (.global (.named n))
      else throw s!"unsupported personality @{n}: only @{personalityName}"
    | some v => throw s!"unsupported personality {valueKind v.val}"
  checkEntry body
  checkPhis mc body
  let arr := body.toArray
  let labels := Cfg.labels g body
  let shapes ← g.order.mapM fun raw => splitBlock mc ix arr[raw]!
  let shapes ← addInvokeParams mc g labels shapes
  if !(shapes[0]!.phis.isEmpty && shapes[0]!.landing.isNone) then
    throw "the entry block has phis or a landingpad"
  let params ← f.params.mapM fun p => do
    let some n := p.name | throw "unnamed parameter in a definition"
    return (n, ← mc.ty p.ty)
  let allNames : Std.HashSet Raw.Name := body.foldl (init := {}) fun s b =>
    let s := b.insts.foldl (fun s i => match i.result with | some n => s.insert n | none => s) s
    match b.term.result with | some n => s.insert n | none => s
  -- An `alloca` starts dead iff its own result is an operand of a `lifetime.start` (LangRef):
  -- decided on SSA names, since a de Bruijn level is shared by sibling blocks.
  let deadAllocas : Std.HashSet Raw.Name := body.foldl (init := {}) fun s b =>
    b.insts.foldl (init := s) fun s i => match i.op with
      | .call _ _ { callee := .global g, args := [⟨_, _, .local n⟩], .. } =>
        if intrinsicOf? (nameStr g) matches .ok (some .lifetimeStart) then s.insert n else s
      | _ => s
  let rawDefs : Std.HashMap Raw.Name Raw.Inst := shapes.foldl (init := {}) fun m sh =>
    sh.body.foldl (init := m) fun m s => match s.result with
      | some n => m.insert n s.op
      | none => m
  -- The phis too: a contraction may pass through one (`products`).
  let rawDefs := shapes.foldl (init := rawDefs) fun m sh =>
    sh.raw.insts.foldl (init := m) fun m s => match s.op, s.result with
      | .phi .., some n => m.insert n s.op
      | _, _ => m
  let ctx0 : FnCtx := { mc, ix, name := f.name, cfg := g, shapes, labelOf := labels, allNames,
                        params, deadAllocas, rawDefs,
                        fpEnvNonDefault := f.fnAttrs.any fpEnvAttr, phiProbe := true,
                        crossProduct := cross.1, crossSum := cross.2 }
  let needs ← (phiGuardNeeds.run ctx0).run' { endSize := Array.replicate shapes.size 0 }
  let (shapes, phiGuards) := addPhiGuards allNames shapes needs
  let ctx : FnCtx := { mc, ix, name := f.name, cfg := g, shapes, labelOf := labels, allNames,
                       params, deadAllocas, rawDefs, phiGuards,
                       fpEnvNonDefault := f.fnAttrs.any fpEnvAttr,
                       crossProduct := cross.1, crossSum := cross.2 }
  let run : FM (Array IR.Block) := do
    let mut out := #[]
    for l in [0:shapes.size] do
      let b ← tryCatch (elabBlock l) fun e => throw s!"block {ctx.blockName l}: {e}"
      out := out.push b
    return out
  let (blocks, st) ← (run.run ctx).run { endSize := Array.replicate shapes.size 0 }
  checkFpScope f blocks (body.any callsLibm)
  let tys := st.defs.fold (init := {}) fun m n b => match b with
    | .val _ _ t => m.insert n t
    | .invokeResult _ => m
  let fn : IR.Func := { decl with personality, blocks }
  return (fn, tys, st.aaRaw.toList)

/-- `elabFuncAA` without the alias attachments. -/
def elabFuncTys (mc : ModCtx) (ix : Raw.MdIndex) (f : Raw.Function) (body : List Raw.Block)
    (g : Cfg) : M (IR.Func × Std.HashMap Raw.Name IR.Ty) := do
  let (fn, tys, _) ← elabFuncAA mc ix f body g
  return (fn, tys)

/-- Elaborate a function definition whose body has numbering `g`. -/
def elabFunc (mc : ModCtx) (ix : Raw.MdIndex) (f : Raw.Function) (body : List Raw.Block)
    (g : Cfg) : M IR.Func :=
  (·.1) <$> elabFuncTys mc ix f body g

end LLVM2Lean.Frontend.Elab
