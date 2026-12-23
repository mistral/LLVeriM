import LLVM2Lean.IR.Sem.Exec
import LLVM2Lean.IR.Syntax.Wf
import FVM.Core.Effects.Adequacy
import FVM.Core.Trace.StepActivation
import SvComp.Overflow

/-!
An adapter, not a replacement LLVM semantics. The imported module stays immutable. Only resolved
call entry, the explicitly admitted verifier declarations and, under no-overflow, the observation
of signed arithmetic before a defined function's instruction (`SvComp/Overflow.lean`) differ from
`IR.sem`.

The properties below are IR claims. Transport to a C SV-COMP task still trusts the exact LP64
frontend/build recipe, poison handling, and a C object/subobject bridge. In particular LLVM's
block bounds alone do not establish C subobject bounds. Heap memtrack is not implemented.
-/

namespace SvComp
open LLVM2Lean FVM LLVM2Lean.IR

/-- An SV-COMP task is a sequential program: every step runs on the main thread (`Who.main`), as
the reference entry points (`IR.run`, `Exec.callSetup`) do. Scoped to `SvComp`, so that the
adapter's modules state and prove facts about its steps at this thread, while importers outside the
namespace see no global instance. -/
scoped instance mainWho : Who := Who.main

inductive Property where
  | unreachCall | validMemsafety | noOverflow
  /-- `termination`: every run of `main` ends, without a bad outcome (`termConfig`,
  `SvComp/Termination.lean`). It monitors no call. -/
  | termination
  deriving DecidableEq, Repr

structure Config where
  property : Property := .unreachCall
  target : String := "reach_error"
  deriving Repr

/-- No interpreter caps or weakened alias checks in the reference property. -/
def semCfg : SemCfg := { noaliasExact := true }

/-- Exact LP64 integer declarations only; signedness does not change the returned bits. Besides
the C integer types, the SV-COMP conventions name the Linux kernel's `u8`/`u32`, `size_t`, `loff_t`
(`long long`) and the 128-bit `uint128`, at their LP64 widths. The non-integer `float`, `double`,
`pointer` and `pchar` declarations are not admitted. -/
def nondetWidth (name : String) : Option Nat :=
  match name with
  | "__VERIFIER_nondet_bool" => some 1
  | "__VERIFIER_nondet_char" | "__VERIFIER_nondet_uchar" | "__VERIFIER_nondet_u8" => some 8
  | "__VERIFIER_nondet_short" | "__VERIFIER_nondet_ushort" => some 16
  | "__VERIFIER_nondet_int" | "__VERIFIER_nondet_uint" | "__VERIFIER_nondet_u32" => some 32
  | "__VERIFIER_nondet_long" | "__VERIFIER_nondet_ulong"
  | "__VERIFIER_nondet_longlong" | "__VERIFIER_nondet_ulonglong"
  | "__VERIFIER_nondet_size_t" | "__VERIFIER_nondet_loff_t" => some 64
  | "__VERIFIER_nondet_uint128" => some 128
  | _ => none

/-- The return attributes a nondet declaration may carry: none or `noundef`, with at most one of
the integer-extension ABI attributes. Clang marks an `i1`/`i8`/`i16` result `zeroext` or `signext`
for the x86-64 calling convention; in `LLVM2Lean` these attributes only take part in the call-site
ABI comparison (`ParamAttrs.abiDiff`) and never change the returned bits. -/
def nondetRetAttrs (r : ParamAttrs) : Bool :=
  let checks := { r with abi := {} }
  (checks == {} || checks == { noundef := true }) &&
    (r.abi == {} || r.abi == { signext := true } || r.abi == { zeroext := true })

/-- A nondet call is pure and always returns defined bits. Range-like attributes would narrow
its demonic domain, so they are rejected rather than silently assumed. The declaration takes no
parameters; it may be variadic, as Clang emits a C declaration without a prototype
(`int __VERIFIER_nondet_int();`) as `declare i32 @__VERIFIER_nondet_int(...)`. A call that passes
arguments is ill-formed (`sem`). -/
def nondetDecl (d : Decl) : Bool :=
  match nondetWidth d.name with
  | none => false
  | some w => d.ty.params.isEmpty && d.ty.ret == .int w && d.cc.isNone &&
      d.paramAttrs.isEmpty && nondetRetAttrs d.retAttrs &&
      !d.attrs.noreturn && d.attrs.unchecked.isNone

/-- The name of SV-COMP's `void __VERIFIER_nondet_memory(void *mem, size_t size)`. -/
def nondetMemoryName : String := "__VERIFIER_nondet_memory"

/-- The parameter attributes a `__VERIFIER_nondet_memory` declaration may carry: none, or
`noundef`, which Clang adds to both parameters. -/
def nondetMemoryParamAttrs (ps : List ParamAttrs) : Bool :=
  ps.length ≤ 2 && ps.all fun a => a == {} || a == { noundef := true }

/-- **`__VERIFIER_nondet_memory`**, as the SV-COMP conventions declare it: `void(ptr, i64)` on the
fixed target, C calling convention, no function or return attribute (a `memory(...)` or
`nofree` would be a claim about the call that the adapter does not check), and parameter
attributes at most `noundef` (`nondetMemoryParamAttrs`). -/
def nondetMemoryDecl (d : Decl) : Bool :=
  d.name == nondetMemoryName && d.ty == { params := [.ptr, .int 64], ret := .void } &&
    d.cc.isNone && d.attrs == {} && d.retAttrs == {} && nondetMemoryParamAttrs d.paramAttrs

/-- The parameter attributes a `memcmp` declaration may carry: none, or `noundef` on all three
parameters (Clang's declaration). -/
def memcmpParamAttrs (ps : List ParamAttrs) : Bool :=
  ps.length ≤ 3 && ps.all fun a => a == {} || a == { noundef := true }

/-- **`memcmp`**, as C17 7.24.4.1 declares it on the fixed target: `i32(ptr, ptr, i64)`, C calling
convention, no function or return attribute, and parameter attributes at most `noundef`. -/
def memcmpDecl (d : Decl) : Bool :=
  d.name == "memcmp" && d.ty == { params := [.ptr, .ptr, .int 64], ret := .int 32 } &&
    d.cc.isNone && d.attrs == {} && d.retAttrs == {} && memcmpParamAttrs d.paramAttrs

/-- This deliberately small set cannot allocate a heap block. Unknown externals never use havoc. -/
def stackBuiltin (d : Decl) : Bool :=
  match d.builtin? with
  | some .free | some .abort | some .exit | some .memcpy | some .memmove
  | some .memset | some .strlen => true
  | _ => false

def allowedDecl (cfg : Config) (d : Decl) : Bool :=
  (cfg.property != .termination && d.name == cfg.target) || nondetDecl d ||
    nondetMemoryDecl d || memcmpDecl d || stackBuiltin d ||
    (d.name == "__assert_fail" && d.ty ==
      { params := [.ptr, .ptr, .int 32, .ptr], ret := .void } && d.cc.isNone)

/-- Admission is whole-module, including unreachable declarations. Defined helpers are not
rewritten or replaced by name. The admitted external declarations are the target, the integer
`__VERIFIER_nondet_*` functions (`nondetDecl`), `__VERIFIER_nondet_memory` (`nondetMemoryDecl`),
the stack built-ins (`stackBuiltin`) and `__assert_fail`; intrinsics such as `llvm.stacksave` are
not declarations of the module. Heap declarations (including malloc/calloc/realloc/new) are
rejected for full valid-memsafety until the memtrack/reachability bridge exists. Termination has no
call target: it neither requires one nor admits a declaration of the configured name. -/
def admitModule (cfg : Config) (m : Module) : Except String FnId := do
  m.wf
  if cfg.property != .termination && cfg.target.isEmpty then throw "empty call target"
  if m.globals.any (·.init.isNone) then throw "external global has no closed-world initializer"
  for d in m.decls do
    unless allowedDecl cfg d do
      throw s!"external @{d.name} is outside the admitted stack-only/no-heap fragment; heap valid-memtrack bridge unavailable"
  if cfg.property == .noOverflow then
    if let some why := ovReject m then throw why
  let some main := m.funcs.findIdx? (·.name == "main") | throw "no defined main"
  let fn := m.funcs[main]!
  unless fn.ty == { params := [], ret := .int 32 } && fn.cc.isNone do
    throw "SV-Comp harness requires exact int main(void); argc/argv inputs need a separate harness"
  return main

def codeName (m : Module) : Code → Option String
  | .fn f => (m.funcs[f]?).map (·.name)
  | .decl d => (m.decls[d]?).map (·.name)
  | .block .. => none

def targetCall (m : Module) (target : String) (c : CallTarget) : Bool :=
  codeName m c.code == some target

/-- Entry is observed after indirect resolution but BEFORE `IR.init` (and thus before any body).
The sentinel is not LLVM UB and is not confused with other unsupported constructs. -/
def entryFailure : String := "svcomp: monitored call entry"

/-- The bytes `__VERIFIER_nondet_memory` writes, from one environment answer each: defined data
bytes (`Byte.ofBits`), so no pointer, and no provenance, is ever written. -/
def nondetBytes (ks : List Nat) : List Byte := ks.map fun k => Byte.ofBits (BitVec.ofNat 8 k)

/-- **`__VERIFIER_nondet_memory(p, n)`** (SV-COMP's conventions: as if each of the `n` bytes at
`p` were assigned `__VERIFIER_nondet_uchar()`). The pointer and the size must be defined
(`Libc.natArg`; a poison argument is UB), and the `n` bytes must be writable, as for `memset`
(`Libc.cArea`: a null, dangling, freed, dead, read-only or out-of-bounds range is UB, even for
`n = 0`, the access judged by the active `memory(...)` limits). Each byte is then a defined data
byte chosen by the environment (`nondetBytes`), so a pointer read from them has no provenance
(`PPtr.noprov`) and dereferencing it is UB, as the conventions require. The call site's
attributes must be the declaration's (none): anything else is `unsupported`. The parameters'
`noundef` is the caller's check (`evalCallArgs`); no other attribute is admitted
(`nondetMemoryDecl`), so the result needs no check (`builtinResult`). -/
def nondetMemoryStep (e : EnvFrame) : M Ret := do
  unless e.attrs == {} do unsupported "__VERIFIER_nondet_memory: call-site function attributes"
  let [p, n] := e.args | throwIllFormed "__VERIFIER_nondet_memory: arguments do not match"
  let n ← Libc.natArg 64 n
  let (q, _) ← Libc.cArea p n .write
  let ks ← chooseEnvs n
  memWrite fun mm => .ok (mm.writeBytes q.blk q.off.toNat (nondetBytes ks))
  return .ret .unit

/-- The value of a byte as `memcmp` reads it, after `Byte.resolveR`: its data bits, or `none`
for a byte with a poison bit, a pointer fragment or unspecified bits (`Byte.unspec`). -/
def memcmpByteVal? : Byte → Option (BitVec 8)
  | .bits v pm => if pm = 0 then some v else none
  | .frag .. | .unspec => none

/-- A byte `memcmp` may not read, its UB decided: a poison bit, or a pointer fragment whose
address `Byte.resolveR` did not give. An unspecified byte (`Byte.unspec`) is not: its bits are no
value the semantics chooses, so reading it is `unsupported` (`Mem.unspecRead`), after the UB of
every other byte the call reads. -/
def memcmpByteUB : Byte → Bool
  | .bits _ pm => pm != 0
  | .frag .. => true
  | .unspec => false

/-- **The comparison of two byte strings as arrays of `unsigned char`** (C17 7.24.4.1p2, 6.2.6.1):
the order of the first differing pair of bytes, `.eq` when there is none. `none` if a byte of
either string is not defined data (`memcmpByteVal?`), wherever it is: every byte the call may read
must be defined, not only those before the first difference. Strings of different lengths compare
their common prefix (`memcmpStep` passes two strings of `n` bytes). -/
def cmpBytes : List Byte → List Byte → Option Ordering
  | a :: as, b :: bs => do
    let x ← memcmpByteVal? a
    let y ← memcmpByteVal? b
    let r ← cmpBytes as bs
    return if x = y then r else compare x.toNat y.toNat
  | _, _ => some .eq

/-- **`memcmp`'s result for the comparison `o`** and the environment answer `k`: `0` for equal
strings, otherwise an `int` of the sign C fixes (7.24.4.1p3) and of a magnitude the environment
chooses: `-1 - (k mod 2³¹)` (every negative `int`) or `1 + (k mod (2³¹ - 1))` (every positive one).
-/
def cmpResult (o : Ordering) (k : Nat) : BitVec 32 :=
  match o with
  | .eq => 0
  | .lt => BitVec.ofInt 32 (-1 - ((k % 2 ^ 31 : Nat) : Int))
  | .gt => BitVec.ofNat 32 (1 + k % (2 ^ 31 - 1))

/-- **`memcmp(a, b, n)`** (C17 7.24.4.1p2): both ranges are read in full, checked as `memcpy`'s
source is (`Libc.cArea` with `.read`), with unmarked `initializes` bytes caught by `poisonInits`.
Both byte lists are resolved (`Bytes.resolveR`) and compared (`cmpBytes`); any poison or
address-less pointer byte is UB, an unspecified byte is `unsupported` (`Mem.unspecRead`). The
result has the sign of the comparison and an environment-chosen magnitude (`cmpResult`). -/
def memcmpStep (e : EnvFrame) : M Ret := do
  unless e.attrs == {} do unsupported "memcmp: call-site function attributes"
  let [a, b, n] := e.args | throwIllFormed "memcmp: arguments do not match"
  let n ← Libc.natArg 64 n
  let (p, urp, pzp) ← Libc.cArea a n .read
  let (q, urq, pzq) ← Libc.cArea b n .read
  let xs ← Bytes.resolveR (← LHeap.access mainWho (.byvalBytes (.val p) n 1 urp))
  let ys ← Bytes.resolveR (← LHeap.access mainWho (.byvalBytes (.val q) n 1 urq))
  poisonInits pzp
  poisonInits pzq
  let some o := cmpBytes xs ys
    | if (xs ++ ys).any memcmpByteUB then
        ub "memcmp: a byte is poison or a pointer byte without an observable address"
      else throw Mem.unspecRead
  let k ← chooseEnv
  return .ret (.int 32 (.val (cmpResult o k)))

/-- The adapter's frame semantics. Under no-overflow a defined function's frame observes signed
arithmetic first (`fnStepOv`), and `__assert_fail` (glibc's failed `assert`, which prints a
message and calls `abort`) ends the run as `abort` does, with `trap`: reaching a failed assertion
is not an overflow. Under the other properties `__assert_fail` stays `unsupported`. -/
def sem (cfg : Config) (m : Module) : FrameSem M CallTarget CallFrame Ret :=
  { IR.sem semCfg m with
    init := fun c => do
      if cfg.property == .unreachCall && targetCall m cfg.target c then
        unsupported entryFailure
      IR.init semCfg m c
    fstep := fun fr => do
      match fr with
      | .fn f =>
        if cfg.property == .noOverflow then fnStepOv semCfg m f else (IR.sem semCfg m).fstep fr
      | .env e =>
        if e.exit.isSome then (IR.sem semCfg m).fstep fr
        else
          let d ← m.decl? e.decl
          if nondetDecl d then
            let some w := nondetWidth d.name | unsupported "invalid nondet declaration"
            unless e.args.isEmpty do throwIllFormed "nondet: nonempty arguments"
            let k ← chooseEnv
            let v := Val.int w (.val (BitVec.ofNat w k))
            return .inr (.inl (.ret (← builtinResult e d [] v)))
          else if nondetMemoryDecl d then return .inr (.inl (← nondetMemoryStep e))
          else if memcmpDecl d then return .inr (.inl (← memcmpStep e))
          else if stackBuiltin d then (IR.sem semCfg m).fstep fr
          else if cfg.property == .noOverflow && d.name == "__assert_fail" then throw .trap
          else unsupported s!"external @{d.name} not admitted" }

/-- Full module initialization and the C exit-processing start frame, not a bare function call.
Only exact main(void) is admitted, so there are no fabricated null argc/argv arguments. -/
def setup (m : Module) (main : FnId) : M CallTarget := Exec.callSetup m main []

def machine (cfg : Config) (m : Module) (o : Orc) : MCfg → T Event (MCfg ⊕ MEnd) :=
  SemM.cstep (mstep (sem cfg m)) o

/-- The adapter's event step at fixed oracles is the `toTStep` reading of `machine`: a diverging
primitive becomes a silent self-step rather than adding a new configuration. -/
theorem machineStep_eq (cfg : Config) (m : Module) (o : Orc) :
    SemM.machineStep (sem cfg m) o = toTStep (machine cfg m o) := by
  rw [SemM.machineStep_at, SemT.machineStep, ← SemM.cstep_mstep_at]
  rfl

theorem machineStep_of_machine {cfg : Config} {m : Module} {o : Orc} {x : MCfg} {es : List Event}
    {r : MCfg ⊕ MEnd} (h : machine cfg m o x = .ret es r) :
    SemM.machineStep (sem cfg m) o x = (es, r) := by
  rw [machineStep_eq, toTStep, h]

theorem machineStep_inl_cases {cfg : Config} {m : Module} {o : Orc} {x y : MCfg} {es : List Event}
    (h : SemM.machineStep (sem cfg m) o x = (es, .inl y)) :
    machine cfg m o x = .ret es (.inl y) ∨ (es = [] ∧ y = x) := by
  rw [machineStep_eq, toTStep] at h
  cases hm : machine cfg m o x with
  | ret l r =>
    rw [hm] at h; simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl rfl
  | div _ =>
    rw [hm] at h; simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    exact .inr ⟨h.1.symm, h.2.symm⟩

def atTarget (m : Module) (target : String) (x : MCfg) : Bool :=
  match x.1 with
  | .call c _ => targetCall m target c
  | _ => false

/-- Every setup returns or has an allowed resource/termination outcome. No primitive divergence,
UB, unsupported construct, or ill-formed initializer can turn a theorem vacuous. -/
def Initialized (m : Module) (main : FnId) : Prop :=
  ∀ o, ∃ es r s, (setup m main).run o St.init = .ret es (r, s) ∧
    ∀ e, r = .error e → e.isBad = false

/-- A primitive is supported and well-defined; resource exhaustion is allowed modulo enough
memory, but the executable still reports it as unknown. -/
def GoodStep (cfg : Config) (m : Module) (o : Orc) (x : MCfg) : Prop :=
  ∃ es r, machine cfg m o x = .ret es r ∧
    ∀ e s, r = .inr (.error e, s) → e.isBad = false

/-- ALL oracles, including initialization, and ALL finite prefixes (also of infinite runs).
No unsupported/UB shortcut is a proof of call unreachability. Standard resource assumptions
are explicit in `Initialized` and `GoodStep`, not bounded successful executions. -/
def UnreachCall (m : Module) (target : String) : Prop :=
  ∃ main, admitModule { target } m = .ok main ∧ Initialized m main ∧
    ∀ o c s events, (setup m main).run o St.init = .ret events (.ok c, s) →
      ∀ t x, TStep.Star (SemM.machineStep (sem { target } m) o) (.call c rootStack, s) t x →
        atTarget m target x = false ∧ GoodStep { target } m o x

/-- A concrete demonic prefix witness, including initialization, not arbitrary negation. -/
def ReachableError (m : Module) (target : String) : Prop :=
  ∃ main o c s events t x, admitModule { target } m = .ok main ∧
    (setup m main).run o St.init = .ret events (.ok c, s) ∧
    TStep.Star (SemM.machineStep (sem { target } m) o) (.call c rootStack, s) t x ∧
    atTarget m target x = true

/-- No heap block, even freed: a stronger stack-only invariant than no outstanding allocation. -/
def NoHeap (s : St) : Prop := ∀ k ∈ s.mem.blocks.toList, ∀ fam, k.kind ≠ .heap fam

def memConfig : Config := { property := .validMemsafety }

/-- The no-overflow configuration. No call is monitored: its `target` only extends the admitted
declarations, and a call of an undefined target is `unsupported` like any unadmitted external. -/
def ovConfig : Config := { property := .noOverflow }

/-- The configuration executes an overflowing signed operation next (`SvComp/Overflow.lean`): a
running frame of a defined function whose next instruction is counted, on defined operands, with
an exact result out of range. -/
def overflowAt (m : Module) (x : MCfg) : Bool :=
  match x.1 with
  | .exec (.fn fr) _ => ovFrame m fr == .overflow
  | _ => false

/-- **no-overflow**: like `UnreachCall`, over ALL oracles and ALL finite prefixes (also of infinite
runs), with initialization and supported/well-defined steps. No prefix reaches an overflowing
signed operation. A poison or unobserved operand of a counted operation is a bad step
(`ovGuard`), so it cannot be proved away. -/
def NoOverflow (m : Module) : Prop :=
  ∃ main, admitModule ovConfig m = .ok main ∧ Initialized m main ∧
    ∀ o c s events, (setup m main).run o St.init = .ret events (.ok c, s) →
      ∀ t x, TStep.Star (SemM.machineStep (sem ovConfig m) o) (.call c rootStack, s) t x →
        overflowAt m x = false ∧ GoodStep ovConfig m o x

/-- A concrete demonic prefix, including initialization, that reaches an overflowing signed
operation. -/
def OverflowViolation (m : Module) : Prop :=
  ∃ main o c s events t x, admitModule ovConfig m = .ok main ∧
    (setup m main).run o St.init = .ret events (.ok c, s) ∧
    TStep.Star (SemM.machineStep (sem ovConfig m) o) (.call c rootStack, s) t x ∧
    overflowAt m x = true

theorem overflowViolation_not_noOverflow {m : Module} (hr : OverflowViolation m) :
    ¬ NoOverflow m := by
  rcases hr with ⟨main, o, c, s, es, t, x, ha, hs, hp, ht⟩
  rintro ⟨main', ha', _, safe⟩
  have hmain : main = main' := by rw [ha] at ha'; exact Except.ok.inj ha'
  subst main'
  have := (safe o c s es hs t x hp).1
  rw [ht] at this
  cases this

/-- Explicitly includes valid-memtrack. The admitted no-heap fragment makes tracking vacuous
only once this invariant is proved; admission alone is not a theorem about executions.
`noUB` is a stronger IR free/deref obligation, NOT an identification of generic SafeCall with
SV-COMP. Poison deferred by LLVM and C subobject checks remain transport trust obligations. -/
structure MemSafetyAt (m : Module) (main : FnId) : Prop where
  admitted : admitModule memConfig m = .ok main
  initialized : Initialized m main
  noUB : ∀ o c s events, (setup m main).run o St.init = .ret events (.ok c, s) →
    ∀ t x, TStep.Star (SemM.machineStep (sem memConfig m) o) (.call c rootStack, s) t x →
      ∀ es why final, machine memConfig m o x ≠ .ret es (.inr (.error (.ub why), final))
  validMemtrack : ∀ o c s events, (setup m main).run o St.init = .ret events (.ok c, s) →
    ∀ t x, TStep.Star (SemM.machineStep (sem memConfig m) o) (.call c rootStack, s) t x →
      NoHeap x.2
  supported : ∀ o c s events, (setup m main).run o St.init = .ret events (.ok c, s) →
    ∀ t x, TStep.Star (SemM.machineStep (sem memConfig m) o) (.call c rootStack, s) t x →
      GoodStep memConfig m o x

def ValidMemSafety (m : Module) : Prop := ∃ main, MemSafetyAt m main

/-- The reusable induction rule for demonic prefix proofs, including loops and defined helpers. -/
theorem unreachCall_of_invariant (m : Module) (target : String) (main : FnId)
    (ha : admitModule { target } m = .ok main) (hinit : Initialized m main)
    (inv : Orc → MCfg → Prop)
    (initial : ∀ o c s es, (setup m main).run o St.init = .ret es (.ok c, s) →
      inv o (.call c rootStack, s))
    (preserved : ∀ o x y es, inv o x → machine { target } m o x = .ret es (.inl y) → inv o y)
    (avoids : ∀ o x, inv o x → atTarget m target x = false)
    (good : ∀ o x, inv o x → GoodStep { target } m o x) : UnreachCall m target := by
  refine ⟨main, ha, hinit, ?_⟩
  intro o c s es hs t x hp
  have hinv : inv o x :=
    hp.inv (fun z z' es' hz hst => by
      rcases machineStep_inl_cases hst with hm | ⟨-, rfl⟩
      · exact preserved o z z' es' hz hm
      · exact hz) (initial o c s es hs)
  exact ⟨avoids o x hinv, good o x hinv⟩

theorem reachableError_not_unreachCall {m : Module} {target : String}
    (hr : ReachableError m target) : ¬ UnreachCall m target := by
  rcases hr with ⟨main, o, c, s, es, t, x, ha, hs, hp, ht⟩
  rintro ⟨main', ha', _, safe⟩
  have hmain : main = main' := by rw [ha] at ha'; exact Except.ok.inj ha'
  subst main'
  have := (safe o c s es hs t x hp).1
  rw [ht] at this
  cases this

inductive Result where
  | violation (subproperty reason : String)
  | unknown (reason : String)
  | runCompleted
  deriving DecidableEq, Repr

/-- An LLVM UB need not be a C memory violation. Only the memory model's and admitted C library
built-ins' concrete free/deref failures are labelled; other poison/arithmetic/attribute UB is
inconclusive for SV properties. Note that LLVM2Lean's two lifetime-ended texts (`library call` and
`C string`) are also raised for a caller's block hidden by an LLVM `tail` call (where the C object
is still alive, though Clang `-O0` does not emit `tail` calls). -/
def memorySubproperty (why : String) : Option String :=
  if ["free of a poison pointer",
      "free of a block that does not exist",
      "free of a pointer that is not the start of its block",
      "double free",
      "free of memory not allocated by this allocator family"].contains why then
    some "valid-free"
  else if ["out-of-bounds access", "use after free", "null pointer dereference",
      "access to a block that does not exist",
      "store to a stack object outside its lifetime",
      "store to read-only memory", "misaligned access",
      "memory access through a poison pointer",
      "library call: the object's lifetime has ended (C17 6.2.4p2)",
      "C string: the object's lifetime has ended (C17 6.2.4p2)",
      "library call: a pointer that is not valid, with a length of 0 (C17 7.24.1p2 with 7.1.4)"
      ].contains why then
    some "valid-deref"
  else none

def endResult (cfg : Config) (y : MEnd) : Result :=
  match y.1 with
  | .error (.ub why) =>
    if cfg.property == .validMemsafety then
      match memorySubproperty why with
      | some sub => .violation sub why
      | none => .unknown s!"IR UB without C memory-property bridge: {why}"
    else if cfg.property == .noOverflow then .unknown s!"IR UB, not a signed overflow: {why}"
    else .unknown s!"IR UB before monitored target: {why}"
  | .error (.unsupported why) | .error (.illFormed why) => .unknown why
  | .error .oom | .error .stackOverflow => .unknown "resource exhaustion"
  | .error (.cut why) => .unknown s!"run cut by an environment assumption: {why}"
  | _ => .runCompleted

/-- One oracle is one counterexample search, never a bounded universal safety certificate. -/
def checkFrom (cfg : Config) (m : Module) (o : Orc) : Nat → MCfg → Result
  | fuel, x =>
    if cfg.property == .unreachCall && atTarget m cfg.target x then
      .violation "unreach-call" entryFailure
    else if cfg.property == .noOverflow && overflowAt m x then
      .violation "no-overflow" overflowFailure
    else match fuel with
    | 0 => .unknown "fuel exhausted"
    | n + 1 =>
      match machine cfg m o x with
      | .ret _ (.inl y) => checkFrom cfg m o n y
      | .ret _ (.inr y) => endResult cfg y
      | .div _ => .unknown "primitive step diverged"

def check (cfg : Config) (m : Module) (o : Orc) (fuel : Nat) : Result :=
  match admitModule cfg m with
  | .error why => .unknown s!"admission rejected: {why}"
  | .ok main =>
    match (setup m main).run o St.init with
    | .ret _ (.ok c, s) => checkFrom cfg m o fuel (.call c rootStack, s)
    | .ret _ (.error e, _) => .unknown s!"initialization outcome: {repr e}"
    | .div _ => .unknown "initialization diverged"

/-- A detected call is a genuine finite semantic prefix, even when the target body diverges. -/
theorem checkFrom_reachable (m : Module) (target : String) (o : Orc) :
    ∀ fuel x, checkFrom { target } m o fuel x = .violation "unreach-call" entryFailure →
      ∃ t y, TStep.Star (SemM.machineStep (sem { target } m) o) x t y ∧ atTarget m target y = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    simp only [checkFrom] at h
    split at h
    · exact ⟨[], x, .refl x, by simpa using ‹_›⟩
    · cases h
  | succ n ih =>
    intro x h
    simp only [checkFrom] at h
    split at h
    · exact ⟨[], x, .refl x, by simpa using ‹_›⟩
    · cases hs : machine { target } m o x with
      | div _ => rw [hs] at h; cases h
      | ret es r =>
        rw [hs] at h
        cases r with
        | inl y =>
          obtain ⟨t, z, hp, ht⟩ := ih y h
          exact ⟨es ++ t, z, .next x y z es t (machineStep_of_machine hs) hp, ht⟩
        | inr y =>
          cases y with
          | mk r s =>
            cases r with
            | ok v => cases h
            | error e => cases e <;> simp [endResult] at h

/-- Whole-program counterexample soundness, including the admission and setup witnesses. -/
theorem check_reachableError (m : Module) (target : String) (o : Orc) (fuel : Nat)
    (h : check { target } m o fuel = .violation "unreach-call" entryFailure) :
    ReachableError m target := by
  unfold check at h
  cases ha : admitModule { target } m with
  | error why => rw [ha] at h; cases h
  | ok main =>
    rw [ha] at h
    dsimp only at h
    cases hs : (setup m main).run o St.init with
    | div _ => rw [hs] at h; cases h
    | ret es p =>
      rw [hs] at h
      rcases p with ⟨r, s⟩
      cases r with
      | ok c =>
        obtain ⟨t, x, hp, ht⟩ := checkFrom_reachable m target o fuel _ h
        exact ⟨main, o, c, s, es, t, x, ha, hs, hp, ht⟩
      | error e => cases h

/-- Memory negatives carry the selected exact memory classifier, not arbitrary LLVM UB. -/
def MemoryViolation (m : Module) : Prop :=
  ∃ main o c s events t x es why final sub,
    admitModule memConfig m = .ok main ∧
    (setup m main).run o St.init = .ret events (.ok c, s) ∧
    TStep.Star (SemM.machineStep (sem memConfig m) o) (.call c rootStack, s) t x ∧
    machine memConfig m o x = .ret es (.inr (.error (.ub why), final)) ∧
    memorySubproperty why = some sub

/-- Termination has no violation target: a refutation of termination is `¬ Terminates m`
(`Terminates.not_of_check_bad`, `Terminates.not_of_check_lasso`). -/
def CanonicalViolation (cfg : Config) (m : Module) : Prop :=
  match cfg.property with
  | .unreachCall => ReachableError m cfg.target
  | .validMemsafety => MemoryViolation m
  | .noOverflow => OverflowViolation m
  | .termination => False

/-- A detected overflow is a genuine finite semantic prefix. -/
theorem checkFrom_overflow (m : Module) (o : Orc) :
    ∀ fuel x, checkFrom ovConfig m o fuel x = .violation "no-overflow" overflowFailure →
      ∃ t y, TStep.Star (SemM.machineStep (sem ovConfig m) o) x t y ∧ overflowAt m y = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    simp only [checkFrom] at h
    split at h
    · simp [ovConfig] at *
    · split at h
      · exact ⟨[], x, .refl x, by simpa [ovConfig] using ‹_›⟩
      · cases h
  | succ n ih =>
    intro x h
    simp only [checkFrom] at h
    split at h
    · simp [ovConfig] at *
    · split at h
      · exact ⟨[], x, .refl x, by simpa [ovConfig] using ‹_›⟩
      · cases hs : machine ovConfig m o x with
        | div _ => rw [hs] at h; cases h
        | ret es r =>
          rw [hs] at h
          cases r with
          | inl y =>
            obtain ⟨t, z, hp, ht⟩ := ih y h
            exact ⟨es ++ t, z, .next x y z es t (machineStep_of_machine hs) hp, ht⟩
          | inr y =>
            obtain ⟨r, s⟩ := y
            cases r with
            | ok v => cases h
            | error e =>
              cases e <;> simp [endResult, ovConfig] at h <;> split at h <;> cases h

/-- **Counterexample soundness for no-overflow**, including the admission and setup witnesses. -/
theorem check_overflowViolation (m : Module) (o : Orc) (fuel : Nat)
    (h : check ovConfig m o fuel = .violation "no-overflow" overflowFailure) :
    OverflowViolation m := by
  unfold check at h
  cases ha : admitModule ovConfig m with
  | error why => rw [ha] at h; cases h
  | ok main =>
    rw [ha] at h
    dsimp only at h
    cases hs : (setup m main).run o St.init with
    | div _ => rw [hs] at h; cases h
    | ret es p =>
      rw [hs] at h
      rcases p with ⟨r, s⟩
      cases r with
      | ok c =>
        obtain ⟨t, x, hp, ht⟩ := checkFrom_overflow m o fuel _ h
        exact ⟨main, o, c, s, es, t, x, ha, hs, hp, ht⟩
      | error e => cases h

theorem memoryViolation_not_validMemSafety {m : Module} (h : MemoryViolation m) :
    ¬ ValidMemSafety m := by
  rcases h with ⟨main, o, c, s, ev, t, x, es, why, final, sub, ha, hs, hp, bad, _⟩
  rintro ⟨main', safe⟩
  have hm : main = main' := by
    have ha' := safe.admitted
    rw [ha] at ha'
    exact Except.ok.inj ha'
  subst main'
  exact safe.noUB o c s ev hs t x hp es why final bad

end SvComp
