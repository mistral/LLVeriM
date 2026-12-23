import LLVM2Lean.IR.Syntax.Ast

/-!
# Intrinsic names (docs: intrinsic functions, "Intrinsic names and overloads")

The intrinsics of the fragment are a closed enumeration (`IR.Intrinsic`). A call to `@llvm.*`
names one by its *base name*, followed, for an overloaded intrinsic, by the suffix LLVM mangles
from the overloaded types (`Intrinsic::getName`: `llvm.umax.i32`, `llvm.memcpy.p0.p0.i64`,
`llvm.smax.v4i32`, `llvm.fabs.f64`). The name is checked in two steps:
* by itself (`intrinsicOf?`): the longest base name it starts with, as LLVM's
  `Intrinsic::lookupIntrinsicID` finds it (`llvm.memcpy.inline.p0.p0.i64` is
  `llvm.memcpy.inline`, another intrinsic than `llvm.memcpy`), then a suffix only on an overloaded
  intrinsic, made of type manglings. LLVM does not read `@llvm.trap.i32` as `llvm.trap`, which is
  not overloaded: undeclared, the name is an unknown intrinsic, an error, which the front end
  rejects as invalid IR, in unreachable code too (`Elab.unknownSuffixIntrinsic?`); declared, an
  unknown `llvm.*` function, refused. An undeclared name the front end does not know is
  refused (`Elab.undeclaredUnknown`), in unreachable code too, where it is not skipped:
  LLVM reads it as an error unless its own table has it, which the front end cannot tell;
* at the call's function type (`checkIntrinsicCall`), as LLVM 23 reads and verifies it. An
  intrinsic the module does not declare, LLVM's parser declares at the function type of each call,
  under the name mangled from that type (`LLParser.cpp:358-395` at `llvmorg-23.1.3`), so its suffix
  is free: a bare `@llvm.sqrt` or `@llvm.scmp.i32` called at `i2 (i32, i32)` is the intrinsic at
  the call's type, as `llvm-as` reads it. A declared intrinsic is called at the declaration's type,
  or LLVM's verifier rejects the call ("Intrinsic called with incompatible signature",
  `Verifier.cpp:3846-3850`): invalid IR, whatever the name. Its name is the mangling of its type,
  or LLVM's reader renames the declaration to that mangling before verifying (AutoUpgrade,
  `UpgradeCallsToIntrinsic`, `LLParser.cpp:473`; older Clang declares `@llvm.stacksave()` for
  `@llvm.stacksave.p0()`), which the elaborator does not, as for the other old forms
  (`Intrinsic.upgradedSig`): a call of such a declaration at its type is refused.

`llvm.memset.inline` denotes `memset` (LangRef: only the generated code differs); `llvm.rint` and
`llvm.nearbyint` denote `fround .roundeven` (the default floating-point environment rounds to
nearest, ties to even, `IR.Intrinsic.fround`).
`llvm.memcpy.inline` is its own intrinsic, `memcpyInline`: its ranges "are not allowed to overlap"
(LangRef c46feed:16755), where `memcpy`'s may be equal, although :16760 calls it "equivalent to
the behavior of `llvm.memcpy.*`"; ranges that overlap from different addresses are UB, and equal
ranges are defined, as LLVM reads them (`IR.checkInlineRanges`).
Every other `llvm.*` name is rejected where called, but for the no-ops the front end drops
(`Elab.noopIntrinsics`, `llvm.prefetch`) and `llvm.is.constant`, which it folds
(`Elab.isConstantInst`): the semantics has no meaning for it.

**GPU intrinsics** (`gpuIntrinsicOf?`): in the GPU mode on the `nvptx64` target, the NVPTX
intrinsics of `IR.GpuIntrinsic.all` (thread identity, the block's barrier, address-space tests),
by their exact names (none is overloaded). The other NVPTX intrinsics stay rejected, each family
with its reason: the barrier's other forms and its old names (which LLVM upgrades, as the
elaborator does not), the PTX fences `membar.*`, the warp collectives.
-/

namespace LLVM2Lean.Frontend.Elab

open LLVM2Lean.IR (Intrinsic)

/-- The base names of the supported intrinsics. -/
def intrinsicBases : List (String × Intrinsic) :=
  [("llvm.lifetime.start", .lifetimeStart), ("llvm.lifetime.end", .lifetimeEnd),
   ("llvm.memcpy", .memcpy), ("llvm.memmove", .memmove), ("llvm.memset", .memset),
   ("llvm.memcpy.inline", .memcpyInline), ("llvm.memset.inline", .memset),
   ("llvm.assume", .assume), ("llvm.expect", .expect),
   ("llvm.umin", .umin), ("llvm.umax", .umax), ("llvm.smin", .smin), ("llvm.smax", .smax),
   ("llvm.abs", .abs), ("llvm.ctlz", .ctlz), ("llvm.cttz", .cttz), ("llvm.ctpop", .ctpop),
   ("llvm.bswap", .bswap), ("llvm.bitreverse", .bitreverse), ("llvm.fshl", .fshl),
   ("llvm.fshr", .fshr),
   ("llvm.sadd.with.overflow", .saddWithOverflow), ("llvm.uadd.with.overflow", .uaddWithOverflow),
   ("llvm.ssub.with.overflow", .ssubWithOverflow), ("llvm.usub.with.overflow", .usubWithOverflow),
   ("llvm.smul.with.overflow", .smulWithOverflow), ("llvm.umul.with.overflow", .umulWithOverflow),
   ("llvm.sadd.sat", .saddSat), ("llvm.uadd.sat", .uaddSat), ("llvm.ssub.sat", .ssubSat),
   ("llvm.usub.sat", .usubSat), ("llvm.ushl.sat", .ushlSat), ("llvm.sshl.sat", .sshlSat),
   ("llvm.trap", .trap), ("llvm.sideeffect", .sideeffect),
   ("llvm.stacksave", .stacksave), ("llvm.stackrestore", .stackrestore),
   ("llvm.objectsize", .objectsize),
   ("llvm.experimental.noalias.scope.decl", .noaliasScopeDecl),
   ("llvm.fabs", .fabs), ("llvm.copysign", .copysign), ("llvm.fma", .fma),
   ("llvm.fmuladd", .fmuladd), ("llvm.sqrt", .sqrt),
   ("llvm.floor", .fround .floor), ("llvm.ceil", .fround .ceil), ("llvm.trunc", .fround .trunc),
   ("llvm.round", .fround .round), ("llvm.roundeven", .fround .roundeven),
   ("llvm.rint", .fround .roundeven), ("llvm.nearbyint", .fround .roundeven),
   ("llvm.minnum", .fminmax .minnum), ("llvm.maxnum", .fminmax .maxnum),
   ("llvm.minimum", .fminmax .minimum), ("llvm.maximum", .fminmax .maximum),
   ("llvm.minimumnum", .fminmax .minimumnum), ("llvm.maximumnum", .fminmax .maximumnum),
   ("llvm.ucmp", .ucmp), ("llvm.scmp", .scmp),
   ("llvm.eh.typeid.for", .ehTypeidFor),
   ("llvm.va_start", .vaStart), ("llvm.va_end", .vaEnd), ("llvm.va_copy", .vaCopy),
   ("llvm.ptrmask", .ptrmask), ("llvm.load.relative", .loadRelative),
   ("llvm.returnaddress", .returnAddress)]

/-- One component of an overload suffix: a type mangling (`Intrinsic::getName`,
`getMangledTypeStr`): `iN`, `pN` (address space), `f16`/`f32`/`f64`/`f80`/`f128`, `bf16`,
`ppcf128`, optionally behind a fixed (`vN`) or scalable (`nxvN`) vector prefix. Struct and
function manglings never occur on the supported intrinsics and are not accepted. -/
def isTypeMangling (s : String) : Bool :=
  let digits (cs : List Char) := !cs.isEmpty && cs.all Char.isDigit
  let scalar (cs : List Char) : Bool :=
    cs == "bf16".toList || cs == "ppcf128".toList || match cs with
    | 'i' :: ds | 'p' :: ds | 'f' :: ds => digits ds
    | _ => false
  let vec : List Char → Bool
    | 'n' :: 'x' :: 'v' :: rest | 'v' :: rest =>
      let (ds, elt) := rest.span Char.isDigit
      !ds.isEmpty && scalar elt
    | cs => scalar cs
  vec s.toList

/-- A type mangling of a pointer of a space other than 0 (`p3`, `v4p1`): the intrinsics of the
fragment are modelled on space-0 pointers only. -/
def isSpacedPtrMangling (s : String) : Bool :=
  let ds := (s.toList.dropWhile fun c => c != 'p').drop 1
  !ds.isEmpty && ds.all Char.isDigit && ds != ['0']

/-- **An NVPTX intrinsic in the GPU mode**: one of `IR.GpuIntrinsic.all` by its name, or the
reason the name is rejected:
* `llvm.nvvm.barrier0`, `llvm.nvvm.barrier.n`, `llvm.nvvm.bar.sync`: old names, which LLVM 23
  upgrades to `llvm.nvvm.barrier.cta.sync.aligned.all` while reading the module
  (`AutoUpgrade.cpp:2934-2938` at `llvmorg-23.1.3`; `barrier0` without its operand, which becomes
  `i32 0`); the elaborator does not upgrade (as for the old forms of `Intrinsic.upgradedSig`), and
  Clang 23 emits the new name;
* the other barriers (`.count`, without `.aligned`, `arrive`, `red`, the cluster barriers): their
  semantics is not the block barrier's;
* `llvm.nvvm.membar.*`: PTX's `membar.{cta,gl,sys}`, a synonym of `fence.sc` at a scope on sm_70
  and later (PTX ISA 9.4 §9.7.15.4), a fence outside LangRef's memory model;
* the warp collectives (`shfl.sync`, `vote.*.sync`, `activemask`, `bar.warp.sync`): the warp is
  not modelled;
* any other `llvm.nvvm.*` name. -/
def gpuIntrinsicOf? (name : String) : Except String Intrinsic :=
  match IR.GpuIntrinsic.all.find? (·.name == name) with
  | some g => .ok (.gpu g)
  | none =>
    let n := (name.drop "llvm.nvvm.".length).toString
    let reason :=
      if ["barrier0", "barrier.n", "bar.sync"].contains n then
        "an old name, which LLVM 23 upgrades to llvm.nvvm.barrier.cta.sync.aligned.all and the \
          elaborator does not"
      else if n.startsWith "barrier" then
        "a barrier other than llvm.nvvm.barrier.cta.sync.aligned.all (the block's aligned \
          barrier of every thread)"
      else if n.startsWith "membar." then
        "a PTX fence (fence.sc at a scope), outside LangRef's memory model"
      else if n.startsWith "shfl." || n.startsWith "vote." || n == "activemask" ||
          n == "bar.warp.sync" then
        "a warp collective; warps are not modelled"
      else "not a GPU intrinsic of the semantics (IR.GpuIntrinsic.all)"
    .error s!"unsupported intrinsic @{name}: {reason}"

/-- **The intrinsic is overloaded**: its name carries a suffix of type manglings
(`llvm_any*_ty` in `Intrinsics.td` at `llvmorg-23.1.3`). -/
def _root_.LLVM2Lean.IR.Intrinsic.overloaded : Intrinsic → Bool
  | .assume | .trap | .sideeffect | .noaliasScopeDecl | .assumeAlign | .assumeNonnull
  | .assumeKnown | .gpu _ => false
  | _ => true

/-- **The overloaded types of an intrinsic at a function type**, in the order LLVM mangles them
into the name (`Intrinsic::getName`; the `llvm_any*_ty` of `Intrinsics.td` at `llvmorg-23.1.3`,
results first): the pointers and the length of the memory intrinsics (`llvm.memset.p0.i64`), the
result and the pointer of `objectsize` (`llvm.objectsize.i64.p0`), the pointer and the mask of
`ptrmask` (`llvm.ptrmask.p0.i64`), the result and the operand of
`ucmp`/`scmp` (`llvm.ucmp.i8.i32`), the first field of the `with.overflow` result
(`llvm.sadd.with.overflow.i32`), otherwise the result or the only pointer. `[]` for an intrinsic
that is not overloaded. Meaningful at a type the intrinsic accepts (`Intrinsic.sigOk`). -/
def _root_.LLVM2Lean.IR.Intrinsic.overloadTys (i : Intrinsic) (s : IR.FnTy) : List IR.Ty :=
  if !i.overloaded then [] else
  match i with
  | .lifetimeStart | .lifetimeEnd | .stackrestore | .ehTypeidFor | .vaStart | .vaEnd | .vaCopy =>
    s.params.take 1
  | .ptrmask => s.ret :: (s.params.drop 1).take 1
  | .memcpy | .memcpyInline | .memmove => s.params.take 3
  | .memset => s.params.take 1 ++ (s.params.drop 2).take 1
  | .objectsize | .ucmp | .scmp => s.ret :: s.params.take 1
  | .loadRelative => (s.params.drop 1).take 1
  | .saddWithOverflow | .uaddWithOverflow | .ssubWithOverflow | .usubWithOverflow
  | .smulWithOverflow | .umulWithOverflow => match s.ret with
    | .struct _ (t :: _) => [t]
    | t => [t]
  | _ => [s.ret]

/-- **A type's mangling in an intrinsic name** (`getMangledTypeStr` at `llvmorg-23.1.3`): `iN`,
`pN` (the address space), `f16`, `bf16`, `f32`, `f64`, `f80`, `f128`, `vN` and `aN` before the
element's, `sl_…s` around a literal structure's fields, `bN` for the byte type (on which no
supported intrinsic is overloaded, `Intrinsic.sigOk`). -/
def _root_.LLVM2Lean.IR.Ty.mangle : IR.Ty → String
  | .void => "isVoid"
  | .int w => s!"i{w}"
  | .byte w => s!"b{w}"
  | .fp f => match f with
    | .half => "f16" | .bfloat => "bf16" | .float => "f32" | .double => "f64"
    | .x86_fp80 => "f80" | .fp128 => "f128"
  | .ptr a => s!"p{a}"
  | .vec n t => s!"v{n}{t.mangle}"
  | .arr n t => s!"a{n}{t.mangle}"
  | .struct _ fs => "sl_" ++ String.join (fs.attach.map fun ⟨f, _⟩ => f.mangle) ++ "s"

/-- The longest base name of `intrinsicBases` that `name` is, or extends by a `.`-separated
suffix, with its intrinsic: the match `Intrinsic::lookupIntrinsicID` makes on LLVM's table. -/
def intrinsicBase? (name : String) : Option (String × Intrinsic) :=
  intrinsicBases.foldl (init := none) fun best (b, i) =>
    if name == b || name.startsWith (b ++ ".") then
      match best with
      | some (b', _) => if b'.length < b.length then some (b, i) else best
      | none => some (b, i)
    else best

/-- The intrinsic a name denotes: a base name (`intrinsicBase?`), followed, for an overloaded
intrinsic only, by one or more type manglings (whether they are the call's is
`checkIntrinsicCall`'s). `none` for a name that is not `llvm.*`; an error for an unsupported
`llvm.*`: an unknown name, a suffix on an intrinsic that is not overloaded (an unknown intrinsic
for LLVM when undeclared, an unknown `llvm.*` function when declared), or a name overloaded on a
pointer of a space other than 0. The NVPTX intrinsics are
known in the GPU mode on the `nvptx64` target only (`gpu`, `gpuIntrinsicOf?`); otherwise they are
unknown, as are the AMDGPU ones. -/
def intrinsicOf? (name : String) (gpu : Bool := false) : Except String (Option Intrinsic) :=
  if !name.startsWith "llvm." then .ok none else
  if gpu && name.startsWith "llvm.nvvm." then some <$> gpuIntrinsicOf? name else
  let suffix (base : String) := ((name.drop (base.length + 1)).toString.splitOn ".")
  match intrinsicBase? name with
  | some (base, i) =>
    if name == base then .ok (some i)
    else if !i.overloaded then
      .error s!"unsupported intrinsic @{name}: {base} is not overloaded, so LLVM does not read \
        a suffix after it; undeclared, the name is an error (LLVM: unknown intrinsic), and \
        declared, an unknown llvm.* function, which the semantics does not model"
    else if !(suffix base).all isTypeMangling then .error s!"unsupported intrinsic @{name}"
    else if (suffix base).any isSpacedPtrMangling then
      .error s!"unsupported intrinsic @{name} on a pointer of an address space other than 0"
    else .ok (some i)
  | none =>
    if name.startsWith "llvm.nvvm." || name.startsWith "llvm.amdgcn." then
      .error s!"unsupported intrinsic @{name}: GPU intrinsics need the GPU mode and the nvptx64 \
        target (Elab.Options.gpu); AMDGPU's are not in the semantics"
    else .error s!"unsupported intrinsic @{name}"

/-- **The name LLVM mangles for an intrinsic at a function type** (`Intrinsic::getName`): the
base name of `name` (`intrinsicBase?`) followed by the manglings of `Intrinsic.overloadTys` at
`s`. `none` for a name of no base: a GPU intrinsic, whose name is exact (`intrinsicOf?`). -/
def mangledIntrinsicName? (name : String) (i : Intrinsic) (s : IR.FnTy) : Option String :=
  (intrinsicBase? name).map fun (base, _) =>
    base ++ String.join ((i.overloadTys s).map ("." ++ ·.mangle))

/-- **A call of the declared intrinsic `i` named `name`, at the function type `s`**, against the
declaration's type `d` (module docstring). A call at a type other than `d` is invalid IR (LLVM:
"Intrinsic called with incompatible signature"), unless `d` is an old form of the intrinsic
(`oldForm`, `Intrinsic.upgradedSig`), which LLVM upgrades with its calls and the elaborator does
not: refused. At `d` itself, the name is `d`'s mangling (`mangledIntrinsicName?`), or LLVM
renames the declaration to it while reading the module, which the elaborator does not:
refused. An undeclared intrinsic is not checked here: LLVM's parser declares it at the
call's type, so its suffix is free. -/
def checkIntrinsicCall (name : String) (d : IR.FnTy) (oldForm : Bool) (i : Intrinsic)
    (s : IR.FnTy) : Except String Unit :=
  if s != d then
    if oldForm then
      .error s!"unsupported call of @{name} at a type other than its declaration's, an old form \
        of the intrinsic, which LLVM upgrades with its calls (AutoUpgrade) and the elaborator \
        does not"
    else
      .error s!"call of @{name} at a type other than its declaration's (LLVM: Intrinsic called \
        with incompatible signature)"
  else if oldForm then .ok ()
  else match mangledIntrinsicName? name i d with
    | some want =>
      if name == want then .ok () else
        .error s!"unsupported call of @{name}: a declaration whose name is not its type's \
          mangling @{want}, which LLVM renames while reading the module (AutoUpgrade) and the \
          elaborator does not"
    | none => .ok ()

end LLVM2Lean.Frontend.Elab
