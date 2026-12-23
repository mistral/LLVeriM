import Equiv.Whole.UBFreeF4
import Equiv.Whole.UBFreeF4Examples
import LLVM2Lean.IR.Spec.Run

/-!
# `UBFreeL` from LLVM2Lean's program logic (statements only)

**Status: statements proved**. Every lemma below is a `Prop`-valued `def …_stmt`. The proofs are in
`UBFreeVCProofs`, `UBFreeVCGlobalArray` and `UBFreeVCGlobalInit`, except the two corollaries, which are
reduced below to `*_of_ubfree_stmt`.

## The route

`UBFreeF4.UBFreeL m file` is a run-outcome statement: at every `LibOk` oracle,
`runL` never ends in `.error (.ub _)`. This file restates it as one **whole-program triple of
LLVM2Lean's program logic** (`Std.WP.Triple` on `SemM`, the logic `vcgen` and the `@[spec]`
lemmas of `LLVM2Lean/IR/Spec/` work in):

* `NotUB`/`noUB`: the exception postcondition that rejects exactly the `ub` outcomes. It is
  `Sound/Logic.lean`'s `NotIll`/`noIll` with `ub` in place of `illFormed`. Every other outcome
  (`oom`, `unsupported`, `exit`, `trap`, …) and divergence (`DivPost.partial`) are allowed, as in
  `UBFreeL`.
* `VC m file`: for `startL`'s `main` and arguments, the triple of `runSetup {} m (mainSetupG m f
  args)`, the computation `runL` runs, from `St.init` at a `LibOk` oracle (the precondition reads
  the oracle: `SemM.Assn` is `Orc → St → List Event → Prop`), with postcondition `True` and
  exception postcondition `noUB`.
* `vcgen_sound_stmt : VC m file → UBFreeL m file`, its soundness, and its converse
  `vcgen_complete_stmt`, so `VC` loses nothing: it is `UBFreeL` in the logic's form.
* `vc_of_call_stmt`: how `VC` is proved on a concrete program. As `Spec/Run.lean`'s `run_of_call`
  does for `IR.run`: a triple of `initModule` (ending with no exit handler) and a triple of
  `main`'s `Module.call`, both with `noUB`. The call triple is what `vcgen` walks, and it composes
  with callee contracts (`Spec/Call.lean`). Unlike `run_of_call` it does not need
  `m.decls.size = 0`, which F4's `malloc`/`free`/`puts` declarations break: the call triple's
  postcondition asks for no handler at the return instead.

## Rule 6

* Instance: `vc_global_array_stmt`, `VC` on `data/p3d-programs/F4/global_array.ll`. With
  `vcgen_sound_stmt` it gives `UBFreeF4Examples.ubfree_global_array_stmt`
  (`ubfree_global_array_of_vc`, proved: the reduction only).
* Mutation: `not_vc_constwrite_stmt`, `¬ VC` on `docs/hypotheses/ubfree/constwrite.ll` (D-0008, the
  `i32 main()` form of `differences/D-0008-align.ll`). LLVM2Lean's run is UB "store to read-only
  memory" at `Orc.zero` (`UBFreeF4Examples.cw_ub`), so `VC` is not trivially true. The two programs
  differ in the kind of access the logic must reject: a load from a writable global against a store
  to a `constant` one.

## The corollary

`equiv_F4_of_vc_stmt`: `UBFreeF4.equiv_F4_of_ubfree_stmt` with `UBFreeL` replaced by `VC`, so a user
proves a real program equivalent from an LLVM2Lean-side triple alone. Same kept premises (`Kept`):
the bridge discharges exactly what the ubfree route discharges; MallocBound and MemBound stay
premises, as `oom` is not UB.
-/

namespace Equiv.Whole.UBFreeVC

open Std.WP LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole

set_option autoImplicit false

/-! ## The exception postcondition -/

/-- An outcome other than `ub` (`Sound.NotIll` with `ub` in place of `illFormed`). -/
def NotUB : Outcome → Prop
  | .ub _ => False
  | _ => True

/-- **No UB**: the exception postcondition that rejects the `ub` outcomes and allows every other
outcome and divergence (partial correctness, `DivPost.partial`), as `UBFreeL` does. -/
def noUB : SemM.EPost Outcome St Event := (fun e _ _ => NotUB e, DivPost.partial)

/-- The precondition of a whole run of `m` from file `file`: a `LibOk` oracle and the initial
state `St.init` (the state `runL` starts from); any history. -/
def StartPre (m : Module) (file : String) : SemM.Assn St Event :=
  fun o s _ => LibOk m file o ∧ s = St.init

/-! ## The verification condition -/

/-- **`VC m file`**: the whole-program triple of `runL`'s computation (`runSetup {} m (mainSetupG m
f args)`, `runL`'s `Exec.finish` aside), for `startL`'s `main` and arguments, with exception
postcondition `noUB`. -/
def VC (m : Module) (file : String) : Prop :=
  ∀ f args, startL m file = some (f, args) →
    Triple (runSetup {} m (mainSetupG m f args)) (StartPre m file) (fun _ _ _ _ => True) noUB

/-! ## Soundness, completeness, decomposition (statements) -/

/-- **Soundness**: the triple gives UB-freedom in `UBFreeL`'s run-outcome form. (`runL` is the run
of the triple's computation at `St.init`, then `Exec.finish`, which only turns an `unwind` result
into `trap`.) `Exec.finish` is the only gap between the two sides: it passes a `ub` result through
unchanged and creates none, so the proof is a case split on `finish`. -/
def vcgen_sound_stmt : Prop :=
  ∀ (m : Module) (file : String), VC m file → UBFreeF4.UBFreeL m file

/-- **Completeness**: `VC` is no stronger than `UBFreeL`, so the restatement loses nothing. -/
def vcgen_complete_stmt : Prop :=
  ∀ (m : Module) (file : String), UBFreeF4.UBFreeL m file → VC m file

/-- **`VC` from an initialisation triple and a call triple** (`run_of_call`'s split, `noUB`): the
initialisation ends in `R` with no exit handler; `main`'s call from `R` returns a value with no
exit handler registered, so the start frame returns it (`runM_rootStack_ret`). The call triple is
the one `vcgen` and the call contracts prove. Stated for `main`s whose arguments are a constant
list (`startL` gives `pure vs`: every `i32 main()` in F4).

**One direction only, on purpose** (root's point 2). This is a proof *method* for `VC`, not a
characterisation: it fixes an intermediate assertion `R` and asks that `main` return with no exit
handler, which a UB-free run need not do (it may diverge, `exit`, or end in `oom`). The
characterisation of `VC` is `vcgen_sound_stmt` with `vcgen_complete_stmt` (an iff with `UBFreeL`).
The converse of this lemma is therefore false in general and is not needed: no route goes from `VC`
back to a call triple. -/
def vc_of_call_stmt : Prop :=
  ∀ (m : Module) (file : String) (f : FnId) (vs : List Val) (R : SemM.Assn St Event),
    startL m file = some (f, pure vs) →
    (haveI : Who := Who.main
     Triple (initModule m : M Unit) (StartPre m file)
       (fun _ o s h => R o s h ∧ s.atexit.handlers = []) noUB) →
    (haveI : Who := Who.main
     Triple (Module.call {} m ⟨.fn f, vs, [], {}⟩ : M Ret) R
       (fun r _ s _ => (∃ v, r = .ret v) ∧ s.atexit.handlers = []) noUB) →
    VC m file

/-- **The call triple in the form `vcgen` produces.** LLVM2Lean's call proofs give total-correctness
triples with no error outcome: `ET = ((fun _ _ _ => False), DivPost.total)` (`IR/Spec/Call.lean`),
e.g. B2's `main_spec` (`Tests/Bench/B2/Main.lean:359`, by `llvm_lvcgen` over owned memory, lifted
by `triple_of_ltripleL`), or `vcgen`'s own `⦃…⦄ … ⦃…; ((fun _ _ _ => False), DivPost.total)⦄`
(`Tests/IR/Sem/Vcgen.lean`). Such a triple is a `noUB` triple: `False` implies `NotUB`
(`SemM.wp_mono_at`) and `DivPost.total` implies `DivPost.partial` (the `triple_partial_of_total`
pattern, `Tests/IR/Own/Body/OneBlock.lean:72`). So `vc_of_call_stmt`'s call premise is discharged by
`vcgen` output directly. A `noUB` triple is the weaker form, for bodies that may diverge or trap. -/
def triple_noUB_of_ET_stmt : Prop :=
  ∀ (α : Type) (x : M α) (P : SemM.Assn St Event) (Q : α → SemM.Assn St Event),
    Triple x P Q ET → Triple x P Q noUB

/-- **`VC` in `run_of_call`'s exact premise shape**, for modules without declarations
(`global_array.ll`: `F4_global_arrayM.decls.size = 0`, checked). The no-handler conjunct of the
call triple is then `Module.call_noHandlers` (`IR/Spec/Run.lean:1003`), as in B2's `main_run`, so
the call premise is `main`'s plain return triple (`vcgen`/`llvm_lvcgen` output via
`triple_noUB_of_ET_stmt`). The init premise is B2's `init_pre` shape, with `init_done`'s `Mem.Wf` and
`keeps_initModule`'s handlers conjoined by `triple_and_anyE`. One direction, as `vc_of_call_stmt`. -/
def vc_of_call_nodecls_stmt : Prop :=
  ∀ (m : Module) (file : String) (f : FnId) (vs : List Val) (R : SemM.Assn St Event),
    m.decls.size = 0 → startL m file = some (f, pure vs) →
    (haveI : Who := Who.main
     Triple (initModule m : M Unit) (StartPre m file)
       (fun _ o s h => R o s h ∧ s.atexit.handlers = []) noUB) →
    (haveI : Who := Who.main
     Triple (Module.call {} m ⟨.fn f, vs, [], {}⟩ : M Ret) R (fun r _ _ _ => ∃ v, r = .ret v) noUB) →
    VC m file

/-! ## Rule 6 (statements) -/

/-- **Rule 6, instance**: `global_array.ll` (Vellvm `i32 50`; a `[3 x i32]` global, an inbounds
`gep`, two aligned loads) satisfies `VC`. To be proved with `vc_of_call_stmt`, an `initModule`
triple for one global (B2's `Main.init_pre` pattern) and `vcgen` on `main`'s body; the module has
no declarations, so `vc_of_call_nodecls_stmt` applies with `run_of_call`'s premise shape. -/
def vc_global_array_stmt : Prop :=
  VC ExamplesRunF4.F4_global_arrayM "global_array.ll"

/-- **Rule 6, mutation**: `constwrite.ll` (D-0008) does not satisfy `VC`. It is a real F4 program:
`UBFreeF4Examples.inF4_cw` (proved, `decide +kernel`). LLVM2Lean's run of it is UB "store to
read-only memory" (`Mem.lean:777`) at `Orc.zero`, a `LibOk` oracle (`libOk_zero`):
`UBFreeF4Examples.cw_ub` (proved, the executable run in the kernel) and `not_ubfree_constwrite`
(proved). Vellvm returns `i32 0` (`constwrite.vellvm-i.json`): D-0008. -/
def not_vc_constwrite_stmt : Prop :=
  ¬ VC UBFreeF4Examples.cwM "constwrite.ll"

/-- The instance gives `UBFreeL` on `global_array.ll` (proved: the reduction, not the lemmas). -/
theorem ubfree_global_array_of_vc (hs : vcgen_sound_stmt) (h : vc_global_array_stmt) :
    UBFreeF4Examples.ubfree_global_array_stmt :=
  hs _ _ h

/-- The mutation follows from soundness and `UBFreeF4Examples.not_ubfree_constwrite` (proved: the
reduction). It is stated on its own so that the pair is visible here. -/
theorem not_vc_constwrite_of_sound (hs : vcgen_sound_stmt) : not_vc_constwrite_stmt :=
  fun h => UBFreeF4Examples.not_ubfree_constwrite (hs _ _ h)

/-! ## The conjuncts discharged (statement) -/

/-- **`RunHypF4` from `VC`** and the kept premises: exactly the set the ubfree route discharges
(the conjunct table, `UBFreeF4`), no more. `InboundsInObject4`, `MemBound4`,
`MallocBound`, `AccessInRange64`, `IntrRange64`, `AllocEndVec` and `AlignedRunL` (D-0053 globals)
stay premises (`Kept`). -/
def runHypF4_of_vc_stmt : Prop :=
  ∀ p m file, UBFreeF4.Setting p m file → VC m file → UBFreeF4.Kept p → GlueF4.RunHypF4 p

/-- It is soundness composed with `runHypF4_of_ubfree` (proved: the reduction). -/
theorem runHypF4_of_vc_of_ubfree (hs : vcgen_sound_stmt) (h : UBFreeF4.runHypF4_of_ubfree_stmt) :
    runHypF4_of_vc_stmt :=
  fun p m file hS hv hk => h p m file hS (hs m file hv) hk

/-! ## The corollary (statement) -/

/-- **`equiv_F4_of_vc`**: `equiv_F4` with the UB conjuncts of `RunHypF4` replaced by the
LLVM2Lean-side triple `VC m file`, and the same kept premises as `equiv_F4_of_ubfree`. -/
def equiv_F4_of_vc_stmt : Prop :=
  ∀ (ι : Equiv.Bridge.PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String),
    Equiv.Fragment.InF4 p → Equiv.Corr.scalarParamsD p = true → Equiv.Corr.CorrP p m →
    FileOk file → GlueF3.ArgcFileOk m file → VC m file → UBFreeF4.Kept p → E1ok ι p m file

/-- The corollary is soundness composed with `equiv_F4_of_ubfree` (proved: the reduction).
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4_of_vc_of_ubfree (hs : vcgen_sound_stmt)
    (h : UBFreeF4.equiv_F4_of_ubfree_stmt) : equiv_F4_of_vc_stmt :=
  fun ι p m file hp hi hc hf hav hv hk => h ι p m file hp hi hc hf hav (hs m file hv) hk

end Equiv.Whole.UBFreeVC
