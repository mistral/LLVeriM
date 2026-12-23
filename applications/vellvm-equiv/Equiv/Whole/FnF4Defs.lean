import Equiv.Whole.F4
import Equiv.Ops.MemInvInitF4

/-!
# Function-level equivalence at F4: definitions

The definitions of the per-call statements (`runVCall`, `fnIdx`, `VFnEntry`, `VPreCall`, `PinsCall`,
`Reach4Call`, `RunHypF4At`, `RunHypF4Call`, `EntryMap`, `CallRet`, `E1okCall`, `ArgsRelEntry`,
`ScalarCall`, `VEndsAt`), moved verbatim from `FnF4.lean` so that the proof leaves can
import them and `FnF4.lean` can import the proofs. The statements and their documentation are in
`FnF4.lean`.
-/

namespace Equiv.Whole.FnF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open Equiv.Bridge (PtrMap ValRel MemMap MemRel)
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Whole.RunHypF3 (FTab VPos entryFrm VMainEntry)
open Equiv.Whole.GlueF4 (VSteps4 withLogG BadConstWrite BadBoundMalloc BadPutsByte BadIntrAccess
  BadFree Reach4)
open Equiv.Whole.RelEntry (ArgsRel)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The two runs of a call -/

/-- **Vellvm's run of a call** of `f` with arguments `a`, at return type `dt`:
`interpreter_gen` (`TopLevel.lean:327`) on the program linked as `runV` links it. -/
def runVCall (p : Equiv.Fragment.Prog) (dt : dtyp) (f : String) (a : List (dtyp × dvalue)) :
    V.Tree :=
  interpreter_gen (Pa := ParamsV) dt (Name (string.ofString f)) (pure a) (link_all [p] [])

/-- The index of the function named `f` in `m`, found the same way `mainIdx` finds `main`. -/
def fnIdx (m : LLVM2Lean.IR.Module) (f : String) : Option LLVM2Lean.IR.FnId :=
  m.funcs.findIdx? (·.name == f)

theorem mainIdx_eq (m : LLVM2Lean.IR.Module) : mainIdx m = fnIdx m "main" := rfl

/-! ## The call's run: positions and run hypotheses -/

/-- **`f`'s entry**, as `denote_function` builds it from `F` and `s0`: `VMainEntry`
(`RunHypF3.lean:225`) with the function's name as a parameter. -/
def VFnEntry (q : mcfg dtyp) (F : FTab) (f : String) (fv : dvalue) (a : List (dtyp × dvalue))
    (s0 : FusedS) (x : VPos) : Prop :=
  ∃ (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (bs : List (local_id × (dtyp × dvalue)))
      (vs : List (dtyp × dvalue)) (σ1 σ2 : state) (va : ptr),
    df ∈ q.m_definitions ∧ dc_name (df_prototype df) = Name (string.ofString f) ∧
    lookup_defn fv F = some (denote_function df) ∧
    RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0 ∧
    combine_lists_varargs (df_args df) a = Vellvm.Semantics.EOU.raise_ret (bs, vs) ∧
    memM_interp (E := MCFGEbot) (handle_memoryM (Alloca (DTYPE_Struct true (List.map Prod.fst vs)) 1 none))
      (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) = Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) ∧
    memM_interp (E := MCFGEbot) (handle_memoryM (Store (DTYPE_Struct true (List.map Prod.fst vs))
      (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg (DTYPE_Struct true (List.map Prod.fst vs)) (List.map Prod.snd vs)))) σ1
      = Ret (σ2, ()) ∧
    x = ⟨entryFrm df b0 (some va), [], callStV s0 σ2 bs, fun _ => none⟩

/-- `VFnEntry` at `"main"` is `VMainEntry`, word for word. -/
theorem vMainEntry_eq (q : mcfg dtyp) (F : FTab) (fv : dvalue) (a : List (dtyp × dvalue))
    (s0 : FusedS) (x : VPos) : VMainEntry q F fv a s0 x = VFnEntry q F "main" fv a s0 x := rfl

/-- **The call's entry state**: `interpreter_gen`'s initial state after `build_global_environment`.
This is `VPre` (`MemInvInitF4Defs.lean:61`) without `build_main_args`, since `pure a` allocates
nothing. -/
def VPreCall (q : mcfg dtyp) (s0 : FusedS) : Prop :=
  Equiv.Ops.MainEntryF4.TopRet (build_global_environment q)
    (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) s0 ()

/-- `VPreCall` fixes the entry state. -/
theorem vPreCall_det {q : mcfg dtyp} {s0 s0' : FusedS} (h : VPreCall q s0) (h' : VPreCall q s0') :
    s0 = s0' :=
  (Equiv.Ops.MemInvInitF4.TopRet_det h h').1

/-- **The call's pins**, the analogues of `Reach4`'s `EntryPinF4`, `GenvPin` and `ArgsPin`:
* entry pin and genv pin: the state `s0` at which `denote_mcfg` starts is `interpreter_gen`'s own,
  after `build_global_environment` (`VPreCall`). It is a single state (`vPreCall_det`), which fixes
  both the memory (`s0.1`) and the global environment (`s0.2.2`). `Reach4`'s `EntryPinF4`/`GenvPin`
  only bound a state given by `VPre`; here the state itself is pinned.
* args pin: the arguments `a'` passed to `denote_mcfg` are the call's `a` (`Reach4`'s
  `ArgsPin a'` says `a' = mainArgs pa` for some `pa`). -/
def PinsCall (q : mcfg dtyp) (a : List (dtyp × dvalue)) (s0 : FusedS) (a' : List (dtyp × dvalue)) :
    Prop :=
  VPreCall q s0 ∧ a' = a

/-- **A position of the call's run** in F4's machine, `Reach4` with the call's root: `runVCall`'s
tree reaches `denote_mcfg F dt fv a'` from `s0`, then `f`'s entry `x0` (`VFnEntry`), then
`VSteps4`, with the call's pins (`PinsCall`: `s0` is `interpreter_gen`'s entry state, `a' = a`). -/
def Reach4Call (p : Equiv.Fragment.Prog) (dt : dtyp) (f : String) (a : List (dtyp × dvalue))
    (F : FTab) (x : VPos) : Prop :=
  ∃ fv a' s0 x0, TauTo (runVCall p dt f a)
      (ITree.bind (interp_mcfg (denote_mcfg F dt fv a') s0) mainK) ∧
    VFnEntry (Equiv.Corr.lower p) F f fv a' s0 x0 ∧ VSteps4 (Equiv.Corr.lower p) F x0 x ∧
    PinsCall (Equiv.Corr.lower p) a s0 a'

/-- **`RunHypF4`'s six conjuncts over a position predicate `R`**. -/
def RunHypF4At (q : mcfg dtyp) (R : FTab → VPos → Prop) : Prop :=
  (∀ F x, R F x → ¬ Equiv.Whole.RunHypF3.Bad F (withLogG q x)) ∧
  (∀ F x, R F x → ¬ BadConstWrite q F x) ∧
  (∀ F x, R F x → ¬ BadBoundMalloc F x) ∧
  (∀ F x, R F x → ¬ BadPutsByte F x) ∧
  (∀ F x, R F x → ¬ BadIntrAccess q F x) ∧
  (∀ F x, R F x → ¬ BadFree F x)

/-- `RunHypF4` is `RunHypF4At` over `@main`'s positions: the per-call run hypotheses below are
`equiv_F4`'s, not a copy.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem runHypF4_eq_at (p : Equiv.Fragment.Prog) :
    GlueF4.RunHypF4 p = RunHypF4At (Equiv.Corr.lower p) (Reach4 p) := rfl

/-- **The run hypotheses of a call**: `RunHypF4`'s conjuncts over the call's positions. -/
def RunHypF4Call (p : Equiv.Fragment.Prog) (dt : dtyp) (f : String) (a : List (dtyp × dvalue)) :
    Prop :=
  RunHypF4At (Equiv.Corr.lower p) (Reach4Call p dt f a)

/-! ## The notion -/

/-- **The entry map**: `μ0` relates the two initialised
memories at oracle `o`. Vellvm's is the call's entry state `s0` (`VPreCall`: `build_global_environment`
from `interpreter_gen`'s initial state). LLVM2Lean's is `initModule m` from `St.init` at `o`, which is
`runAt`'s own first step. The conjuncts are `memInv_init_F4_main0_blk`'s `MemInv`, `GlobalsRel` and
`GlobalsBlk`, and its padding is pinned to the globals' initialiser padding (`μ0.pad = padF4 m`,
as `memInv_init_F4_main0_pad` concludes): a free `pad` would let `CellRel`'s
slack relate Vellvm poison to LLVM2Lean `.bits 0 0` at any global byte. `μ0` depends on `o`, because
`initModule` draws the globals' addresses from the oracle. -/
def EntryMap (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (o : FVM.Orc) (μ0 : MemMap) : Prop :=
  ∃ (s0 : FusedS) (sL : LLVM2Lean.IR.St), VPreCall (Equiv.Corr.lower p) s0 ∧
    (letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main;
      (LLVM2Lean.IR.initModule m : LLVM2Lean.IR.M Unit)).run o LLVM2Lean.IR.St.init = .ret [] (.ok (), sL) ∧
    Equiv.Ops.MemInv μ0 s0.1 sL.mem ∧ Equiv.Ops.MemInvInitF4.GlobalsRel μ0 (Equiv.Corr.lower p) s0.2.2 sL ∧
    Equiv.Ops.MemInvInitF4.GlobalsBlk μ0 (Equiv.Corr.lower p) m s0.2.2 sL.mem ∧
    μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m

/-- **The return relation of a call**: the values are related at an extension `μ` of the entry
map `μ0` (pointers returned by the call may name blocks allocated during the call). -/
def CallRet (μ0 : MemMap) (dt : dtyp) (v : dvalue) (w : LLVM2Lean.IR.Val) : Prop :=
  ∃ μ : MemMap, MemMap.Le μ0 μ ∧ ValRel μ.ι dt v w

/-- **E1ok at a call**: `f` has an index `g` in `m`. Vellvm's call has one observation `oV`, and at
every `LibOk` oracle `o` there is an entry map `μ0` at `o` under which LLVM2Lean's call
`runAt {} m g vs o` agrees with `oV`, with returned values related by `CallRet μ0 dt`. -/
def E1okCall (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (dt : dtyp)
    (f : String) (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) : Prop :=
  ∃ g, fnIdx m f = some g ∧
    ∃ oV, ObsV (runVCall p dt f a) oV ∧
      ∀ o, LibOk m "" o → ∃ μ0, EntryMap p m o μ0 ∧
        Agree (CallRet μ0 dt) oV (ObsL (LLVM2Lean.IR.runAt {} m g vs o))

/-- **The arguments are related at every entry map**: `ArgsRel μ0.ι` for each `μ0` that relates
the initialised memories at a `LibOk` oracle. For scalar parameters this does not depend on `μ0`
(`ValRel`'s `int` and `poison` cases do not mention the map). -/
def ArgsRelEntry (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (a : List (dtyp × dvalue))
    (tys : List LLVM2Lean.IR.Ty) (vs : List LLVM2Lean.IR.Val) : Prop :=
  ∀ o μ0, LibOk m "" o → EntryMap p m o μ0 → ArgsRel μ0.ι a tys vs

/-! ## The statements (scalar parameters) -/

/-- A function with scalar parameters: integer parameters and return type, and not variadic. -/
def ScalarCall (fn : LLVM2Lean.IR.Func) : Prop :=
  (∀ t ∈ fn.ty.params, ∃ w, t = .int w) ∧ (∃ w, fn.ty.ret = .int w) ∧ fn.ty.varargs = false


/-- **Vellvm's call ends in `sV` with `v`**: finitely many `Tau`, `Debug` and output nodes
(`V.node`'s continuing cases), then `Ret (sV, v)`. -/
inductive VEndsAt : V.Tree → FusedS → dvalue → Prop where
  | ret {t : V.Tree} {s : FusedS} {v : dvalue} : observe t = .RetF (s, v) → VEndsAt t s v
  | step {t t' : V.Tree} {w : Out} {s : FusedS} {v : dvalue} :
      V.node t = .inl (w, t') → VEndsAt t' s v → VEndsAt t s v

end Equiv.Whole.FnF4
