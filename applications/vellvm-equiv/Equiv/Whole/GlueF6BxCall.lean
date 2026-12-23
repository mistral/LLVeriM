import Equiv.Whole.CallStepWildF6
import Equiv.Whole.AAStmtProvisional
import Equiv.Whole.PutsF4Run
/-!
# The call producers at `{Bx}`

The call producers take an excuse predicate `Bx`:
* `CallLibF6.callPutchar6_rq` holds at every `Bx`, because `putchar` never takes `StepF6`'s excused
  alternative.
* `CallLibF6.callPuts6_rq` takes `hBB : ∀ x i c, Reach6 p F x → x.top.code = i :: c → PutsHead i →
  ¬ Bx x → ¬ Bad6 (lower p) F x`. `puts` excuses only at its own head `x` (`BadPutsByte`,
  `BadUnnamedPuts`), so `hBB` is needed only at reached `@puts` heads.
* `CallStepWildF6.callStep6W_rq` takes the same `hBB` and concludes `CallStep6 … (Bx := Bx)`.
* `callDef6W_ofRq` concludes at `{Bx}`.
* `CallLibF6.callPuts6_scan` / `CallStepWildF6.callStep6W_scan` (split `hargv`:
  `PutsExcept6 E₀`, `PutsScanOk E₁`) take the same `hBB`; `callStep6W_scan_BxAA` is the instance.

This file holds the instances and the rule-6 pair:
* `hBB_default`: at `Bx := Bad6`, `hBB` is the identity. The default callers in CallLibF6,
  CallStepWildF6, F6NonMallocAA and TermStepF6AdAA pass it.
* `hBB_AA`: at the aa route's `Bx := Bad6AA`, `hBB` holds with no premise. A `@puts` head is not an
  intrinsic call (`libIntr_putsHead`), so `headMalloc x = none`, and
  `AAStmtProvisional.not_bad6_of_not_bad6AA` applies. `callStep6W_BxAA` is `callStep6W_rq` there
  (named apart from `F6NonMallocAA.callPuts6_AA`, which is at `Rq6AA` and the default `Bx`).
* Rule 6: `putspoison.ll`'s real entry (`poison_entry_bad6`) is a reached `@puts` head where
  `Bad6` holds (`BadPutsByte`, the poison byte `0` of `@s`). So `hBB` fails at the toy
  `Bx := fun _ => False` (`not_hBB_false_poison`). The excuse is live there, and the hypothesis
  cannot be dropped. `Bad6AA` also holds there (`bad6AA_poison`), so the aa instance still has
  the excuse available.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
attribute [local instance] IPZ IPZTheory
set_option autoImplicit false

namespace Equiv.Whole.GlueF6BxCall
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory
open Equiv.Whole.F6 (Reach6)
open Equiv.Whole.GlueF6Step (Bad6)
open Equiv.Whole.AAStmtProvisional (Bad6AA)
open Equiv.Whole.CallLibF6 (PutsHead libIntr_putsHead)
attribute [local instance] Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The `hBB` premise of `callPuts6_rq` / `callStep6W_rq` at `(p, F, Bx)`. -/
def HBB (p : Equiv.Fragment.Prog) (F : FTab) (Bx : VPos → Prop) : Prop :=
  ∀ x i c, Reach6 p F x → x.top.code = i :: c → PutsHead i → ¬ Bx x → ¬ Bad6 (lower p) F x

/-- **Default instance**: at `Bx := Bad6`, `hBB` is the identity. -/
theorem hBB_default (p : Equiv.Fragment.Prog) (F : FTab) : HBB p F (Bad6 (lower p) F) :=
  fun _ _ _ _ _ _ hn => hn

/-- **The aa instance**: at `Bx := Bad6AA`, `hBB` holds with no premise. A `@puts` head has no
intrinsic (`libIntr_putsHead`), so it is not a `malloc` head, and away from a `malloc` head
`¬ Bad6AA → ¬ Bad6` (`not_bad6_of_not_bad6AA`). -/
theorem hBB_AA (p : Equiv.Fragment.Prog) (F : FTab) : HBB p F (Bad6AA (lower p) F) :=
  fun _ _ _ _ hc hi hn =>
    Equiv.Whole.AAStmtProvisional.not_bad6_of_not_bad6AA hn
      (Equiv.Whole.AAStmtProvisional.headMalloc_none_of_libIntr_none hc (libIntr_putsHead hi))

section Classes
open LLVM2Lean.IR FVM
open Equiv.Corr (CorrWith FnWit)
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : FTab) (genv : rmap dvalue) (o : Orc)

/-- **The call step at the aa route's `Bx := Bad6AA`**: `callStep6W_rq` with `hBB_AA`, at any
standard request map and any `[AdCarry Ad E New]`. -/
theorem callStep6W_BxAA (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hargv : Equiv.Whole.PutsStrF6.PutsExcept6 E p F)
    {Rq : VPos → List Equiv.Whole.F6.Req6} (hRqS : Equiv.Whole.F6.RqStd Rq) :
    Equiv.Whole.RelF6Lock.CallStep6 p ws m F genv o true (Rq := Rq) (Ad := Ad)
      (Bx := Bad6AA (lower p) F) :=
  Equiv.Whole.CallStepWildF6.callStep6W_rq p ws m F genv o hC hp hargv hRqS (hBB_AA p F)

/-- **The call step at `Bx := Bad6AA` with `puts`' exemption split** (`callStep6W_scan` with
`hBB_AA`): `PutsExcept6 E₀`, `PutsScanOk E₁` and `E ⊆ E₀ ∪ E₁`, as in `callStep6W_scan`. -/
theorem callStep6W_scan_BxAA (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New] {E₀ E₁ : N → Prop}
    (hargv : Equiv.Whole.PutsStrF6.PutsExcept6 E₀ p F)
    (hscan : Equiv.Whole.PutsStrF6.PutsScanOk E₁ p F) (hEs : ∀ a, E a → E₀ a ∨ E₁ a)
    {Rq : VPos → List Equiv.Whole.F6.Req6} (hRqS : Equiv.Whole.F6.RqStd Rq) :
    Equiv.Whole.RelF6Lock.CallStep6 p ws m F genv o true (Rq := Rq) (Ad := Ad)
      (Bx := Bad6AA (lower p) F) :=
  Equiv.Whole.CallStepWildF6.callStep6W_scan p ws m F genv o hC hp hargv hscan hEs hRqS (hBB_AA p F)

/-- `callPuts6_rq` at `Bx := Bad6AA`. -/
theorem callPuts6_BxAA {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hargv : Equiv.Whole.PutsStrF6.PutsExcept6 E p F)
    {Rq : VPos → List Equiv.Whole.F6.Req6} (hRqS : Equiv.Whole.F6.RqStd Rq) :
    Equiv.Whole.CallStepF6.CallPuts6 p ws m F genv o wild (Rq := Rq) (Ad := Ad)
      (Bx := Bad6AA (lower p) F) :=
  Equiv.Whole.CallLibF6.callPuts6_rq p ws m F genv o hC hp hargv hRqS (hBB_AA p F)

end Classes

/-! ## Rule 6: `hBB` is needed (`putspoison.ll`) -/

open Equiv.Whole.PutsF4Examples

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **`putspoison.ll`'s real entry is a reached `@puts` head with `BadPutsByte`, in F6's machine**
(`PutsF4Examples.poison_entry_bad`, which is at `Reach4`, rebuilt at `Reach6`). The position is
`VSteps6.refl` from the entry, with the same pins (`reach6_main0_entry`'s tuple). -/
theorem poison_entry_bad6 : ∃ F x, Reach6 poisonP F x ∧ x.top.code = poisonB0.blk_code ∧
    GlueF4.BadPutsByte F x := by
  have hrv : Equiv.Whole.runV poisonP = interpreter [string.ofString "todo"] (link_all [poisonP] []) :=
    congrArg (fun a => interpreter [a] (link_all [poisonP] [])) (by decide +kernel)
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib, -, -, -, hAI, hgl⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [poisonP] []) poisonV poisonDf lower_poison
      (by rw [← lower_poison]; exact hba_poison) (by decide +kernel)
      (by rw [poison_defs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by rw [poison_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (by rw [poison_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (fun g => Equiv.Ops.GInitF4.iniOf g) poison_hgi
      (by rw [poison_defs]; simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  obtain ⟨hfind, hlen⟩ := poison_facts
  obtain ⟨addr, aid, hsl, hbytes⟩ := hgl poisonG (by rw [poison_globs]; exact List.mem_singleton_self _)
  obtain ⟨b1, hini⟩ := poison_ini s0
  have hb0 : read_byte_raw_mem (Equiv.Ops.memV s0.1) (Z.ofInt (addr.toInt + (0 : Nat))) =
      some (Vellvm.Semantics.MemoryBytes.poison_memory_byte, some aid) := by
    have := hbytes 0 (by rw [hini]; simp)
    simpa [hini] using this
  have haid : aid.toNat ≤ s0.1.state_provenance.toNat := hAI.2.1 _ _ _ hb0
  obtain ⟨pv, hpl, hpd⟩ := hlib _
    (List.mem_filter.2 ⟨List.mem_cons_self .., by decide +kernel⟩)
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  obtain ⟨σ1, va, hal, σ2, hst, -, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hcomb : combine_lists_varargs (df_args poisonDf) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by
    generalize df_args poisonDf = l at hlen
    match l, hlen with
    | [], _ => rfl
  let x0 : VPos := ⟨entryFrm poisonDf poisonB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower poisonP) F fv (mainArgs pa) s0 x0 := by
    rw [lower_poison]
    exact ⟨poisonDf, poisonB0, [], mainArgs pa, σ1, σ2, va, by rw [poison_defs]; simp,
      by rw [Equiv.Sim.VMainF1.main_str]; rfl, hfv, hfind, hcomb, hal, hst, rfl⟩
  have hR : Reach6 poisonP F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _,
      .inr ⟨GlueF4.entryPin4_F4 modF4_poison hba_poison (lower_poison ▸ hV), lower_poison ▸ hV⟩,
      GlueF4.genvPin_F4 modF4_poison hba_poison (lower_poison ▸ hV), ⟨_, rfl⟩, lower_poison ▸ hV,
      lower_poison ▸ ⟨hnull_, htab_⟩, lower_poison ▸ hlib, rfl⟩
  have hb0' : read_byte_raw_mem (Equiv.Ops.memV σ2) (Z.ofInt (addr.toInt + (0 : Nat))) =
      some (Vellvm.Semantics.MemoryBytes.poison_memory_byte, some aid) :=
    byte_keep_va s0 _ _ (by decide +kernel) hal hst _ _ _ hb0 haid
  obtain ⟨md, c, hcode⟩ := poison_code
  refine ⟨F, x0, hR, rfl, Name (string% "r") |> IId, DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global putsId),
    DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global sId), [], [], [], md, c, pv, (addr, some [aid]), 0,
    DVALUE_Base DVALUE_Poison, hcode, ?_, hpd, ?_, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, rfl⟩
  · intro T O r _ k
    rw [Equiv.Sim.Call.denote_exp'_global, ITree.bind_vis]
    exact (r.gread putsId _ x0.st pv hpl).trans (.of_eq (by simp only [ITree.bind_ret_l]))
  · intro T O r _ k
    rw [Equiv.Sim.Call.denote_exp'_global, ITree.bind_vis]
    exact (r.gread sId _ x0.st _ (poisonG_id ▸ hsl)).trans (.of_eq (by simp only [ITree.bind_ret_l]))
  · refine strByteLoad_run F addr _ _ _ _ ?_
    have e : addr.toInt + (Z.of_nat 0).toInt = addr.toInt + ((0 : Nat) : Int) := by
      first | rfl | simp [Z.of_nat, Z.toInt]
    rw [e, show Z.ofInt (addr.toInt + ((0 : Nat) : Int)) = addr by
      simp [Equiv.Bridge.Num.Z_ofInt_toInt]]
    exact load_i8_byte σ2 addr aid _ _ hb0' poison_byte0

set_option maxRecDepth 10000 in
/-- `putspoison.ll`'s entry head is a direct `@puts` call. -/
theorem putsHead_poison : ∃ i c, poisonB0.blk_code = i :: c ∧ PutsHead i := by
  obtain ⟨md, c, hcode⟩ := poison_code
  have hp : putsId = Equiv.FragX.nm "puts" := by unfold Equiv.FragX.nm; decide +kernel
  exact ⟨_, c, hcode, IId (Name (string% "r")), DTYPE_Base (DTYPE_I 32),
    [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global sId)), [])], [], [], md, by rw [hp]⟩

/-- **Mutation** (rule 6): at the toy excuse `Bx := fun _ => False`, `hBB` fails on
`putspoison.ll`. Its reached entry is a `@puts` head where `Bad6` holds (`BadPutsByte`), so the
`puts` producer's excused alternative is live there and `hBB` cannot be dropped. -/
theorem not_hBB_false_poison : ∃ F, ¬ HBB poisonP F (fun _ => False) := by
  obtain ⟨F, x, hR, hc, hb⟩ := poison_entry_bad6
  obtain ⟨i, c, hcode, hi⟩ := putsHead_poison
  exact ⟨F, fun h => h x i c hR (hc.trans hcode) hi id (.inl (.inr (.inr (.inr (.inl hb)))))⟩

/-- At that position `Bad6AA` holds too (its `Bad4` part), so at the aa route's `Bx := Bad6AA`
the excuse stays available, which is what `hBB_AA` relies on. -/
theorem bad6AA_poison : ∃ F x, Reach6 poisonP F x ∧ Bad6AA (lower poisonP) F x := by
  obtain ⟨F, x, hR, -, hb⟩ := poison_entry_bad6
  exact ⟨F, x, hR, .inl (.inr (.inr (.inr (.inl hb))))⟩

end Equiv.Whole.GlueF6BxCall
