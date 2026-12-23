import Equiv.Whole.F6MemTypingStep
import Equiv.Ops.MemInvInitF4V
import Equiv.Ops.MemInvInitF4N
import Equiv.Ops.MemInvInitF4Mod
import Equiv.Ops.ModF5
import Equiv.Whole.RelF3frLock

/-!
# Helpers: the pointer bytes of `@main`'s entry

`F6MemTyping.ptrBytesAvoid_entry` needs, at `Reach6`'s entry position (`VMainEntry` from the
interpreter's own entry state, `PinF4`), that every `BYTE_Pointer` byte of Vellvm's memory points
to allocation 1 or 2 (`argv`'s array and its string), and that no name of the global environment is
bound to a pointer into either:

* `ptrTo2_s0`: at `s0` (`VPre`), every pointer byte is `argv`'s pointer to its string
  `(16, some [2])` (`MemInvInitMain.a4_ptr`): `build_global_environment`'s allocations write poison
  (`MemInvInitMain.alloca_bytes_back`) and its initialiser stores write clean values
  (`clean_iniOf`: a `ValRel` at a pointer-free type, `ser_noPtr`);
* `serChk_*`: the varargs block's serialisation (`@main`'s arguments after the declared ones, a
  suffix of `mainArgs (8, some [1])`, `varargs_mainArgs`) has only pointer bytes of `(8, some [1])`,
  by evaluation;
* `genv_aid_gt2`: every pointer in `s0`'s global environment has an allocation id above 2
  (`build_env_split`'s table, `VAllocs.spec`'s freshness above `build_main_args`' provenance 2).

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.F6MemTyping
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG
open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.EOU
open Equiv.Ops.MemInvInitF4 (ModF4 VPre)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Clean global initialisers -/

mutual
/-- A value related at a pointer-free type is clean (no pointer leaf; `ValRel` has no `DVALUE_B`). -/
theorem clean_of_valRel {ι : Equiv.Bridge.PtrMap} : ∀ {dt : dtyp} {v : dvalue} {w : LLVM2Lean.IR.Val},
    Equiv.Bridge.ValRel ι dt v w → Equiv.Corr.ptrFreeD dt = true → Clean v
  | _, _, _, .int _ _, _ => ⟨rfl, rfl⟩
  | _, _, _, .float _, _ => ⟨rfl, rfl⟩
  | _, _, _, .double _, _ => ⟨rfl, rfl⟩
  | _, _, _, .ptr _ _ _, h | _, _, _, .none, h => by simp [Equiv.Corr.ptrFreeD] at h
  | _, _, _, .poison _ _ _, _ => ⟨rfl, rfl⟩
  | _, _, _, .struct _ _ _ _ hs, h => by
      simp only [Equiv.Corr.ptrFreeD] at h
      obtain ⟨h1, h2⟩ := cleanL_of_fields hs h
      exact ⟨by simpa only [F6Typing.noBV] using h1, by simpa only [F6.ptrLeaves] using h2⟩
  | _, _, _, .arr _ _ _ _ _ _ _ he, h | _, _, _, .vec _ _ _ _ _ _ _ he, h => by
      simp only [Equiv.Corr.ptrFreeD] at h
      obtain ⟨h1, h2⟩ := cleanL_of_elts he h
      exact ⟨by simpa only [F6Typing.noBV] using h1, by simpa only [F6.ptrLeaves] using h2⟩
theorem cleanL_of_fields {ι : Equiv.Bridge.PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue}
    {ws : List LLVM2Lean.IR.Val}, Equiv.Bridge.ValRelFields ι dts vs ws →
    Equiv.Corr.ptrFreeDL dts = true → CleanL vs
  | _, _, _, .nil, _ => ⟨rfl, rfl⟩
  | _, _, _, .cons hv hs, h => by
      simp only [Equiv.Corr.ptrFreeDL, Bool.and_eq_true] at h
      obtain ⟨a1, a2⟩ := clean_of_valRel hv h.1
      obtain ⟨b1, b2⟩ := cleanL_of_fields hs h.2
      exact ⟨by simp [F6Typing.noBVL, a1, b1], by simp [F6.ptrLeaves.ptrLeavesL, a2, b2]⟩
theorem cleanL_of_elts {ι : Equiv.Bridge.PtrMap} : ∀ {dt : dtyp} {vs : List dvalue}
    {ws : List LLVM2Lean.IR.Val}, Equiv.Bridge.ValRelElts ι dt vs ws →
    Equiv.Corr.ptrFreeD dt = true → CleanL vs
  | _, _, _, .nil _, _ => ⟨rfl, rfl⟩
  | _, _, _, .cons hv hs, h => by
      obtain ⟨a1, a2⟩ := clean_of_valRel hv h
      obtain ⟨b1, b2⟩ := cleanL_of_elts hs h
      exact ⟨by simp [F6Typing.noBVL, a1, b1], by simp [F6.ptrLeaves.ptrLeavesL, a2, b2]⟩
end

/-- **A global's initialiser value is clean** (`ModF4.ok`: a byte-sized or F5 memory type, both
pointer-free; `ValRel` from `ginit_of_const`/`ginit_of_const5`, at `iniOf` by `iniOf_spec`). -/
theorem clean_iniOf {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} (hM : ModF4 q m) {g : global dtyp}
    (hg : g ∈ q.m_globals) : Clean (Equiv.Ops.GInitF4.iniOf g).1 := by
  obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
  obtain ⟨-, -, -, -, -, ⟨e, c, he, -, hcr⟩, -⟩ := hr
  letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
  rcases hM.ok g hg with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨v, bs, w, t, hgi, -, hvr, -, -⟩ := Equiv.Ops.GInitF4.ginit_of_const (H := LLVM2Lean.IR.Mem)
      Equiv.Bridge.PtrMap.empty g e c he hcr (ha e he) hb
    rw [Equiv.Ops.MemInvInitF4.iniOf_spec hgi]
    exact clean_of_valRel hvr
      (Equiv.Whole.RelF3frLock.ptrFree_of_tyD2 _ (Equiv.Ops.GInitF4.tyD2_of_byteTy _ hb))
  · obtain ⟨v, bs, w, t, hgi, -, hvr, -, -⟩ := Equiv.Ops.GInitF5.ginit_of_const5 (H := LLVM2Lean.IR.Mem)
      Equiv.Bridge.PtrMap.empty g e c he hcr (ha e he) hb
    rw [Equiv.Ops.MemInvInitF4.iniOf_spec hgi]
    exact clean_of_valRel hvr (Equiv.Ops.GInitF5.ptrFreeD_of_memTyD5' _ hb)

/-! ## The pointer bytes of the entry state `s0` -/

/-- Every pointer byte of `σ` is `argv`'s pointer to its string, `(16, some [2])`. -/
def PtrTo2 (σ : Equiv.Bridge.VState) : Prop :=
  ∀ z p i o, read_byte_raw_mem (Equiv.Ops.memV σ) z = some (BYTE_Pointer p i, o) →
    p = (Z.ofInt 16, some [N.ofNat 2])

theorem ptrTo2_a4 : PtrTo2 Equiv.Ops.MemInvVOnlyExamples.a4 :=
  fun _ _ _ _ h => Equiv.Ops.MemInvInitMain.a4_ptr h

theorem ptrTo2_allocs {s s' : Equiv.Bridge.VState} {ys : List Equiv.Ops.AllocE}
    (h : Equiv.Ops.VAllocs s ys s') (hP : PtrTo2 s) : PtrTo2 s' := by
  induction h with
  | nil => exact hP
  | cons dt n align hv hrun _ ih =>
    exact ih (fun z p i o hz => hP z p i o
      ((Equiv.Ops.MemInvInitMain.alloca_bytes_back dt n align hv hrun).1 z p i o hz))

theorem ptrTo2_stores {s s' : Equiv.Bridge.VState} {ws : List (dtyp × (Z × N) × dvalue)}
    (h : Equiv.Ops.MainEntryF4.VStores s ws s') (hc : ∀ w ∈ ws, Clean w.2.2) (hP : PtrTo2 s) :
    PtrTo2 s' := by
  induction h with
  | nil => exact hP
  | @cons σ σ1 σ' dt a aid v rest hrun _ ih =>
    refine ih (fun w hw => hc w (List.mem_cons_of_mem _ hw)) ?_
    obtain ⟨bs, hbs, hk⟩ := Equiv.Whole.RelF4.store_kept σ dt _ v hrun
    have hn := ser_noPtr (hc _ List.mem_cons_self) hbs
    intro z p i o hz
    rcases hk z _ hz with h | h
    · exact hP z p i o h
    · exact (hn _ h p i rfl).elim

/-- **At the entry state `s0`, every pointer byte is `argv`'s** (`vpre_split`). -/
theorem ptrTo2_s0 {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0) : PtrTo2 s0.1 := by
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := Equiv.Ops.MemInvInitF4.vpre_split hM hba hV
  refine ptrTo2_stores hS.stores ?_ (ptrTo2_allocs hS.allocsG (ptrTo2_allocs hS.allocsD ptrTo2_a4))
  intro w hw
  rw [hS.ws_eq] at hw
  obtain ⟨gy, hgy, rfl⟩ := List.mem_map.1 hw
  exact clean_iniOf hM (List.of_mem_zip hgy).1

/-! ## The global environment of `s0` -/

/-- **Every pointer bound in `s0`'s global environment has an allocation id above 2**, the ids of
`build_main_args`' `argv` array and string. -/
theorem genv_aid_gt2 {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0) :
    ∀ (n : raw_id) (gv : dvalue) (c : Z) (aid : N), Maps.lookup n s0.2.2 = some gv →
      Equiv.Whole.RunHypF3.ptrOf gv = some (c, aid) → 2 < aid.toNat := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := Equiv.Ops.MemInvInitF4.main_args_a4
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det h1' h1
  have hal : ∀ g ∈ q.m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
  obtain ⟨sA, ys, ws, s', hr, hva, htr, -, -, -, hs2, hAI, -⟩ :=
    Equiv.Ops.MainEntryF4.build_env_split q hba s1' hM.nodup hal hv Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hA
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det hr h2
  have hprov : s1'.1.state_provenance.toNat = 2 := by rw [h4]; decide +kernel
  have hfresh : ∀ y ∈ ys, 2 < y.1.toNat := fun y hy => hprov ▸ ((Equiv.Ops.VAllocs.spec hva).1 y hy).1
  intro n gv c aid hl hp
  by_cases hn : n ∈ (Equiv.Ops.MainEntryF4.declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++
      Equiv.Ops.MainEntryF4.globTab q.m_globals).map Prod.fst
  · obtain ⟨py, hpy, rfl⟩ := List.mem_map.1 hn
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpy
    have hk' : k < ys.length := by rw [htr.1]; exact hk
    obtain ⟨e1, -⟩ := htr.2 _ (Equiv.Ops.MemInvInitF4.mem_zip_getElem _ _ k hk hk')
    rw [hs2] at hl
    rw [e1] at hl
    cases hl
    simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hp
    rw [← hp.2]
    exact hfresh _ (List.getElem_mem hk')
  · rw [hAI.2.2.2.1 n hn] at hl; cases hl

/-! ## `@main`'s varargs block -/

theorem varargs_mainArgs {A : Type} (l : List A) (P : Vellvm.Semantics.Interfaces.Pointer.ptr)
    {bs : List (A × (dtyp × dvalue))} {vs : List (dtyp × dvalue)}
    (h : Vellvm.Semantics.Denotation.combine_lists_varargs l (Equiv.Sim.VInstr.mainArgs P) =
      raise_ret (bs, vs)) :
    vs = Equiv.Sim.VInstr.mainArgs P ∨ vs = (Equiv.Sim.VInstr.mainArgs P).tail ∨ vs = [] := by
  match l with
  | [] => left; cases h; rfl
  | [_] => right; left; cases h; rfl
  | [_, _] => right; right; cases h; rfl
  | _ :: _ :: _ :: _ => cases h

/-- The pointer bytes of the varargs block's serialisation of `vs` are `argv`'s pointer
`(8, some [1])`. -/
def serChk (vs : List (dtyp × dvalue)) : Bool :=
  match dvalue_to_memory_bytes (DTYPE_Struct true (vs.map Prod.fst))
      (canonicalize_agg (DTYPE_Struct true (vs.map Prod.fst)) (vs.map Prod.snd)) none with
  | .raise_ret bs => bs.all fun b => match b with
      | .BYTE_Pointer _ j => Equiv.Ops.MemInvInitMain.ptrByte? (Z.ofInt 8) (some [N.ofNat 1]) j b
      | _ => true
  | _ => true

theorem serChk_main : serChk (Equiv.Sim.VInstr.mainArgs (Z.ofInt 8, some [N.ofNat 1])) = true := by
  decide +kernel
theorem serChk_one : serChk (Equiv.Sim.VInstr.mainArgs (Z.ofInt 8, some [N.ofNat 1])).tail = true := by
  decide +kernel
theorem serChk_nil : serChk [] = true := by
  decide +kernel

theorem serChk_varargs {A : Type} (l : List A) {bs : List (A × (dtyp × dvalue))} {vs : List (dtyp × dvalue)}
    (h : Vellvm.Semantics.Denotation.combine_lists_varargs l
      (Equiv.Sim.VInstr.mainArgs (Z.ofInt 8, some [N.ofNat 1])) = raise_ret (bs, vs)) :
    serChk vs = true := by
  rcases varargs_mainArgs l _ h with rfl | rfl | rfl
  · exact serChk_main
  · exact serChk_one
  · exact serChk_nil

theorem serChk_ptr {vs : List (dtyp × dvalue)} (h : serChk vs = true) {bs : List memory_byte}
    (hb : dvalue_to_memory_bytes (DTYPE_Struct true (vs.map Prod.fst))
      (canonicalize_agg (DTYPE_Struct true (vs.map Prod.fst)) (vs.map Prod.snd)) none = raise_ret bs)
    {p : Vellvm.Semantics.Interfaces.Pointer.ptr} {i : N} (hm : BYTE_Pointer p i ∈ bs) :
    p = (Z.ofInt 8, some [N.ofNat 1]) := by
  unfold serChk at h
  rw [hb] at h
  have := List.all_eq_true.1 h _ hm
  simp only at this
  cases Equiv.Ops.MemInvInitMain.ptrByte?_eq this
  rfl

end Equiv.Whole.F6MemTyping
