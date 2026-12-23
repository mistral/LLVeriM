import Equiv.Whole.FnF4Defs
import Equiv.Whole.RunHypF3NoMem

/-!
# `RunHypF4Call`'s quiet clauses on memory-free programs

`runHypF4Call_quiet5`: if no block of any definition of `lower p` has a `load`, `store`, `alloca`,
`getelementptr`, an intrinsic call (`libIntr?`: `malloc`, `free`, `llvm.*`) or a call of a memory
intrinsic by name (`Corr.memIntr?`), which is `quietD`, a `Bool` the kernel decides, then five of
`RunHypF4Call`'s six clauses hold over **every** call's positions (`Reach4Call p dt f a`, any `f`,
any `a`): `Bad` (at `withLogG`), `BadConstWrite`, `BadBoundMalloc`, `BadIntrAccess` and `BadFree`.
The sixth, `BadPutsByte`, reads the callee's binding in `F` and is not syntactic; with it as a
premise `runHypF4Call_quiet` gives `RunHypF4Call` in full.

The invariant is `RunHypF3NoMem.Inv` with `quietI` for `noMemI`: the top frame and every caller's
frame have code and a block map drawn from `lower p`'s definitions. `VStep` keeps it as in
`RunHypF3NoMem.inv_step` (a call enters a definition of `lower p`); a `LibCallStep` only drops the
head instruction. The entry is `VFnEntry`'s `entryFrm` of a definition of `lower p`.
`runHypF4_quiet` is the same for `@main`'s run (`Reach4`), with `PutsDefined` as a premise.
-/

set_option autoImplicit false

namespace Equiv.Whole.FnF4RunHypNoMem

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Interfaces.Pointer
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Whole.FnF4
open Equiv.Whole.RunHypF3NoMem (noMemI mem_of_find_ocfg_map not_bad_of_noMem)

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `i` is quiet: not a memory instruction (`noMemI`), not an intrinsic call (`libIntr?`), and not a
call of a memory intrinsic by name (`Corr.memIntr?`). Calls of defined functions are allowed. -/
def quietI (i : VInstrT) : Bool :=
  noMemI i && (libIntr? i).isNone &&
    match i.1.2 with
    | INSTR_Call (_, EXP_Ident (ID_Global (Name s))) _ _ _ => (Equiv.Corr.memIntr? s).isNone
    | _ => true

/-- **The decider**: every instruction of every block of every definition of `q` is quiet. -/
def quietD (q : mcfg dtyp) : Bool :=
  q.m_definitions.all fun df => (blks (df_instrs df)).all fun b => b.blk_code.all quietI

/-- A frame whose code, and the code of every block of its block map, is quiet. -/
def FrmQ (fr : VFrm) : Prop :=
  (∀ i ∈ fr.code, quietI i = true) ∧
    ∀ tgt b, RM.find tgt fr.bmap = some b → ∀ i ∈ b.blk_code, quietI i = true

/-- The invariant: the top frame and every caller's frame are `FrmQ`. -/
def Inv (x : VPos) : Prop := FrmQ x.top ∧ ∀ c ∈ x.callers, FrmQ c.frm

theorem frmQ_entry {q : mcfg dtyp} (hq : quietD q = true) {df : definition dtyp (cfg dtyp)}
    (hdf : df ∈ q.m_definitions) {b0 : block dtyp}
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (va : Option ptr) : FrmQ (entryFrm df b0 va) := by
  have hdf' := List.all_eq_true.1 hq df hdf
  have hb : ∀ b ∈ blks (df_instrs df), ∀ i ∈ b.blk_code, quietI i = true :=
    fun b hb i hi => List.all_eq_true.1 (List.all_eq_true.1 hdf' b hb) i hi
  exact ⟨hb b0 (mem_of_find_ocfg_map hb0), fun tgt b h => hb b (mem_of_find_ocfg_map h)⟩

theorem inv_vstep {q : mcfg dtyp} {F : FTab} (hq : quietD q = true) {x y : VPos}
    (hx : Inv x) (h : VStep q F x y) : Inv y := by
  obtain ⟨⟨hc0, hm0⟩, hcs⟩ := hx
  cases h with
  | instr fr i c cs s s' log log' hc _ _ _ =>
    simp only at hc0 hm0 hcs ⊢
    rw [hc] at hc0
    exact ⟨⟨fun j hj => hc0 j (List.mem_cons_of_mem _ hj), hm0⟩, hcs⟩
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc _ _ _ hdf _ hb0 =>
    simp only at hc0 hm0 hcs ⊢
    rw [hc] at hc0
    refine ⟨frmQ_entry hq hdf hb0 _, ?_⟩
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨fun j hj => hc0 j (List.mem_cons_of_mem _ hj), hm0⟩
    · exact hcs c' hc'
  | jump fr cs s s' s'' log tgt b _ _ hf _ =>
    simp only at hc0 hm0 hcs ⊢
    exact ⟨⟨hm0 tgt b hf, hm0⟩, hcs⟩
  | ret fr c cs s s2 s3 log v fm _ _ _ _ =>
    simp only at hcs ⊢
    exact ⟨hcs c List.mem_cons_self, fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')⟩

theorem inv_lib {F : FTab} {x y : VPos} (hx : Inv x) (h : LibCallStep F x y) : Inv y := by
  obtain ⟨⟨hc0, hm0⟩, hcs⟩ := hx
  cases h with
  | intr fr i c cs s s' log log' n hc =>
    simp only at hc0 hm0 hcs ⊢
    rw [hc] at hc0
    exact ⟨⟨fun j hj => hc0 j (List.mem_cons_of_mem _ hj), hm0⟩, hcs⟩
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc =>
    simp only at hc0 hm0 hcs ⊢
    rw [hc] at hc0
    exact ⟨⟨fun j hj => hc0 j (List.mem_cons_of_mem _ hj), hm0⟩, hcs⟩

theorem inv_steps4 {q : mcfg dtyp} {F : FTab} (hq : quietD q = true) {x y : VPos}
    (hx : Inv x) (h : VSteps4 q F x y) : Inv y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih =>
    exact ih (h1.1.elim (fun h => inv_vstep hq hx h.1) (fun h => inv_lib hx h.1))

/-- The entry of a call of a definition is `Inv`. -/
theorem inv_fnEntry {q : mcfg dtyp} (hq : quietD q = true) {F : FTab} {f : String} {fv : dvalue}
    {a : List (dtyp × Vellvm.Semantics.DynamicValues.dvalue)} {s0 : Vellvm.Semantics.InterpretationStack.FusedS}
    {x : VPos} (h : VFnEntry q F f fv a s0 x) : Inv x := by
  obtain ⟨df, b0, -, -, -, -, -, hdf, -, -, hb, -, -, -, rfl⟩ := h
  exact ⟨frmQ_entry hq hdf hb _, by simp⟩

/-- **Every position of a call's run of a quiet program satisfies `Inv`.** -/
theorem reach4Call_inv {p : Equiv.Fragment.Prog} (hq : quietD (Equiv.Corr.lower p) = true)
    {dt : dtyp} {f : String} {a : List (dtyp × Vellvm.Semantics.DynamicValues.dvalue)}
    {F : FTab} {x : VPos} (h : Reach4Call p dt f a F x) : Inv x := by
  obtain ⟨fv, a', s0, x0, -, he, hs, -⟩ := h
  exact inv_steps4 hq (inv_fnEntry hq he) hs

/-- **Every position of `@main`'s run of a quiet program satisfies `Inv`.** -/
theorem reach4_inv {p : Equiv.Fragment.Prog} (hq : quietD (Equiv.Corr.lower p) = true)
    {F : FTab} {x : VPos} (h : Reach4 p F x) : Inv x := by
  obtain ⟨fv, a, s0, x0, -, he, hs, -⟩ := h
  exact inv_steps4 hq (inv_fnEntry (f := "main") hq he) hs

/-- The head of an `Inv` position is quiet. -/
theorem head_quiet {x : VPos} (hx : Inv x) : ∀ i c, x.top.code = i :: c → quietI i = true :=
  fun i c h => hx.1.1 i (by rw [h]; exact List.mem_cons_self)

theorem noMem_of_quiet {i : VInstrT} (h : quietI i = true) : noMemI i = true := by
  unfold quietI at h; simp only [Bool.and_eq_true] at h; exact h.1.1

theorem libIntr_of_quiet {i : VInstrT} (h : quietI i = true) : libIntr? i = none := by
  unfold quietI at h; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h; exact h.1.2

/-- **The five quiet clauses at a position whose head is quiet.** -/
theorem quiet_clauses (q : mcfg dtyp) (F : FTab) (x : VPos)
    (hq : ∀ i c, x.top.code = i :: c → quietI i = true) :
    ¬ Bad F (withLogG q x) ∧ ¬ BadConstWrite q F x ∧ ¬ BadBoundMalloc F x ∧
      ¬ BadIntrAccess q F x ∧ ¬ BadFree F x := by
  refine ⟨not_bad_of_noMem (x := withLogG q x) fun i c h => noMem_of_quiet (hq i c h), ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, _, _, _, _, _, _, _, _, h, _⟩
    unfold headStore at h
    split at h
    · rename_i hc; have := noMem_of_quiet (hq _ _ hc); simp [noMemI] at this
    · cases h
  · rintro ⟨_, _, _, _, h, _⟩
    unfold headMalloc at h
    split at h
    · rename_i f _ _ _ _ _ _ _ hc
      have := libIntr_of_quiet (hq _ _ hc)
      simp only [libIntr?] at this
      simp [isMallocExp, this] at h
    · cases h
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩
    unfold headMemIntr at h
    split at h
    · rename_i s _ _ _ _ _ hc
      have := hq _ _ hc
      unfold quietI at this
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
      simp [this.2] at h
    · cases h
  · rintro ⟨_, _, _, _, h, _⟩
    unfold headFree at h
    split at h
    · rename_i f _ _ _ _ _ _ _ hc
      have := libIntr_of_quiet (hq _ _ hc)
      simp only [libIntr?] at this
      simp [isFreeExp, this] at h
    · cases h

/-- **`RunHypF4Call`'s five quiet clauses on a quiet program**, for every call (any `dt`, `f`, `a`). -/
theorem runHypF4Call_quiet5 {p : Equiv.Fragment.Prog} (hq : quietD (Equiv.Corr.lower p) = true)
    (dt : dtyp) (f : String) (a : List (dtyp × Vellvm.Semantics.DynamicValues.dvalue)) :
    (∀ F x, Reach4Call p dt f a F x → ¬ Bad F (withLogG (Equiv.Corr.lower p) x)) ∧
    (∀ F x, Reach4Call p dt f a F x → ¬ BadConstWrite (Equiv.Corr.lower p) F x) ∧
    (∀ F x, Reach4Call p dt f a F x → ¬ BadBoundMalloc F x) ∧
    (∀ F x, Reach4Call p dt f a F x → ¬ BadIntrAccess (Equiv.Corr.lower p) F x) ∧
    (∀ F x, Reach4Call p dt f a F x → ¬ BadFree F x) := by
  have k := fun F x (h : Reach4Call p dt f a F x) =>
    quiet_clauses (Equiv.Corr.lower p) F x (head_quiet (reach4Call_inv hq h))
  exact ⟨fun F x h => (k F x h).1, fun F x h => (k F x h).2.1, fun F x h => (k F x h).2.2.1,
    fun F x h => (k F x h).2.2.2.1, fun F x h => (k F x h).2.2.2.2⟩

/-- **`RunHypF4Call` on a quiet program**, given its `BadPutsByte` clause.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem runHypF4Call_quiet {p : Equiv.Fragment.Prog} (hq : quietD (Equiv.Corr.lower p) = true)
    (dt : dtyp) (f : String) (a : List (dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (hP : ∀ F x, Reach4Call p dt f a F x → ¬ BadPutsByte F x) : RunHypF4Call p dt f a :=
  let ⟨h1, h2, h3, h5, h6⟩ := runHypF4Call_quiet5 hq dt f a
  ⟨h1, h2, h3, hP, h5, h6⟩

/-- **`RunHypF4` on a quiet program** (`@main`'s run), given its `PutsDefined` clause. -/
theorem runHypF4_quiet {p : Equiv.Fragment.Prog} (hq : quietD (Equiv.Corr.lower p) = true)
    (hP : PutsDefined p) : RunHypF4 p := by
  have k := fun F x (h : Reach4 p F x) =>
    quiet_clauses (Equiv.Corr.lower p) F x (head_quiet (reach4_inv hq h))
  exact ⟨fun F x h => (k F x h).1, fun F x h => (k F x h).2.1, fun F x h => (k F x h).2.2.1,
    hP, fun F x h => (k F x h).2.2.2.1, fun F x h => (k F x h).2.2.2.2⟩

end Equiv.Whole.FnF4RunHypNoMem
