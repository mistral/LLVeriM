import Equiv.Whole.UBFreeF4VecPadOnlyCall
import Equiv.Whole.RunHypF3Loop

/-!
# `VecPadOnly` at a return

`term_inr`: an F4 terminator (`termOkD4`) that returns `.inr v` is `ret` of an operand evaluating
to `v`, or `v = NONE`. `vecPadOnly_ret_of`: if the top frame's terminator is its current block's,
the returned value is an F4 atom that `AllocEndVecElemD` (`termMentionsD`) forbids from mentioning
a vecPad `alloca`, so it holds no aid of `V` (`RelF4.atomAids4`). The caller's continuation binds
only that value (`KVPost`), on the caller's own locals (`retSt`), so `vecPadOnly_frame` applies.

`vecPadOnly_ret : vecPadOnly_ret_stmt` takes the terminator fact from `VPOCtx.term`.
-/

namespace Equiv.Whole.UBFreeF4VecPadOnly
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr Vellvm.Semantics.EOU
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VCaller RunsTo LogE ptrOf)
open Equiv.Whole.UBFreeF4AllocEndVecE (VecPadOnly VecPadDef vecPadD)
set_option autoImplicit false

theorem noret_raiseUB {Y : Type} (ctx : CallE ~> CFGtop) (m : string) (s : FusedS) (p : FusedS × Y) :
    ¬ TauTo (VRun ctx (raiseUB m : CFGtop Y) s) (Ret p) := by
  intro h
  rw [VRun_raiseUB] at h
  obtain ⟨X, e, k, he⟩ := Equiv.Whole.GlueExamples.raiseUB_vis (T := FusedS × Y) m
  rw [he] at h; exact Equiv.Whole.RunHypF3.TauTo.not_vis_ret h

/-- **What an F4 terminator returns**: `ret` of an operand returns its value, `ret void` returns
`NONE`, and no other terminator of F4 (`termOkD true`) returns. -/
theorem term_inr {F : FTab} {iid : instr_id} {t : terminator dtyp} {md : List (metadata dtyp)}
    {s s' : FusedS} {v : dvalue} {gl : List global_id}
    (ht : Equiv.Corr.termOkD4 gl t = true)
    (h : RunsTo F (denote_terminator ((iid, t), md)) s (.inr v) s') :
    (∃ dt e s1, t = TERM_Ret (dt, e) ∧
      TauTo (VRun (mcfg_ctx F) (denote_exp' (some dt) e) s) (Ret (s1, v))) ∨
      v = Vellvm.Semantics.Denotation.NONE := by
  have h1 := Equiv.Whole.RunHypF3Reach.RunsTo.vrun h
  cases t with
  | TERM_Ret te =>
    obtain ⟨dt, e⟩ := te
    simp only [denote_terminator, ITree.bind_eq, VRun_bind] at h1
    obtain ⟨⟨s1, a⟩, h2, h3⟩ := RelF4.tauTo_bind_ret_inv4 h1
    simp only [ITree.pure_eq, VRun_ret] at h3
    have := Equiv.Whole.RunHypF3.TauTo.ret_ret h3
    simp only [Prod.mk.injEq, Sum.inr.injEq] at this
    obtain ⟨-, rfl⟩ := this
    exact .inl ⟨dt, e, s1, rfl, h2⟩
  | TERM_Ret_void =>
    right
    simp only [denote_terminator, ITree.pure_eq, VRun_ret] at h1
    have := Equiv.Whole.RunHypF3.TauTo.ret_ret h1
    simp at this; exact this.2.symm
  | TERM_Br te b1 b2 =>
    exfalso
    obtain ⟨dt, e⟩ := te
    simp only [denote_terminator, ITree.bind_eq, VRun_bind] at h1
    obtain ⟨⟨s1, a⟩, -, h2⟩ := RelF4.tauTo_bind_ret_inv4 h1
    simp only at h2
    split at h2
    · split at h2 <;>
      · simp only [ITree.pure_eq, VRun_ret] at h2
        have := Equiv.Whole.RunHypF3.TauTo.ret_ret h2; simp at this
    · exact noret_raiseUB _ _ _ _ h2
    · exact Equiv.Whole.RunHypF3Loop.VRun_EOU_noret _ (raise_error _) (fun _ h => by cases h) Ret s1 _
        (by rw [bind_ret_r]; exact h2)
  | TERM_Br_1 b =>
    exfalso
    simp only [denote_terminator, ITree.pure_eq, VRun_ret] at h1
    have := Equiv.Whole.RunHypF3.TauTo.ret_ret h1; simp at this
  | TERM_Switch te dflt dests =>
    exfalso
    obtain ⟨dt, e⟩ := te
    simp only [denote_terminator, ITree.bind_eq, VRun_bind] at h1
    obtain ⟨⟨s1, a⟩, -, h2⟩ := RelF4.tauTo_bind_ret_inv4 h1
    simp only at h2
    split at h2
    · exact noret_raiseUB _ _ _ _ h2
    · rw [VRun_bind] at h2
      obtain ⟨⟨s2, b⟩, -, h3⟩ := RelF4.tauTo_bind_ret_inv4 h2
      simp only [ITree.pure_eq, VRun_ret] at h3
      have := Equiv.Whole.RunHypF3.TauTo.ret_ret h3; simp at this
  | TERM_Unreachable =>
    exfalso
    simp only [denote_terminator] at h1
    exact noret_raiseUB _ _ _ _ h1
  | _ => simp [Equiv.Corr.termOkD4, Equiv.Corr.termOkD] at ht


/-- **Core**: `vecPadOnly_ret_stmt` given that the top frame's terminator is its current
block's (`hterm`), the fact `VPOCtx` does not carry. -/
theorem vecPadOnly_ret_of {q : mcfg dtyp} {F : FTab} {V : N → Prop} {fr : VFrm} {c : VCaller}
    {cs : List VCaller} {s s2 s3 : FusedS} {log : N → Option LogE} {v : dvalue} {fm : Frame}
    (hC : VPOCtx q ⟨fr, c :: cs, s, log⟩) (hK : KVPost F c)
    (hterm : ∃ b, RM.find fr.cur fr.bmap = some b ∧ fr.term = b.blk_term)
    (hr : RunsTo F (denote_terminator fr.term) s (.inr v) s2)
    (hk : RunsTo F (c.kV (.inr v)) (retSt c.st s2 fm) () s3) (hs3 : s3.2.2 = s.2.2)
    (h : VecPadOnly q V ⟨fr, c :: cs, s, log⟩) : VecPadOnly q V ⟨c.frm, cs, s3, log⟩ := by
  obtain ⟨b, hb, hbt⟩ := hterm
  obtain ⟨d, hd, hbm⟩ := hC.defs (fr.bmap, s) (List.mem_cons_self ..)
  simp only at hbm
  have hbd : b ∈ (df_instrs d).blks := by
    rw [hbm] at hb; exact RunHypF3NoMem.mem_of_find_ocfg_map hb
  have hok := Equiv.Corr.defOkD4_of_f4frD hC.f4 hd
  simp only [Equiv.Corr.defOkD4, Bool.and_eq_true, List.all_eq_true] at hok
  have hbok := hok.1.1.2 b hbd
  rcases hbt0 : b.blk_term with ⟨⟨iid, t⟩, md⟩
  rw [hbt0] at hbt
  simp only [Equiv.Corr.blockOkD4, Bool.and_eq_true, hbt0] at hbok
  rw [hbt] at hr
  -- the returned value holds no aid of `V`
  have hv : ∀ a, V a → a ∉ RelF3.dvAids v := by
    rcases term_inr hbok.2.1 hr with ⟨dt, e, s1, rfl, hev⟩ | rfl
    · simp only [Equiv.Corr.termOkD4, Equiv.Corr.tatomD4, Bool.and_eq_true] at hbok
      intro a ha hav
      rcases RelF4.atomAids4 (mcfg_ctx F) q ⟨fr, c :: cs, s, log⟩ hC.globs dt e hbok.2.1.2 s1 v hev a hav
        with ⟨y, u, hy, hm, hau⟩ | hg
      · obtain ⟨le, -, hL, -⟩ := h a ha
        obtain ⟨-, d', hd', hbm', blk, hblk, t', anns, md', hal, hvp, -⟩ :=
          hL (fr.bmap, s) (List.mem_cons_self ..) y u hy hau
        have hel := hC.elem d' hd' blk hblk y t' anns md' hal hvp
        have h2 := (elemUses_block hb hbm' hel).2
        rw [hbt0] at h2
        simp only [Equiv.Corr.termMentionsD] at h2 hm
        rw [h2] at hm; cases hm
      · exact notV_of_globalLogE h ha hg
    · intro a _ hav; simp [Vellvm.Semantics.Denotation.NONE, RelF3.dvAids] at hav
  obtain ⟨-, hloc⟩ := hK v _ _ hk
  refine vecPadOnly_frame (x := ⟨fr, c :: cs, s, log⟩) (x' := ⟨c.frm, cs, s3, log⟩)
    (fun _ _ => rfl) hs3 ?_ h
  intro fs' hfs' y w hy a ha hav
  simp only [frames, List.mem_cons] at hfs'
  rcases hfs' with rfl | hfs'
  · rcases hloc y w hy with hy0 | rfl
    · simp only [locals_retSt] at hy0
      exact ⟨(c.frm.bmap, c.st), by simp [frames], rfl, hy0⟩
    · exact absurd hav (hv a ha)
  · exact ⟨fs', by simp only [frames, List.map_cons, List.mem_cons]; exact .inr (.inr hfs'), rfl, hy⟩

/-- **(3b)** `vecPadOnly_ret_stmt` given the top terminator is its block's (see `vecPadOnly_ret_of`). -/
theorem vecPadOnly_ret_of_term
    (hT : ∀ (q : mcfg dtyp) (fr : VFrm) (c : VCaller) (cs : List VCaller) (s : FusedS)
      (log : N → Option LogE), VPOCtx q ⟨fr, c :: cs, s, log⟩ →
      ∃ b, RM.find fr.cur fr.bmap = some b ∧ fr.term = b.blk_term) :
    vecPadOnly_ret_stmt := by
  intro q F V fr c cs s s2 s3 log v fm hC hK _ hr _ hk hs3 h
  exact vecPadOnly_ret_of hC hK (hT q fr c cs s log hC) hr hk hs3 h

/-- **(3b)** `VecPadOnly` at a return. -/
theorem vecPadOnly_ret : vecPadOnly_ret_stmt :=
  vecPadOnly_ret_of_term (fun _ _ _ _ _ _ hC => hC.term)

end Equiv.Whole.UBFreeF4VecPadOnly
