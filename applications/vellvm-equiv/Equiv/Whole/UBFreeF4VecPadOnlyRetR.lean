import Equiv.Whole.UBFreeF4VecPadOnlyRet

/-!
# allocendvec-refine at a return-restricted `KVPost` (`KVPostRet`)

The lock's ghost caller continuation is pinned to
the real `callPost` only where the callee actually returns (`CallPrem`/`CallSpecOut`), so `KVPost`'s
quantification over every state is not available for it. `KVPostRet F c fr s` restricts `KVPost`'s
locals clause to the states an actual return from the frame `fr` at `s` reaches: the run of the
terminator, the popped memory frame, the run of `c.kV` from `retSt c.st s2 fm`. The globals clause is
dropped, since the ret leaf takes `s3.2.2 = s.2.2` as its own premise.

`vecPadOnly_ret_of_kvPostRet : vecPadOnly_retR_stmt` is `vecPadOnly_ret_stmt` at `KVPostRet` (the
proof of `vecPadOnly_ret_of`, which reads `KVPost` only at that return). `KVPost` and
`vecPadOnly_ret_stmt` are unchanged; `vecPadOnly_ret_of_retR` recovers the latter.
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

/-- **`KVPost` at an actual return** from the top frame `fr` at state `s`: after the terminator
returns `v` in `s2` with the callee's memory frame `fm` popped, a run of the caller's continuation
from `retSt c.st s2 fm` to `s3` binds at most `v` over the caller's locals. -/
def KVPostRet (F : FTab) (c : VCaller) (fr : VFrm) (s : FusedS) : Prop :=
  ∀ (v : dvalue) (s2 s3 : FusedS) (fm : Frame), fr.code = [] →
    RunsTo F (denote_terminator fr.term) s (.inr v) s2 →
    s2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm →
    RunsTo F (c.kV (.inr v)) (retSt c.st s2 fm) () s3 →
    ∀ z w, Maps.lookup z (locals s3) = some w → Maps.lookup z (locals c.st) = some w ∨ w = v

/-- `KVPost` gives `KVPostRet` at every frame and state. -/
theorem kvPostRet_of_kvPost {F : FTab} {c : VCaller} (fr : VFrm) (s : FusedS) (h : KVPost F c) :
    KVPostRet F c fr s := fun v _ _ _ _ _ _ hk => (h v _ _ hk).2

/-- **(3b) at `KVPostRet`**: `vecPadOnly_ret_stmt` with `KVPostRet F c fr s` for `KVPost F c`. -/
def vecPadOnly_retR_stmt : Prop :=
  ∀ (q : mcfg dtyp) (F : FTab) (V : N → Prop) (fr : VFrm) (c : VCaller) (cs : List VCaller)
    (s s2 s3 : FusedS) (log : N → Option LogE) (v : dvalue) (fm : Frame),
    VPOCtx q ⟨fr, c :: cs, s, log⟩ → KVPostRet F c fr s →
    fr.code = [] → RunsTo F (denote_terminator fr.term) s (.inr v) s2 →
    s2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm →
    RunsTo F (c.kV (.inr v)) (retSt c.st s2 fm) () s3 → s3.2.2 = s.2.2 →
    VecPadOnly q V ⟨fr, c :: cs, s, log⟩ → VecPadOnly q V ⟨c.frm, cs, s3, log⟩

/-- **Core** (`vecPadOnly_ret_of`'s proof, reading the continuation through `KVPostRet`). -/
theorem vecPadOnly_ret_of_kvPostRet_core {q : mcfg dtyp} {F : FTab} {V : N → Prop} {fr : VFrm} {c : VCaller}
    {cs : List VCaller} {s s2 s3 : FusedS} {log : N → Option LogE} {v : dvalue} {fm : Frame}
    (hC : VPOCtx q ⟨fr, c :: cs, s, log⟩) (hK : KVPostRet F c fr s) (hc : fr.code = [])
    (hterm : ∃ b, RM.find fr.cur fr.bmap = some b ∧ fr.term = b.blk_term)
    (hr : RunsTo F (denote_terminator fr.term) s (.inr v) s2)
    (hfm : s2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm)
    (hk : RunsTo F (c.kV (.inr v)) (retSt c.st s2 fm) () s3) (hs3 : s3.2.2 = s.2.2)
    (h : VecPadOnly q V ⟨fr, c :: cs, s, log⟩) : VecPadOnly q V ⟨c.frm, cs, s3, log⟩ := by
  have hloc := hK v s2 s3 fm hc hr hfm hk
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
  refine vecPadOnly_frame (x := ⟨fr, c :: cs, s, log⟩) (x' := ⟨c.frm, cs, s3, log⟩)
    (fun _ _ => rfl) hs3 ?_ h
  intro fs' hfs' y w hy a ha hav
  simp only [frames, List.mem_cons] at hfs'
  rcases hfs' with rfl | hfs'
  · rcases hloc y w hy with hy0 | rfl
    · exact ⟨(c.frm.bmap, c.st), by simp [frames], rfl, hy0⟩
    · exact absurd hav (hv a ha)
  · exact ⟨fs', by simp only [frames, List.map_cons, List.mem_cons]; exact .inr (.inr hfs'), rfl, hy⟩

/-- **(3b) at `KVPostRet`**. -/
theorem vecPadOnly_ret_of_kvPostRet : vecPadOnly_retR_stmt := by
  intro q F V fr c cs s s2 s3 log v fm hC hK hc hr hfm hk hs3 h
  exact vecPadOnly_ret_of_kvPostRet_core hC hK hc hC.term hr hfm hk hs3 h

/-- The restricted leaf gives the original one (`kvPostRet_of_kvPost`). -/
theorem vecPadOnly_ret_of_retR (h : vecPadOnly_retR_stmt) : vecPadOnly_ret_stmt :=
  fun q F V fr c cs s s2 s3 log v fm hC hK hc hr hfm hk hs3 hV =>
    h q F V fr c cs s s2 s3 log v fm hC (kvPostRet_of_kvPost fr s hK) hc hr hfm hk hs3 hV

end Equiv.Whole.UBFreeF4VecPadOnly
