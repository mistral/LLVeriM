import Equiv.Whole.PrefixLockDefBmap
import Equiv.Whole.PrefixLockLocalsStep
import Equiv.Whole.RunHypF3NoMem
import Equiv.Whole.UBFreeF4

/-!
# No `invoke` on F4's run (`frame_main`'s `hinv`)

`PrefixLockLocalsStep`'s
`runsTo_term_locals` needs the terminator not to be an `invoke`,
and `frame_main` takes that for every position of the frame run. On `Reach4` it holds: every
frame's terminator is its current block's (`TermInv`, kept by every step), that block belongs to
a definition of `lower p` (`PrefixLockDefBmap.DefBmap`), and F4's terminators (`termOkD4`) are
never `invoke`.
-/

namespace Equiv.Whole.PrefixLockNoInvoke

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VCaller VStep VMainEntry)
open Equiv.Whole.GlueF4 (VStep4 VSteps4 LibCallStep Reach4)
open Equiv.Whole.PrefixLockLocalsStep (isInvoke)
open Equiv.Whole.PrefixLockDefBmap (DefBmap)
set_option autoImplicit false

/-- `fr`'s terminator is its current block's. -/
def TermFrm (fr : VFrm) : Prop := ∃ b : block dtyp, RM.find fr.cur fr.bmap = some b ∧ fr.term = b.blk_term

/-- **The terminator invariant** of a position: its top frame and every caller frame. -/
def TermInv (x : VPos) : Prop := TermFrm x.top ∧ ∀ c ∈ x.callers, TermFrm c.frm

/-- **One `VStep`** keeps `TermInv`. -/
theorem VStep.termInv {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep q F x y)
    (hx : TermInv x) : TermInv y := by
  cases h with
  | instr => exact ⟨hx.1, hx.2⟩
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 _ _ _ _ _ _ hb0 =>
      refine ⟨⟨b0, hb0, rfl⟩, ?_⟩
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hx.1
      · exact hx.2 c' hc'
  | jump fr cs s s' s'' log tgt b _ _ hb _ => exact ⟨⟨b, hb, rfl⟩, hx.2⟩
  | ret => exact ⟨hx.2 _ (List.mem_cons_self ..), fun c' hc' => hx.2 c' (List.mem_cons_of_mem _ hc')⟩

/-- **One library step** keeps `TermInv`. -/
theorem LibCallStep.termInv {F : FTab} {x y : VPos} (h : LibCallStep F x y) (hx : TermInv x) :
    TermInv y := by
  cases h with
  | intr => exact ⟨hx.1, hx.2⟩
  | io => exact ⟨hx.1, hx.2⟩

/-- **`VSteps4`** keeps `TermInv`. -/
theorem VSteps4.termInv {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VSteps4 q F x y)
    (hx : TermInv x) : TermInv y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih =>
      exact ih (h1.1.elim (fun hv => VStep.termInv hv.1 hx) (fun hl => LibCallStep.termInv hl.1 hx))

/-- `@main`'s entry satisfies `TermInv`. -/
theorem termInv_vMainEntry {q : mcfg dtyp} {F : FTab} {fv : _} {a : _} {s0 : _} {x0 : VPos}
    (h : VMainEntry q F fv a s0 x0) : TermInv x0 := by
  obtain ⟨df, b0, _, _, _, _, _, _, _, _, hb0, _, _, _, rfl⟩ := h
  exact ⟨⟨b0, hb0, rfl⟩, fun _ hc => nomatch hc⟩

/-- **Every `Reach4` position satisfies `TermInv`.** -/
theorem Reach4.termInv {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach4 p F x) :
    TermInv x := by
  obtain ⟨_, _, _, _, -, he, hs, -⟩ := h
  exact VSteps4.termInv hs (termInv_vMainEntry he)

/-- An F4 terminator is not an `invoke`. -/
theorem isInvoke_of_termOkD4 {gl : List global_id} {t : Equiv.Whole.RunHypF3.VTermT} (h : Equiv.Corr.termOkD4 gl t.1.2 = true) :
    isInvoke t = false := by
  obtain ⟨⟨_, t⟩, _⟩ := t
  cases t <;> simp_all [isInvoke, Equiv.Corr.termOkD4, Equiv.Corr.termOkD]

/-- **No `invoke` on F4's run**: the top frame of a `Reach4` position of a program in the setting
does not end in an `invoke`. -/
theorem noInvoke_reach4 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {file : String}
    (hs : Equiv.Whole.UBFreeF4.Setting p m file) {F : FTab} {x : VPos} (hx : Reach4 p F x) :
    isInvoke x.top.term = false := by
  obtain ⟨b, hb, ht⟩ := (Reach4.termInv hx).1
  obtain ⟨d, hd, hbm⟩ := (PrefixLockDefBmap.Reach4.defBmap hx).1
  rw [hbm] at hb
  have hbd := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb
  have hok := Equiv.Corr.defOkD4_of_f4frD (Equiv.Corr.lower_F4 p hs.1) hd
  simp only [Equiv.Corr.defOkD4, Bool.and_eq_true, List.all_eq_true] at hok
  have hblk := hok.1.1.2 b hbd
  simp only [Equiv.Corr.blockOkD4, Bool.and_eq_true] at hblk
  rw [ht]
  exact isInvoke_of_termOkD4 hblk.2.1

end Equiv.Whole.PrefixLockNoInvoke
