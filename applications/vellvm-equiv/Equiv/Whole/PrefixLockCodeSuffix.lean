import Equiv.Whole.GlueF4

/-!
# Every frame's code is a suffix of its block's code

Along `Reach4` paths, the top frame
**and every caller frame** run the rest of the code of the block they are in, and that a caller's
rest follows a `call` instruction. Then the instruction before a caller's code is determined by the
caller (`site_unique`), which is what pins `i` in `CallerSim`.

* `FrmSuffix fr`: `RM.find fr.cur fr.bmap = some b ∧ b.blk_code = pre ++ fr.code`.
* `CallerSuffix c`: the same for `c.frm` with a `call` instruction `i` right before `c.frm.code`.
* `CodeSuffix x`: `FrmSuffix x.top` and `CallerSuffix` for each caller.

Proof: a `VSteps4` induction. `VMainEntry`'s `entryFrm` holds by its `RM.find init` premise (with
`pre = []`), as does `VStep.call`'s; `jump` by its `RM.find tgt`; `instr`, `call` and the library
steps take the head off the code (`pre ++ [i]`), and `call` pushes the caller with its `call`
instruction; `ret` restores a caller, which already has it. Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockCodeSuffix

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VCaller VInstrT entryFrm isCall VStep VMainEntry)
open Equiv.Whole.GlueF4 (VStep4 VSteps4 LibCallStep Reach4)
set_option autoImplicit false

/-- `fr`'s code is the rest of the block `fr.cur` of `fr.bmap`. -/
def FrmSuffix (fr : VFrm) : Prop :=
  ∃ (b : block dtyp) (pre : code dtyp), RM.find fr.cur fr.bmap = some b ∧ b.blk_code = pre ++ fr.code

/-- A caller's code is the rest of its block after a `call` instruction `i`. -/
def CallerSuffix (c : VCaller) : Prop :=
  ∃ (b : block dtyp) (pre : code dtyp) (i : VInstrT), RM.find c.frm.cur c.frm.bmap = some b ∧
    b.blk_code = pre ++ i :: c.frm.code ∧ isCall i = true

/-- **The code-suffix invariant** of a position: its top frame and every caller frame. -/
def CodeSuffix (x : VPos) : Prop := FrmSuffix x.top ∧ ∀ c ∈ x.callers, CallerSuffix c

/-- **The site is unique**: the instruction before a code suffix of a block is determined. -/
theorem site_unique {bc pre pre' c : code dtyp} {i i' : VInstrT}
    (h : bc = pre ++ i :: c) (h' : bc = pre' ++ i' :: c) : i = i' ∧ pre = pre' := by
  have := List.append_inj' (h.symm.trans h') rfl
  exact ⟨(List.cons.inj this.2).1, this.1⟩

/-- Taking the head instruction off keeps `FrmSuffix`. -/
theorem FrmSuffix.tail {fr : VFrm} {i : VInstrT} {c : code dtyp} (h : FrmSuffix fr)
    (hc : fr.code = i :: c) : FrmSuffix { fr with code := c } := by
  obtain ⟨b, pre, hb, hbc⟩ := h
  refine ⟨b, pre ++ [i], hb, ?_⟩
  simp only [hbc, hc, List.append_assoc, List.singleton_append]

/-- An entry frame satisfies `FrmSuffix`. -/
theorem frmSuffix_entry {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp} {va : Option _}
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0) :
    FrmSuffix (entryFrm dfg b0 va) :=
  ⟨b0, [], hb0, rfl⟩

/-- A caller pushed at a `call` head `i`. -/
theorem callerSuffix_push {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {kV : _} {s : _} (h : FrmSuffix fr) (hc : fr.code = i :: c) (hi : isCall i = true) :
    CallerSuffix ⟨{ fr with code := c }, kV, s⟩ := by
  obtain ⟨b, pre, hb, hbc⟩ := h
  exact ⟨b, pre, i, hb, by rw [hbc, hc], hi⟩

/-- A caller that is returned to satisfies `FrmSuffix`. -/
theorem CallerSuffix.frm {c : VCaller} (h : CallerSuffix c) : FrmSuffix c.frm := by
  obtain ⟨b, pre, i, hb, hbc, -⟩ := h
  exact ⟨b, pre ++ [i], hb, by simp [hbc]⟩

/-- **One `VStep`** keeps `CodeSuffix`. -/
theorem VStep.codeSuffix {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep q F x y)
    (hx : CodeSuffix x) : CodeSuffix y := by
  cases h with
  | instr fr i c cs s s' log log' hc => exact ⟨hx.1.tail hc, hx.2⟩
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hi _ _ _ _ hb0 =>
      refine ⟨frmSuffix_entry hb0, ?_⟩
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact callerSuffix_push hx.1 hc hi
      · exact hx.2 c' hc'
  | jump fr cs s s' s'' log tgt b _ _ hb _ => exact ⟨⟨b, [], hb, rfl⟩, hx.2⟩
  | ret fr c cs s s2 s3 log v fm =>
      exact ⟨(hx.2 c (List.mem_cons_self ..)).frm, fun c' hc' => hx.2 c' (List.mem_cons_of_mem _ hc')⟩

/-- **One library step** keeps `CodeSuffix`. -/
theorem LibCallStep.codeSuffix {F : FTab} {x y : VPos} (h : LibCallStep F x y)
    (hx : CodeSuffix x) : CodeSuffix y := by
  cases h with
  | intr _ _ _ _ _ _ _ _ _ hc => exact ⟨hx.1.tail hc, hx.2⟩
  | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc => exact ⟨hx.1.tail hc, hx.2⟩

/-- **One `VStep4`** keeps `CodeSuffix`. -/
theorem VStep4.codeSuffix {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep4 q F x y)
    (hx : CodeSuffix x) : CodeSuffix y := by
  exact h.1.elim (fun hv => VStep.codeSuffix hv.1 hx)
    (fun hl => PrefixLockCodeSuffix.LibCallStep.codeSuffix hl.1 hx)

/-- **`VSteps4`** keeps `CodeSuffix`. -/
theorem VSteps4.codeSuffix {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VSteps4 q F x y)
    (hx : CodeSuffix x) : CodeSuffix y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (VStep4.codeSuffix h1 hx)

/-- `@main`'s entry satisfies `CodeSuffix`. -/
theorem codeSuffix_vMainEntry {q : mcfg dtyp} {F : FTab} {fv : _} {a : _} {s0 : _} {x0 : VPos}
    (h : VMainEntry q F fv a s0 x0) : CodeSuffix x0 := by
  obtain ⟨df, b0, _, _, _, _, _, _, _, _, hb0, _, _, _, rfl⟩ := h
  exact ⟨frmSuffix_entry hb0, fun _ hc => nomatch hc⟩

/-- **Every `Reach4` position satisfies `CodeSuffix`.** -/
theorem Reach4.codeSuffix {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach4 p F x) :
    CodeSuffix x := by
  obtain ⟨_, _, _, _, -, he, hs, -⟩ := h
  exact PrefixLockCodeSuffix.VSteps4.codeSuffix hs (codeSuffix_vMainEntry he)

/-- **The call site of a `Reach4` caller is unique**: the block and the `call` instruction before
its code are determined by the caller's frame. This pins the instruction only (its block and
position), not the call data: the callee, arguments and call-time state still need
`ghost_on_walk_of_prem` / `call_unique`. -/
theorem Reach4.caller_site {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach4 p F x)
    {c : VCaller} (hc : c ∈ x.callers) {b : block dtyp} {pre : code dtyp} {i : VInstrT}
    (hb : RM.find c.frm.cur c.frm.bmap = some b) (hbc : b.blk_code = pre ++ i :: c.frm.code) :
    isCall i = true := by
  obtain ⟨b', pre', i', hb', hbc', hi'⟩ := (Reach4.codeSuffix h).2 c hc
  rw [hb] at hb'; cases hb'
  rw [(site_unique hbc hbc').1]; exact hi'

end Equiv.Whole.PrefixLockCodeSuffix
