import Equiv.Whole.UBFreeF4VecPadOnlyLower
import Equiv.Whole.UBFreeF4

/-!
# `VPOCtx` on every `Reach4` position

The per-step leaves of `UBFreeF4VecPadOnlyStmts` take the context `VPOCtx (lower p) x`. It holds at
every `Reach4` position of a program in the setting with `allocEndVecElem`:

* `f4`: `Equiv.Corr.lower_F4`;
* `elem`: `allocEndVecElemD_lower`;
* `defs` (`FramesDef`) and `term`: a `VSteps4` induction (`DefTerm`, every frame runs a block map of a
  definition and the top frame's terminator is its current block's): `VMainEntry` and `VStep.call`
  build `entryFrm d` from `d ∈ m_definitions` and its entry block, `jump` loads `term` from the
  target, `instr` and the library steps keep both, `ret` restores a caller frame, which kept them;
* `suffix`: `PrefixLockCodeSuffix.Reach4.codeSuffix`;
* `globs`: `Reach4.genv_eq` and `GenvPin`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreeF4VecPadOnly

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VCaller VStep VMainEntry)
open Equiv.Whole.GlueF4 (VStep4 VSteps4 LibCallStep Reach4)
set_option autoImplicit false

/-- A frame runs the blocks of a definition of `q`. -/
def DefFrmV (q : mcfg dtyp) (fr : VFrm) : Prop :=
  ∃ d ∈ q.m_definitions, fr.bmap = ocfg_map (blks (df_instrs d))

/-- A frame's terminator is its current block's. -/
def TermFrmV (fr : VFrm) : Prop :=
  ∃ b, RM.find fr.cur fr.bmap = some b ∧ fr.term = b.blk_term

/-- The invariant of the induction: both facts for the top frame and every caller frame. -/
def DefTerm (q : mcfg dtyp) (x : VPos) : Prop :=
  (DefFrmV q x.top ∧ TermFrmV x.top) ∧ ∀ c ∈ x.callers, DefFrmV q c.frm ∧ TermFrmV c.frm

theorem VStep.defTerm {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep q F x y)
    (hx : DefTerm q x) : DefTerm q y := by
  cases h with
  | instr => exact ⟨hx.1, hx.2⟩
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 _ _ _ _ hdm _ hb0 =>
      refine ⟨⟨⟨dfg, hdm, rfl⟩, ⟨b0, hb0, rfl⟩⟩, ?_⟩
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hx.1
      · exact hx.2 c' hc'
  | jump fr cs s s' s'' log tgt b _ _ hb _ => exact ⟨⟨hx.1.1, ⟨b, hb, rfl⟩⟩, hx.2⟩
  | ret => exact ⟨hx.2 _ (List.mem_cons_self ..), fun c' hc' => hx.2 c' (List.mem_cons_of_mem _ hc')⟩

theorem LibCallStep.defTerm {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : LibCallStep F x y)
    (hx : DefTerm q x) : DefTerm q y := by
  cases h with
  | intr => exact ⟨hx.1, hx.2⟩
  | io => exact ⟨hx.1, hx.2⟩

theorem VSteps4.defTerm {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VSteps4 q F x y)
    (hx : DefTerm q x) : DefTerm q y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih =>
      exact ih (h1.1.elim (fun hv => VStep.defTerm hv.1 hx) (fun hl => LibCallStep.defTerm hl.1 hx))

theorem defTerm_vMainEntry {q : mcfg dtyp} {F : FTab} {fv : _} {a : _} {s0 : _} {x0 : VPos}
    (h : VMainEntry q F fv a s0 x0) : DefTerm q x0 := by
  obtain ⟨df, b0, _, _, _, _, _, hdm, _, _, hb0, _, _, _, rfl⟩ := h
  exact ⟨⟨⟨df, hdm, rfl⟩, ⟨b0, hb0, rfl⟩⟩, fun _ hc => nomatch hc⟩

/-- **Every `Reach4` position satisfies `DefTerm`.** -/
theorem Reach4.defTerm {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach4 p F x) :
    DefTerm (Equiv.Corr.lower p) x := by
  obtain ⟨_, _, _, _, -, he, hs, -⟩ := h
  exact VSteps4.defTerm hs (defTerm_vMainEntry he)

/-- `DefTerm` gives `FramesDef`. -/
theorem framesDef_of_defTerm {q : mcfg dtyp} {x : VPos} (h : DefTerm q x) : FramesDef q x := by
  intro fs hfs
  simp only [frames, List.mem_cons, List.mem_map] at hfs
  rcases hfs with rfl | ⟨c, hc, rfl⟩
  · obtain ⟨d, hd, he⟩ := h.1.1
    exact ⟨d, hd, he⟩
  · obtain ⟨d, hd, he⟩ := (h.2 c hc).1
    exact ⟨d, hd, he⟩

/-- **`GlobPtrs` on `Reach4`**: the global environment is the entry's, pinned by `GenvPin`. -/
theorem Reach4.globPtrs {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach4 p F x) :
    Equiv.Whole.RelF4.GlobPtrs (Equiv.Corr.lower p) x := by
  obtain ⟨_, _, s0, _, -, -, -, -, hg, -, he⟩ := Equiv.Whole.GlueF4.Reach4.genv_eq h
  intro g hgm
  obtain ⟨gl, hgl, rfl⟩ := List.mem_map.1 hgm
  obtain ⟨a, aid, hl, -⟩ := hg gl hgl
  refine ⟨(a, some [aid]), ?_⟩
  show Maps.lookup gl.g_ident x.st.2.2 = _
  rw [he]; exact hl

/-- **`VPOCtx` on every `Reach4` position** of a program in the setting with `allocEndVecElem`. -/
theorem vpoCtx_reach4 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {file : String}
    (hs : Equiv.Whole.UBFreeF4.Setting p m file) (hE : Equiv.Whole.UBFreeF4.AllocEndVecElem p)
    {F : FTab} {x : VPos} (hx : Reach4 p F x) : VPOCtx (Equiv.Corr.lower p) x where
  f4 := Equiv.Corr.lower_F4 p hs.1
  elem := allocEndVecElemD_lower p hs.1 hE
  defs := framesDef_of_defTerm (Reach4.defTerm hx)
  suffix := Equiv.Whole.PrefixLockCodeSuffix.Reach4.codeSuffix hx
  globs := Reach4.globPtrs hx
  term := (Reach4.defTerm hx).1.2

end Equiv.Whole.UBFreeF4VecPadOnly
