import Equiv.Whole.PrefixLockCodeSuffix

/-!
# Every frame's block map is a definition's

Along `Reach4`
paths, the top frame **and every caller frame** run blocks of a definition of `q`: their `bmap` is
`ocfg_map (blks (df_instrs d))` for some `d ∈ q.m_definitions`. Together with
`Reach4.codeSuffix` this puts the head instruction of a `Reach4` position in a block of a
definition (`Reach4.head_in_def`), which is what `callOkD4` at the head needs
(`Equiv.Corr.callOkD4_of_f4frD`), for `callPrem_state` and `callSide_reach4`.

Proof: a `VSteps4` induction. `VMainEntry` and `VStep.call` build `entryFrm d` with
`d ∈ q.m_definitions`; `instr`, `jump` and the library steps keep `bmap`; `call` pushes the caller
frame with the same `bmap`; `ret` restores a caller, which already has it. Standard axioms only.
-/

namespace Equiv.Whole.PrefixLockDefBmap

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VCaller VInstrT entryFrm isCall VStep VMainEntry)
open Equiv.Whole.GlueF4 (VStep4 VSteps4 LibCallStep Reach4)
set_option autoImplicit false

/-- `fr` runs the blocks of a definition of `q`. -/
def DefFrm (q : mcfg dtyp) (fr : VFrm) : Prop :=
  ∃ d ∈ q.m_definitions, fr.bmap = ocfg_map (blks (df_instrs d))

/-- **The definition-block-map invariant** of a position: its top frame and every caller frame. -/
def DefBmap (q : mcfg dtyp) (x : VPos) : Prop :=
  DefFrm q x.top ∧ ∀ c ∈ x.callers, DefFrm q c.frm

/-- **One `VStep`** keeps `DefBmap`. -/
theorem VStep.defBmap {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep q F x y)
    (hx : DefBmap q x) : DefBmap q y := by
  cases h with
  | instr fr i c cs s s' log log' hc => exact ⟨hx.1, hx.2⟩
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hi _ _ hdm _ hb0 =>
      refine ⟨⟨dfg, hdm, rfl⟩, ?_⟩
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hx.1
      · exact hx.2 c' hc'
  | jump fr cs s s' s'' log tgt b _ _ hb _ => exact ⟨hx.1, hx.2⟩
  | ret fr c cs s s2 s3 log v fm =>
      exact ⟨hx.2 c (List.mem_cons_self ..), fun c' hc' => hx.2 c' (List.mem_cons_of_mem _ hc')⟩

/-- **One library step** keeps `DefBmap`. -/
theorem LibCallStep.defBmap {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : LibCallStep F x y)
    (hx : DefBmap q x) : DefBmap q y := by
  cases h with
  | intr => exact ⟨hx.1, hx.2⟩
  | io => exact ⟨hx.1, hx.2⟩

/-- **One `VStep4`** keeps `DefBmap`. -/
theorem VStep4.defBmap {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep4 q F x y)
    (hx : DefBmap q x) : DefBmap q y :=
  h.1.elim (fun hv => VStep.defBmap hv.1 hx) (fun hl => LibCallStep.defBmap hl.1 hx)

/-- **`VSteps4`** keeps `DefBmap`. -/
theorem VSteps4.defBmap {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VSteps4 q F x y)
    (hx : DefBmap q x) : DefBmap q y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (VStep4.defBmap h1 hx)

/-- `@main`'s entry satisfies `DefBmap`. -/
theorem defBmap_vMainEntry {q : mcfg dtyp} {F : FTab} {fv : _} {a : _} {s0 : _} {x0 : VPos}
    (h : VMainEntry q F fv a s0 x0) : DefBmap q x0 := by
  obtain ⟨df, b0, _, _, _, _, _, hdm, _, _, _, _, _, _, rfl⟩ := h
  exact ⟨⟨df, hdm, rfl⟩, fun _ hc => nomatch hc⟩

/-- **Every `Reach4` position satisfies `DefBmap`.** -/
theorem Reach4.defBmap {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach4 p F x) :
    DefBmap (Equiv.Corr.lower p) x := by
  obtain ⟨_, _, _, _, -, he, hs, -⟩ := h
  exact VSteps4.defBmap hs (defBmap_vMainEntry he)

/-- **The head of a `Reach4` position is an instruction of a block of a definition** of
`lower p`: the block `x.top.cur` of `d`'s block map, at the code suffix `x.top.code`. -/
theorem Reach4.head_in_def {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach4 p F x)
    {i : VInstrT} {c : code dtyp} (hc : x.top.code = i :: c) :
    ∃ d ∈ (Equiv.Corr.lower p).m_definitions, ∃ (b : block dtyp) (pre : code dtyp),
      RM.find x.top.cur (ocfg_map (blks (df_instrs d))) = some b ∧ b.blk_code = pre ++ i :: c := by
  obtain ⟨d, hd, hbm⟩ := (Reach4.defBmap h).1
  obtain ⟨b, pre, hb, hbc⟩ := (PrefixLockCodeSuffix.Reach4.codeSuffix h).1
  exact ⟨d, hd, b, pre, hbm ▸ hb, hc ▸ hbc⟩

end Equiv.Whole.PrefixLockDefBmap
