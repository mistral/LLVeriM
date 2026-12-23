import Equiv.Whole.UBFreeF4VecPadOnlyStmts
import Equiv.Whole.UBFreeF4AllocSzOkE

/-!
# `allocEndVecElemD_lower`

`UBFreeF4.allocEndVecElem p` (read on the source, `typ`) gives `AllocEndVecElemD (lower p)` (read on
`mcfg dtyp`) for every F4 program. Every `alloca`, `load` and `store` type of an F4 program has
`memTyOk 4`, so it contains no `TYPE_Identified`, and `LowerF3.memDt_eq` makes its lowering
independent of the type environment. Hence `storeSizeT` (empty environment) is the lowered
`Store_size_dtyp` (`storeSizeT_low`), and `vecPad` is `vecPadD` of the lowering (`vecPadD_low`).
The uses of `%y` carry over through `mentions_ft`, `instrMentions_ft`, `phiArgs_ft` and
`termMentions_low`, as in `outputUnused_low`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreeF4VecPadOnly

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp
open Vellvm.Syntax.CFG Vellvm.Syntax.ModuleRefs Vellvm.Syntax.Traversal
open Equiv.Fragment Equiv.FragX
open Equiv.Corr.Lower (MD GR CA)
open Equiv.Whole.UBFreeF4AllocEndVecE (vecPadD)

set_option autoImplicit false

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

/-- On F4 memory types, `storeSizeT` (empty environment) is the lowered store size. -/
theorem storeSizeT_low (t : typ) (h : memTyOk 4 t = true) :
    UBFreeF4.storeSizeT t = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (τ t)).toNat := by
  have h3 : memTyOk 3 t = true := by rw [← Equiv.Corr.LowerF4.memTyOk4_eq]; exact h
  unfold UBFreeF4.storeSizeT
  rw [Equiv.Corr.LowerF3.memDt_eq [] t h3, Equiv.Corr.LowerF3.memDt_eq env t h3]

/-- On a vecPad-or-not F4 memory type, `vecPadD` of the lowering is `vecPad`. -/
theorem vecPadD_low (t : typ) (h : memTyOk 4 t = true) :
    vecPadD (τ t) = UBFreeF4.vecPad t := by
  have h3 : memTyOk 3 t = true := by rw [← Equiv.Corr.LowerF4.memTyOk4_eq]; exact h
  rw [Equiv.Corr.LowerF3.memDt_eq _ t h3]
  rcases Equiv.Corr.LowerF3.memTyOk3_cases h3 with ⟨sz, rfl, -⟩ | ⟨n, sz, rfl, -, -⟩ |
    ⟨n, u, rfl, -, -⟩ | ⟨ts, rfl, -, -⟩ <;> rfl

/-- One instruction: `elemUseOk` (source, F4) gives `elemUseOkD` of its lowering. -/
theorem elemUseOk_low (G : GR) (C : CA) (fr : Bool) (envX : Equiv.FragX.Env) (ha : Bool)
    (y : local_id) (S : N) (iid : instr_id) (i : instr typ)
    (hx : instrX 4 fr envX ha (iid, i) = true) (h : UBFreeF4.elemUseOk y S.toNat i = true) :
    elemUseOkD y S (tfmap (T := instr) (τ) (resolve_instr G C i)) = true := by
  have key := Equiv.Corr.LowerF4.instrMentions_ft env G C y i
  cases i with
  | INSTR_Load u pp a =>
    have hu : memTyOk 4 u = true := by
      cases iid <;> simp_all [instrX, instrOk, instrF3]
    rcases pp with ⟨pt, pe⟩
    cases pe with
    | EXP_Ident id =>
      cases id with
      | ID_Local z =>
        simp only [resolve_instr, tfmap, ft_exp, elemUseOkD] at h ⊢
        simpa [UBFreeF4.elemUseOk, storeSizeT_low env u hu, endo] using h
      | ID_Global g =>
        simp_all [resolve_instr, tfmap, ft_exp, elemUseOkD, UBFreeF4.elemUseOk,
          Equiv.Corr.instrMentionsD, instrMentions, Equiv.Corr.mentionsD, mentions, endo]
    | _ =>
      simp_all [resolve_instr, tfmap, ft_exp, elemUseOkD, UBFreeF4.elemUseOk,
        Equiv.Corr.instrMentionsD, instrMentions, Equiv.Corr.LowerF4.mentions_ft,
        Equiv.Corr.mentionsD, mentions, Equiv.Corr.LowerF4.mentionsL_ft, ft_exp.ftexp]
  | INSTR_Store uv pp a =>
    have hu : memTyOk 4 uv.1 = true := by
      cases iid <;> simp_all [instrX, instrOk, instrF3]
    rcases uv with ⟨u, v⟩
    rcases pp with ⟨pt, pe⟩
    cases pe with
    | EXP_Ident id =>
      cases id with
      | ID_Local z =>
        simp only [resolve_instr, tfmap, ft_exp, elemUseOkD] at h ⊢
        simpa [UBFreeF4.elemUseOk, storeSizeT_low env u hu, endo,
          Equiv.Corr.LowerF4.mentions_ft] using h
      | ID_Global g =>
        simp_all [resolve_instr, tfmap, ft_exp, elemUseOkD, UBFreeF4.elemUseOk,
          Equiv.Corr.instrMentionsD, instrMentions, Equiv.Corr.mentionsD, mentions, endo,
          Equiv.Corr.LowerF4.mentions_ft]
    | _ =>
      simp_all [resolve_instr, tfmap, ft_exp, elemUseOkD, UBFreeF4.elemUseOk,
        Equiv.Corr.instrMentionsD, instrMentions, Equiv.Corr.LowerF4.mentions_ft,
        Equiv.Corr.mentionsD, mentions, Equiv.Corr.LowerF4.mentionsL_ft, ft_exp.ftexp]
  | INSTR_Call fn args anns obs =>
    obtain ⟨args', anns', he, -⟩ := Equiv.Corr.LowerF4.resolve_call_any G C fn args anns obs
    rw [he] at key ⊢
    simp only [UBFreeF4.elemUseOk] at h
    simp only [tfmap, elemUseOkD] at key ⊢
    rw [key, h]
  | _ => simp_all [elemUseOkD, UBFreeF4.elemUseOk, resolve_instr, tfmap]

/-- One block: the conjunct of `elemUsesOk` gives that of `elemUsesOkD` on its lowering. -/
theorem elemUsesOk_block_low (D : MD) (G : GR) (C : CA) (fn : function_id) (fr : Bool)
    (envX : Equiv.FragX.Env) (ha : Bool) (rt : Option typ) (y : local_id) (S : N) (b : block typ)
    (hx : blockX 4 fr envX ha rt b = true)
    (h : (!b.blk_phis.any (fun ((_, Phi _ _ args), _) => args.any (fun (_, e) => mentions y e)) &&
      b.blk_code.all (fun ((_, i), _) => UBFreeF4.elemUseOk y S.toNat i) &&
      !termMentions y b.blk_term.1.2) = true) :
    let b' := Equiv.Corr.LowerF4.lowB env D G C fn b
    (!b'.blk_phis.any (fun ((_, Phi _ _ args), _) => args.any (fun (_, e) => Equiv.Corr.mentionsD y e)) &&
      b'.blk_code.all (fun ((_, i), _) => elemUseOkD y S i) &&
      !Equiv.Corr.termMentionsD y b'.blk_term.1.2) = true := by
  intro b'
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h ⊢
  obtain ⟨⟨hp, hc⟩, ht⟩ := h
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at hx
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [b', Equiv.Corr.LowerF4.lowB_phis, List.any_map]
    rw [← hp]
    congr 1; funext e; rcases e with ⟨⟨_, ph⟩, _⟩
    exact Equiv.Corr.LowerF4.phiArgs_ft env y ph
  · simp only [b', Equiv.Corr.LowerF4.lowB_code, List.mem_map]
    rintro _ ⟨⟨⟨iid, i⟩, md⟩, hm, rfl⟩
    exact elemUseOk_low env G C fr envX ha y S iid i (hx.1.2 _ hm).1 (hc _ hm)
  · simp only [b']; rw [Equiv.Corr.LowerF4.termMentions_low]; exact ht

end Env

/-- **Leaf (0)**: `allocEndVecElem p` gives `AllocEndVecElemD (lower p)` on F4. -/
theorem allocEndVecElemD_lower : allocEndVecElemD_lower_stmt := by
  intro p hp hE d hd b hb y t anns md hi hv
  rw [Equiv.Corr.Lower.lower_defs, List.mem_map] at hd
  obtain ⟨d0, hd0, rfl⟩ := hd
  -- the source definition is F4
  have hdx : ∃ fr envX ha rt, ∀ b0 ∈ blocksOf d0, blockX 4 fr envX ha rt b0 = true := by
    unfold f4? f4fr? fxfr? at hp
    simp only [Bool.and_eq_true, List.all_eq_true] at hp
    have hx := hp.1.1.2 _ hd0
    unfold defX at hx
    simp only at hx
    generalize (if isMain _ = true then _ else _) = rt? at hx
    rcases rt? with _ | rt
    · simp at hx
    · simp only [Bool.and_eq_true, List.all_eq_true] at hx
      exact ⟨_, _, _, _, hx.1.1.2⟩
  obtain ⟨fr, envX, ha, rt, hbx⟩ := hdx
  rw [Equiv.Corr.LowerF4.lowerDef_blks] at hb ⊢
  rw [List.mem_map] at hb
  obtain ⟨b1, hb1, rfl⟩ := hb
  rw [Equiv.Corr.LowerF4.lowB_code, List.mem_map] at hi
  obtain ⟨⟨⟨iid0, i0⟩, md0⟩, hm0, heq⟩ := hi
  simp only [Prod.mk.injEq] at heq
  obtain ⟨⟨hid, hins⟩, -⟩ := heq
  cases i0 with
  | INSTR_Alloca t0 anns0 =>
    simp only [resolve_instr, tfmap, instr.INSTR_Alloca.injEq] at hins
    obtain ⟨rfl, -⟩ := hins
    have hid' : iid0 = IId y := by rw [← hid, Equiv.Corr.Lower.endo_iid]
    subst hid'
    have hmem : memTyOk 4 t0 = true :=
      Equiv.Whole.UBFreeF4ConverseAllocSize.memTyOk_of_instrX ((hbx b1 hb1) |> fun h => by
        simp only [blockX, Bool.and_eq_true, List.all_eq_true] at h; exact (h.1.2 _ hm0).1)
    rw [vecPadD_low _ t0 hmem] at hv
    -- the source condition at this alloca
    have hs := hE
    unfold UBFreeF4.AllocEndVecElem UBFreeF4.allocEndVecElem at hs
    simp only [List.all_eq_true] at hs
    have hs1 := hs d0 hd0 b1 hb1 _ hm0
    simp only [hv, Bool.not_true, Bool.false_or] at hs1
    rw [storeSizeT_low ((resolve_module_refs p).flatMap type_defs_of) t0 hmem] at hs1
    unfold elemUsesOkD
    unfold UBFreeF4.elemUsesOk at hs1
    simp only [List.all_eq_true, List.mem_map] at hs1 ⊢
    rintro _ ⟨b2, hb2, rfl⟩
    exact elemUsesOk_block_low _ _ _ _ _ fr envX ha rt y _ b2 (hbx b2 hb2) (hs1 b2 hb2)
  | INSTR_Call fn args anns0 obs =>
    obtain ⟨args', anns', he, -⟩ := Equiv.Corr.LowerF4.resolve_call_any
      (attribute_groups p) (callee_attrs p) fn args anns0 obs
    rw [he] at hins; simp [tfmap] at hins
  | _ => simp [resolve_instr, tfmap] at hins
end Equiv.Whole.UBFreeF4VecPadOnly
