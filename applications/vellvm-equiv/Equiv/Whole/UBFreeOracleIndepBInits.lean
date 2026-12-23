import Equiv.Whole.UBFreeOracleIndepBSetup
import Equiv.Ops.MemInvInitF4
import Equiv.Ops.MemInvInitF4Mod

/-!
# Oracle independence (B), M1: `InitsBlind` from F4

Discharges `setup_ren`'s premise `InitsBlind m`: every global initialiser of an F4 module is a
memory-blind constant (`cblind`), so module set-up reads no address.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Corr
set_option autoImplicit false

theorem cblind_of_zeroConst {t : Ty} {c : Const} (h : ZeroConst t c) : cblind c = true := by
  cases h <;> rfl

mutual
theorem cblind_of_constRel {m : Module} : {dt : Vellvm.Syntax.DynamicTypes.dtyp} → {e : VExp} → {c : Const} →
    ConstRel m dt e c → atomD2 e = true → cblind c = true
  | _, _, _, .int, _ => rfl
  | _, _, _, .bool, _ => rfl
  | _, _, _, .undef _, _ => rfl
  | _, _, _, .poison _, _ => rfl
  | _, _, _, .zero _ hz, _ => cblind_of_zeroConst hz
  | _, _, _, .null, _ => rfl
  | _, _, _, .fp _ _, h => by simp [atomD2, atomD] at h
  | _, _, _, .func _ _, _ => rfl
  | _, _, _, .global _ _, _ => rfl
  | _, _, _, .decl _ _ _, _ => rfl
  | _, _, _, .struct _ hs, h => by
      simp only [cblind]; exact cblindL_of_constsRel hs (by simpa [atomD2] using h)
  | _, _, _, .packedStruct _ _, h => by simp [atomD2, atomD] at h
  | _, _, _, .array _ _ _ _ hs, h => by
      simp only [cblind]; exact cblindL_of_constsRel hs (by simpa [atomD2] using h)
  | _, _, _, .cstring _ _ _ hs, h => by
      simp only [cblind]; exact cblindL_of_constsRel hs (by simpa [atomD2] using h)
  | _, _, _, .vector _ _ _ hs, h => by
      simp only [cblind]; exact cblindL_of_constsRel hs (by simpa [atomD2] using h)
  | _, _, _, .splat _ _ _ _, h => by simp [atomD2, atomD] at h
theorem cblindL_of_constsRel {m : Module} : {es : List (Vellvm.Syntax.DynamicTypes.dtyp × VExp)} →
    {cs : List Const} → ConstsRel m es cs → atomD2L es = true → cblindL cs = true
  | _, _, .nil, _ => rfl
  | _, _, .cons hc hs, h => by
      simp only [atomD2L, Bool.and_eq_true] at h
      simp only [cblindL, Bool.and_eq_true]
      exact ⟨cblind_of_constRel hc h.1.2, cblindL_of_constsRel hs h.2⟩
end

section Ok4
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemInvInitF4.ModF4Of
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.CFG
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Equiv.Corr (atomD2 lower)

/-- **F4's clause of `ModF4.ok`** for every global of an F4 program's lowering: its initialiser is an
F2 atom at a byte-sized memory type. `ModF4.ok` is the
disjunction of this clause and F5's (`atomD5`/`memTyD5`), and F5's float literals are not
memory-blind constants. So `InF4` is used here to give the F4 clause directly. The proof is the
`ok` part of `modF4_of_inF4` (`MemInvInitF4Mod.lean`), which builds this clause inline (`.inl`). -/
theorem ok4_of_inF4 {p : Equiv.Fragment.Prog} {m : Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) :
    ∀ g ∈ (lower p).m_globals, (∀ e, g.g_exp = some e → atomD2 e = true) ∧
      Equiv.Ops.LayoutMemTy.byteTy g.g_typ = true := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  have hp' := hp
  unfold Equiv.Fragment.InF4 Equiv.FragX.f4? Equiv.FragX.f4fr? Equiv.FragX.fxfr? at hp'
  simp only [Bool.and_eq_true, List.all_eq_true] at hp'
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, -⟩, -⟩ := hp'
  intro g hg
  obtain ⟨gl, -, hrel⟩ := forall2_mem_left hw.globals hg
  obtain ⟨-, -, -, -, -, ⟨e, c, he, -, hcr⟩, -⟩ := hrel
  have hg' := hg
  rw [Equiv.Whole.BaFX.lower_globals'] at hg'
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg'
  have hok := htle _ (Equiv.Whole.BaFX.mem_globals hg0)
  simp only [Equiv.FragX.tleX, Equiv.Fragment.tleOk, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, Nat.le_refl, true_and] at hok
  simp only [Equiv.FragX.globalOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨-, hmt⟩, hpf⟩, hx⟩, -⟩ := hok
  have hbt := byteTy_ft ((resolve_module_refs p).flatMap type_defs_of) g0.g_typ hmt hpf
  refine ⟨?_, hbt⟩
  intro e' he'
  rw [he] at he'; cases he'
  revert he hcr hx
  rcases g0 with ⟨_, _, _, ge, _, _, _⟩
  cases ge with
  | none => intro he; cases he
  | some e0 =>
    intro he hcr hx
    simp only [tfmap, Option.some.injEq] at he hcr ⊢
    subst he
    exact atomD2_of_constRel _ e0 hx hcr hbt
end Ok4

open Equiv.Ops.MemInvInitF4 in
/-- `InitsBlind` from `ModF4` and F4's clause of `ModF4.ok` on every global (`hok`): F4's initialisers
are atoms (`atomD2`), and the constants `ConstRel` relates to atoms are memory-blind (the only
non-blind form, the `fp` bit cast, needs a float literal, which is not an F4 atom). `hok` is
explicit because `ModF4.ok` also admits F5's float globals. -/
theorem initsBlind_of_modF4 {q : Vellvm.Syntax.CFG.mcfg Vellvm.Syntax.DynamicTypes.dtyp} {m : Module}
    (hM : ModF4 q m)
    (hok : ∀ g ∈ q.m_globals, (∀ e, g.g_exp = some e → atomD2 e = true) ∧
      Equiv.Ops.LayoutMemTy.byteTy g.g_typ = true) : InitsBlind m := by
  have key : ∀ g ∈ m.globals.toList, ∃ c, g.init = some c ∧ cblind c = true := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have hlen := forall2_length hM.globals
    have hq : j < q.m_globals.length := hlen ▸ hj
    obtain ⟨-, -, -, -, -, ⟨e, c', he, hc', hcr⟩, -⟩ :=
      forall2_getElem? hM.globals (List.getElem?_eq_getElem hq)
        (List.getElem?_eq_getElem hj)
    exact ⟨c', hc', cblind_of_constRel hcr ((hok _ (List.getElem_mem hq)).1 e he)⟩
  refine ⟨fun g hg c hc => ?_, fun g hg hn => ?_⟩
  · obtain ⟨c', hc', hb⟩ := key g hg
    rw [hc] at hc'; cases hc'; exact hb
  · obtain ⟨c', hc', -⟩ := key g hg
    rw [hn] at hc'; cases hc'

/-- `InitsBlind` from `InF4` and the correspondence. -/
theorem initsBlind_of_inF4 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : CorrP p m) : InitsBlind m :=
  initsBlind_of_modF4 (Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc) (ok4_of_inF4 hp hc)

end Equiv.Whole.UBFreeOracleIndepB
