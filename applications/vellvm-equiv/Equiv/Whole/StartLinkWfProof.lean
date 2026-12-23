import Equiv.Whole.StartLinkWfLink
import Equiv.Corr.FragmentF5
import Equiv.Whole.EntryF2
import Equiv.Whole.StartLinkWf

/-!
# Proof of `linkWith_check_stmt`

From `InF6fr p` and `CorrP p m`:
* `m.wf = .ok ()` and `m.target = .x86` (`CorrWith.check`, `Module.check_iff`; `CorrWith.target`);
* `Shape m`: globals have an initializer (`GlobalRel`), so none is `declared`; declarations are
  the built-ins (`declsBuiltin_of_corr5`, from `declOkD` of `lower p`'s declarations, which
  `fxfr?`'s `tleX 6` clause gives through `LowerF4.decl_ok4`);
* `@main`: `mainOf? m = some (f, main)` (`fxfr?`'s `main ∈ defNames`, `ProtoRel`), and its type is
  `mainSigL`'s (`defX_proto`, `mainSig_of`).
Then `link_check_of_shape` (`StartLinkWfLink.lean`).
-/

open LLVM2Lean.IR

namespace Equiv.Whole.StartLinkWf
open Equiv.Fragment Equiv.FragX
open Equiv.Corr (CorrP ProtoRel Corr CorrWith lower declOkD GlobalRel)

theorem parts_of_F6fr {p : Prog} (hp : InF6fr p) :
    (∀ e ∈ p, tleX 6 p ((globals p).map (·.g_ident)) e = true) ∧
    (defNames p).contains (Vellvm.Syntax.LLVMAst.Name (string% "main")) = true ∧
    ∀ d ∈ defs p, ∃ env, defX 6 p true env d = true := by
  unfold InF6fr f6fr? fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨htle, hmain⟩, -⟩, hdefs⟩, -⟩, -⟩ := hp
  exact ⟨htle, hmain, fun d hd => ⟨_, hdefs d hd⟩⟩

theorem declOkD_of_inF6fr {p : Prog} (hp : InF6fr p) :
    (lower p).m_declarations.all declOkD = true := by
  obtain ⟨htle, -, -⟩ := parts_of_F6fr hp
  rw [List.all_eq_true, Equiv.Corr.LowerF4.lower_decls']
  intro vd hvd
  obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hvd
  have := htle _ (Equiv.Corr.LowerF4.mem_decls hd')
  exact Equiv.Corr.LowerF4.decl_ok4 _ p _ (Equiv.Corr.Lower.groups_inert p)
    (Equiv.Corr.LowerF4.groups_noNofree p) d (by simpa [tleX, tleOk] using this)

theorem shape_of_F6fr {p : Prog} {m : Module} (hp : InF6fr p) (hc : Corr (lower p) m) : Shape m := by
  refine ⟨?_, ?_⟩
  · intro g hg
    obtain ⟨ws, hw⟩ := hc
    obtain ⟨a, -, hr⟩ := Equiv.Corr.Forall2.exists_left hw.globals hg
    obtain ⟨-, -, -, -, -, ⟨e, c, -, hi, -⟩, -⟩ := hr
    simp [Start.Global.declared, hi]
  · intro d hd
    have hB := Equiv.Corr.declsBuiltin_of_corr5 hc (declOkD_of_inF6fr hp)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hd
    obtain ⟨f, hf, hl⟩ := hB k d (by simpa using hk)
    exact ⟨f, hf, hl⟩

theorem mainOf_of_F6fr {p : Prog} {m : Module} (hp : InF6fr p) (h : ProtoRel p m) :
    ∃ f main, Start.mainOf? m = some (f, main) ∧ m.funcs[f]? = some main ∧
      (main.ty = tyA ∨ main.ty = tyB) := by
  obtain ⟨-, hmain, hdefs⟩ := parts_of_F6fr hp
  rw [Equiv.Corr.defNames_eq, List.contains_iff_mem, List.mem_map] at hmain
  obtain ⟨d, hd, he⟩ := hmain
  obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hd
  have hk' : k < m.funcs.size := h.1 ▸ hk
  have hr := Equiv.Whole.EntryF2.protoRel_at h (List.getElem?_eq_some_iff.2 ⟨hk, hdk⟩)
    (Array.getElem?_eq_getElem hk')
  have hfn : m.funcs[k].name = "main" := by
    have := hr.1
    rw [he, Equiv.Corr.string_main] at this
    injection this with this
    exact (Equiv.Corr.ofString_inj this).symm
  have hany : m.funcs.any (·.name == "main") = true :=
    Array.any_eq_true'.2 ⟨_, Array.getElem_mem hk', by simp [hfn]⟩
  obtain ⟨f, hmi⟩ : ∃ f, m.funcs.findIdx? (·.name == "main") = some f := by
    cases h' : m.funcs.findIdx? (·.name == "main") with
    | none =>
      rw [Array.any_eq_true'] at hany
      obtain ⟨g, hg, hgm⟩ := hany
      exact absurd hgm (by simpa using Array.findIdx?_eq_none_iff.1 h' g hg)
    | some f => exact ⟨f, rfl⟩
  obtain ⟨fn, hf, hfnm⟩ : ∃ fn, m.funcs[f]? = some fn ∧ fn.name = "main" := by
    have := Array.of_findIdx?_eq_some (p := fun g : Func => g.name == "main") hmi
    revert this
    cases h' : m.funcs[f]? with
    | none => simp
    | some fn => intro h''; exact ⟨fn, rfl, by simpa using h''⟩
  have hfl : f < (defs p).length := by rw [h.1]; exact (Array.getElem?_eq_some_iff.1 hf).1
  have hdf : (defs p)[f]? = some (defs p)[f] := List.getElem?_eq_getElem hfl
  have hpr := Equiv.Whole.EntryF2.protoRel_at h hdf hf
  obtain ⟨env, hx⟩ := hdefs _ (List.getElem_mem hfl)
  have hism : isMain (defs p)[f].df_prototype.dc_name = true := by
    rw [hpr.1, hfnm]; exact Equiv.Corr.name_main_iff.2 rfl
  have hsig := Equiv.Corr.mainSig_of ((Equiv.Whole.EntryF2.defX_proto hx).1 hism) hpr.2
  refine ⟨f, fn, by simp [Start.mainOf?, hmi, hf], hf, ?_⟩
  unfold Equiv.Corr.mainSigL at hsig
  rcases of_decide_eq_true hsig with h1 | h1
  · left; rw [h1]; rfl
  · right; rw [h1]; rfl

/-- **The linked module passes the checker** (`linkWith_check_stmt`). -/
theorem linkWith_check : linkWith_check_stmt := by
  intro p m sc hp ⟨hc, hpr⟩
  obtain ⟨f, main, hmo, hmain, hty⟩ := mainOf_of_F6fr hp hpr
  obtain ⟨ws, hw⟩ := hc
  obtain ⟨start, h1, h2⟩ := link_check_of_shape sc ((Module.check_iff m).1 hw.check)
    hw.target (shape_of_F6fr hp ⟨ws, hw⟩) hmain hty
  exact ⟨f, main, start, hmo, h1, h2⟩

end Equiv.Whole.StartLinkWf
