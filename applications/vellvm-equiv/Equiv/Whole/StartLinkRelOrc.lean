import Equiv.Whole.StartLinkRel
import Equiv.Whole.StartLinkWfProof
import Equiv.Sim.HeapDeclF4

/-!
# `OrcRel` at the start link, address-free form

Option (4): the unlinked run's oracle is `o`
itself (`StartLinkOrc.orcOf o (fun _ => none)` is `o`, `orcOf_none` in `StartLinkRel`; `stepSim_stmt`
takes `oU := o`), and `StartLinkRel.OrcRel` only says that the linked oracle
`withStart (startOf m lm file) o` is `o` shifted by the link's own draws (`kI`) and start answers
(`kE`).

* `orcRel_ofLink : orcRel_ofLink_stmt`: `OrcRel (Off.ofLink m lm file) o (withStart (startOf m lm
  file) o)` for an F4 program's counterpart `m` and its link `lm`.
  - Environment: `StartLinkOrc.withStart_env_skip` past `lm.declaredBytes`.
  - Internal: F4's link has no `envp` start built-in (`no_envp`, from `StartLinkWf.Shape.startOps`
    and `main : i32()` / `i32(i32, ptr)`, `StartLinkWf.mainOf_of_F6fr`), so every own draw
    (`startDraws`) lies below `initU - 1 + |startDraws|` (`startDraws_lt`), and `skipOwn` past all
    of them is the plain shift (`skipOwn_past`). With `envp` the claim is false (its two draws sit
    at `initU - 1 + 2 + |startDraws| - 2`, inside the shifted range), so the premises `InF4`,
    `CorrP` and the link are needed; all three are `startLink_stmt`'s.

The internal part uses `orcRel_init` on the option-(a) `OrcRel`, without its `placed`/`orcPrime`
layer. Standard axioms only, no `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLink (withStart startOf startDraws skipOwn)

namespace Equiv.Whole.StartLinkRel
set_option autoImplicit false

/-! ## Statements -/

/-- **`OrcRel` at the start link**: the linked oracle `withStart (startOf m lm file) o` is the
unlinked oracle `o` shifted by `Off.ofLink m lm file`, from `e0`/`i0` on. A `Prop`. -/
def orcRel_ofLink_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (o : Orc),
    Equiv.Fragment.InF4 p → Equiv.Corr.CorrP p m → Start.link m = .ok lm →
    OrcRel (Off.ofLink m lm file) o (withStart (startOf m lm file) o)

/-! ## Proofs -/

/-- What a successful `Start.link` is: `linkWith` of `m`'s `main` and some start function. -/
theorem link_main {m lm : Module} {sc : Bool} (h : Start.link m sc = .ok lm) :
    ∃ f main start, Start.mainOf? m = some (f, main) ∧ lm = Start.linkWith m main start sc := by
  unfold Start.link at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i f main hmo
      split at h
      · cases h
      · split at h
        · cases h; exact ⟨f, main, _, hmo, rfl⟩
        · cases h

theorem startFn_ofName_envp {n : String} (h : Libc.StartFn.ofName? n = some .envp) :
    n = "__llvm2lean.envp" := by
  unfold Libc.StartFn.ofName? at h
  simp only [List.find?_cons, Libc.StartFn.name] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i h3; exact (beq_iff_eq.1 h3).symm
      · cases h

theorem startFn_ofName_name (op : Libc.StartFn) : Libc.StartFn.ofName? op.name = some op := by
  cases op <;> rfl

/-- No `envp` start built-in in the start link of an F4-shaped module whose `main` is `i32()` or
`i32(i32, ptr)`. -/
theorem no_envp {m : Module} {main start : Func} (hS : StartLinkWf.Shape m)
    (hty : main.ty = StartLinkWf.tyA ∨ main.ty = StartLinkWf.tyB) :
    ((Start.linkWith m main start false).decls.toList.filterMap
      fun dc => Libc.StartFn.ofName? dc.name).contains .envp = false := by
  rw [Bool.eq_false_iff]
  intro hc
  rw [List.contains_iff_mem, List.mem_filterMap] at hc
  obtain ⟨dc, hdc, he⟩ := hc
  simp only [Start.linkWith, Array.toList_append, List.mem_append] at hdc
  rcases hdc with hdc | hdc
  · obtain ⟨g, hb, hl⟩ := hS.lib dc hdc
    have h1 := Equiv.Sim.HeapDeclF4.name_of_builtin hb
    rw [startFn_ofName_envp he] at h1
    have : g = .start .envp := (Option.some.inj h1).symm
    subst this
    rcases hl with h | h | h | h <;> cases h
  · simp only [List.mem_map] at hdc
    obtain ⟨op, hop, rfl⟩ := hdc
    have : op = .envp := by
      have := startFn_ofName_name op
      simp only [Start.startDecl] at he
      rw [this] at he; exact Option.some.inj he
    subst this
    rw [hS.startOps] at hop
    rcases hty with h | h <;> simp [h, StartLinkWf.tyA, StartLinkWf.tyB] at hop

/-- `skipOwn` past every own position is the plain shift. -/
theorem skipOwn_past {own : List Nat} {o : Nat → Nat} {i : Nat} (h : ∀ x ∈ own, x < i) :
    skipOwn own o i = o (i - own.length) := by
  unfold skipOwn
  have hc : own.contains i = false := by
    rw [Bool.eq_false_iff]; intro hc
    have := h i (List.contains_iff_mem.1 hc); omega
  rw [hc, List.filter_eq_self.2 (fun x hx => decide_eq_true (h x hx))]
  rfl

/-- Every own draw of the start link lies below the first unlinked post-initialisation index
shifted by `|startDraws|`. -/
theorem startDraws_lt {m : Module} {main start : Func} (hS : StartLinkWf.Shape m)
    (hty : main.ty = StartLinkWf.tyA ∨ main.ty = StartLinkWf.tyB) (t : Nat)
    (ht : (Cut.ofLink m (Start.linkWith m main start false)).initU - 1 ≤ t) :
    ∀ x ∈ startDraws m (Start.linkWith m main start false),
      x < t + (startDraws m (Start.linkWith m main start false)).length := by
  have henv := no_envp (start := start) hS hty
  have hg : (Start.linkWith m main start false).globals.size =
      m.globals.size + (if Start.needsErrno m then 1 else 0) := by
    simp only [Start.linkWith, hS.linkGlobals, Array.size_append]; split <;> simp
  have hf : (Start.linkWith m main start false).funcs.size = m.funcs.size + 1 := by
    simp [Start.linkWith]
  have hd : (Start.linkWith m main start false).decls.size =
      m.decls.size + (Start.startOps m main).length := by
    simp [Start.linkWith]
  have hsum : ((Start.linkWith m main start false).funcs.toList.map Func.addrCount).sum =
      (m.funcs.toList.map Func.addrCount).sum + start.addrCount := by
    simp [Start.linkWith]
  have hback : ((Start.linkWith m main start false).funcs.back?.map Func.addrCount).getD 0 =
      start.addrCount := by
    simp [Start.linkWith]
  simp only [Cut.initU, Cut.ofLink] at ht
  unfold startDraws
  simp only [henv, hg, hf, hd, hsum, hback]
  intro x hx
  simp only [List.mem_append, List.mem_range', List.mem_singleton, Bool.false_eq_true, ite_false,
    List.not_mem_nil, List.length_append, List.length_range', List.length_singleton,
    List.length_nil, or_false] at hx ⊢
  omega

theorem orcRel_ofLink : orcRel_ofLink_stmt := by
  intro p m lm file o hp hc hl
  obtain ⟨f, main, start, hmo, hlm⟩ := link_main hl
  subst hlm
  have hF6 : Equiv.Fragment.InF6fr p := hp.inF5.inF6.inF6fr
  have hS := StartLinkWf.shape_of_F6fr hF6 hc.1
  obtain ⟨f', main', hmo', -, hty⟩ := StartLinkWf.mainOf_of_F6fr hF6 hc.2
  rw [hmo] at hmo'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hmo')
  refine ⟨?_, ?_⟩
  · intro t ht
    have h := StartLinkOrc.withStart_env_skip (startOf m (Start.linkWith m main start false) file) o t
    have ht' : ¬ t < (Start.linkWith m main start false).declaredBytes := Nat.not_lt.2 ht
    simp only [startOf, ht', ite_false] at h
    simpa [Off.ofLink, startOf] using h
  · intro t ht
    show skipOwn (startDraws m (Start.linkWith m main start false)) o.int _ = _
    simp only [Off.ofLink] at ht ⊢
    rw [skipOwn_past (startDraws_lt hS hty t ht)]
    congr 1; omega

end Equiv.Whole.StartLinkRel
