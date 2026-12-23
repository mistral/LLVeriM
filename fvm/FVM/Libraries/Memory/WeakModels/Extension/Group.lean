import FVM.Libraries.Concurrency.Model.Extension.Group
import FVM.Libraries.Memory.WeakModels.Extension.Coh

/-!
# RC11 and coherence-only are extensible by a group

A group of events appended to a thread no event joins (`ExtList`,
`FVM.Libraries.Concurrency.Model.Extension.Group`) keeps RC11 and coherence-only with initial values
consistent, for a release sequence that only loops at a sink (`ExtList.snocs_pre_rc11`,
`ExtList.snocs_pre_coh`), and with no tearing too, when the access's sources are one write access
(`ExtList.snocs_pre_noTear_rc11`, `ExtList.snocs_pre_noTear_coh`) or among joint sources
(`ExtList.snocs_pre_noTearJ_rc11`, `ExtList.snocs_pre_noTearJ_coh`). These lemmas extend
`ExtList` and keep its namespace, `FVM.Concurrency`.
-/

namespace FVM.Concurrency

open FVM.Memory.WeakModels
open Graph

variable {Md X V O : Type}

section Ext

variable {init : X → V} {t : Nat}

/-- **RC11 with initial values is extensible by a group**, for a release sequence that only loops
at a sink. -/
theorem ExtList.snocs_pre_rc11 [ModeClass Md] [DecidableEq X] {rs : RE Md X V O}
    (hrs : RC11.RsLoops rs) {G : Graph Md X V O} {es : List (Lab Md X V O × Option Eid)}
    (h : ExtList init t G es) (hw : G.Wf) (hc : (RC11.splitInit init rs).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) :
    (G.snocs t es).Wf ∧ (RC11.splitInit init rs).pre (G.snocs t es) :=
  h.preserve (fun _ _ _ _ hw hc hlive hx => (RC11.snoc_pre hrs hw hc hlive hx).2) hw hc hlive

/-- **Coherence-only with initial values is extensible by a group**, for a release sequence that
only loops at a sink (`Coh.snoc_pre`). -/
theorem ExtList.snocs_pre_coh [ModeClass Md] [DecidableEq X] {rs : RE Md X V O}
    (hrs : RC11.RsLoops rs) {G : Graph Md X V O} {es : List (Lab Md X V O × Option Eid)}
    (h : ExtList init t G es) (hw : G.Wf) (hc : (Coh.splitInit init rs).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) :
    (G.snocs t es).Wf ∧ (Coh.splitInit init rs).pre (G.snocs t es) :=
  h.preserve (fun _ _ _ _ hw hc hlive hx => (Coh.snoc_pre hrs hw hc hlive hx).2) hw hc hlive

end Ext

section NoTear

variable {γ : Type} [ModeClass Md] {grp : Md → Option γ} {pos : Md → Nat} {untorn : Md → Bool}

/-- **RC11 with initial values and no tearing is extensible by an access whose sources are one
write access**, for a release sequence that only loops at a sink. -/
theorem ExtList.snocs_pre_noTear_rc11 [DecidableEq X] {init : X → V} {rs : RE Md X V O}
    (hrs : RC11.RsLoops rs) {t : Nat} {G : Graph Md X V O}
    {es : List (Lab Md X V O × Option Eid)} {a h : γ × Nat × Int}
    (hl : ExtList init t G es) (hw : G.Wf)
    (hc : ((RC11.splitInit init rs).withNoTear grp pos untorn).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) (hg : SrcReads grp pos G a h untorn)
    (hes : ∀ k (hk : k < es.length) a',
      (es[k]'hk).1.aacc grp pos ⟨t, G.len t + k⟩ untorn = some a' → a' = a)
    (hsrc : ∀ e ∈ es, ∀ w, e.2 = some w →
      G.mem w ∧ ∀ h', G.aacc grp pos w untorn = some h' → h' = h) :
    (G.snocs t es).Wf ∧ ((RC11.splitInit init rs).withNoTear grp pos untorn).pre (G.snocs t es) :=
  have h1 := hl.snocs_pre_rc11 hrs hw hc.1 hlive
  ⟨h1.1, h1.2, (noTear_snocs hl hw hc.2 hg hes hsrc).1⟩

/-- **Coherence-only with initial values and no tearing is extensible by an access whose sources
are one write access**, for a release sequence that only loops at a sink. -/
theorem ExtList.snocs_pre_noTear_coh [DecidableEq X] {init : X → V} {rs : RE Md X V O}
    (hrs : RC11.RsLoops rs) {t : Nat} {G : Graph Md X V O}
    {es : List (Lab Md X V O × Option Eid)} {a h : γ × Nat × Int}
    (hl : ExtList init t G es) (hw : G.Wf)
    (hc : ((Coh.splitInit init rs).withNoTear grp pos untorn).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) (hg : SrcReads grp pos G a h untorn)
    (hes : ∀ k (hk : k < es.length) a',
      (es[k]'hk).1.aacc grp pos ⟨t, G.len t + k⟩ untorn = some a' → a' = a)
    (hsrc : ∀ e ∈ es, ∀ w, e.2 = some w →
      G.mem w ∧ ∀ h', G.aacc grp pos w untorn = some h' → h' = h) :
    (G.snocs t es).Wf ∧ ((Coh.splitInit init rs).withNoTear grp pos untorn).pre (G.snocs t es) :=
  have h1 := hl.snocs_pre_coh hrs hw hc.1 hlive
  ⟨h1.1, h1.2, (noTear_snocs hl hw hc.2 hg hes hsrc).1⟩

end NoTear

section NoTearJ

variable {γ : Type} [ModeClass Md] {grp : Md → Option γ} {pos : Md → Nat} {untorn : Md → Bool}

/-- **RC11 with initial values and no tearing among joint sources is extensible by such an
access**, for a release sequence that only loops at a sink. -/
theorem ExtList.snocs_pre_noTearJ_rc11 [DecidableEq X] {init : X → V} {rs : RE Md X V O}
    (hrs : RC11.RsLoops rs) {t : Nat} {G : Graph Md X V O}
    {es : List (Lab Md X V O × Option Eid)} {a h : γ × Nat × Int}
    (hl : ExtList init t G es) (hw : G.Wf)
    (hc : ((RC11.splitInit init rs).withNoTearJ grp pos untorn).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) (hg : AccReads grp pos G a h untorn)
    (hes : ∀ k (hk : k < es.length) a',
      (es[k]'hk).1.aacc grp pos ⟨t, G.len t + k⟩ untorn = some a' → a' = a)
    (hsrc : ∀ e ∈ es, ∀ w, e.2 = some w →
      G.mem w ∧ ∀ h', ((G.lab w).bind fun lw => e.1.jacc grp pos w lw untorn) = some h' →
        h' = h) :
    (G.snocs t es).Wf ∧ ((RC11.splitInit init rs).withNoTearJ grp pos untorn).pre (G.snocs t es) :=
  have h1 := hl.snocs_pre_rc11 hrs hw hc.1 hlive
  ⟨h1.1, h1.2, (noTearJ_snocs hl hw hc.2 hg hes hsrc).1⟩

/-- **Coherence-only with initial values and no tearing among joint sources is extensible by such
an access**, for a release sequence that only loops at a sink. -/
theorem ExtList.snocs_pre_noTearJ_coh [DecidableEq X] {init : X → V} {rs : RE Md X V O}
    (hrs : RC11.RsLoops rs) {t : Nat} {G : Graph Md X V O}
    {es : List (Lab Md X V O × Option Eid)} {a h : γ × Nat × Int}
    (hl : ExtList init t G es) (hw : G.Wf)
    (hc : ((Coh.splitInit init rs).withNoTearJ grp pos untorn).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) (hg : AccReads grp pos G a h untorn)
    (hes : ∀ k (hk : k < es.length) a',
      (es[k]'hk).1.aacc grp pos ⟨t, G.len t + k⟩ untorn = some a' → a' = a)
    (hsrc : ∀ e ∈ es, ∀ w, e.2 = some w →
      G.mem w ∧ ∀ h', ((G.lab w).bind fun lw => e.1.jacc grp pos w lw untorn) = some h' →
        h' = h) :
    (G.snocs t es).Wf ∧ ((Coh.splitInit init rs).withNoTearJ grp pos untorn).pre (G.snocs t es) :=
  have h1 := hl.snocs_pre_coh hrs hw hc.1 hlive
  ⟨h1.1, h1.2, (noTearJ_snocs hl hw hc.2 hg hes hsrc).1⟩

end NoTearJ

end FVM.Concurrency
