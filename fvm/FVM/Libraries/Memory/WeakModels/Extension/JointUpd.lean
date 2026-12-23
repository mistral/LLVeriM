import FVM.Libraries.Concurrency.Model.Extension.JointUpd
import FVM.Libraries.Memory.WeakModels.Extension.Coh
import FVM.Libraries.Memory.WeakModels.Extension.RC11.OneThread
import FVM.Libraries.Memory.WeakModels.Extension.Group
import FVM.Libraries.Memory.WeakModels.CohFrag

/-!
# RC11 and coherence-only with update atomicity among joint sources

The joint sources of an access (`JointRel`, `FVM.Libraries.Concurrency.Model.Extension.JointUpd`)
let an update be read in two parts. RC11's relations through such updates (`RC11.comK`, `RC11.ecoJ`,
`RC11.scbJ`, `RC11.pscJ`) give `RC11.catJ`, and coherence-only's `Coh.catJ`; both with initial
values are extensible by a sink (`RC11.snoc_preJ`, `Coh.snoc_preJ`) and by a group
(`ExtList.snocs_preJ_rc11`, `ExtList.snocs_preJ_coh`), RC11 is truncation-exact
(`RC11.truncExact_initJ`), the per-access reading accepts more (`RC11.cons_acc`), and on the
coincidence fragment the two agree (`Coh.rc11J_iff_of_frag`; docs: weak memory models, "What a
binding needs of the models").

Each accepts every graph its model accepts (`RC11.cons_J`, `Coh.cons_J`), and on the graphs whose
updates all have a joint source (`JointRel.AllJoint`) no update is read in two parts, so each
accepts only those: RC11 and RC11 through such updates agree there, and so do coherence-only and
its form (`RC11.cons_iff_catJ_of_joint`, `Coh.cons_iff_catJ_of_joint`), for every reading. So a
verdict of RC11 checked against herd7 and Dat3M is one of `RC11.catJ` on a well-formed graph whose
updates all have a joint source for the reading, and on no other graph do the theorems say
anything: an update that reads no write is off the fragment at every reading, and one that reads a
plain write is off it at the per-event reading (`JointRel.event`), as in four of Dat3M's tests,
whose acquire update reads a plain write (`c_p`, `c_p_reorder`, `c_pq`, `c_pq_reorder`,
`FVM.Validations.Memory.WeakModels.LitmusSuite.Dat3M1`).
-/

namespace FVM.Concurrency

open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-! ## Graphs whose updates all have a joint source -/

omit [ModeClass Md] in
/-- **Every update has a joint source write** for the reading `J`: each update of `G` reads a
write that `J` keeps its atomicity towards (`JointRel.rel`). No update of such a graph is read in
two parts, and none reads the initial value, so the models through updates read in two parts
accept there what the models accept (`FVM.Memory.WeakModels.RC11.cons_iff_catJ_of_joint`,
`FVM.Memory.WeakModels.Coh.cons_iff_catJ_of_joint`). -/
def JointRel.AllJoint (J : JointRel Md X V O) (G : Graph Md X V O) : Prop :=
  ∀ u, G.has Lab.isU u → ∃ s, G.rf u = some s ∧ J.rel.den G s u

namespace JointRel.AllJoint

variable {J : JointRel Md X V O} {G : Graph Md X V O}

/-- **An update is one with a joint source.** -/
theorem updJ_of_isU (hj : J.AllJoint G) {u : Eid} (hu : G.has Lab.isU u) : (updJ J).den G u u :=
  let ⟨_, hl, hU⟩ := hu
  let ⟨_, hs, hr⟩ := hj u hu
  den_updJ_of hs hl hU hr

/-- **An update whose source is read in two parts also has a joint source**, so it is read
whole. -/
theorem updJ_of_updN (hj : J.AllJoint G) {a b : Eid} (h : (updN J).den G a b) :
    (updJ J).den G a b := by
  obtain ⟨rfl, hu⟩ := den_filt.mp h.1
  exact hj.updJ_of_isU hu

omit [ModeClass Md] in
/-- **No update reads the initial value.** -/
theorem not_frNone (hj : J.AllJoint G) {u w : Eid} (hu : G.has Lab.isU u) : ¬ G.frNone u w :=
  fun h => by
    obtain ⟨_, hs, -⟩ := hj u hu
    rw [h.2.1] at hs; cases hs

/-- **Reads-from into an update's read part is reads-from into an event read whole.** -/
theorem rfK_of_rfU (hj : J.AllJoint G) {a b : Eid} (h : (rfU J).den G a b) : (rfK J).den G a b :=
  let ⟨m, hrf, hu⟩ := h
  ⟨m, hrf, .inr (hj.updJ_of_updN hu)⟩

/-- **The from-reads of an update read in two parts are kept whole**, the update having a joint
source. -/
theorem frK_of_frU (hj : J.AllJoint G) {a b : Eid} (h : (frU J).den G a b) : (frK J).den G a b := by
  rcases h with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
  · exact .inl ⟨m, .inr (hj.updJ_of_updN hm), h⟩
  · obtain ⟨rfl, hu⟩ := den_filt.mp hm
    exact absurd h (hj.not_frNone hu)

/-- **Every from-read is kept whole** (`fr_kinds`, `frNone_kinds`, `frK_of_frU`). -/
theorem frK_of_frAll (hW : G.Wf) (hj : J.AllJoint G) {a b : Eid}
    (h : (frAll : RE Md X V O).den G a b) : (frK J).den G a b := by
  rcases h with h | h
  · rcases fr_kinds (J := J) hW h with h | h
    · exact h
    · exact hj.frK_of_frU h
  · rcases frNone_kinds (J := J) h with h | h
    · exact h
    · exact hj.frK_of_frU h

end JointRel.AllJoint

end FVM.Concurrency

namespace FVM.Memory.WeakModels

open FVM.Concurrency
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-! ## RC11 through updates read in two parts -/

namespace RC11

section Defs

variable [DecidableEq X] {γ : Type} [DecidableEq γ] (grp : Md → Option γ) (pos : Md → Nat)

/-- **A step of extended coherence that passes no update read in two parts** from its write part
to its read part: reads-from into an event read whole, coherence, the from-reads kept whole, and
reads-from into the read part of such an update followed by its from-reads. -/
def comK (J : JointRel Md X V O := .event) : RE Md X V O :=
  union (rfK J) (union co (union (frK J) (seq (rfU J) (frU J))))

/-- **Extended coherence through updates read in two parts**: steps of `comK`, possibly started
by the from-reads of such an update (leaving its read part) and ended by reads-from into one
(entering its read part). -/
def ecoJ (J : JointRel Md X V O := .event) : RE Md X V O :=
  union (plus (comK J)) (union (seq (frU J) (star (comK J))) (union (seq (star (comK J)) (rfU J))
    (seq (frU J) (seq (star (comK J)) (rfU J)))))

/-- **The SC-before order through updates read in two parts**: RC11's (`scb`), the from-reads of
such an update, which must be sequentially consistent, only after an edge into its read part. -/
def scbJ (rs : RE Md X V O) (J : JointRel Md X V O := .event) : RE Md X V O :=
  union po (union (seq pol (seq (hb rs) pol)) (union (inter (hb rs) loc) (union co (union (frK J)
    (seq (union (poR grp pos) (union (seq pol (seq (hb rs) pol)) (inter (hb rs) loc)))
      (seq esc (frU J)))))))

/-- **The partial SC order through updates read in two parts**: RC11's (`psc`) over `scbJ` and
`ecoJ`; after a sequentially consistent fence and happens-before, the from-reads of such an update
may follow, as they enter its read part. Like `psc`, it lacks C++20's rule for sequentially
consistent fences (docs: weak memory models, "Known wrong answers of this release"). -/
def pscJ (rs : RE Md X V O) (J : JointRel Md X V O := .event) : RE Md X V O :=
  union (seq (union esc (seq fsc (opt (hb rs)))) (seq (scbJ grp pos rs J) (union esc
    (seq (opt (hb rs)) fsc))))
  (union (seq fsc (seq (hb rs) (seq (frU J) (union esc (seq (opt (hb rs)) fsc)))))
    (seq fsc (seq (union (hb rs) (seq (hb rs) (seq (ecoJ J) (hb rs)))) fsc)))

/-- RC11's coherence axioms through updates read in two parts: coherence (`irrefl (hb ; ecoJ?)`),
`irrefl (updJ ; ecoJ)` (RC11's `irrefl ([U] ; eco)`, at the updates with a joint source),
atomicity among joint sources (`irrefl atomicityJ`), and SC (`acyclic pscJ`). -/
def cohAxsJ (rs : RE Md X V O) (J : JointRel Md X V O := .event) : List (Ax Md X V O) :=
  [.irrefl (seq (hb rs) (opt (ecoJ J))), .irrefl (seq (updJ J) (ecoJ J)), .irrefl (atomicityJ J),
    .acyclic (pscJ grp pos rs J)]

/-- **RC11 with update atomicity among the joint sources of `J`**, over a release sequence
`rs`. -/
def catJ (rs : RE Md X V O) (J : JointRel Md X V O := .event) : Cat Md X V O where
  axs := cohAxsJ grp pos rs J ++ [.acyclic (union po rf), Cat.causalAx]
  hb := hb rs

/-- RC11 with update atomicity among the joint sources of `J`, on memories that start at
`init`. -/
abbrev splitInitJ (init : X → V) (rs : RE Md X V O) (J : JointRel Md X V O := .event) :
    SplitModel Md X V O :=
  (SplitModel.ofCat .anyValue (catJ grp pos rs J) trueFin).withInit init

end Defs

variable [DecidableEq X] {γ : Type} [DecidableEq γ] (grp : Md → Option γ) (pos : Md → Nat)
  {J : JointRel Md X V O}

instance porfAcyclicJ (src : Sourceless) (rs : RE Md X V O) :
    ((catJ grp pos rs J).toModel src).PorfAcyclic :=
  Cat.porfAcyclic_of src (catJ grp pos rs J) (union po rf) (by simp [catJ]) (by simp [catJ])
    fun _ _ =>
    porf_sub (fun _ _ h => .inl (den_po ▸ h)) fun _ _ h => .inr h

theorem truncExact_initJ (init : X → V) (rs : RE Md X V O) :
    (splitInitJ grp pos init rs J).TruncExact :=
  (SplitModel.truncExact_ofCat .anyValue (catJ grp pos rs J)).withInit init

variable {grp pos} {G : Graph Md X V O}

omit [DecidableEq X] in
/-- **Every communication edge is a step of extended coherence through updates read in two
parts**: one of `comK`, or a from-read leaving an update's read part, or a reads-from entering
it. -/
theorem com_sub_ecoJ (hW : G.Wf) {a b : Eid} (h : (com : RE Md X V O).den G a b) :
    (ecoJ J).den G a b := by
  have hma : G.mem a := by
    rcases h with h | h | h | h
    · exact (mem_of_rf hW h).2
    · exact mem_of_isW (hW.co_dom a b h).1
    · obtain ⟨-, s, hs, -⟩ := h; exact mem_of_has (hW.rf_dom a s hs).1
    · obtain ⟨-, -, h1, -⟩ := h; exact mem_of_has h1
  have hmb : G.mem b := by
    rcases h with h | h | h | h
    · exact (mem_of_rf hW h).1
    · exact mem_of_isW (hW.co_dom a b h).2.1
    · obtain ⟨-, s, -, hco⟩ := h; exact mem_of_isW (hW.co_dom s b hco).2.1
    · obtain ⟨-, -, -, h1, -⟩ := h; exact mem_of_has h1
  have frU_eco : (frU J).den G a b → (ecoJ J).den G a b := fun h =>
    .inr (.inl ⟨b, h, .inl (den_id.mpr ⟨rfl, hmb⟩)⟩)
  rcases h with h | h | h | h
  · rcases rf_kinds (J := J) hW h with h | h
    · exact .inl (.single (.inl h))
    · exact .inr (.inr (.inl ⟨a, .inl (den_id.mpr ⟨rfl, hma⟩), h⟩))
  · exact .inl (.single (.inr (.inl h)))
  · rcases fr_kinds (J := J) hW h with h | h
    · exact .inl (.single (.inr (.inr (.inl h))))
    · exact frU_eco h
  · rcases frNone_kinds (J := J) h with h | h
    · exact .inl (.single (.inr (.inr (.inl h))))
    · exact frU_eco h

omit [DecidableEq X] in
/-- **Its coherence axiom forbids `po ; com` two-cycles**: program order is inside happens-before
and communication inside extended coherence through updates read in two parts. -/
theorem noPoComJ {rs : RE Md X V O} (hW : G.Wf)
    (hirr : Irrefl ((seq (hb rs) (opt (ecoJ J)) : RE Md X V O).den G)) : G.NoPoCom :=
  fun a b hab hba => hirr a ⟨b, po_sub_hb rs a b hab, .inr (com_sub_ecoJ hW hba)⟩

/-- Its coherence axiom, from a consistent graph. -/
theorem irrefl_hb_ecoJ {rs : RE Md X V O} {src : Sourceless}
    (hc : (catJ grp pos rs J).cons src G) :
    Irrefl ((seq (hb rs) (opt (ecoJ J)) : RE Md X V O).den G) :=
  hc.2.2 (.irrefl _) (by simp [catJ, cohAxsJ])

omit [DecidableEq X] in
/-- A step of `comK` is one or two steps of communication. -/
theorem comK_sub {a b : Eid} (h : (comK J).den G a b) :
    Relation.TransGen ((com : RE Md X V O).den G) a b := by
  rcases h with h | h | h | ⟨m, h1, h2⟩
  · exact .single (.inl (rfK_sub h))
  · exact .single (.inr (.inl h))
  · exact .single (.inr (.inr (frK_sub h)))
  · exact .tail (.single (.inl (rfU_sub h1))) (.inr (.inr (frU_sub h2)))

omit [DecidableEq X] in
/-- **Extended coherence through updates read in two parts is inside extended coherence.** -/
theorem ecoJ_sub {a b : Eid} (h : (ecoJ J).den G a b) : (eco : RE Md X V O).den G a b := by
  have hK : ∀ {x y : Eid}, (plus (comK J)).den G x y →
      Relation.TransGen ((com : RE Md X V O).den G) x y :=
    fun h => transGen_flatten (transGen_mono (fun _ _ => comK_sub) h)
  have hS : ∀ {x y : Eid}, (star (comK J)).den G x y →
      x = y ∨ Relation.TransGen ((com : RE Md X V O).den G) x y :=
    fun h => h.elim (fun h => .inl (den_id.mp h).1) (fun h => .inr (hK h))
  have hF : ∀ {x y : Eid}, (frU J).den G x y →
      Relation.TransGen ((com : RE Md X V O).den G) x y :=
    fun h => .single (.inr (.inr (frU_sub h)))
  have hR : ∀ {x y : Eid}, (rfU J).den G x y →
      Relation.TransGen ((com : RE Md X V O).den G) x y :=
    fun h => .single (.inl (rfU_sub h))
  show Relation.TransGen _ a b
  rcases h with h | ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩ | ⟨m, h1, n, h2, h3⟩
  · exact hK h
  · rcases hS h2 with rfl | h2
    · exact hF h1
    · exact (hF h1).trans h2
  · rcases hS h1 with rfl | h1
    · exact hR h2
    · exact h1.trans (hR h2)
  · rcases hS h2 with rfl | h2
    · exact (hF h1).trans (hR h3)
    · exact ((hF h1).trans h2).trans (hR h3)

/-- **The partial SC order through updates read in two parts is inside RC11's**, a step or two:
the from-reads of an update read in two parts after an edge into its read part are two steps of
RC11's, the update being sequentially consistent. -/
theorem pscJ_sub {rs : RE Md X V O} {a b : Eid} (h : (pscJ grp pos rs J).den G a b) :
    Relation.TransGen ((psc rs : RE Md X V O).den G) a b := by
  rcases h with ⟨m, hs, n, h, he⟩ | ⟨f, hf, m, hh, n, h, he⟩ | ⟨f, hf, m, h, hf'⟩
  · rcases h with h | h | h | h | h | ⟨u, hin, u', hesc, h⟩
    · exact .single (.inl ⟨m, hs, n, .inl h, he⟩)
    · exact .single (.inl ⟨m, hs, n, .inr (.inl h), he⟩)
    · exact .single (.inl ⟨m, hs, n, .inr (.inr (.inl h)), he⟩)
    · exact .single (.inl ⟨m, hs, n, .inr (.inr (.inr (.inl h))), he⟩)
    · exact .single (.inl ⟨m, hs, n, .inr (.inr (.inr (.inr (frK_sub h)))), he⟩)
    · obtain ⟨rfl, -⟩ := den_filt.mp hesc
      have hin' : (scb rs : RE Md X V O).den G m u := by
        rcases hin with h | h | h
        · exact .inl h.1
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
      exact .tail (.single (.inl ⟨m, hs, u, hin', .inl hesc⟩))
        (.inl ⟨u, .inl hesc, n, .inr (.inr (.inr (.inr (frU_sub h)))), he⟩)
  · exact .single (.inl ⟨m, .inr ⟨f, hf, .inr hh⟩, n, .inr (.inr (.inr (.inr (frU_sub h)))), he⟩)
  · refine .single (.inr ⟨f, hf, m, ?_, hf'⟩)
    rcases h with h | ⟨p, h1, q, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨p, h1, q, ecoJ_sub h2, h3⟩

/-- **RC11's coherence axioms through updates read in two parts hold where RC11's hold**, for every
reading: extended coherence, the SC order and atomicity through such updates are inside RC11's
(`ecoJ_sub`, `pscJ_sub`, `atomicityJ_sub`). -/
theorem cohAxsJ_of_cohAxs {rs : RE Md X V O} (hax : ∀ ax ∈ cohAxs rs, ax.holds G) :
    ∀ ax ∈ cohAxsJ grp pos rs J, ax.holds G := by
  intro ax hm
  simp only [cohAxsJ, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · intro a ⟨m, h1, h2⟩
    refine hax (.irrefl (seq (hb rs) (opt eco))) (by simp [cohAxs]) a ⟨m, h1, ?_⟩
    rcases h2 with h2 | h2
    · exact .inl h2
    · exact .inr (ecoJ_sub h2)
  · intro a ⟨m, h1, h2⟩
    exact hax (.irrefl (seq (filt Lab.isU) eco)) (by simp [cohAxs]) a ⟨m, h1.1, ecoJ_sub h2⟩
  · exact fun a ha => hax (.irrefl atomicity) (by simp [cohAxs]) a (atomicityJ_sub ha)
  · exact fun a ha => hax (.acyclic (psc rs)) (by simp [cohAxs]) a
      (transGen_flatten (transGen_mono (fun _ _ => pscJ_sub) ha))

/-- **RC11 with update atomicity among joint sources accepts every graph RC11 accepts**, for every
reading (`cohAxsJ_of_cohAxs`). So a binding to it judges consistent every run a binding to RC11
does, and reports no less. -/
theorem cons_J {rs : RE Md X V O} {src : Sourceless} (h : (cat rs).cons src G) :
    (catJ grp pos rs J).cons src G := by
  refine ⟨h.1, h.2.1, fun ax hm => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact cohAxsJ_of_cohAxs (fun ax hm => h.2.2 ax (List.mem_append_left _ hm)) ax hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact h.2.2 (.acyclic (union po rf)) (by simp [cat])
    · exact h.2.2 Cat.causalAx (by simp [cat])

/-- **And so do the split forms**, on memories that start at `init`. -/
theorem pre_J {init : X → V} {rs : RE Md X V O} (h : (splitInit init rs).pre G) :
    (splitInitJ grp pos init rs J).pre G :=
  ⟨cons_J h.1, h.2⟩

/-! ### Where every update has a joint source

On a graph whose updates all have a joint source (`JointRel.AllJoint`), no update is read in two
parts: every communication edge is a step of `comK`, so extended coherence, the SC-before order and
the partial SC order are inside their forms through such updates, and an update's atomicity is
atomicity among joint sources. -/

omit [DecidableEq X] in
/-- **Every communication edge is a step of `comK`** where every update has a joint source. -/
theorem comK_of_com (hW : G.Wf) (hj : J.AllJoint G) {a b : Eid}
    (h : (com : RE Md X V O).den G a b) : (comK J).den G a b := by
  rcases h with h | h | h
  · rcases rf_kinds (J := J) hW h with h | h
    · exact .inl h
    · exact .inl (hj.rfK_of_rfU h)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (hj.frK_of_frAll hW h)))

omit [DecidableEq X] in
/-- **Extended coherence is a path of `comK`** where every update has a joint source. -/
theorem plus_comK_of_eco (hW : G.Wf) (hj : J.AllJoint G) {a b : Eid}
    (h : (eco : RE Md X V O).den G a b) : (plus (comK J)).den G a b :=
  transGen_mono (fun _ _ => comK_of_com hW hj) h

/-- **The SC-before order is inside its form through updates read in two parts** where every
update has a joint source: its from-reads are kept whole. -/
theorem scbJ_of_scb {rs : RE Md X V O} (hW : G.Wf) (hj : J.AllJoint G) {a b : Eid}
    (h : (scb rs).den G a b) : (scbJ grp pos rs J).den G a b := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl (hj.frK_of_frAll hW h)))))

/-- **The partial SC order is inside its form through updates read in two parts** where every
update has a joint source (`scbJ_of_scb`, `plus_comK_of_eco`). -/
theorem pscJ_of_psc {rs : RE Md X V O} (hW : G.Wf) (hj : J.AllJoint G) {a b : Eid}
    (h : (psc rs).den G a b) : (pscJ grp pos rs J).den G a b := by
  rcases h with ⟨m, hs, n, h, he⟩ | ⟨f, hf, m, h, hf'⟩
  · exact .inl ⟨m, hs, n, scbJ_of_scb hW hj h, he⟩
  · refine .inr (.inr ⟨f, hf, m, ?_, hf'⟩)
    rcases h with h | ⟨p, h1, q, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨p, h1, q, .inl (plus_comK_of_eco hW hj h2), h3⟩

/-- **RC11's coherence axioms hold where their forms through updates read in two parts hold**, on
a graph whose updates all have a joint source: the converse of `cohAxsJ_of_cohAxs` there. Each
update is one with a joint source (`JointRel.AllJoint.updJ_of_isU`) and reads a write, so its
from-reads are those of `atomicityJ`. -/
theorem cohAxs_of_cohAxsJ {rs : RE Md X V O} (hW : G.Wf) (hj : J.AllJoint G)
    (hax : ∀ ax ∈ cohAxsJ grp pos rs J, ax.holds G) : ∀ ax ∈ cohAxs rs, ax.holds G := by
  intro ax hm
  simp only [cohAxs, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · intro a ⟨m, h1, h2⟩
    refine hax (.irrefl (seq (hb rs) (opt (ecoJ J)))) (by simp [cohAxsJ]) a ⟨m, h1, ?_⟩
    rcases h2 with h2 | h2
    · exact .inl h2
    · exact .inr (.inl (plus_comK_of_eco hW hj h2))
  · intro a ⟨m, h1, h2⟩
    obtain ⟨hma, hu⟩ := den_filt.mp h1
    subst hma
    exact hax (.irrefl (seq (updJ J) (ecoJ J))) (by simp [cohAxsJ]) a
      ⟨a, hj.updJ_of_isU hu, .inl (plus_comK_of_eco hW hj h2)⟩
  · intro a ⟨m, h1, n, h2, h3⟩
    obtain ⟨hma, hu⟩ := den_filt.mp h1
    subst hma
    rcases h2 with h2 | h2
    · exact hax (.irrefl (atomicityJ J)) (by simp [cohAxsJ]) a ⟨a, hj.updJ_of_isU hu, n, h2, h3⟩
    · exact hj.not_frNone hu h2
  · exact fun a ha => hax (.acyclic (pscJ grp pos rs J)) (by simp [cohAxsJ]) a
      (transGen_mono (fun _ _ => pscJ_of_psc hW hj) ha)

/-- **Where every update has a joint source, RC11 through updates read in two parts accepts only
graphs RC11 accepts** (`cohAxs_of_cohAxsJ`); the other two axioms and happens-before are RC11's. -/
theorem cons_of_catJ {rs : RE Md X V O} {src : Sourceless} (hW : G.Wf) (hj : J.AllJoint G)
    (h : (catJ grp pos rs J).cons src G) : (cat rs).cons src G := by
  refine ⟨h.1, h.2.1, fun ax hm => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact cohAxs_of_cohAxsJ hW hj (fun ax hm => h.2.2 ax (List.mem_append_left _ hm)) ax hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact h.2.2 (.acyclic (union po rf)) (by simp [catJ])
    · exact h.2.2 Cat.causalAx (by simp [catJ])

/-- **Where every update has a joint source, RC11 and RC11 through updates read in two parts
accept the same graphs**, for every reading (`cons_J`, `cons_of_catJ`). So on such graphs a
verdict of RC11, checked against herd7 or Dat3M, is one of RC11 with update atomicity among joint
sources. Off them the two may differ: an update whose source is not joint, or that reads no write,
is read in two parts, and the theorem says nothing there. -/
theorem cons_iff_catJ_of_joint {rs : RE Md X V O} {src : Sourceless} (hW : G.Wf)
    (hj : J.AllJoint G) : (cat rs).cons src G ↔ (catJ grp pos rs J).cons src G :=
  ⟨cons_J, cons_of_catJ hW hj⟩

/-! ### Fewer joint sources, more graphs -/

section Mono
variable {J' : JointRel Md X V O}

omit [DecidableEq X] in
/-- A step of `comK` for a reading `J'` whose joint sources are among `J`'s is one or two steps of
`J`'s. -/
theorem comK_mono (hW : G.Wf) (hJ : ∀ s r, G.rfE s r → J'.rel.den G s r → J.rel.den G s r)
    {a b : Eid} (h : (comK J').den G a b) : Relation.TransGen ((comK J).den G) a b := by
  rcases h with h | h | h | ⟨m, h1, h2⟩
  · exact .single (.inl (rfK_mono hJ h))
  · exact .single (.inr (.inl h))
  · exact .single (.inr (.inr (.inl (frK_mono hJ h))))
  · obtain ⟨m', hrf, hu⟩ := h1
    obtain ⟨rfl, -⟩ := den_id.mp hu.2.1
    rcases updN_split (J := J) hW hu with hu' | hu'
    · exact .tail (.single (.inl ⟨_, hrf, .inr hu'⟩)) (.inr (.inr (.inl (frK_of_frU hu' h2))))
    · exact .single (.inr (.inr (.inr ⟨_, ⟨_, hrf, hu'⟩, frU_of_frU hu' h2⟩)))

omit [DecidableEq X] in
theorem plus_comK_mono (hW : G.Wf) (hJ : ∀ s r, G.rfE s r → J'.rel.den G s r → J.rel.den G s r)
    {a b : Eid} (h : (plus (comK J')).den G a b) : (plus (comK J)).den G a b :=
  transGen_flatten (transGen_mono (fun _ _ => comK_mono hW hJ) h)

omit [DecidableEq X] in
theorem star_comK_mono (hW : G.Wf) (hJ : ∀ s r, G.rfE s r → J'.rel.den G s r → J.rel.den G s r)
    {a b : Eid} (h : (star (comK J')).den G a b) : (star (comK J)).den G a b := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (plus_comK_mono hW hJ h)

omit [DecidableEq X] in
/-- A step of `comK` before a path of them is a path. -/
theorem plus_of_comK_star {a m b : Eid} (h1 : (comK J).den G a m) (h2 : (star (comK J)).den G m b) :
    (plus (comK J)).den G a b := by
  rcases h2 with h2 | h2
  · obtain ⟨rfl, -⟩ := den_id.mp h2
    exact .single h1
  · exact (Relation.TransGen.single h1).trans h2

omit [DecidableEq X] in
/-- A path of `comK` before a step of it is a path. -/
theorem plus_of_star_comK {a m b : Eid} (h1 : (star (comK J)).den G a m) (h2 : (comK J).den G m b) :
    (plus (comK J)).den G a b := by
  rcases h1 with h1 | h1
  · obtain ⟨rfl, -⟩ := den_id.mp h1
    exact .single h2
  · exact .tail h1 h2

omit [DecidableEq X] in
/-- **Extended coherence through updates read in two parts shrinks with the joint sources**: for a
reading `J'` whose joint sources are among `J`'s, it is inside `J`'s. -/
theorem ecoJ_mono (hW : G.Wf) (hJ : ∀ s r, G.rfE s r → J'.rel.den G s r → J.rel.den G s r)
    {a b : Eid} (h : (ecoJ J').den G a b) : (ecoJ J).den G a b := by
  have hS : ∀ {x y : Eid}, (star (comK J')).den G x y → (star (comK J)).den G x y :=
    fun h => star_comK_mono hW hJ h
  rcases h with h | ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩ | ⟨m, h1, n, h2, h3⟩
  · exact .inl (plus_comK_mono hW hJ h)
  · rcases frU_split (J := J) hW h1 with h1 | h1
    · exact .inl (plus_of_comK_star (.inr (.inr (.inl h1))) (hS h2))
    · exact .inr (.inl ⟨m, h1, hS h2⟩)
  · rcases rfU_split (J := J) hW h2 with h2 | h2
    · exact .inl (plus_of_star_comK (hS h1) (.inl h2))
    · exact .inr (.inr (.inl ⟨m, hS h1, h2⟩))
  · rcases frU_split (J := J) hW h1 with h1 | h1 <;> rcases rfU_split (J := J) hW h3 with h3 | h3
    · exact .inl (plus_of_star_comK (.inr (plus_of_comK_star (.inr (.inr (.inl h1))) (hS h2)))
        (.inl h3))
    · exact .inr (.inr (.inl ⟨n, .inr (plus_of_comK_star (.inr (.inr (.inl h1))) (hS h2)), h3⟩))
    · exact .inr (.inl ⟨m, h1, .inr (plus_of_star_comK (hS h2) (.inl h3))⟩)
    · exact .inr (.inr (.inr ⟨m, h1, n, hS h2, h3⟩))

/-- **The partial SC order shrinks with the joint sources**, up to a step: for a reading `J'`
whose joint sources are among `J`'s, a step of it is one or two of `J`'s, the update between them
being sequentially consistent. -/
theorem pscJ_mono {rs : RE Md X V O} (hW : G.Wf)
    (hJ : ∀ s r, G.rfE s r → J'.rel.den G s r → J.rel.den G s r) {a b : Eid}
    (h : (pscJ grp pos rs J').den G a b) : Relation.TransGen ((pscJ grp pos rs J).den G) a b := by
  rcases h with ⟨m, hs, n, h, he⟩ | ⟨f, hf, m, hh, n, h, he⟩ | ⟨f, hf, m, h, hf'⟩
  · rcases h with h | h | h | h | h | ⟨u, hin, u', hesc, h⟩
    · exact .single (.inl ⟨m, hs, n, .inl h, he⟩)
    · exact .single (.inl ⟨m, hs, n, .inr (.inl h), he⟩)
    · exact .single (.inl ⟨m, hs, n, .inr (.inr (.inl h)), he⟩)
    · exact .single (.inl ⟨m, hs, n, .inr (.inr (.inr (.inl h))), he⟩)
    · exact .single (.inl ⟨m, hs, n, .inr (.inr (.inr (.inr (.inl (frK_mono hJ h))))), he⟩)
    · obtain ⟨rfl, -⟩ := den_filt.mp hesc
      rcases frU_split (J := J) hW h with h | h
      · have hin' : (scbJ grp pos rs J).den G m u := by
          rcases hin with h | h | h
          · exact .inl h.1
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
        exact .tail (.single (.inl ⟨m, hs, u, hin', .inl hesc⟩))
          (.inl ⟨u, .inl hesc, n, .inr (.inr (.inr (.inr (.inl h)))), he⟩)
      · exact .single (.inl ⟨m, hs, n, .inr (.inr (.inr (.inr (.inr ⟨u, hin, u, hesc, h⟩)))), he⟩)
  · rcases frU_split (J := J) hW h with h | h
    · exact .single (.inl ⟨m, .inr ⟨f, hf, .inr hh⟩, n, .inr (.inr (.inr (.inr (.inl h)))), he⟩)
    · exact .single (.inr (.inl ⟨f, hf, m, hh, n, h, he⟩))
  · refine .single (.inr (.inr ⟨f, hf, m, ?_, hf'⟩))
    rcases h with h | ⟨p, h1, q, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨p, h1, q, ecoJ_mono hW hJ h2, h3⟩

/-- **Fewer joint sources, more graphs, for the coherence axioms**: those of a reading `J'` hold
where those of `J` hold, when every joint source of `J'` is one of `J`'s. -/
theorem cohAxsJ_mono {rs : RE Md X V O} (hW : G.Wf)
    (hJ : ∀ s r, G.rfE s r → J'.rel.den G s r → J.rel.den G s r)
    (hax : ∀ ax ∈ cohAxsJ grp pos rs J, ax.holds G) :
    ∀ ax ∈ cohAxsJ grp pos rs J', ax.holds G := by
  intro ax hm
  simp only [cohAxsJ, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · intro a ⟨m, h1, h2⟩
    refine hax (.irrefl (seq (hb rs) (opt (ecoJ J)))) (by simp [cohAxsJ]) a ⟨m, h1, ?_⟩
    rcases h2 with h2 | h2
    · exact .inl h2
    · exact .inr (ecoJ_mono hW hJ h2)
  · intro a ⟨m, h1, h2⟩
    exact hax (.irrefl (seq (updJ J) (ecoJ J))) (by simp [cohAxsJ]) a
      ⟨m, updJ_mono hJ h1, ecoJ_mono hW hJ h2⟩
  · exact fun a ha => hax (.irrefl (atomicityJ J)) (by simp [cohAxsJ]) a
      (atomicityJ_mono hJ ha)
  · exact fun a ha => hax (.acyclic (pscJ grp pos rs J)) (by simp [cohAxsJ]) a
      (transGen_flatten (transGen_mono (fun _ _ => pscJ_mono hW hJ) ha))

/-- **Fewer joint sources, more graphs**: RC11 with update atomicity among the joint sources of a
reading `J'` accepts every graph it accepts among those of `J`, when every joint source of `J'`
is one of `J`'s. -/
theorem cons_mono {rs : RE Md X V O} {src : Sourceless} (hW : G.Wf)
    (hJ : ∀ s r, G.rfE s r → J'.rel.den G s r → J.rel.den G s r)
    (h : (catJ grp pos rs J).cons src G) : (catJ grp pos rs J').cons src G := by
  refine ⟨h.1, h.2.1, fun ax hm => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact cohAxsJ_mono hW hJ (fun ax hm => h.2.2 ax (List.mem_append_left _ hm)) ax hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact h.2.2 (.acyclic (union po rf)) (by simp [catJ])
    · exact h.2.2 Cat.causalAx (by simp [catJ])

end Mono

section Leaves
variable {G' : Graph Md X V O} {e : Eid} {rs : RE Md X V O}

omit [DecidableEq X] in
theorem leaves_comK (hJ : J.LeavesAt G' e) : (comK J).Leaves G' e .sink :=
  .union (.seqS .rf (.union (leaves_filt _) (leaves_updJ hJ)))
    (.union .co (.union (leaves_frK hJ)
      (.seqS (.seqS .rf (leaves_updN hJ)) (.loop (leaves_frU hJ)))))

omit [DecidableEq X] in
theorem leaves_ecoJ (hJ : J.LeavesAt G' e) : (ecoJ J).Leaves G' e .sink :=
  have hrfU : (rfU J).Leaves G' e .sink := .seqS .rf (leaves_updN hJ)
  .union (.plusS (leaves_comK hJ))
    (.union (.seqS (leaves_frU hJ) (leaves_star (.loop (leaves_comK hJ))))
    (.union (.seqLS (leaves_star (.loop (leaves_comK hJ))) hrfU)
      (.seqS (leaves_frU hJ) (.loop (.seqLS (leaves_star (.loop (leaves_comK hJ))) hrfU)))))

theorem scbJ_leaves (h : PoSink G' e) (hrs : rs.Leaves G' e .loop) (hJ : J.LeavesAt G' e) :
    (scbJ grp pos rs J).Leaves G' e .sink :=
  have hh := hb_leaves h hrs
  have hpol : (pol : RE Md X V O).Leaves G' e .sink := .interL h.po (leaves_stat _)
  have hphp : (seq pol (seq (hb rs) pol) : RE Md X V O).Leaves G' e .sink :=
    .seqS hpol (.loop (.seqS hh (.loop hpol)))
  .union h.po (.union hphp (.union (.interL hh (leaves_stat _)) (.union .co (.union (leaves_frK hJ)
    (.seqS (.union (.interL h.po (leaves_stat _)) (.union hphp (.interL hh (leaves_stat _))))
      (.loop (.seqLS (leaves_filt _) (leaves_frU hJ))))))))

theorem pscJ_leaves (h : PoSink G' e) (hrs : rs.Leaves G' e .loop) (hJ : J.LeavesAt G' e) :
    (pscJ grp pos rs J).Leaves G' e .sink :=
  have hh := hb_leaves h hrs
  have hend : (union esc (seq (opt (hb rs)) fsc) : RE Md X V O).Leaves G' e .loop :=
    .union (leaves_filt _) (.seqL (leaves_opt (.loop hh)) (leaves_filt _))
  .union
    (.seqLS (.union (leaves_filt _) (.seqL (leaves_filt _) (leaves_opt (.loop hh))))
      (.seqS (scbJ_leaves h hrs hJ) hend))
    (.union (.seqLS (leaves_filt _) (.seqS hh (.loop (.seqS (leaves_frU hJ) hend))))
      (.seqLS (leaves_filt _) (.seqS (.union hh (.seqS hh (.loop (.seqS (leaves_ecoJ hJ)
        (.loop hh))))) (leaves_filt _))))

/-- **Its coherence axioms are sinks** where program order is, when the release sequence only
loops and the reading is bounded there. -/
theorem cohAxsJ_leaves (h : PoSink G' e) (hrs : rs.Leaves G' e .loop) (hJ : J.LeavesAt G' e) :
    ∀ ax ∈ cohAxsJ grp pos rs J, ax.Leaves G' e := by
  intro ax hm
  simp only [cohAxsJ, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact .seqS (hb_leaves h hrs) (leaves_opt (.loop (leaves_ecoJ hJ)))
  · exact .seqLS (leaves_updJ hJ) (leaves_ecoJ hJ)
  · exact leaves_atomicityJ hJ
  · exact pscJ_leaves h hrs hJ

/-- **Its axioms are sinks** where program order is, when the release sequence only loops and the
reading is bounded there. -/
theorem axs_leavesJ (h : PoSink G' e) (hrs : rs.Leaves G' e .loop) (hJ : J.LeavesAt G' e) :
    ∀ ax ∈ (catJ grp pos rs J).axs, ax.Leaves G' e := by
  intro ax hm
  rcases List.mem_append.mp hm with hm | hm
  · exact cohAxsJ_leaves h hrs hJ ax hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .union h.po .rf
    · exact Cat.causalAx_leaves h.po h.not_cau

end Leaves

variable {init : X → V} {t : Nat} {l : Lab Md X V O} {x : X} {src : Option Eid}

/-- **RC11 with update atomicity among joint sources is extensible** as RC11 is (`snoc_pre`), for
a release sequence that only loops at a sink and a reading bounded at a sink (the per-event one
by default). -/
theorem snoc_preJ {rs : RE Md X V O} (hrs : RsLoops rs) (hw : G.Wf)
    (hc : (splitInitJ grp pos init rs J).pre G) (hlive : ∀ a, G.lab a ≠ some (.join t))
    (h : ExtOk init G l x src) (hJ : J.Bounded := by exact JointRel.event_bounded) :
    (G.snoc t l src).Wf ∧ (splitInitJ grp pos init rs J).pre (G.snoc t l src) := by
  have hp := poSink_snoc hlive h
  exact ⟨wf_snoc hw h,
    Cat.cons_of_sink (newSink_snoc hw h) (axs_leavesJ hp (hrs _ _ hp) (hJ _ _ hp))
    (valOk_snoc hw hc.1.1 h) trivial hc.1, initVal_snoc hc.2 h⟩

end RC11

end FVM.Memory.WeakModels

namespace FVM.Concurrency

open FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-- **RC11 with update atomicity among joint sources is extensible by a group**, for a release
sequence that only loops at a sink and a reading bounded at a sink. -/
theorem ExtList.snocs_preJ_rc11 [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ}
    {pos : Md → Nat} {J : JointRel Md X V O} {init : X → V} {t : Nat} {rs : RE Md X V O}
    (hrs : RC11.RsLoops rs)
    {G : Graph Md X V O} {es : List (Lab Md X V O × Option Eid)} (h : ExtList init t G es)
    (hw : G.Wf) (hc : (RC11.splitInitJ grp pos init rs J).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) (hJ : J.Bounded := by exact JointRel.event_bounded) :
    (G.snocs t es).Wf ∧ (RC11.splitInitJ grp pos init rs J).pre (G.snocs t es) :=
  h.preserve (fun _ _ _ _ hw hc hlive hx => (RC11.snoc_preJ hrs hw hc hlive hx hJ).2) hw hc hlive

end FVM.Concurrency

namespace FVM.Memory.WeakModels

open FVM.Concurrency
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

section PerAccessCons

variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {lst : Md → Bool} {G : Graph Md X V O}

/-- **RC11 with update atomicity among per-access joint sources accepts every graph it accepts
among per-event ones** (`RC11.cons_mono`, `JointRel.acc_sub_event`), as SC does
(`SC.cons_acc`). -/
theorem RC11.cons_acc {rs : RE Md X V O} {src : Sourceless} (hW : G.Wf)
    (h : (RC11.catJ grp pos rs).cons src G) :
    (RC11.catJ grp pos rs (JointRel.acc grp pos lst)).cons src G :=
  RC11.cons_mono hW (fun _ _ _ h => JointRel.acc_sub_event _ _ _ h) h

end PerAccessCons

/-! ## Coherence only through updates read in two parts -/

namespace Coh

section Defs

variable [DecidableEq X] {γ : Type} [DecidableEq γ] (grp : Md → Option γ) (pos : Md → Nat)

/-- **Coherence only with update atomicity among the joint sources of `J`**, over a release
sequence `rs`: RC11's coherence axioms through updates read in two parts (`RC11.cohAxsJ`) without
no-thin-air (`acyclic (po ∪ rf)`), and no event reading from itself. An update read in two parts
reads before it writes, so its read reading its own write is a coherence cycle of its two parts
(the read, then the write, which the read reads from); on its one event the other axioms do not
see it, and RC11 excludes it by no-thin-air. Happens-before is RC11's. -/
def catJ (rs : RE Md X V O) (J : JointRel Md X V O := .event) : Cat Md X V O where
  axs := RC11.cohAxsJ grp pos rs J ++ [.irrefl rf, Cat.causalAx]
  hb := RC11.hb rs

/-- Coherence only with update atomicity among the joint sources of `J`, on memories that start at
`init`. -/
abbrev splitInitJ (init : X → V) (rs : RE Md X V O) (J : JointRel Md X V O := .event) :
    SplitModel Md X V O :=
  (SplitModel.ofCat .anyValue (catJ grp pos rs J) trueFin).withInit init

end Defs

variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {J : JointRel Md X V O} {G : Graph Md X V O} {rs : RE Md X V O} {src : Sourceless}

/-- **RC11 through updates read in two parts is coherence-only through them plus no-thin-air.** -/
theorem rc11J_iff :
    (RC11.catJ grp pos rs J).cons src G ↔
      (catJ grp pos rs J).cons src G ∧ Acyclic ((union po rf : RE Md X V O).den G) := by
  simp only [Cat.cons, RC11.catJ, catJ, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨hv, hs, hax⟩
    have hp : Acyclic ((union po rf : RE Md X V O).den G) := hax _ (.inr (.inl rfl))
    refine ⟨⟨hv, hs, fun ax hm => ?_⟩, hp⟩
    rcases hm with hm | rfl | rfl
    · exact hax ax (.inl hm)
    · exact fun a ha => hp a (.single (.inr ha))
    · exact hax _ (.inr (.inr rfl))
  · rintro ⟨⟨hv, hs, hax⟩, hp⟩
    refine ⟨hv, hs, fun ax hm => ?_⟩
    rcases hm with hm | rfl | rfl
    · exact hax ax (.inl hm)
    · exact hp
    · exact hax _ (.inr (.inr rfl))

/-- Its coherence axiom, from a consistent graph. -/
theorem irrefl_hb_ecoJ (hc : (catJ grp pos rs J).cons src G) :
    Irrefl ((seq (RC11.hb rs) (opt (RC11.ecoJ J)) : RE Md X V O).den G) :=
  hc.2.2 (.irrefl _) (by simp [catJ, RC11.cohAxsJ])

/-- **No event reads from itself** in a consistent graph. -/
theorem rf_irreflJ (hc : (catJ grp pos rs J).cons src G) : Irrefl ((rf : RE Md X V O).den G) :=
  hc.2.2 (.irrefl rf) (by simp [catJ])

/-- **It forbids `po ; com` two-cycles**, as RC11 through updates read in two parts does. -/
theorem noPoComJ (hW : G.Wf) (hc : (catJ grp pos rs J).cons src G) : G.NoPoCom :=
  RC11.noPoComJ hW (irrefl_hb_ecoJ hc)

/-- **Coherence only through updates read in two parts accepts every graph coherence-only
accepts**, for every reading: its coherence axioms as RC11's (`RC11.cohAxsJ_of_cohAxs`), and no
self-read by update atomicity (`Coh.rf_irrefl`). -/
theorem cons_J (hW : G.Wf) (h : (cat rs).cons src G) : (catJ grp pos rs J).cons src G := by
  refine ⟨h.1, h.2.1, fun ax hm => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact RC11.cohAxsJ_of_cohAxs (fun ax hm => h.2.2 ax (List.mem_append_left _ hm)) ax hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact rf_irrefl hW h
    · exact h.2.2 Cat.causalAx (by simp [cat])

/-- **And so do the split forms**, on memories that start at `init`. -/
theorem pre_J {init : X → V} (hW : G.Wf) (h : (splitInit init rs).pre G) :
    (splitInitJ grp pos init rs J).pre G :=
  ⟨cons_J hW h.1, h.2⟩

/-- **Every RC11 graph through updates read in two parts is coherence-only through them.** -/
theorem cons_of_rc11J (h : (RC11.catJ grp pos rs J).cons src G) : (catJ grp pos rs J).cons src G :=
  (rc11J_iff.mp h).1

/-- **Where every update has a joint source, coherence-only through updates read in two parts
accepts only graphs coherence-only accepts** (`RC11.cohAxs_of_cohAxsJ`). -/
theorem cons_of_catJ (hW : G.Wf) (hj : J.AllJoint G) (h : (catJ grp pos rs J).cons src G) :
    (cat rs).cons src G := by
  refine ⟨h.1, h.2.1, fun ax hm => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact RC11.cohAxs_of_cohAxsJ hW hj (fun ax hm => h.2.2 ax (List.mem_append_left _ hm)) ax hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    exact h.2.2 Cat.causalAx (by simp [catJ])

/-- **Where every update has a joint source, coherence-only and coherence-only through updates
read in two parts accept the same graphs**, for every reading (`cons_J`, `cons_of_catJ`), as RC11
and its form do (`RC11.cons_iff_catJ_of_joint`). -/
theorem cons_iff_catJ_of_joint (hW : G.Wf) (hj : J.AllJoint G) :
    (cat rs).cons src G ↔ (catJ grp pos rs J).cons src G :=
  ⟨cons_J hW, cons_of_catJ hW hj⟩

/-- **Fewer joint sources, more graphs**, as for RC11 (`RC11.cohAxsJ_mono`). -/
theorem cons_mono {J' : JointRel Md X V O} (hW : G.Wf)
    (hJ : ∀ s r, G.rfE s r → J'.rel.den G s r → J.rel.den G s r)
    (h : (catJ grp pos rs J).cons src G) : (catJ grp pos rs J').cons src G := by
  refine ⟨h.1, h.2.1, fun ax hm => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact RC11.cohAxsJ_mono hW hJ (fun ax hm => h.2.2 ax (List.mem_append_left _ hm)) ax hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact rf_irreflJ h
    · exact h.2.2 Cat.causalAx (by simp [catJ])

/-- **The per-access reading accepts more** (`cons_mono`, `JointRel.acc_sub_event`). -/
theorem cons_acc {lst : Md → Bool} (hW : G.Wf) (h : (catJ grp pos rs).cons src G) :
    (catJ grp pos rs (JointRel.acc grp pos lst)).cons src G :=
  cons_mono hW (fun _ _ _ h => JointRel.acc_sub_event _ _ _ h) h

/-- **Its axioms are sinks** where program order is, when the release sequence only loops and the
reading is bounded there (RC11's coherence axioms, `RC11.cohAxsJ_leaves`; reads-from is a base
relation). -/
theorem axs_leavesJ {G' : Graph Md X V O} {e : Eid} (h : PoSink G' e) (hrs : rs.Leaves G' e .loop)
    (hJ : J.LeavesAt G' e) : ∀ ax ∈ (catJ grp pos rs J).axs, ax.Leaves G' e := by
  intro ax hm
  rcases List.mem_append.mp hm with hm | hm
  · exact RC11.cohAxsJ_leaves h hrs hJ ax hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .rf
    · exact Cat.causalAx_leaves h.po h.not_cau

/-- **Coherence only with update atomicity among joint sources is extensible** as RC11 is
(`RC11.snoc_preJ`), for a release sequence that only loops at a sink and a reading bounded at a
sink (the per-event one by default). -/
theorem snoc_preJ {init : X → V} {t : Nat} {l : Lab Md X V O} {x : X} {src : Option Eid}
    (hrs : RC11.RsLoops rs) (hw : G.Wf) (hc : (splitInitJ grp pos init rs J).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) (h : ExtOk init G l x src)
    (hJ : J.Bounded := by exact JointRel.event_bounded) :
    (G.snoc t l src).Wf ∧ (splitInitJ grp pos init rs J).pre (G.snoc t l src) := by
  have hp := poSink_snoc hlive h
  exact ⟨wf_snoc hw h,
    Cat.cons_of_sink (newSink_snoc hw h) (axs_leavesJ hp (hrs _ _ hp) (hJ _ _ hp))
    (valOk_snoc hw hc.1.1 h) trivial hc.1, initVal_snoc hc.2 h⟩

/-! ### One thread -/

/-- **On one thread, a consistent graph's reads see the latest earlier write.** -/
theorem seesLatest_of_graphJ {init : X → V} {ls : List (Lab Md X V O)}
    (hlab : ∀ e, G.lab e = if e.tid = 0 then ls[e.idx]? else none) (hW : G.Wf)
    (hc : (splitInitJ grp pos init rs J).pre G) : SeesLatest init ls :=
  seesLatest_of_noPoCom hlab hW hc.1.1 hc.2 (noPoComJ hW hc.1)

/-! ### The coincidence fragment -/

/-- **A consistent graph in the coincidence fragment is acyclic in `po ∪ rf`**
(`Graph.CohFrag.porf_acyclic_rc11`). -/
theorem porf_acyclic_of_fragJ (hG : G.Wf) (hc : (catJ grp pos rs J).cons src G)
    (hf : G.CohFrag (RC11.hb rs)) : Acyclic ((union po rf : RE Md X V O).den G) :=
  hf.porf_acyclic_rc11 hG (irrefl_hb_ecoJ hc)

/-- **A consistent graph in the coincidence fragment is RC11-consistent through updates read in
two parts.** -/
theorem rc11J_of_frag (hG : G.Wf) (hc : (catJ grp pos rs J).cons src G)
    (hf : G.CohFrag (RC11.hb rs)) : (RC11.catJ grp pos rs J).cons src G :=
  rc11J_iff.mpr ⟨hc, porf_acyclic_of_fragJ hG hc hf⟩

/-- **On the coincidence fragment the two models agree.** -/
theorem rc11J_iff_of_frag (hG : G.Wf) (hf : G.CohFrag (RC11.hb rs)) :
    (RC11.catJ grp pos rs J).cons src G ↔ (catJ grp pos rs J).cons src G :=
  ⟨cons_of_rc11J, fun h => rc11J_of_frag hG h hf⟩

end Coh

end FVM.Memory.WeakModels

namespace FVM.Concurrency

open FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-- **Coherence only with update atomicity among joint sources is extensible by a group**, for a
release sequence that only loops at a sink and a reading bounded at a sink. -/
theorem ExtList.snocs_preJ_coh [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ}
    {pos : Md → Nat} {J : JointRel Md X V O} {init : X → V} {t : Nat} {rs : RE Md X V O}
    (hrs : RC11.RsLoops rs)
    {G : Graph Md X V O} {es : List (Lab Md X V O × Option Eid)} (h : ExtList init t G es)
    (hw : G.Wf) (hc : (Coh.splitInitJ grp pos init rs J).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) (hJ : J.Bounded := by exact JointRel.event_bounded) :
    (G.snocs t es).Wf ∧ (Coh.splitInitJ grp pos init rs J).pre (G.snocs t es) :=
  h.preserve (fun _ _ _ _ hw hc hlive hx => (Coh.snoc_preJ hrs hw hc hlive hx hJ).2) hw hc hlive

end FVM.Concurrency
