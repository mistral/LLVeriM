import FVM.Libraries.Concurrency.Model.Split

/-!
# RC11, with two release sequences

RC11, transcribed from Dat3M's `cat/rc11.cat` with one event per update, over any mode type with
`[ModeClass Md]` (docs: weak memory models, "RC11 and coherence-only").

**Two release sequences**, a parameter of the model (`RC11.cat rs`):
* `rs11` (the cat file's): a write, then optionally a same-thread same-location write that is
  atomic, then chains of updates each reading from the previous write. The release sequence of the
  C11 and C++11 standards (N1570 5.1.2.4p10, N3337 [intro.multithread]/7) is "a maximal contiguous
  sub-sequence of side effects in the modification order", each write after the first being of the
  same thread or an update; the same-thread step of `rs11` is not bound to be contiguous in
  coherence (another thread's write that is not an update may come between), so `rs11` relates more
  pairs than the standards' text;
* `rs20`: an atomic write, then only chains of updates (`(rf ; [U])*`).
`cat11 := cat rs11`, `cat20 := cat rs20`. The sequence `rs20` is contained in `rs11`, and RC11 is
antitone in synchronises-with, so every graph consistent under `rs11` is consistent under `rs20`
(`cons20_of_cons11`). The two agree on graphs with no releasing event (`cons_iff_of_noRel`) or no
two same-thread same-location writes (`cons_iff_of_noWWLoc`).

**Not C++20's model.** `rs20` is C++20's release sequence, but the SC order `psc` (and `pscJ`)
lacks C++20's rule for sequentially consistent fences ([atomics.order] p4.2,
`esc ; eco ; [atomic] ; hb ; fsc`), so `cat20`, and coherence-only over it, accept some graphs
that C++20 forbids (docs: weak memory models, "Known wrong answers of this release").

**Program order and thread creation.** Happens-before is `(po ∪ sw)⁺` with the graph's program
order, so the thread-creation and join edges synchronise (`po_sub_hb`): a write before `spawn u`
happens before every event of `u`, and every event of `u` before `join u`. In the language RC11
was written for, the creation of a thread and its join synchronise but are not sequenced-before,
so the cat file's `sb` is transcribed in two ways:
* **In the SC order, program order.** `sb` and `sb|≠loc` in `scb` (`pol`) stand for strong
  happens-before, which the SC order must respect and which includes thread creation and join: an
  SC access before `spawn u` is sequenced before the creation, which synchronises with the start of
  `u`, which is sequenced before `u`'s accesses, so the access strongly happens before them. With
  the order within a thread there, store buffering with SC accesses across a spawn or a join would
  be allowed, and a no-op fence as the child's first event would forbid it again
  (`FVM.Tests.Memory.WeakModels.LitmusSync.ThreadCreation1`: `sbSpawn`, `sbSpawnF`;
  `ThreadCreation2`: `sbJoin`).
* **In synchronisation, the order within a thread (`RE.sb`).** The release sequence's same-thread
  write (`rs11` continues through writes of the same thread) and the fence steps of `sw` (the fence
  is sequenced before the access) name sequenced-before itself. Program order there would add
  synchronisation that RC11 does not have, and forbid graphs that it allows.

**No-thin-air over the whole program order.** The no-thin-air axiom is `acyclic (po ∪ rf)` with the
graph's program order, where RC11's is `acyclic (sb ∪ rf)`. The construction builds a graph along
`po ∪ rf`, so this, with the causal axiom (`Cat.causalAx`, RC11's last; docs: graphs and models,
"The causal order"), is what makes RC11 porf-acyclic (no `po ∪ rf ∪ cau` cycle) and its consistent
graphs exactly the built ones (`RC11.porfAcyclic`, `RC11.built_iff`). It strengthens RC11 at thread
boundaries: load buffering whose cycle passes through a spawn or a join edge is forbidden here and
allowed by RC11 with `sb ∪ rf` (`FVM.Tests.Memory.WeakModels.LitmusSync.ThreadCreation2`:
`lbSpawn`). Such a cycle needs a read
before `spawn u` to read from a write that depends on an event of `u`, which no implementation
shows: thread creation and join are opaque and serialising. The coherence-only models (`Coh`) have
no such axiom and allow it.

**Synchronisation needs modes that are not apart.** Every reads-from step of synchronises-with and
of both release sequences is synchronising reads-from (`RE.rfS`): between two accesses whose modes
are not apart (`ModeClass.apart`). Two apart accesses do not act atomically together (for a
language that judges accesses per byte, two bytes of accesses of different extents), so a read of
a write with a mode apart from its own acquires nothing from it and continues no release sequence,
and the two are left to race. With no apart modes, `RE.rfS` is reads-from (`RE.rfS_of_noApart`)
and apartness changes nothing: the model is RC11 as published but for program order at thread
creation and joins (above); with apart modes it has less happens-before, hence more races, never
fewer.

**Sourceless reads.** From-reads include those of sourceless reads (`RE.frAll`), so under
`Sourceless.anyValue` coherence (`irrefl (hb ; eco?)`) keeps a sourceless read from having a write
to its location happen before it (`RC11.sees_of_hb`).

**Credits.** RC11 is the model of O. Lahav, V. Vafeiadis, J. Kang, C.-K. Hur, D. Dreyer,
"Repairing Sequential Consistency in C/C++11", PLDI 2017, here as Dat3M's `cat/rc11.cat` writes
it; its definitions are those of herdtools7's `herd/libdir/rc11.cat` (CeCILL-B;
`fvm/THIRD-PARTY.md`). The release sequence `rs11` is RC11's form of the release sequence of the
C11 and C++11 standards; `rs20` is the one of C++20, weakened by the proposal P0982R1, "Weaken
release sequences" (docs: credits, "Weak memory models").
-/

namespace FVM.Memory.WeakModels

open FVM.Concurrency
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

namespace RC11

/-- the release sequence `rs20`: an atomic write, then only chains of updates -/
def rs20 : RE Md X V O :=
  seq (filt fun l => l.isW && l.md ModeClass.atomic) (star (seq rfS (filt Lab.isU)))

/-- synchronises-with, over a release sequence `rs` -/
def sw (rs : RE Md X V O) : RE Md X V O :=
  seq (filt (Lab.md ModeClass.rel)) (seq (opt (seq (filt Lab.isF) sb)) (seq rs (seq rfS
    (seq (filt fun l => l.isR && l.md ModeClass.atomic) (seq (opt (seq sb (filt Lab.isF)))
      (filt (Lab.md ModeClass.acq)))))))

/-- happens-before: program order (thread creation and joins included) and synchronisation -/
def hb (rs : RE Md X V O) : RE Md X V O := plus (union po (sw rs))

/-- sequentially consistent fences -/
def fsc : RE Md X V O := filt fun l => l.isF && l.md ModeClass.sc

/-- sequentially consistent events -/
def esc : RE Md X V O := filt (Lab.md ModeClass.sc)

section Loc
variable [DecidableEq X]

/-- **the release sequence `rs11`** (`rc11.cat`'s `rs`), not `rs20`. Its same-thread step
(`opt sbLoc`) lets any write head a sequence that a later atomic write of its thread to the
location continues, a clause that `rs20` drops; unlike the C11 and C++11 standards' text, the step
does not ask that every write between the two in coherence be its thread's or an update. So it
synchronises more than `rs20`: through same-size writes of one thread, and, since only its
reads-from steps go through `rfS` and the same-thread step reads no modes' apartness, through
accesses of apart modes too (mixed-size, say). A language whose release sequence is C++20's
uses `rs20`, which brings that release sequence and nothing else of C++20; this one serves the C11
litmus suites. -/
def rs11 : RE Md X V O :=
  seq (filt Lab.isW) (seq (opt sbLoc)
    (seq (filt fun l => l.isW && l.md ModeClass.atomic) (star (seq rfS (filt Lab.isU)))))

/-- `sb|≠loc` of the cat file, over the program order: `po` between events that are not two
accesses to one location -/
def pol : RE Md X V O := inter po nloc

/-- the SC-before order, `sb ∪ sb|≠loc ; hb ; sb|≠loc ∪ hb|loc ∪ co ∪ fr` of the cat file with `po`
for `sb` (see the module docstring: it encodes strongly-happens-before, which includes thread
creation and join) -/
def scb (rs : RE Md X V O) : RE Md X V O :=
  union po (union (seq pol (seq (hb rs) pol)) (union (inter (hb rs) loc) (union co frAll)))

/-- the partial SC order -/
def psc (rs : RE Md X V O) : RE Md X V O :=
  union (seq (union esc (seq fsc (opt (hb rs)))) (seq (scb rs) (union esc (seq (opt (hb rs)) fsc))))
    (seq fsc (seq (union (hb rs) (seq (hb rs) (seq eco (hb rs)))) fsc))

/-- RC11's axioms but no-thin-air: coherence (`irrefl (hb ; eco?)`), update atomicity, SC. -/
def cohAxs (rs : RE Md X V O) : List (Ax Md X V O) :=
  [.irrefl (seq (hb rs) (opt eco)), .irrefl (seq (filt Lab.isU) eco), .irrefl atomicity,
    .acyclic (psc rs)]

/-- **RC11** over a release sequence `rs`. -/
def cat (rs : RE Md X V O) : Cat Md X V O where
  axs := cohAxs rs ++ [.acyclic (union po rf), Cat.causalAx]
  hb := hb rs

/-- RC11 with the release sequence `rs11`. -/
abbrev cat11 : Cat Md X V O := cat rs11

/-- RC11 with the release sequence `rs20`. -/
abbrev cat20 : Cat Md X V O := cat rs20

end Loc

/-! ## Happens-before and visibility -/

variable {G : Graph Md X V O}

/-- **Program order is happens-before**, thread-creation and join edges included. -/
theorem po_sub_hb (rs : RE Md X V O) : Rel.Sub G.po ((hb rs).den G) :=
  fun _ _ h => .single (.inl (den_po ▸ h))

/-- **A write that happens before a read is visible to it**, under the coherence axiom
`irrefl (hb ; eco?)`: the read reads from it or from a write coherence-after it, and is not
sourceless. -/
theorem sees_of_hb {rs : RE Md X V O} (hG : G.Wf)
    (hirr : Irrefl ((seq (hb rs) (opt eco)).den G)) {r w : Eid} (hhb : (hb rs).den G w r)
    (hr : G.isR r) (hw : G.isW w) (hl : G.sameLoc r w) : G.Sees r w := by
  have hne : r ≠ w := by
    rintro rfl; exact hirr r ⟨r, hhb, .inl (den_id.mpr ⟨rfl, mem_of_has hr⟩)⟩
  refine hG.sees_of_not_fr hr hw hl hne (fun h => ?_) (fun h => ?_)
  · exact hirr w ⟨r, hhb, .inr (frAll_sub_eco (.inl h))⟩
  · exact hirr w ⟨r, hhb, .inr (frAll_sub_eco (.inr h))⟩

theorem irrefl_hb_eco [DecidableEq X] {rs : RE Md X V O} {src : Sourceless}
    (hc : (cat rs).cons src G) :
    Irrefl ((seq (hb rs) (opt eco)).den G) :=
  hc.2.2 (.irrefl _) (by simp [cat, cohAxs])

/-! ## Synchronisation by a release write read by an acquire read -/

/-- The release sequence `rs20` starts at every atomic write. -/
theorem rs20_refl {w : Eid} {lw : Lab Md X V O} (hlw : G.lab w = some lw)
    (hW : (lw.isW && lw.md ModeClass.atomic) = true) : (rs20 : RE Md X V O).den G w w :=
  ⟨w, den_filt.mpr ⟨rfl, lw, hlw, hW⟩, .inl (den_id.mpr ⟨rfl, mem_of_lab hlw⟩)⟩

/-- **A release write read by an atomic acquire read synchronises with it**, when their modes are
not apart, for a release sequence that starts at the write (no fences in between: the optional
fence steps of `sw` are the identity). -/
theorem sw_of_rf {rs : RE Md X V O} {w r : Eid} (hrs : rs.den G w w) {lw lr : Lab Md X V O}
    (hlw : G.lab w = some lw) (hrel : lw.md ModeClass.rel = true) (hlr : G.lab r = some lr)
    (hR : (lr.isR && lr.md ModeClass.atomic) = true) (hacq : lr.md ModeClass.acq = true)
    (hrf : G.rf r = some w) (hap : lw.apart lr = false) : (sw rs).den G w r :=
  ⟨w, den_filt.mpr ⟨rfl, lw, hlw, hrel⟩, w, .inl (den_id.mpr ⟨rfl, mem_of_lab hlw⟩), w, hrs,
    r, rfS_of hrf hlw hlr hap, r, den_filt.mpr ⟨rfl, lr, hlr, hR⟩, r,
    .inl (den_id.mpr ⟨rfl, mem_of_lab hlr⟩), den_filt.mpr ⟨rfl, lr, hlr, hacq⟩⟩

/-- **Message passing**: a write before a release write, read by an acquire read, happens before
everything after the read. -/
theorem hb_of_mp {rs : RE Md X V O} {a w r d : Eid} (haw : G.po a w) (hsw : (sw rs).den G w r)
    (hrd : G.po r d) : (hb rs).den G a d :=
  .tail (.tail (po_sub_hb rs a w haw) (.inr hsw)) (.inl (den_po ▸ hrd))

/-! ## The construction theorem -/

section Loc
variable [DecidableEq X]

/-- The release sequence `rs11` starts at every atomic write. -/
theorem rs11_refl {w : Eid} {lw : Lab Md X V O} (hlw : G.lab w = some lw)
    (hW : (lw.isW && lw.md ModeClass.atomic) = true) : (rs11 : RE Md X V O).den G w w := by
  have hw : lw.isW = true := by simp only [Bool.and_eq_true] at hW; exact hW.1
  exact ⟨w, den_filt.mpr ⟨rfl, lw, hlw, hw⟩, w, .inl (den_id.mpr ⟨rfl, mem_of_lab hlw⟩),
    rs20_refl hlw hW⟩

/-- RC11 is porf-acyclic, by its no-thin-air axiom and its causal axiom. -/
instance porfAcyclic (src : Sourceless) (rs : RE Md X V O) : ((cat rs).toModel src).PorfAcyclic :=
  Cat.porfAcyclic_of src (cat rs) (union po rf) (by simp [cat]) (by simp [cat]) fun _ _ =>
    porf_sub (fun _ _ h => .inl (den_po ▸ h)) fun _ _ h => .inr h

/-- **The construction theorem for RC11**, either release sequence. -/
theorem built_iff (src : Sourceless) (rs : RE Md X V O) (G : Graph Md X V O) :
    Built ((cat rs).toModel src) G ↔ G.Wf ∧ (cat rs).cons src G :=
  FVM.Concurrency.built_iff G

/-- RC11 as a split model with no whole-run part. -/
abbrev split (src : Sourceless) (rs : RE Md X V O) : SplitModel Md X V O :=
  .ofCat src (cat rs) trueFin

theorem truncExact (src : Sourceless) (rs : RE Md X V O) : (split src rs).TruncExact :=
  SplitModel.truncExact_ofCat src (cat rs)

end Loc

/-! ## RC11 is antitone in synchronises-with -/

section Mono

theorem sub_refl (r : Rel) : Rel.Sub r r := fun _ _ h => h

theorem seq_sub {r r' s s' : Rel} (h1 : Rel.Sub r r') (h2 : Rel.Sub s s') :
    Rel.Sub (Rel.seq r s) (Rel.seq r' s') := fun _ _ ⟨b, hab, hbc⟩ => ⟨b, h1 _ _ hab, h2 _ _ hbc⟩

theorem union_sub {r r' s s' : Rel} (h1 : Rel.Sub r r') (h2 : Rel.Sub s s') :
    Rel.Sub (Rel.union r s) (Rel.union r' s') := fun a b h =>
  h.elim (fun h => .inl (h1 a b h)) (fun h => .inr (h2 a b h))

theorem inter_sub {r r' s s' : Rel} (h1 : Rel.Sub r r') (h2 : Rel.Sub s s') :
    Rel.Sub (Rel.inter r s) (Rel.inter r' s') := fun a b h => ⟨h1 a b h.1, h2 a b h.2⟩

theorem plus_sub {r r' : Rel} (h : Rel.Sub r r') : Rel.Sub (Rel.plus r) (Rel.plus r') :=
  fun _ _ hab => transGen_mono h hab

variable {rs rs' : RE Md X V O}

theorem hb_sub (h : Rel.Sub ((sw rs).den G) ((sw rs').den G)) :
    Rel.Sub ((hb rs).den G) ((hb rs').den G) :=
  plus_sub (union_sub (sub_refl _) h)

theorem scb_sub [DecidableEq X] (h : Rel.Sub ((hb rs).den G) ((hb rs').den G)) :
    Rel.Sub ((scb rs).den G) ((scb rs').den G) :=
  union_sub (sub_refl _) (union_sub (seq_sub (sub_refl _) (seq_sub h (sub_refl _)))
    (union_sub (inter_sub h (sub_refl _)) (sub_refl _)))

theorem psc_sub [DecidableEq X] (h : Rel.Sub ((hb rs).den G) ((hb rs').den G)) :
    Rel.Sub ((psc rs).den G) ((psc rs').den G) :=
  union_sub
    (seq_sub (union_sub (sub_refl _) (seq_sub (sub_refl _) (union_sub (sub_refl _) h)))
      (seq_sub (scb_sub h) (union_sub (sub_refl _) (seq_sub (union_sub (sub_refl _) h)
        (sub_refl _)))))
    (seq_sub (sub_refl _) (seq_sub (union_sub h (seq_sub h (seq_sub (sub_refl _) h)))
      (sub_refl _)))

theorem sw_sub (h : Rel.Sub (rs.den G) (rs'.den G)) : Rel.Sub ((sw rs).den G) ((sw rs').den G) :=
  seq_sub (sub_refl _) (seq_sub (sub_refl _) (seq_sub h (sub_refl _)))

/-- The coherence axioms are antitone in synchronises-with. -/
theorem cohAxs_of_sw [DecidableEq X] (h : Rel.Sub ((sw rs).den G) ((sw rs').den G))
    (hax : ∀ ax ∈ cohAxs rs', ax.holds G) : ∀ ax ∈ cohAxs rs, ax.holds G := by
  have hh := hb_sub h
  intro ax hm
  simp only [cohAxs, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · have := hax (.irrefl (seq (hb rs') (opt eco))) (by simp [cohAxs])
    exact fun a ha => this a (seq_sub hh (sub_refl _) a a ha)
  · exact hax _ (by simp [cohAxs])
  · exact hax _ (by simp [cohAxs])
  · exact Acyclic.mono (psc_sub hh) (hax (.acyclic (psc rs')) (by simp [cohAxs]))

/-- **RC11 is antitone in synchronises-with.** -/
theorem cons_of_sw [DecidableEq X] {src : Sourceless} (h : Rel.Sub ((sw rs).den G) ((sw rs').den G))
    (hc : (cat rs').cons src G) : (cat rs).cons src G := by
  obtain ⟨hv, hs, hax⟩ := hc
  refine ⟨hv, hs, fun ax hm => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact cohAxs_of_sw h (fun ax hm => hax ax (List.mem_append_left _ hm)) ax hm
  · exact hax ax (List.mem_append_right _ hm)

end Mono

/-! ## The release sequence `rs20` against `rs11` -/

section Loc
variable [DecidableEq X]

theorem rs20_sub (G : Graph Md X V O) : Rel.Sub ((rs20 : RE Md X V O).den G) (rs11.den G) := by
  rintro a b ⟨c, h1, hch⟩
  obtain ⟨rfl, la, ha, hp⟩ := den_filt.mp h1
  have hW : la.isW = true := by simp only [Bool.and_eq_true] at hp; exact hp.1
  exact ⟨a, den_filt.mpr ⟨rfl, la, ha, hW⟩, a, .inl (den_id.mpr ⟨rfl, mem_of_lab ha⟩), a, h1, hch⟩

/-- **Every graph consistent under `rs11` is consistent under `rs20`.** -/
theorem cons20_of_cons11 {src : Sourceless} (h : (cat11 : Cat Md X V O).cons src G) :
    (cat20 : Cat Md X V O).cons src G :=
  cons_of_sw (sw_sub (rs20_sub G)) h

end Loc

/-- No event has a releasing mode. -/
def NoRel (G : Graph Md X V O) : Prop := ∀ e l, G.lab e = some l → l.md ModeClass.rel = false

/-- No two writes of a thread are to the same location. -/
def NoWWLoc (G : Graph Md X V O) : Prop :=
  ∀ a b la lb, G.lab a = some la → G.lab b = some lb → a.tid = b.tid → a.idx < b.idx →
    la.isW = true → lb.isW = true → ∀ x, la.loc? = some x → lb.loc? = some x → False

theorem sw_empty {rs : RE Md X V O} (h : NoRel G) : Rel.Sub ((sw rs).den G) (fun _ _ => False) := by
  rintro a b ⟨_, h1, _⟩
  obtain ⟨rfl, la, ha, hp⟩ := den_filt.mp h1
  rw [h a la ha] at hp; cases hp

theorem rs11_sub [DecidableEq X] (h : NoWWLoc G) :
    Rel.Sub ((rs11 : RE Md X V O).den G) (rs20.den G) := by
  rintro a b ⟨c1, h1, c2, hopt, c3, h3, hch⟩
  obtain ⟨rfl, la, ha, hW⟩ := den_filt.mp h1
  obtain ⟨rfl, l3, h3l, hp⟩ := den_filt.mp h3
  rcases hopt with hid | ⟨⟨_, _, ha', hb', hsb⟩, ⟨_, _, ha'', hb'', hloc⟩⟩
  · obtain ⟨rfl, -⟩ := den_id.mp hid
    exact ⟨a, h3, hch⟩
  · rw [ha] at ha' ha''; cases ha'; cases ha''
    rw [h3l] at hb' hb''; cases hb'; cases hb''
    obtain ⟨ht, hi⟩ := of_decide_eq_true hsb
    obtain ⟨x, hx1, hx2⟩ := locB_iff.mp hloc
    simp only [Bool.and_eq_true] at hp
    exact (h _ _ _ _ ha h3l ht hi hW hp.1 x hx1 hx2).elim

/-- With no releasing event the two release sequences agree. -/
theorem cons_iff_of_noRel [DecidableEq X] {src : Sourceless} (h : NoRel G) :
    (cat11 : Cat Md X V O).cons src G ↔ (cat20 : Cat Md X V O).cons src G :=
  ⟨cons20_of_cons11, cons_of_sw fun a b hab => (sw_empty h a b hab).elim⟩

/-- With no two same-thread same-location writes the two release sequences agree. -/
theorem cons_iff_of_noWWLoc [DecidableEq X] {src : Sourceless} (h : NoWWLoc G) :
    (cat11 : Cat Md X V O).cons src G ↔ (cat20 : Cat Md X V O).cons src G :=
  ⟨cons20_of_cons11, cons_of_sw (sw_sub (rs11_sub h))⟩

/-! ## RC11 reads modes only through the classifiers -/

section MapMd
variable {Md' : Type} [ModeClass Md'] [DecidableEq X] {f : Md → Md'}

/-- **RC11 (release sequence `rs11`) over `Md'`, pulled back along a map that preserves the
classification, is RC11 over `Md`.** A propositional equality of models, not a definitional one:
each mode filter is rewritten through `Lab.md_mapMd`. With `Cat.cons_mapMd`, RC11 gives the same
verdict on a graph and on its image (`cons11_mapMd`), so a language's mode type and any other
with the same classification (`C11Ord`, say) are interchangeable. -/
theorem comap_cat11 (hf : ModeClass.Preserves f) :
    (cat11 : Cat Md' X V O).comap f = (cat11 : Cat Md X V O) := by
  simp only [cat11, cat, cohAxs, rs11, sw, hb, pol, scb, fsc, esc, psc, Cat.comap, List.map,
    List.cons_append, List.nil_append, Ax.comap, RE.comap, RE.sb, RE.poStep, RE.po, RE.filt,
    Cat.causalAx, RE.cau, RE.cauB_mapMd,
    RE.id, RE.opt, RE.star, RE.loc, RE.nloc, RE.sbLoc, RE.com, RE.frAll, RE.atomicity, RE.eco,
    RE.rfS, RE.napart, Lab.apart_mapMd hf.apart,
    Lab.md_mapMd, Lab.isW_mapMd, Lab.isR_mapMd, Lab.isU_mapMd, Lab.isF_mapMd, RE.poStepB_mapMd,
    RE.locB_mapMd, hf.atomic, hf.rel, hf.acq, hf.sc]

/-- the same with the release sequence `rs20` -/
theorem comap_cat20 (hf : ModeClass.Preserves f) :
    (cat20 : Cat Md' X V O).comap f = (cat20 : Cat Md X V O) := by
  simp only [cat20, cat, cohAxs, rs20, sw, hb, pol, scb, fsc, esc, psc, Cat.comap, List.map,
    List.cons_append, List.nil_append, Ax.comap, RE.comap, RE.sb, RE.poStep, RE.po, RE.filt,
    Cat.causalAx, RE.cau, RE.cauB_mapMd,
    RE.id, RE.opt, RE.star, RE.loc, RE.nloc, RE.com, RE.frAll, RE.atomicity, RE.eco,
    RE.rfS, RE.napart, Lab.apart_mapMd hf.apart,
    Lab.md_mapMd, Lab.isW_mapMd, Lab.isR_mapMd, Lab.isU_mapMd, Lab.isF_mapMd, RE.poStepB_mapMd,
    RE.locB_mapMd, hf.atomic, hf.rel, hf.acq, hf.sc]

theorem cons11_mapMd (hf : ModeClass.Preserves f) (src : Sourceless) (G : Graph Md X V O) :
    (cat11 : Cat Md' X V O).cons src (G.mapMd f) ↔ (cat11 : Cat Md X V O).cons src G := by
  rw [Cat.cons_mapMd, comap_cat11 hf]

theorem cons20_mapMd (hf : ModeClass.Preserves f) (src : Sourceless) (G : Graph Md X V O) :
    (cat20 : Cat Md' X V O).cons src (G.mapMd f) ↔ (cat20 : Cat Md X V O).cons src G := by
  rw [Cat.cons_mapMd, comap_cat20 hf]

end MapMd

end RC11

end FVM.Memory.WeakModels
