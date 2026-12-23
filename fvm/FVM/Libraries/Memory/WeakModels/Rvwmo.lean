import FVM.Libraries.Concurrency.Model.Cat
import FVM.Libraries.Concurrency.Model.Lift

/-!
# RVWMO, an instruction set's ordering model

RVWMO as a model of the cat fragment (`Model.Cat`), over any mode type `Md` classified by
`ModeClass` (docs: weak memory models, "RVWMO, an ordering model"). It reads modes only through the
classifiers: the annotations (`acq`, `rel`, and `sc` for the sequentially consistent ones), the
fence classifier `orders`, exclusivity `excl`, the dependencies `deps` and the pairing `pair?` of a
split read-modify-write (`Model.Modes`; how an instruction set's access strengths give the
annotations is below).

* **Preserved program order** `ppo`: the rules of `riscv-defs.cat` (r1–r13) but rule 2. Rule 4, a
  fence, is `RE.fenced` for the four pairs of access kinds; rules 8–13 read the pairing and the
  dependencies the later event's mode cites (`RE.rmw`, `RE.dep`).
* **Axioms** (`cat`): coherence `acyclic (po-loc ∪ com)`, the main axiom
  `acyclic (co ∪ rfe ∪ fr ∪ ppo)`, the atomicity of a split read-modify-write
  `empty (rmw ∩ (fre ; coe))`, the atomicity of a read-modify-write that is one event
  (`RE.atomicity`), and the causal axiom of graphs and models (`Cat.causalAx`; docs: graphs and
  models, "The causal order"): no cycle of `po ∪ rf ∪ cau` through a causal edge, so a read takes no
  write of an agent started after it, while load buffering through `po ∪ rf` alone stays allowed.
  `catAcc` appends it too.
* **Rule 2 is left out, at no cost.** `([R] ; po-loc-no-w ; [R]) \ rsw` (two reads of a location
  with no write to it between them, reading from different writes) is outside the fragment: it
  reads the events between two events, and `\ rsw` is a difference of dynamic relations. Under the
  coherence axiom every pair it orders is already a path `fr ; rfe` of the main axiom
  (`rule2_sub`), so the model with the rule accepts the same graphs as the model without it
  (`acyclic_rule2`). A herd7 run of `riscv.cat` with rule 2 removed gave the same verdicts on the
  RISC-V litmus tests it ran; the run is not recorded here.
* **Mixed sizes** (`catAcc grp`): the main axiom lifted over whole accesses
  (`RE.liftAccess`, `Model.Lift`), coherence kept per location, for an instruction set whose
  accesses cover several locations and are single-copy atomic. With no groups it is `cat`
  (`cons_catAcc_of_none`); a read access that reads another thread's write access sees, at each
  other location it reads where that access writes, its write there or a later one
  (`sees_of_catAcc`).
* **Happens-before** is `(ppo ∪ rfe)⁺`. An instruction set gives a race a defined outcome, so a
  language bound to RVWMO gives races a defined outcome and this relation only names the order the
  model keeps.

**Modes from access strengths.** An instruction set whose accesses carry a direction and a strength
(release-consistent, processor-consistent `rcpc` or sequentially consistent `rcsc`, exclusive,
atomic read-modify-write) gets the annotations of an RVWMO-style model from them, with
annotated = `rcpc ∨ rcsc`:
* `acq` = (read ∧ annotated) ∨ (exclusive write ∧ `rcsc`);
* `rel` = (write ∧ annotated) ∨ (exclusive read ∧ `rcsc`);
* `sc` = `rcsc` ∨ (annotated ∧ (exclusive ∨ atomic read-modify-write)).

The `sc` rule keeps the order between a releasing read-modify-write and a later acquiring one, and
gives a plain load or store its strength: the specification makes every annotation of an AMO, LR or
SC an RCsc one, and the load-acquire and store-release of its Zalasr extension always RCsc, so PPO
rule 7 orders a store-release before a later load-acquire. herd7's `riscv-defs.cat` (7.58) counts
as RCsc only annotated read-modify-writes and exclusive accesses: it reads the litmus suite's
`lw.aq` and `sw.rl` as RCpc, and allows store buffering between them (`SB+porlaqs`), which the
specification forbids for Zalasr's (`FVM.Tests.Memory.WeakModels.RvwmoLitmus.Zalasr`). The second
clauses of `acq` and `rel` give a sequentially consistent exclusive read its release annotation and
a sequentially consistent exclusive write its acquire annotation. Without these clauses, or
without the second disjunct of `sc`, a litmus test that herd7's model of RVWMO forbids would become
allowed; no test of the library checks this derivation, since its tests' modes carry the
annotations directly (`FVM.Tests.Memory.WeakModels.RvwmoSupport`, `RvMd`, where `acc` is herd's
reading of `lw.aq` and `sw.rl`, and `lasr` Zalasr's). A read-modify-write that is one event
(`Lab.upd`) takes `acq` from its read and `rel` from its write.

**A language bound to RVWMO is judged on the whole run.** RVWMO allows load buffering, so a
consistent graph can have a `po ∪ rf` cycle and the model is not porf-acyclic (shown on the LB graph
in `FVM.Tests.Memory.WeakModels.Rvwmo.PorfAcyclic`, `not_porfAcyclic`). Judging a run in order,
prefix by prefix, needs a truncation-exact split model, hence porf-acyclicity, so a language bound
to RVWMO is judged on whole runs (`Model.Extension.Fit`). Nor can a graph be built one event at a
time along `ppo ∪ rfe`: a read that takes its value from an earlier write of its own thread (`rfi`)
may come before that write in `ppo ∪ rfe`, and the test `LB+pos-rfi-addr+data` has a consistent
graph whose `ppo ∪ rf` has a cycle (`FVM.Tests.Memory.WeakModels.Rvwmo.Construction`,
`lbRfi_no_lin`).

**Credits.** RVWMO is the memory model of the RISC-V unprivileged specification (chapter "RVWMO
Memory Consistency Model"), here as herdtools7's `riscv.cat` with `riscv-defs.cat` writes it
(docs: credits, "Weak memory models"). herdtools7 (version 7.58) is copyright 2013-present
Institut National de Recherche en Informatique et en Automatique and the authors (Jade Alglave, Luc
Maranget), under the CeCILL-B licence (`fvm/LICENSES/CeCILL-B.txt`).
-/

namespace FVM.Memory.WeakModels

open FVM.Concurrency

namespace Rvwmo
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-- memory accesses -/
abbrev isM : RE Md X V O := filt Lab.isMem

/-- memory accesses whose mode passes `p` -/
def accM (p : Md → Bool) : RE Md X V O := filt fun l => l.isMem && l.md p

/-- an update (a read-modify-write that is one event) or an exclusive write -/
def updX : RE Md X V O := filt fun l => l.isU || (l.isW && l.md ModeClass.excl)

/-- rule 4: the four fence orders -/
def fence : RE Md X V O :=
  union (fenced .read .read) (union (fenced .read .write)
    (union (fenced .write .read) (fenced .write .write)))

variable [DecidableEq X]

/-- **Preserved program order**: `riscv-defs.cat`'s rules but rule 2.
1. `[M] ; po-loc ; [W]`;
3. `[AMO ∪ X] ; rfi ; [R]` (an update or an exclusive write, then a read of its thread reading it);
4. fences (`fence`);
5. `[AQ] ; po ; [M]`; 6. `[M] ; po ; [RL]`; 7. `[RCsc] ; po ; [RCsc]`;
8. `rmw`;
9. `[M] ; addr ; [M]`; 10. `[M] ; data ; [W]`; 11. `[M] ; ctrl ; [W]`;
12. `[M] ; (addr ∪ data) ; [W] ; rfi ; [R]`; 13. `[M] ; addr ; [M] ; po ; [W]`. -/
def ppo : RE Md X V O :=
  union (seq isM (seq poLoc (acc .write))) <|
  union (seq updX (seq rfi (acc .read))) <|
  union fence <|
  union (seq (accM ModeClass.acq) (seq po isM)) <|
  union (seq isM (seq po (accM ModeClass.rel))) <|
  union (seq (accM ModeClass.sc) (seq po (accM ModeClass.sc))) <|
  union rmw <|
  union (seq isM (seq (dep .addr) isM)) <|
  union (seq isM (seq (dep .data) (acc .write))) <|
  union (seq isM (seq (dep .ctrl) (acc .write))) <|
  union (seq isM (seq (union (dep .addr) (dep .data)) (seq (acc .write) (seq rfi (acc .read))))) <|
  seq isM (seq (dep .addr) (seq isM (seq po (acc .write))))

/-- the relation of the coherence axiom: `po-loc ∪ com` -/
def coh : RE Md X V O := union poLoc com

/-- the relation of the main axiom: `co ∪ rfe ∪ fr ∪ ppo` -/
def main : RE Md X V O := union co (union rfe (union frAll ppo))

/-- **RVWMO.** -/
def cat : Cat Md X V O where
  axs := [.acyclic coh, .acyclic main, .empty (inter rmw (seq fre coe)), .irrefl atomicity,
    Cat.causalAx]
  hb := plus (union ppo rfe)

/-! ## Rule 2 -/

variable {G : Graph Md X V O}

/-- Two events with the same thread and position are one. -/
theorem eid_ext {a b : Eid} (ht : a.tid = b.tid) (hi : a.idx = b.idx) : a = b := by
  cases a; cases b; simp_all

/-- **Rule 2, as RVWMO states it**: two reads of one location, in this order in a thread, the first
not a write, no write to the location between them, reading from different writes (one of them may
be sourceless, which reads the initial value). -/
def rule2 (G : Graph Md X V O) : Rel := fun a b =>
  G.isR a ∧ G.isR b ∧ ¬ G.isW a ∧ G.sb a b ∧ G.sameLoc a b ∧
    (∀ w, G.isW w → G.sb a w → G.sb w b → ¬ G.sameLoc w a) ∧ G.rf a ≠ G.rf b

omit [ModeClass Md] in
/-- **Under coherence, rule 2 orders nothing new**: each pair it orders is a from-read then an
external reads-from, both relations of the main axiom. The source of the later read is not the
earlier read's (and not older in coherence: that reads backwards, against coherence), so the
earlier read reads before it; and it is in another thread (a write of the thread after the later
read, or before the earlier one, closes a coherence cycle, and none is between them). -/
theorem rule2_sub (hG : G.Wf) (hc : Acyclic ((coh : RE Md X V O).den G)) {a b : Eid}
    (h : rule2 G a b) :
    Rel.seq ((frAll : RE Md X V O).den G) ((rfe : RE Md X V O).den G) a b := by
  obtain ⟨hRa, hRb, hWa, hab, hl, hnw, hne⟩ := h
  have pl : ∀ {x y : Eid}, G.sb x y → G.sameLoc x y → (coh : RE Md X V O).den G x y :=
    fun hs hxy => .inl ⟨by rw [den_po]; exact .single (Graph.poStep_iff_union.mpr (.inl hs)),
      den_loc.mpr hxy⟩
  have rfS : ∀ {x y : Eid}, G.rf y = some x → (coh : RE Md X V O).den G x y :=
    fun h => .inr (.inl h)
  have frS : ∀ {x y : Eid}, (frAll : RE Md X V O).den G x y → (coh : RE Md X V O).den G x y :=
    fun h => .inr (.inr (.inr h))
  -- the earlier read does not read the later one
  have hba : ∀ {w}, G.rf a = some w → b ≠ w := fun hw hbw => by
    subst hbw; exact hc a (.tail (.single (pl hab hl)) (rfS hw))
  cases hb : G.rf b with
  | none =>
    exfalso
    obtain ⟨wa, hwa⟩ : ∃ wa, G.rf a = some wa := by
      cases ha : G.rf a with
      | none => exact absurd (ha.trans hb.symm) hne
      | some wa => exact ⟨wa, rfl⟩
    obtain ⟨-, hWwa, hla⟩ := hG.rf_dom a wa hwa
    exact hc a (.tail (.tail (.single (pl hab hl))
      (frS (.inr ⟨hba hwa, hb, hRb, hWwa, sameLoc_trans (sameLoc_symm hl) hla⟩))) (rfS hwa))
  | some wb =>
    obtain ⟨-, hWwb, hlb⟩ := hG.rf_dom b wb hb
    have hlab : G.sameLoc a wb := sameLoc_trans hl hlb
    have hawb : a ≠ wb := fun h => hWa (h ▸ hWwb)
    have hA : (frAll : RE Md X V O).den G a wb := by
      cases ha : G.rf a with
      | none => exact .inr ⟨hawb, ha, hRa, hWwb, hlab⟩
      | some wa =>
        have hne' : wa ≠ wb := fun h => hne (by rw [ha, hb, h])
        obtain ⟨-, hWwa, hla⟩ := hG.rf_dom a wa ha
        rcases hG.co_total wa wb hWwa hWwb (sameLoc_trans (sameLoc_symm hla) hlab) hne' with h | h
        · exact .inl ⟨hawb, wa, ha, h⟩
        · exact (hc a (.tail (.tail (.single (pl hab hl))
            (frS (.inl ⟨hba ha, wb, hb, h⟩))) (rfS ha))).elim
    have hmw := (mem_of_rf hG hb).2
    have hmb := (mem_of_rf hG hb).1
    have ht : wb.tid ≠ b.tid := by
      intro ht
      rcases Nat.lt_trichotomy wb.idx b.idx with hi | hi | hi
      · rcases Nat.lt_trichotomy a.idx wb.idx with hj | hj | hj
        · exact hnw wb hWwb ⟨hab.1.trans ht.symm, hj, hmw⟩ ⟨ht, hi, hmb⟩ (sameLoc_symm hlab)
        · exact hawb (eid_ext (hab.1.trans ht.symm) hj)
        · exact hc wb (.tail (.single (pl ⟨ht.trans hab.1.symm, hj, mem_of_has hRa⟩
            (sameLoc_symm hlab))) (frS hA))
      · rw [eid_ext ht hi] at hb; exact hc b (.single (rfS hb))
      · exact hc b (.tail (.single (pl ⟨ht.symm, hi, hmw⟩ hlb)) (rfS hb))
    obtain ⟨lw, hlw⟩ := Option.isSome_iff_exists.mp hmw
    obtain ⟨lb, hlb'⟩ := Option.isSome_iff_exists.mp hmb
    exact ⟨wb, hA, hb, lw, lb, hlw, hlb', decide_eq_true ht⟩

/-- **The model with rule 2 accepts the graphs RVWMO accepts**: on a consistent graph, the main
axiom's relation with rule 2's pairs added is still acyclic. (The converse is monotonicity.) -/
theorem acyclic_rule2 {src : Sourceless} (hG : G.Wf) (hc : (cat : Cat Md X V O).cons src G) :
    Acyclic (Rel.union ((main : RE Md X V O).den G) (rule2 G)) := by
  have hcoh : Acyclic ((coh : RE Md X V O).den G) := hc.2.2 _ (List.Mem.head _)
  have hmain : Acyclic ((main : RE Md X V O).den G) := hc.2.2 _ (.tail _ (List.Mem.head _))
  intro a ha
  refine hmain a (transGen_flatten (transGen_mono (fun x y h => ?_) ha))
  rcases h with h | h
  · exact .single h
  · obtain ⟨w, h1, h2⟩ := rule2_sub hG hcoh h
    exact .tail (.single (.inr (.inr (.inl h1)))) (.inr (.inl h2))

/-! ## RVWMO reads modes only through the classifiers -/

section MapMd
variable {Md' : Type} [ModeClass Md'] {f : Md → Md'}

/-- **RVWMO over `Md'`, pulled back along a map that preserves what an ordering model reads, is
RVWMO over `Md`** (`ModeClass.PreservesOrd`: release, acquire, sequential consistency, the fence
classifier, exclusivity, dependencies and pairing). A propositional equality of models: each mode
filter is rewritten through `Lab.md_mapMd`. With `Cat.cons_mapMd`, RVWMO gives the same verdict on
a graph and on its image (`cons_mapMd`), so an instruction set's mode type and any other with the
same classification (one built from access strengths, say, `Model.Modes`) are interchangeable. -/
theorem comap_cat (hf : ModeClass.PreservesOrd f) :
    (cat : Cat Md' X V O).comap f = (cat : Cat Md X V O) := by
  have hrel : ∀ m, ModeClass.rel (f m) = ModeClass.rel m := fun m => congrFun hf.rel m
  have hacq : ∀ m, ModeClass.acq (f m) = ModeClass.acq m := fun m => congrFun hf.acq m
  have hsc : ∀ m, ModeClass.sc (f m) = ModeClass.sc m := fun m => congrFun hf.sc m
  have hexcl : ∀ m, ModeClass.excl (f m) = ModeClass.excl m := fun m => congrFun hf.excl m
  simp only [cat, ppo, coh, main, fence, isM, accM, updX, Cat.comap, List.map, Ax.comap,
    RE.comap, RE.poLoc, RE.po, RE.poStep, RE.loc, RE.acc, RE.filt, RE.rfi, RE.int, RE.rfe, RE.ext,
    RE.frAll, RE.com, RE.coe, RE.fre, RE.atomicity, RE.fenced, RE.dep, RE.rmw, RE.citesB,
    Lab.isMem, Lab.md_mapMd, Lab.isW_mapMd, Lab.isR_mapMd, Lab.isU_mapMd, Lab.isF_mapMd,
    RE.poStepB_mapMd, RE.locB_mapMd, RE.cauB_mapMd, Cat.causalAx, RE.cau, RE.star, RE.opt, RE.id,
    Function.comp_def, hrel, hacq, hsc, hexcl, hf.orders, hf.deps, hf.pair?]

/-- **RVWMO gives the same verdict on a graph and on its image** along a map that preserves what
an ordering model reads. -/
theorem cons_mapMd (hf : ModeClass.PreservesOrd f) (src : Sourceless) (G : Graph Md X V O) :
    (cat : Cat Md' X V O).cons src (G.mapMd f) ↔ (cat : Cat Md X V O).cons src G := by
  rw [Cat.cons_mapMd, comap_cat hf]

end MapMd

/-! ## Mixed sizes: the main axiom over whole accesses -/

section Acc
variable {γ : Type} [DecidableEq γ]

/-- **RVWMO over whole accesses**, for accesses that cover several locations, each access one
group of events (`grp`, the language's): the main axiom is lifted over accesses (`RE.liftAccess`),
so that no access's event comes between two events of another in the global memory order, and the
other axioms stay per location, as RVWMO states its load value axiom per byte. Happens-before is
lifted too. -/
def catAcc (grp : Md → Option γ) : Cat Md X V O where
  axs := [.acyclic coh, .acyclic (liftAccess grp main), .empty (inter rmw (seq fre coe)),
    .irrefl atomicity, Cat.causalAx]
  hb := plus (liftAccess grp (union ppo rfe))

variable {grp : Md → Option γ}

/-- **With no groups, RVWMO over accesses is RVWMO** on a well-formed graph: the same consistent
graphs (`RE.den_liftAccess_of_none`). -/
theorem cons_catAcc_of_none (hG : G.Wf) (h : ∀ m, grp m = none) (src : Sourceless) :
    (catAcc grp : Cat Md X V O).cons src G ↔ (cat : Cat Md X V O).cons src G := by
  simp only [Cat.cons, catAcc, cat, List.forall_mem_cons, Ax.holds, den_liftAccess_of_none hG h]

/-- With no groups, RVWMO over accesses has RVWMO's happens-before on a well-formed graph. -/
theorem hb_catAcc_of_none (hG : G.Wf) (h : ∀ m, grp m = none) :
    (catAcc grp : Cat Md X V O).hb.den G = (cat : Cat Md X V O).hb.den G := by
  simp only [catAcc, cat, den, den_liftAccess_of_none hG h]

/-- **Single-copy atomicity under RVWMO over accesses** (`Graph.Wf.sees_of_liftAccess`): on a
consistent graph, a read access whose read `y` reads from a write access of another thread sees,
at the location of each of its reads `x` where that access writes, that access's write `w` there or
a later one. -/
theorem sees_of_catAcc {src : Sourceless} (hG : G.Wf) (hc : (catAcc grp : Cat Md X V O).cons src G)
    {x y w' w : Eid} (hxy : (opt (sameAccess grp)).den G x y) (hy : G.rf y = some w')
    (ht : w'.tid ≠ y.tid) (hww : (opt (sameAccess grp)).den G w' w) (hx : G.isR x)
    (hw : G.isW w) (hl : G.sameLoc x w) : G.Sees x w :=
  hG.sees_of_liftAccess (hc.2.2 _ (.tail _ (.head _))) (fun _ _ h => .inr (.inl h))
    (fun _ _ h => .inr (.inr (.inl h))) hxy hy ht hww hx hw hl

/-- **No tearing between write accesses that cover the read, under RVWMO over accesses**
(`Graph.Wf.untorn_of_liftAccess`): on a consistent graph, a read access whose reads `x` and `y` read
from write accesses of other threads, each with a write at the other read's location, reads from one
write access. -/
theorem untorn_of_catAcc {src : Sourceless} (hG : G.Wf)
    (hc : (catAcc grp : Cat Md X V O).cons src G) {x y w₁ w₂ w₁' w₂' : Eid}
    (hxy : (opt (sameAccess grp)).den G x y) (hx : G.rf x = some w₁) (hy : G.rf y = some w₂)
    (ht₁ : w₁.tid ≠ x.tid) (ht₂ : w₂.tid ≠ y.tid) (h₁ : (opt (sameAccess grp)).den G w₁ w₁')
    (h₂ : (opt (sameAccess grp)).den G w₂ w₂') (hw₁ : G.isW w₁') (hw₂ : G.isW w₂')
    (hl₁ : G.sameLoc y w₁') (hl₂ : G.sameLoc x w₂') : (opt (sameAccess grp)).den G w₁ w₂ :=
  hG.untorn_of_liftAccess (hc.2.2 _ (.tail _ (.head _))) (fun _ _ h => .inr (.inl h))
    (fun _ _ h => .inr (.inr (.inl h))) (fun _ _ h => .inl h) hxy hx hy ht₁ ht₂ h₁ h₂ hw₁ hw₂
    hl₁ hl₂

end Acc

end Rvwmo

end FVM.Memory.WeakModels
