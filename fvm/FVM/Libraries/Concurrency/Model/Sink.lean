import FVM.Libraries.Concurrency.Model.SC

/-!
# A new sink keeps a cat model consistent

A decoder extends a partial run by one event (`Graph.snoc`). When the new event `e` is a **sink**
of the base relations (reads-from, coherence and from-reads have no edge leaving it, and lie
inside the old graph's off it: `NewSink`), it stays a sink of every relation a cat model builds from
them, provided the static relations the model uses do not lead out of it either. Then each axiom
`acyclic r` or `irrefl r` survives: a cycle of the new graph through `e` would leave `e`, and a
cycle avoiding it is a cycle of the old graph (docs: graphs and models, "Extension by a sink").
This is extensibility, proved once for the fragment instead of once per relation.

**The syntactic bound** (`RE.Leaves G' e k r`): how far the edges of `r` leaving `e` may go,
`sink` (nowhere), `loop` (only back to `e`) or `any`, derived from the form of `r`:
* the base relations are sinks (`NewSink`); a static relation has the bound it satisfies on the
  new graph: `[p]` and the identity only loop (`leaves_filt`, `leaves_id`); the order within a
  thread and program order are sinks when `e` is the last event of its thread, is not a
  synchronising spawn, is not joined, is the source of no failed-join edge and of no barrier edge
  (`leaves_sb`, `leaves_po`): an event that is neither a synchronising arrival nor a synchronising
  drop, or one of them whose phase no thread has left yet, which is how a pool's log adds one (a
  phase is left only once complete); same location and its complement have no bound;
* a union is bounded by the bound of both sides, an intersection by either side's;
* `a ; b` is a sink when one side is a sink and the other only loops, loops when both loop, and
  has no bound when `a` has none and `b` loops; the closure of a sink or of a loop keeps it;
* the inverse has no bound.

**Off `e`, the relations are the old ones.** Every edge of the new graph between two events other
than `e` is an edge of the old graph (`Rel.SubOff`), for every expression whose sequences have a
right side that at most loops and whose closures at most loop: a path of the new graph between
old events cannot pass through `e`, since nothing that only loops leaves it. Same location, its
complement and the inverse keep it too, so they may be met with a sink (`po ∩ loc`, `hb ∩ loc`).

So the cat fragment's static part may filter (`[p]`), meet (`∩ loc`) or follow `sb` and `po`
anywhere, and a model whose axioms are `acyclic` or `irrefl` of sink-bounded expressions is
extensible by a sink (`Cat.cons_of_sink`). SC is (`SC.axs_leaves`). The causal axiom passes where
program order is a sink and no causal edge leaves the new event (`Cat.causalAx_leaves`,
`RE.leaves_cau`), as at an access, a fence or an observable event (`Graph.not_cau_of_lab`). An
`empty r` axiom is not covered: an edge into `e` can make `r` non-empty.
-/

namespace FVM.Concurrency

open Graph RE

variable {Md X V O : Type}

/-! ## Bounds on the edges leaving an event -/

/-- How far the edges of a relation that leave an event may go: nowhere, only back to the event,
or anywhere. -/
inductive Leaving where
  /-- no edge leaves the event -/
  | sink
  /-- only the loop at the event -/
  | loop
  /-- no bound -/
  | any
  deriving DecidableEq, Repr

/-- The edges of `r` leaving `e` are bounded by `k`. -/
def Leaving.Holds (r : Rel) (e : Eid) : Leaving → Prop
  | .sink => ∀ b, ¬ r e b
  | .loop => ∀ b, r e b → b = e
  | .any => True

/-- **Off `e`, `r` is inside `s`**: every edge of `r` between two events other than `e` is an edge
of `s`. -/
def Rel.SubOff (r s : Rel) (e : Eid) : Prop := ∀ a b, a ≠ e → b ≠ e → r a b → s a b

theorem Leaving.Holds.mono {r s : Rel} {e : Eid} (h : ∀ b, r e b → s e b) :
    ∀ {k : Leaving}, k.Holds s e → k.Holds r e
  | .sink, hs => fun b hb => hs b (h b hb)
  | .loop, hs => fun b hb => hs b (h b hb)
  | .any, _ => trivial

/-- Paths of `r` between events other than `e` are paths of `s`, when `r` is inside `s` off `e`
and only loops at `e`: such a path cannot pass through `e`. -/
theorem transGen_subOff {r s : Rel} {e : Eid} (h : Rel.SubOff r s e)
    (hout : ∀ b, r e b → b = e) {a b : Eid} (hab : Relation.TransGen r a b) (ha : a ≠ e)
    (hb : b ≠ e) : Relation.TransGen s a b := by
  induction hab with
  | single h1 => exact .single (h _ _ ha hb h1)
  | @tail c d _ h2 ih =>
    have hc : c ≠ e := fun hc => hb (hout _ (hc ▸ h2))
    exact .tail (ih hc) (h _ _ hc hb h2)

/-- The closure of a relation that only loops at `e` only loops at `e`. -/
theorem transGen_loop {r : Rel} {e : Eid} (hout : ∀ b, r e b → b = e) {b : Eid}
    (h : Relation.TransGen r e b) : b = e := by
  induction h with
  | single h1 => exact hout _ h1
  | tail _ h2 ih => subst ih; exact hout _ h2

/-! ## The new event is a sink of the base relations -/

/-- **`e` is a new sink of `G'` over `G`**: off `e`, `G'` has the labels of `G`, and its
reads-from, coherence and from-reads are inside `G`'s; none of them has an edge leaving `e`. -/
structure NewSink (G G' : Graph Md X V O) (e : Eid) : Prop where
  /-- off `e`, the labels are the old ones -/
  lab : ∀ a, a ≠ e → G'.lab a = G.lab a
  /-- off `e`, reads-from is inside the old one -/
  rf : Rel.SubOff G'.rfE G.rfE e
  /-- off `e`, coherence is inside the old one -/
  co : Rel.SubOff G'.co G.co e
  /-- off `e`, from-reads is inside the old one -/
  fr : Rel.SubOff G'.fr G.fr e
  /-- off `e`, the from-reads of sourceless reads are inside the old ones -/
  frNone : Rel.SubOff G'.frNone G.frNone e
  /-- no event reads from `e` -/
  rf_out : ∀ b, ¬ G'.rfE e b
  /-- no write is coherence-after `e` -/
  co_out : ∀ b, ¬ G'.co e b
  /-- no write is coherence-after the source of `e` -/
  fr_out : ∀ b, ¬ G'.fr e b
  /-- `e` is no sourceless read with a write to its location -/
  frNone_out : ∀ b, ¬ G'.frNone e b

namespace RE

/-- **The bound of an expression's edges leaving a new event `e` of `G'`**, derived from its form
(the module docstring). A static relation carries the bound it satisfies on `G'`. -/
inductive Leaves (G' : Graph Md X V O) (e : Eid) : Leaving → RE Md X V O → Prop where
  /-- a static relation has the bound it satisfies on `G'` -/
  | stat {k : Leaving} {s : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool} :
      k.Holds ((RE.stat s).den G') e → Leaves G' e k (.stat s)
  /-- reads-from is a sink -/
  | rf : Leaves G' e .sink .rf
  /-- coherence is a sink -/
  | co : Leaves G' e .sink .co
  /-- from-reads is a sink -/
  | fr : Leaves G' e .sink .fr
  /-- the from-reads of sourceless reads are a sink -/
  | frNone : Leaves G' e .sink .frNone
  /-- a union has the bound both sides have -/
  | union {k : Leaving} {a b : RE Md X V O} :
      Leaves G' e k a → Leaves G' e k b → Leaves G' e k (.union a b)
  /-- an intersection has the bound of its left side -/
  | interL {k k' : Leaving} {a b : RE Md X V O} :
      Leaves G' e k a → Leaves G' e k' b → Leaves G' e k (.inter a b)
  /-- an intersection has the bound of its right side -/
  | interR {k k' : Leaving} {a b : RE Md X V O} :
      Leaves G' e k a → Leaves G' e k' b → Leaves G' e k' (.inter a b)
  /-- a sink followed by a loop is a sink -/
  | seqS {a b : RE Md X V O} : Leaves G' e .sink a → Leaves G' e .loop b →
      Leaves G' e .sink (.seq a b)
  /-- a loop followed by a sink is a sink -/
  | seqLS {a b : RE Md X V O} : Leaves G' e .loop a → Leaves G' e .sink b →
      Leaves G' e .sink (.seq a b)
  /-- a loop followed by a loop is a loop -/
  | seqL {a b : RE Md X V O} : Leaves G' e .loop a → Leaves G' e .loop b →
      Leaves G' e .loop (.seq a b)
  /-- anything followed by a loop has no bound, but stays the old relation off `e` -/
  | seqA {a b : RE Md X V O} : Leaves G' e .any a → Leaves G' e .loop b →
      Leaves G' e .any (.seq a b)
  /-- the closure of a sink is a sink -/
  | plusS {a : RE Md X V O} : Leaves G' e .sink a → Leaves G' e .sink (.plus a)
  /-- the closure of a loop is a loop -/
  | plusL {a : RE Md X V O} : Leaves G' e .loop a → Leaves G' e .loop (.plus a)
  /-- an inverse has no bound -/
  | inv {k : Leaving} {a : RE Md X V O} : Leaves G' e k a → Leaves G' e .any (.inv a)
  /-- a sink only loops -/
  | loop {a : RE Md X V O} : Leaves G' e .sink a → Leaves G' e .loop a
  /-- a bounded relation has no bound -/
  | any {k : Leaving} {a : RE Md X V O} : Leaves G' e k a → Leaves G' e .any a

variable {G G' : Graph Md X V O} {e : Eid}

/-- **The bound is sound**: off `e` the expression's relation on `G'` is inside its relation on
`G`, and its edges leaving `e` are bounded as derived. -/
theorem Leaves.sound (hs : NewSink G G' e) {k : Leaving} {r : RE Md X V O} (h : r.Leaves G' e k) :
    Rel.SubOff (r.den G') (r.den G) e ∧ k.Holds (r.den G') e := by
  induction h with
  | stat h =>
    refine ⟨fun a b ha hb ⟨la, lb, h1, h2, h3⟩ => ⟨la, lb, ?_, ?_, h3⟩, h⟩
    · rwa [← hs.lab a ha]
    · rwa [← hs.lab b hb]
  | rf => exact ⟨hs.rf, hs.rf_out⟩
  | co => exact ⟨hs.co, hs.co_out⟩
  | fr => exact ⟨hs.fr, hs.fr_out⟩
  | frNone => exact ⟨hs.frNone, hs.frNone_out⟩
  | @union k _ _ _ _ iha ihb =>
    refine ⟨fun x y hx hy h => h.imp (iha.1 x y hx hy) (ihb.1 x y hx hy), ?_⟩
    cases k with
    | sink => exact fun y h => h.elim (iha.2 y) (ihb.2 y)
    | loop => exact fun y h => h.elim (iha.2 y) (ihb.2 y)
    | any => trivial
  | interL _ _ iha ihb =>
    exact ⟨fun x y hx hy h => ⟨iha.1 x y hx hy h.1, ihb.1 x y hx hy h.2⟩,
      iha.2.mono fun _ h => h.1⟩
  | interR _ _ iha ihb =>
    exact ⟨fun x y hx hy h => ⟨iha.1 x y hx hy h.1, ihb.1 x y hx hy h.2⟩,
      ihb.2.mono fun _ h => h.2⟩
  | seqS _ _ iha ihb =>
    refine ⟨fun x y hx hy ⟨c, h1, h2⟩ => ?_, fun y ⟨c, h1, _⟩ => iha.2 c h1⟩
    have hc : c ≠ e := fun hc => hy (ihb.2 y (hc ▸ h2))
    exact ⟨c, iha.1 x c hx hc h1, ihb.1 c y hc hy h2⟩
  | seqLS _ _ iha ihb =>
    refine ⟨fun x y hx hy ⟨c, h1, h2⟩ => ?_, fun y ⟨c, h1, h2⟩ => ?_⟩
    · have hc : c ≠ e := fun hc => ihb.2 y (hc ▸ h2)
      exact ⟨c, iha.1 x c hx hc h1, ihb.1 c y hc hy h2⟩
    · have hc := iha.2 c h1; subst hc; exact ihb.2 y h2
  | seqL _ _ iha ihb =>
    refine ⟨fun x y hx hy ⟨c, h1, h2⟩ => ?_, fun y ⟨c, h1, h2⟩ => ?_⟩
    · have hc : c ≠ e := fun hc => hy (ihb.2 y (hc ▸ h2))
      exact ⟨c, iha.1 x c hx hc h1, ihb.1 c y hc hy h2⟩
    · have hc := iha.2 c h1; subst hc; exact ihb.2 y h2
  | seqA _ _ iha ihb =>
    refine ⟨fun x y hx hy ⟨c, h1, h2⟩ => ?_, trivial⟩
    have hc : c ≠ e := fun hc => hy (ihb.2 y (hc ▸ h2))
    exact ⟨c, iha.1 x c hx hc h1, ihb.1 c y hc hy h2⟩
  | plusS _ ih =>
    refine ⟨fun x y hx hy h => transGen_subOff ih.1 (fun b hb => (ih.2 b hb).elim) h hx hy,
      fun y h => ?_⟩
    obtain ⟨c, hc⟩ := transGen_head h
    exact ih.2 c hc
  | plusL _ ih =>
    exact ⟨fun x y hx hy h => transGen_subOff ih.1 ih.2 h hx hy,
      fun y h => transGen_loop ih.2 h⟩
  | inv _ ih => exact ⟨fun x y hx hy h => ih.1 y x hy hx h, trivial⟩
  | loop _ ih => exact ⟨ih.1, fun b hb => (ih.2 b hb).elim⟩
  | any _ ih => exact ⟨ih.1, trivial⟩

/-! ### Bounds of the derived expressions -/

theorem leaves_filt (p : Lab Md X V O → Bool) : (filt p).Leaves G' e .loop :=
  .stat fun _ h => ((den_filt.mp h).1).symm

theorem leaves_id : (RE.id : RE Md X V O).Leaves G' e .loop :=
  .stat fun _ h => ((den_id.mp h).1).symm

theorem leaves_opt {r : RE Md X V O} (h : r.Leaves G' e .loop) : (opt r).Leaves G' e .loop :=
  .union leaves_id h

theorem leaves_star {r : RE Md X V O} (h : r.Leaves G' e .loop) : (star r).Leaves G' e .loop :=
  leaves_opt (.plusL h)

/-- A static relation has no bound. -/
theorem leaves_stat (s : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool) :
    (RE.stat s).Leaves G' e .any :=
  .stat trivial

/-- **The order within a thread is a sink at the last event of its thread.** -/
theorem leaves_sb (hlast : ∀ b, G'.mem b → b.tid = e.tid → b.idx ≤ e.idx) :
    (sb : RE Md X V O).Leaves G' e .sink :=
  .stat fun b h => by
    have h' : (sb : RE Md X V O).den G' e b := h
    rw [den_sb] at h'
    obtain ⟨ht, hi, hb⟩ := h'
    exact absurd (hlast b hb ht.symm) (by omega)

/-- **Program order is a sink at the last event of its thread** that is not a synchronising spawn,
whose thread no event joins, and that no failed-join or barrier edge leaves. -/
theorem leaves_po (hlast : ∀ b, G'.mem b → b.tid = e.tid → b.idx ≤ e.idx)
    (hsp : ∀ u, G'.lab e ≠ some (.spawn u)) (hj : ∀ b, G'.lab b ≠ some (.join e.tid))
    (hbad : ∀ b, ¬ G'.badE e b) (hbar : ∀ b, ¬ G'.barE e b) :
    (po : RE Md X V O).Leaves G' e .sink := by
  refine .plusS (.stat fun b h => ?_)
  have h' : (poStep : RE Md X V O).den G' e b := h
  rw [den_poStep] at h'
  rcases Graph.poStep_iff_union.mp h' with ⟨ht, hi, hb⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨u, h, -⟩ | h | h
  · exact absurd (hlast b hb ht.symm) (by omega)
  · exact hsp _ h
  · exact hj _ h
  · exact hsp _ h
  · exact hbad b h
  · exact hbar b h

theorem leaves_frAll : (frAll : RE Md X V O).Leaves G' e .sink := .union .fr .frNone

/-- Synchronising reads-from is a sink, as reads-from. -/
theorem leaves_rfS [ModeClass Md] : (rfS : RE Md X V O).Leaves G' e .sink :=
  .interL .rf (leaves_stat _)

theorem leaves_com : (com : RE Md X V O).Leaves G' e .sink := .union .rf (.union .co leaves_frAll)

theorem leaves_eco : (eco : RE Md X V O).Leaves G' e .sink := .plusS leaves_com

theorem leaves_atomicity : (atomicity : RE Md X V O).Leaves G' e .sink :=
  .seqLS (leaves_filt _) (.seqS leaves_frAll (.loop .co))

/-- **The causal edges are a sink at an event no causal edge leaves**: one whose label starts none
(`Graph.not_cau_of_lab`), such as an access, a fence or an observable event. -/
theorem leaves_cau (h : ∀ b, ¬ G'.cau e b) : (cau : RE Md X V O).Leaves G' e .sink :=
  .stat fun b hb => h b (den_cau ▸ hb)

end RE

/-! ## Axioms and cat models -/

/-- **An axiom whose relation is a sink at `e`**: `acyclic r` or `irrefl r` with `r` bounded by
`sink`. -/
def Ax.Leaves (G' : Graph Md X V O) (e : Eid) : Ax Md X V O → Prop
  | .acyclic r => r.Leaves G' e .sink
  | .irrefl r => r.Leaves G' e .sink
  | .empty _ => False

variable {G G' : Graph Md X V O} {e : Eid}

/-- **An axiom whose relation is a sink at a new sink `e` survives the extension.** -/
theorem Ax.holds_of_sink (hs : NewSink G G' e) :
    ∀ {ax : Ax Md X V O}, ax.Leaves G' e → ax.holds G → ax.holds G'
  | .acyclic r, hl, h => fun a ha => by
    obtain ⟨hsub, hout⟩ := hl.sound hs
    have hae : a ≠ e := by
      rintro rfl; obtain ⟨c, hc⟩ := transGen_head ha; exact hout c hc
    exact h a (transGen_subOff hsub (fun b hb => (hout b hb).elim) ha hae hae)
  | .irrefl r, hl, h => fun a ha => by
    obtain ⟨hsub, hout⟩ := hl.sound hs
    have hae : a ≠ e := by rintro rfl; exact hout a ha
    exact h a (hsub a a hae hae ha)
  | .empty _, hl, _ => hl.elim

/-- **A cat model whose axioms are sinks at a new sink keeps a graph consistent**, when the new
graph's values and sourceless reads pass. -/
theorem Cat.cons_of_sink {src : Sourceless} {c : Cat Md X V O} (hs : NewSink G G' e)
    (hax : ∀ ax ∈ c.axs, ax.Leaves G' e) (hv : G'.ValOk) (hsrc : src.ok G') (h : c.cons src G) :
    c.cons src G' :=
  ⟨hv, hsrc, fun ax hm => Ax.holds_of_sink hs (hax ax hm) (h.2.2 ax hm)⟩

/-! ## Program order as a sink, and SC -/

section Models

/-- The conditions under which program order is a sink at `e`: `e` is the last event of its
thread, is not a synchronising spawn, no event joins its thread, and no failed-join or barrier edge
leaves it. -/
structure PoSink (G' : Graph Md X V O) (e : Eid) : Prop where
  /-- `e` is the last event of its thread -/
  last : ∀ b, G'.mem b → b.tid = e.tid → b.idx ≤ e.idx
  /-- `e` is no synchronising creation of a thread -/
  not_spawn : ∀ u, G'.lab e ≠ some (.spawn u)
  /-- no event waits for `e`'s thread -/
  not_joined : ∀ b, G'.lab b ≠ some (.join e.tid)
  /-- `e` is neither a failed join attempted before a creation nor a join a failed join follows -/
  not_bad : ∀ b, ¬ G'.badE e b
  /-- no barrier edge leaves `e`: it is no arrival or synchronising drop at a phase that a thread
  has left -/
  not_bar : ∀ b, ¬ G'.barE e b
  /-- no causal edge leaves `e` -/
  not_cau : ∀ b, ¬ G'.cau e b

/-- No failed-join edge leaves an event that is neither a failed join attempted before a creation
nor a join. -/
theorem not_badE_of_lab {G' : Graph Md X V O} {e : Eid} {l : Lab Md X V O} (he : G'.lab e = some l)
    (h1 : ∀ u, l ≠ .early u) (h2 : ∀ u, l ≠ .join u) (b : Eid) : ¬ G'.badE e b := by
  rintro (⟨u, hu, -⟩ | ⟨u, hu, -⟩) <;> rw [he] at hu <;> cases hu
  · exact h1 u rfl
  · exact h2 u rfl

/-- **No barrier edge leaves an event that is neither a synchronising arrival nor a synchronising
drop**: a leave, an unsynchronised arrival or drop, an access, a fence, an observable event, a
thread's creation or join is a sink of the barrier edges. -/
theorem not_barE_of_lab {G' : Graph Md X V O} {e : Eid} {l : Lab Md X V O} (he : G'.lab e = some l)
    (h : ∀ β n, l ≠ .arrive β n) (hd : ∀ β n, l ≠ .drop β n .sync) (b : Eid) :
    ¬ G'.barE e b := by
  rintro ⟨β, n, ⟨hu, -⟩ | ⟨hu, -⟩⟩ <;> rw [he] at hu <;> cases hu
  · exact h β n rfl
  · exact hd β n rfl

/-- **No barrier edge leaves an arrival at a phase no thread has left**: the arrival a pool's log
adds is one, since a phase is left only once complete, after its last arrival. -/
theorem not_barE_of_arrive {G' : Graph Md X V O} {e : Eid} {β n : Nat}
    (he : G'.lab e = some (.arrive β n)) (h : ∀ c d, G'.lab c ≠ some (.leave β n d)) (b : Eid) :
    ¬ G'.barE e b := by
  rintro ⟨β', n', ⟨hu, d, hc⟩ | ⟨hu, -⟩⟩ <;> rw [he] at hu <;> cases hu
  exact h b d hc

theorem PoSink.po (h : PoSink G' e) : (po : RE Md X V O).Leaves G' e .sink :=
  leaves_po h.last h.not_spawn h.not_joined h.not_bad h.not_bar

theorem PoSink.sb (h : PoSink G' e) : (sb : RE Md X V O).Leaves G' e .sink := leaves_sb h.last

/-- **The causal axiom is a sink** where program order is and no causal edge leaves `e`: its
relation starts with a causal edge, followed by a closure of sinks. -/
theorem Cat.causalAx_leaves (hpo : (po : RE Md X V O).Leaves G' e .sink)
    (hc : ∀ b, ¬ G'.cau e b) : (Cat.causalAx : Ax Md X V O).Leaves G' e :=
  .seqS (leaves_cau hc)
    (leaves_star (.union (.loop hpo) (.union (.loop .rf) (.loop (leaves_cau hc)))))

/-- **SC's axioms are sinks** where program order is. -/
theorem SC.axs_leaves (h : PoSink G' e) :
    ∀ ax ∈ (SC.cat : Cat Md X V O).axs, ax.Leaves G' e := by
  intro ax hm
  simp only [SC.cat, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact .union h.po leaves_com
  · exact leaves_atomicity
  · exact Cat.causalAx_leaves h.po h.not_cau

end Models

end FVM.Concurrency
