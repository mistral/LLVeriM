import FVM.Libraries.Concurrency.Pool.Basic

/-!
# The pool's rendezvous moves: arrivals first

The pool keeps every rendezvous's numbering of its meetings sound (`Cfg.RdvsOk`, `Rdv.Ok`): a
creation adds a new rendezvous, whose numbering is sound, and an arrival or a quit keeps it
(`Cfg.rdvMove_rdvsOk`). So the event of an arrival names a meeting that has no result yet
(`Cfg.rdvMove_meet_fresh`): every arrival at meeting `(r, n)` comes before the meeting completes,
hence before every leave of it, which waits for its result (`Cfg.rdvMove`). That is the property a
model of runs reads when it orders a meeting's synchronising arrivals before its leaves (the clock
pass, `FVM.Memory.Races.HbRun.step`, and the graph's labels, `PoolEv.lab`). Along a run it is
`PostUB.Reach.meetInv` (`Pool.Shape.Rendezvous`).
-/

namespace FVM.Concurrency

variable {σ μ ε E C R M : Type}

/-- **Every rendezvous of a configuration numbers its meetings soundly** (`Rdv.Ok`). -/
def Cfg.RdvsOk (k : Cfg σ μ E C R) : Prop := ∀ o ∈ k.rdvs, o.Ok

/-- The object `Cfg.rdv?` finds is one of the configuration's rendezvous. -/
theorem Cfg.rdv?_mem {k : Cfg σ μ E C R} {r : Tid} {o : Rdv} (h : k.rdv? r = some o) :
    o ∈ k.rdvs :=
  List.mem_of_find?_eq_some h

/-- Replacing a rendezvous by one whose numbering is sound keeps every numbering sound. -/
theorem Cfg.RdvsOk.setRdv {k : Cfg σ μ E C R} (h : k.RdvsOk) {o : Rdv} (ho : o.Ok) :
    (k.setRdv o).RdvsOk := by
  intro u hu
  change u ∈ k.rdvs.map (fun u => if u.id = o.id then o else u) at hu
  rw [List.mem_map] at hu
  obtain ⟨u', hu', rfl⟩ := hu
  split
  · exact ho
  · exact h u' hu'

/-- Creating a rendezvous keeps every numbering sound. -/
theorem Cfg.RdvsOk.createRdv {k : Cfg σ μ E C R} (h : k.RdvsOk) (i : Tid) (th : Thr σ μ E C R)
    (s : Bool) (c : C) (eo : Bool) : (k.createRdv i th s c eo).RdvsOk := by
  intro o ho
  change o ∈ k.rdvs ++ [Rdv.mk' th.next s eo] at ho
  rw [List.mem_append, List.mem_singleton] at ho
  rcases ho with ho | rfl
  · exact h o ho
  · exact Rdv.ok_mk' _ _ _

/-- **A rendezvous move keeps every rendezvous's numbering sound.** -/
theorem Cfg.rdvMove_rdvsOk {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {q : RdvReq C}
    {l : List (Ev E M)} {x : Except (Fault ε) Unit} (h : k.RdvsOk)
    (hm : k.rdvMove i th q = some (.ret l (x, k'))) : k'.RdvsOk := by
  cases q with
  | new s f eo =>
    simp only [Cfg.rdvMove] at hm
    cases hm
    exact h.createRdv _ _ _ _ _
  | meet r key ms v kd f =>
    simp only [Cfg.rdvMove] at hm
    cases hr : k.rdv? r with
    | none => simp only [hr] at hm; cases hm; exact h
    | some o =>
      simp only [hr] at hm
      cases hme : o.meet i key ms v with
      | error w => simp only [hme] at hm; cases hm; exact h
      | ok p =>
        obtain ⟨o', n⟩ := p
        simp only [hme] at hm
        cases hm
        exact (h.setRdv ((h o (Cfg.rdv?_mem hr)).meet hme))
  | gathered r n _ f =>
    simp only [Cfg.rdvMove] at hm
    cases hr : k.rdv? r with
    | none => simp only [hr] at hm; cases hm
    | some o =>
      simp only [hr] at hm
      cases hres : o.result n with
      | some g => simp only [hres] at hm; cases hm; exact h
      | none =>
        simp only [hres] at hm
        split at hm
        · cases hm; exact h
        · cases hm
  | quit r kd c =>
    simp only [Cfg.rdvMove] at hm
    cases hr : k.rdv? r with
    | none => simp only [hr] at hm; cases hm; exact h
    | some o =>
      simp only [hr] at hm
      cases hq : o.quit i with
      | error w => simp only [hq] at hm; cases hm; exact h
      | ok o' =>
        simp only [hq] at hm
        cases hm
        exact h.setRdv ((h o (Cfg.rdv?_mem hr)).quit hq)

/-- **Arrivals first, at a move**: in a configuration whose rendezvous number their meetings
soundly, an arrival's event names a meeting that has no result yet. -/
theorem Cfg.rdvMove_meet_fresh {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {r : Tid}
    {key : BKey} {ms : List Tid} {v : List Nat} {kd : DropKind} {f : Gather → C} {n : Nat}
    {x : Except (Fault ε) Unit} {o : Rdv} (h : k.RdvsOk) (ho : k.rdv? r = some o)
    (hm : k.rdvMove i th (.meet r key ms v kd f) =
      some (.ret [(i, (.rdv r (.meet n kd) : PoolEv E M))] (x, k'))) :
    o.result n = none := by
  simp only [Cfg.rdvMove, ho] at hm
  cases hme : o.meet i key ms v with
  | error w =>
    simp only [hme] at hm
    cases hm
  | ok p =>
    obtain ⟨o', n'⟩ := p
    simp only [hme, Option.some.injEq, T.ret.injEq, List.cons.injEq, Prod.mk.injEq,
      PoolEv.rdv.injEq, RdvEv.meet.injEq, and_true] at hm
    obtain ⟨⟨-, -, rfl⟩, -⟩ := hm
    cases hres : o.result n' with
    | none => rfl
    | some g => exact absurd rfl (Rdv.meet_fresh (h o (Cfg.rdv?_mem ho)) hres hme)

end FVM.Concurrency
