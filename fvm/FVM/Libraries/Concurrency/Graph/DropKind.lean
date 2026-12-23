/-!
# How a pool event synchronises: a drop, an arrival, a spawn

A member of a barrier may leave its members for good: a _drop_. It then counts toward the expected
number from the phase it drops in on, or from the next one if it arrived in that phase; a phase
whose count an arrival named counts arrivals only. Whether the drop also synchronises as an arrival
at the first phase it counts in does is the language's choice, per drop, as its definition says.
The pool asks the same of two more events, an arrival at a barrier and a spawn, and one type kinds
all three:

* `sync`: the event orders as its kind's synchronising form does: an arrival before the leaves of
  its phase, a drop before those of the first phase it counts in, a spawn before the child's
  events;
* `unsync`: the event orders nothing: a drop or an arrival only stops the phase waiting for the
  member, a spawn only starts the child.

A graph's drop, arrival and spawn labels carry the kind (`Lab.drop`, `Lab.arrive`, `Lab.spawn`): a
synchronising arrival precedes the leaves of its phase, a synchronising drop those of the first
phase it counts in, a synchronising spawn the child's events,
and an unsynchronised one adds no edge of its own (docs: graphs and models, "Program order across
threads"). The pool's events carry it for drops, arrivals and spawns; the graph of a pool run keeps
it in their labels, so an arrival or a spawn that orders nothing is an event of its thread with no
edge of its own. A module of its own,
with no import, so that every module that names a drop shares one type without importing the
others.
-/

namespace FVM.Concurrency

/-- **How a pool event that may synchronise does**: a drop from a barrier, an arrival at one, a
spawn. A graph reads it in a drop's, an arrival's and a spawn's label, for their edges; the pool's
events carry it for drops, arrivals and spawns. -/
inductive DropKind where
  /-- the event orders as its kind's synchronising form does: an arrival before the leaves of its
  phase, a drop before those of the first phase it counts in, a spawn before the child's events -/
  | sync
  /-- the event orders nothing: a drop or an arrival only stops the phase waiting for the member,
  a spawn only starts the child -/
  | unsync
  deriving DecidableEq, Repr

end FVM.Concurrency
