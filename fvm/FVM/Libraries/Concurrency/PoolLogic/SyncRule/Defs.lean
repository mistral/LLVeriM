import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Carry

/-!
# Barriers and rendezvous in one program: the definitions

The definitions of the pool logic at one ghost component holding both the barriers' ghost state
(`PoolLogic.PhaseRule`) and the rendezvous's (`PoolLogic.RdvRule`), for a program whose threads
synchronise at both (`PoolLogic.SyncRule`). A thread's view (`SyncV`) is its join permissions, its
barrier slots, its rendezvous slots and its count of creations; its request assertion is the
phase rule's at a barrier request and the meeting rule's at a rendezvous request, each read at the
view's other parts (`barInv`, `rdvInv`), with **the level rule across both kinds** (`BarCross`,
`RdvCross`): a thread waits at a barrier's phase or at a meeting only if every slot of the other
kind it holds that is not over has a higher level at its next phase or meetings than the phase or
meeting it waits at. The agreement (`SyncOkAll`) is each logic's, with the cross-kind level rule of
the waiting slots (`CrossOk`). Levels belong to phases and meetings, so a thread alternates between
the kinds with levels rising along its order (a meeting, a phase, a meeting: `1`, `2`, `3`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

/-- **A thread's view at the combined component**: its join permissions, its barrier slots, its
rendezvous slots and its count of creations. -/
abbrev SyncV (X Blk Loc Cell Info : Type) :=
  Perms X × BarView Blk Loc Cell Info × RdvView Blk Loc Cell Info × Nat

/-- **The combined ghost state**: join permissions, the barriers', the rendezvous's, the counts of
creations. -/
abbrev SyncG (X Blk Loc Cell Info : Type) :=
  Ghost X × BarGhost Blk Loc Cell Info × RdvGhost Blk Loc Cell Info × (Tid → Nat)

/-- **The level rule across kinds, in the ghost state**: a thread waiting at a barrier's phase holds
only rendezvous slots above the phase's level (`RdvProtocol.above`), and a thread waiting at a
meeting holds only barrier slots whose phases are over or whose next phase is of a level above the
meeting's, an idle slot at its phase, a pending one at the phase after the one it arrived at. -/
structure CrossOk {Blk Loc Cell Info : Type} (bg : BarGhost Blk Loc Cell Info)
    (rg : RdvGhost Blk Loc Cell Info) : Prop where
  /-- a thread waiting at a barrier's phase -/
  bar : ∀ b s t n π r t' p π', bg.slot b s = some (.wait t n) → bg.protocol b = some π →
    rg.slot r t' = some (.idle t p) → rg.protocol r = some π' → π'.above t' p (π.level n)
  /-- a thread waiting at a meeting -/
  rdv : ∀ r t j v π b s n π', rg.slot r t = some (.wait j v) → rg.protocol r = some π →
    bg.slot b s = some (.idle t n) → bg.protocol b = some π' → n < π'.phases →
      π.level j < π'.level n
  /-- a thread waiting at a meeting, at its slots pending at a phase before the last -/
  rdv_pend : ∀ r t j v π b s n π', rg.slot r t = some (.wait j v) → rg.protocol r = some π →
    bg.slot b s = some (.pend t n) → bg.protocol b = some π' → n + 1 < π'.phases →
      π.level j < π'.level (n + 1)

/-- **The combined component agrees with a configuration, its holders blocked only on the joins `jn`
admits**, for what barrier phases carry `cy` and what meetings carry `rc`: the join permissions as
`HoldOk` says, the barriers as `BarsOk` and the rendezvous as `MeetsOk`, both at `jn` (a holder of a
slot of either kind is neither finished nor blocked on a join, except a join `jn` admits), the
counts as the threads', the level rule across kinds (`CrossOk`), what barrier phases carry
(`CarryOk`) and what meetings carry (`MeetCarryOk`). Provisional: the parameter `jn`. -/
def SyncOkJ (cy : BarCarry Blk Loc Cell Info) (g : SyncG X Blk Loc Cell Info)
    (k : Cfg σ μ E C R) (rc : RdvCarry Blk Loc Cell Info) (jn : Tid → Tid → Prop) : Prop :=
  HoldOk g.1 k ∧ BarsOk g.2.1 k jn ∧ MeetsOk g.2.2.1 k jn ∧ KidsOk g.2.2.2 k ∧
    CrossOk g.2.1 g.2.2.1 ∧ CarryOk cy g.2.1 k ∧ MeetCarryOk rc g.2.1 g.2.2.1

/-- **The combined component agrees with a configuration**, for what barrier phases carry `cy`
and what meetings carry `rc` (nothing by default): `SyncOkJ` at the relation that admits no join,
so a holder of a slot of either kind is neither finished nor blocked on a join. -/
def SyncOkAll (cy : BarCarry Blk Loc Cell Info) (g : SyncG X Blk Loc Cell Info)
    (k : Cfg σ μ E C R) (rc : RdvCarry Blk Loc Cell Info := RdvCarry.none) : Prop :=
  SyncOkJ cy g k rc (fun _ _ => False)

/-! ## Steady threads

Provisional: the steady threads' notions below have no language user yet (CONTRIBUTING, "Stability
tiers"). -/

/-- **A steady status**: not blocked on a join, not waiting for a phase or a meeting, and not at a
request that would make it wait there (an arrival that waits, a meet). Provisional. A steady thread
may still wait on a condition or at a detach, which the pool counts as able to move (`Cfg.live`), so
it may wait there for good: the status stops nothing a join of it needs. -/
def Status.Steady : Status μ C R → Prop
  | .blocked (.join _ _) => False
  | .blocked (.bar (.arrive _ _ _ opt)) => opt.wait = false
  | .blocked (.bar (.phase _ _ _)) => False
  | .blocked (.bar (.rdv (.meet _ _ _ _ _ _))) => False
  | .blocked (.bar (.rdv (.gathered _ _ _ _))) => False
  | _ => True

/-- **The threads of the indices `q` names are steady** (in the ghost state `g`): each one's status
is steady (`Status.Steady`). Provisional. -/
def SteadyOk (q : X → Prop) (g : Ghost X) (k : Cfg σ μ E C R) : Prop :=
  ∀ t th, k.get t = some th → q (g.ix t) → th.status.Steady

/-- **The joins a holder may block on, for the indices `q` names**: thread `t` may wait to join `u`
while it holds slots when it holds `u`'s join permission (`Ghost.hold`) and `u`'s index is one `q`
names. Provisional. -/
def steadyJn (q : X → Prop) (g : Ghost X) (t u : Tid) : Prop := g.hold u = some t ∧ q (g.ix u)

/-- **The combined component agrees with a configuration, with steady threads**, for the indices
of such threads `sd` (`none`, the default: none, and then exactly `SyncOkAll`): the agreement at
the joins `steadyJn` admits (`SyncOkJ`), and the threads of those indices are steady (`SteadyOk`).
Provisional. -/
def SyncOkS (cy : BarCarry Blk Loc Cell Info) (rc : RdvCarry Blk Loc Cell Info) :
    Option (X → Prop) → SyncG X Blk Loc Cell Info → Cfg σ μ E C R → Prop
  | none, g, k => SyncOkAll cy g k rc
  | some q, g, k => SyncOkJ cy g k rc (steadyJn q g.1) ∧ SteadyOk q g.1 k

/-- What the combined component holds: what the barriers and the rendezvous hold. -/
def syncHeld (g : SyncG X Blk Loc Cell Info) (k : Cfg σ μ E C R) : MProp Blk Loc Cell Info :=
  barsHeld g.2.1 k ∗ rdvsHeld g.2.2.1

/-! ## The assertions -/

section Assn

variable (Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E)
  (Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E)

/-- A running assertion at the barrier logic's views, at rendezvous view `rv` and count `kd`. -/
def barInv (rv : RdvView Blk Loc Cell Info) (kd : Nat) :
    Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E :=
  fun j x w c => Inv j x (w.1, w.2, rv, kd) c

/-- A blocked assertion at the barrier logic's views, at rendezvous view `rv` and count `kd`. -/
def barWt (rv : RdvView Blk Loc Cell Info) (kd : Nat) :
    Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E :=
  fun j x w wt => Wt j x (w.1, w.2, rv, kd) wt

/-- A running assertion at the meeting rule's views, at barrier view `bv`. -/
def rdvInv (bv : BarView Blk Loc Cell Info) :
    Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E :=
  fun j x w c => Inv j x (w.1, bv, w.2.1, w.2.2) c

/-- A blocked assertion at the meeting rule's views, at barrier view `bv`. -/
def rdvWt (bv : BarView Blk Loc Cell Info) :
    Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E :=
  fun j x w wt => Wt j x (w.1, bv, w.2.1, w.2.2) wt

/-- **The level rule across kinds at an arrival at barrier `b`**: every rendezvous slot is above
the level of the next phase of `b`'s slots whose phases are not over (the phase the arrival is
at), each meeting ahead of it of a higher level (`RdvProtocol.above`). -/
def BarCross (v : SyncV X Blk Loc Cell Info) (b : Tid) : Prop :=
  ∀ sl (π : BarProtocol Blk Loc Cell Info) n, v.2.1 b sl = some (π, n) → n < π.phases →
    ∀ r t (π' : RdvProtocol Blk Loc Cell Info) p, v.2.2.1 r t = some (π', p) →
      π'.above t p (π.level n)

/-- **The level rule across kinds at an arrival of thread `i` at rendezvous `r`**: every barrier
slot whose phases are not over is of a higher level at its next phase (`BarProtocol.nextAt`, a
pending slot's being the one after the phase it arrived at) than the meeting the arrival is at, the
first at or after the slot's position that lists `i`. -/
def RdvCross (v : SyncV X Blk Loc Cell Info) (r i : Tid) : Prop :=
  ∀ (π : RdvProtocol Blk Loc Cell Info) p j, v.2.2.1 r i = some (π, p) → p ≤ j →
    j < π.meetings → i ∈ π.mem j → (∀ j', p ≤ j' → j' < j → i ∉ π.mem j') →
    ∀ b s (π' : BarProtocol Blk Loc Cell Info) n, v.2.1 b s = some (π', n) →
      π'.nextAt n < π'.phases → π.level j < π'.level (π'.nextAt n)

/-- **Thread `i`'s assertion at a request the combined component answers**, for what a barrier
slot may hand in at its arrival (`carryIn`, `BarCarry.carryIn`) and what a member may hand in at a
meeting (`meetIn`, `RdvCarry.meetIn`): at a creation, the creator's
assertion at the id the pool gives, `i.child kids`, the count `kids` being the view's
(`barNewAssn`, at the thread's rendezvous view, its count moved on), so that a specification can
name the barrier its thread creates, and a sibling's the barrier its parent or sibling created; at
another barrier request, the phase rule's (`barRequestAssn`) at the thread's rendezvous view,
with the level rule across kinds at an arrival; at a test and at a free, the phase rule's too
(a free's: the thread holds every entry of the barrier, `BarView.HoldsAll`); at a rendezvous
request, the meeting rule's (`rdvRequestAssn`) at the thread's barrier view, with the level rule
across kinds at an arrival, and barrier entries `W` handed in for the meeting to carry: entries the
thread sees (`BarView.Sub`), that a meeting may carry (`BarView.MCarried`), what `meetIn` allows at
the meeting the arrival is at with the payload it brings, and nothing unless every member of the
meeting attends it (so that no quit completes a meeting that carries entries); the thread waits
with its barrier view without `W`. -/
def syncRequestAssn
    (carryIn : BarProtocol Blk Loc Cell Info → Nat → Nat → BarView Blk Loc Cell Info → Prop)
    (meetIn : RdvProtocol Blk Loc Cell Info → Nat → Tid → List Nat → BarView Blk Loc Cell Info →
      Prop)
    (Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E)
    (i : Tid) (x : X) (v : SyncV X Blk Loc Cell Info) :
    BarReq C → SAssn Blk Loc Cell Info σ E
  | .new n st f _ => barNewAssn (barInv Inv v.2.2.1 (v.2.2.2 + 1)) i x (v.1, v.2.1) n st f
      (i.child v.2.2.2)
  | .arrive b key c opt => fun o s h a => BarCross v b ∧
      barRequestAssn carryIn (barInv Inv v.2.2.1 v.2.2.2) (barWt Wt v.2.2.1 v.2.2.2) i x (v.1, v.2.1)
        (.arrive b key c opt) o s h a
  | .phase b n c => Wt i x v (.bar (.phase b n c))
  | .drop b kd c => barRequestAssn carryIn (barInv Inv v.2.2.1 v.2.2.2) (barWt Wt v.2.2.1 v.2.2.2)
      i x (v.1, v.2.1) (.drop b kd c)
  | .test b sel k => barRequestAssn carryIn (barInv Inv v.2.2.1 v.2.2.2) (barWt Wt v.2.2.1 v.2.2.2)
      i x (v.1, v.2.1) (.test b sel k)
  | .free b k => barRequestAssn carryIn (barInv Inv v.2.2.1 v.2.2.2) (barWt Wt v.2.2.1 v.2.2.2)
      i x (v.1, v.2.1) (.free b k)
  | .rdv (.meet r key ms val kd f) => fun o s h a => RdvCross v r i ∧
      ∃ W : BarView Blk Loc Cell Info, W.Sub v.2.1 ∧ W.MCarried ∧
        (∀ (π : RdvProtocol Blk Loc Cell Info) p j, v.2.2.1 r i = some (π, p) → p ≤ j →
          j < π.meetings → i ∈ π.mem j → (∀ j', p ≤ j' → j' < j → i ∉ π.mem j') →
          meetIn π j i val W ∧ (W ≠ BarView.empty → π.live j = π.mem j)) ∧
        rdvRequestAssn (rdvInv Inv (v.2.1.without W)) (rdvWt Wt (v.2.1.without W)) i x
          (v.1, v.2.2.1, v.2.2.2) (.rdv (.meet r key ms val kd f)) o s h a
  | .rdv q => rdvRequestAssn (rdvInv Inv v.2.1) (rdvWt Wt v.2.1) i x (v.1, v.2.2.1, v.2.2.2)
      (.rdv q)

/-- **What the specification owes the combined component's moves**, for what barrier phases
carry `cy` and what meetings carry `rc`: the phase rule's leave and the meeting rule's, at full
views. The former takes out `post n sl` and the slot's share `G` of what the slots handed in
(`Ws`), as `cy.carryOut` says, and resumes with the share in its barrier view; the latter takes out
`post j i g` and its share `G` of what the members handed in (`Ws`), as `rc.meetOut` says, and
resumes at the meeting's gather `g`, whose entry for the thread is the payload it brought, with the
share in its barrier view. -/
def syncObligation (cy : BarCarry Blk Loc Cell Info) (rc : RdvCarry Blk Loc Cell Info)
    (Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E) :
    Prop :=
  (∀ i x (v : SyncV X Blk Loc Cell Info) b n c sl (π : BarProtocol Blk Loc Cell Info) o s h a,
    v.2.1 b sl = some (π, n + 1) → ∀ Ws G, cy.carryOut π n sl Ws G → G.Carried b →
    (Wt i x v (.bar (.phase b n c)) o s h ∗ π.post n sl) a →
    Inv i x (v.1, v.2.1.union G, v.2.2.1, v.2.2.2) c o s h a) ∧
  (∀ i x (v : SyncV X Blk Loc Cell Info) r n val f (π : RdvProtocol Blk Loc Cell Info) j g o s h a,
    v.2.2.1 r i = some (π, j + 1) → (∃ vals, g = π.gatherOf j vals ∧ vals i = val) →
    ∀ Ws G, rc.meetOut π j i g Ws G → G.MCarried →
    (Wt i x v (.bar (.rdv (.gathered r n val f))) o s h ∗ π.post j i g) a →
    Inv i x (v.1, v.2.1.union G, v.2.2.1, v.2.2.2) (f g) o s h a)

end Assn

/-- **How a step may end at the combined component**: a thread finishes, or blocks on a join, only
with every slot of both kinds over; a step never waits for a phase or a meeting directly. -/
def SyncEndOk (v : SyncV X Blk Loc Cell Info) : Next σ μ C R → Prop
  | .done _ => v.2.1.Idle ∧ v.2.2.1.Idle
  | .block (.join _ _) => v.2.1.Idle ∧ v.2.2.1.Idle
  | .block (.bar (.phase _ _ _)) => False
  | .block (.bar (.rdv (.gathered _ _ _ _))) => False
  | _ => True

/-- **How a step of a steady thread may end**: not blocked on a join, nor at an arrival that waits
or a meet (`Status.Steady` of the status it leads to); finishing, running on and spawning are
allowed. Provisional. -/
def SteadyEnd : Next σ μ C R → Prop
  | .block w => (Status.blocked w : Status μ C R).Steady
  | _ => True

/-- **How a step may end, with steady threads** (the indices `q`): as `SyncEndOk`, except that a
thread may block on a join of `t` with slots of either kind not over when it holds `t`'s
permission at an index `q` names. Provisional. -/
def SyncEndJoin (q : X → Prop) (v : SyncV X Blk Loc Cell Info) : Next σ μ C R → Prop
  | .block (.join t _) => (v.2.1.Idle ∧ v.2.2.1.Idle) ∨ ∃ xt, v.1 t = some xt ∧ q xt
  | nx => SyncEndOk v nx

/-- **How a step of a thread of index `x` may end at the combined component**, for the indices of
steady threads `sd`: with none (`none`, the default), as `SyncEndOk` says; with `some q`, a thread
of an index `q` names ends as `SteadyEnd` says, and every thread as `SyncEndJoin` says (it may block
on a join of a thread of such an index while it holds slots). Provisional. -/
def SyncEndOkS : Option (X → Prop) → X → SyncV X Blk Loc Cell Info → Next σ μ C R → Prop
  | none, _, v, nx => SyncEndOk v nx
  | some q, x, v, nx => (q x → SteadyEnd nx) ∧ SyncEndJoin q v nx

end FVM.Concurrency
