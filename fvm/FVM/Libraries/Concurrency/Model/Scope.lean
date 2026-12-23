import FVM.Libraries.Concurrency.Model.Cat

/-!
# Scopes, places and proxies

On a GPU, an atomic access names a **scope**, a level of the hierarchy of groups the launch
arranges its threads in (a thread block, a cluster of blocks, the device, the system): two accesses
act together (they synchronise, and they do not race) only when each one's scope includes the
other's issuing thread. They act together only through one **proxy**, too: one method of access
(generic, through a texture, asynchronous, …). This module reads the scope classifiers of
`Model.Modes`: `ModeClass.scope`, `ModeClass.place`, `ModeClass.proxy` and `ModeClass.bridges`
(docs: graphs and models, "Scopes, places and proxies").

* **Places and scopes.** A thread's place (`Place`) is its coordinates in the hierarchy, outermost
  first, and a scope is a level of it: scope level `s` at place `p` includes a thread at `p'` when
  their first `s` coordinates agree (`Place.includes`). Two modes are **in scope**
  (`ModeClass.inScope`) when each one's scope includes the other's place: every rule that reads
  scopes asks it of each of the two accesses, so the relation is symmetric.
* **Folded into `apart`.** A language with scopes makes a pair of modes out of each other's scope,
  or through different proxies, apart (the law `ModeClass.ScopedApart`). Synchronising reads-from
  (`RE.rfS`), the models that synchronise through it and the race rules that read `apart` then stop
  taking such a pair to act together, with no change to any of them. `Scoped Md` adds a scope, a
  place and a proxy to a language's mode `Md`, takes every other classifier from it, and folds the
  scope and the proxy into `apart` (`Scoped.scopedApart`).
* **The place in the mode.** Thread numbers alone cannot tell whether two threads share a group
  when the group's size is chosen at run time and the launch creates its threads flat, so the place
  is the mode's: the language stamps each access with its issuing thread's place. When it does
  (`Graph.PlacesAgree`), the scopes read off the modes (`RE.inScope`) are those read off the thread
  numbers through the launch's geometry (`RE.inScopeOf`, `RE.den_inScope_of_placesAgree`).
* **Proxy fences.** A fence may bridge two proxies (`ModeClass.bridges`): it orders the accesses
  through one before it with the accesses through the other after it, along an order the model
  chooses, program order or a causality order (`RE.bridgedBy`).

**Credits.** Scopes, the moral strength that asks each access's scope to include the other's
thread, proxies and proxy fences are the PTX memory model's (NVIDIA, *Parallel Thread Execution
ISA*, version 9.5, chapter "Memory Consistency Model"; D. Lustig, S. Sahasrabuddhe, O. Giroux, "A
Formal Analysis of the NVIDIA PTX Memory Consistency Model", ASPLOS 2019; D. Lustig, S. Cooksey,
O. Giroux, "Mixed-Proxy Extensions for the NVIDIA PTX Memory Consistency Model", ISCA 2022) (docs:
credits, "Graphs and models").
-/

namespace FVM.Concurrency

/-! ## Places and scopes -/

/-- **Scope level `s` at place `p` includes the place `p'`**: the two places agree on their first
`s` coordinates, outermost first. Level `0` includes every place; a level at least as deep as both
places includes only the place itself. -/
def Place.includes (s : Nat) (p p' : Place) : Bool := p.take s == p'.take s

namespace Place

@[simp] theorem includes_zero (p p' : Place) : includes 0 p p' = true := by
  simp [includes]

@[simp] theorem includes_self (s : Nat) (p : Place) : includes s p p = true := by
  simp [includes]

theorem includes_comm (s : Nat) (p p' : Place) : includes s p p' = includes s p' p := by
  unfold includes
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact eq_comm

end Place

namespace ModeClass
variable {Md : Type} [ModeClass Md]

/-- **The two modes are in each other's scope**: each mode's scope, at its own place, includes
the other mode's place (`Place.includes`). Each rule that reads scopes asks inclusion of both
accesses, so the relation is symmetric (`ModeClass.inScope_comm`). The default scope `0` includes
every place, and the default places are all equal: with the defaults every pair is in scope. -/
def inScope (m m' : Md) : Bool :=
  Place.includes (scope m) (place m) (place m') && Place.includes (scope m') (place m') (place m)

theorem inScope_comm (m m' : Md) : inScope m m' = inScope m' m := Bool.and_comm _ _

/-- Two modes at one place are in each other's scope, whatever their scopes. -/
theorem inScope_of_place_eq {m m' : Md} (h : place m = place m') : inScope m m' = true := by
  simp [inScope, h]

/-- Two modes of scope `0`, the default, are in each other's scope, wherever their places. -/
theorem inScope_of_scope_eq_zero {m m' : Md} (h : scope m = 0) (h' : scope m' = 0) :
    inScope m m' = true := by
  simp [inScope, h, h']

end ModeClass

/-- **The law of a scoped mode type**: a pair of modes out of each other's scope
(`ModeClass.inScope`), or through different proxies, is apart. Synchronising reads-from
(`RE.rfS`), and every model and race rule that reads `apart`, then take such a pair not to act
together. `Scoped Md` obeys it (`Scoped.scopedApart`). -/
def ModeClass.ScopedApart (Md : Type) [ModeClass Md] : Prop :=
  ∀ m m' : Md, ModeClass.inScope m m' = false ∨ ModeClass.proxy m ≠ ModeClass.proxy m' →
    ModeClass.apart m m' = true

/-! ## Scoped modes -/

/-- **A scoped mode**: a language's mode with the scope of the access, the place of its issuing
thread and its proxy. Its classification (`ModeClass (Scoped Md)`) is the language mode's, but that
a pair out of each other's scope or through different proxies is apart. -/
structure Scoped (Md : Type) where
  /-- the language's mode: its ordering, its extent, and whatever else the models read of it -/
  base : Md
  /-- the scope of the access: how many levels of their places another access's issuing thread
  must share with this one's for the scope to include it (`Place.includes`) -/
  scope : Nat
  /-- the issuing thread's place in the hierarchy of thread groups, outermost group first -/
  place : Place
  /-- the proxy: the method of access, by number -/
  proxy : Nat
  deriving DecidableEq, Repr

namespace Scoped
variable {Md : Type}

/-- **The two scoped modes act together**: each one's scope includes the other's place, and they
access through one proxy. -/
def together (m m' : Scoped Md) : Bool :=
  Place.includes m.scope m.place m'.place && Place.includes m'.scope m'.place m.place &&
    m.proxy == m'.proxy

variable [ModeClass Md]

/-- **A scoped mode is classified as its base mode**, with its own scope, place and proxy; two
scoped modes are apart when their base modes are or they do not act together (`Scoped.together`).
The base modes' test comes first, so that over base modes none of which are apart the test is the
scope's and the proxy's alone, definitionally. -/
instance : ModeClass (Scoped Md) where
  atomic m := ModeClass.atomic m.base
  rel m := ModeClass.rel m.base
  acq m := ModeClass.acq m.base
  sc m := ModeClass.sc m.base
  apart m m' := ModeClass.apart m.base m'.base || !m.together m'
  orders m := ModeClass.orders m.base
  excl m := ModeClass.excl m.base
  deps m := ModeClass.deps m.base
  pair? m := ModeClass.pair? m.base
  kind m := ModeClass.kind m.base
  contextSynchronising m := ModeClass.contextSynchronising m.base
  instruction? m := ModeClass.instruction? m.base
  coherent m := ModeClass.coherent m.base
  bookkeeping m := ModeClass.bookkeeping m.base
  scope m := m.scope
  place m := m.place
  proxy m := m.proxy
  bridges m := ModeClass.bridges m.base
  untorn m := ModeClass.untorn m.base

@[simp] theorem atomic_eq (m : Scoped Md) : ModeClass.atomic m = ModeClass.atomic m.base := rfl
@[simp] theorem rel_eq (m : Scoped Md) : ModeClass.rel m = ModeClass.rel m.base := rfl
@[simp] theorem acq_eq (m : Scoped Md) : ModeClass.acq m = ModeClass.acq m.base := rfl
@[simp] theorem sc_eq (m : Scoped Md) : ModeClass.sc m = ModeClass.sc m.base := rfl
@[simp] theorem orders_eq (m : Scoped Md) (k k' : AccKind) :
    ModeClass.orders m k k' = ModeClass.orders m.base k k' := rfl
@[simp] theorem excl_eq (m : Scoped Md) : ModeClass.excl m = ModeClass.excl m.base := rfl
@[simp] theorem deps_eq (m : Scoped Md) : ModeClass.deps m = ModeClass.deps m.base := rfl
@[simp] theorem pair?_eq (m : Scoped Md) : ModeClass.pair? m = ModeClass.pair? m.base := rfl
@[simp] theorem kind_eq (m : Scoped Md) : ModeClass.kind m = ModeClass.kind m.base := rfl
@[simp] theorem contextSynchronising_eq (m : Scoped Md) :
    ModeClass.contextSynchronising m = ModeClass.contextSynchronising m.base := rfl
@[simp] theorem instruction?_eq (m : Scoped Md) :
    ModeClass.instruction? m = ModeClass.instruction? m.base := rfl
@[simp] theorem coherent_eq (m : Scoped Md) : ModeClass.coherent m = ModeClass.coherent m.base :=
  rfl
@[simp] theorem bookkeeping_eq (m : Scoped Md) :
    ModeClass.bookkeeping m = ModeClass.bookkeeping m.base := rfl
@[simp] theorem bridges_eq (m : Scoped Md) (p p' : Nat) :
    ModeClass.bridges m p p' = ModeClass.bridges m.base p p' := rfl
@[simp] theorem scope_eq (m : Scoped Md) : ModeClass.scope m = m.scope := rfl
@[simp] theorem place_eq (m : Scoped Md) : ModeClass.place m = m.place := rfl
@[simp] theorem proxy_eq (m : Scoped Md) : ModeClass.proxy m = m.proxy := rfl
@[simp] theorem untorn_eq (m : Scoped Md) : ModeClass.untorn m = ModeClass.untorn m.base := rfl

/-- Two scoped modes are apart when their base modes are or they do not act together. -/
theorem apart_def (m m' : Scoped Md) :
    ModeClass.apart m m' = (ModeClass.apart m.base m'.base || !m.together m') := rfl

/-- Two scoped modes are in each other's scope as their scopes and places say. -/
theorem inScope_eq (m m' : Scoped Md) :
    ModeClass.inScope m m' =
      (Place.includes m.scope m.place m'.place && Place.includes m'.scope m'.place m.place) :=
  rfl

/-- Two scoped modes act together when they are in each other's scope, through one proxy. -/
theorem together_eq (m m' : Scoped Md) :
    m.together m' = (ModeClass.inScope m m' && m.proxy == m'.proxy) := rfl

theorem together_comm (m m' : Scoped Md) : m.together m' = m'.together m := by
  rw [together_eq, together_eq, ModeClass.inScope_comm]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact eq_comm

/-- **Scoped modes obey the law of scoped modes**: a pair out of each other's scope, or through
different proxies, does not act together, so it is apart. -/
theorem scopedApart : ModeClass.ScopedApart (Scoped Md) := by
  intro m m' h
  have : m.together m' = false := by
    rw [together_eq]
    rcases h with h | h
    · rw [h, Bool.false_and]
    · cases hp : (m.proxy == m'.proxy)
      · exact Bool.and_false _
      · exact absurd (beq_iff_eq.mp hp) h
  rw [apart_def, this, Bool.not_false, Bool.or_true]

/-- **Apartness is symmetric** over base modes whose apartness is. -/
theorem apart_comm (h : ∀ a b : Md, ModeClass.apart a b = ModeClass.apart b a)
    (m m' : Scoped Md) : ModeClass.apart m m' = ModeClass.apart m' m := by
  rw [apart_def, apart_def, h, together_comm]

/-- **Scoped modes have symmetric apartness** when their base modes have it. -/
instance [ModeClass.ApartSymm Md] : ModeClass.ApartSymm (Scoped Md) :=
  ⟨apart_comm ModeClass.ApartSymm.apart_comm⟩

/-- **At one place, two scoped modes are apart when their base modes are or their proxies
differ**: their scopes do not matter. -/
theorem apart_of_place_eq {m m' : Scoped Md} (h : m.place = m'.place) :
    ModeClass.apart m m' = (ModeClass.apart m.base m'.base || m.proxy != m'.proxy) := by
  rw [apart_def, together_eq, ModeClass.inScope_of_place_eq h, Bool.true_and]
  rfl

/-- **Over base modes none of which are apart, two scoped modes are apart exactly when they do
not act together.** -/
theorem apart_eq_of_noApart (h : ∀ a b : Md, ModeClass.apart a b = false) (m m' : Scoped Md) :
    ModeClass.apart m m' = !m.together m' := by
  rw [apart_def, h, Bool.false_or]

end Scoped

/-! ## The place in the mode, and a launch's geometry -/

variable {Md X V O : Type} [ModeClass Md]

/-- **Every mode of the graph carries its thread's place** under the geometry `geo` of a launch,
which gives each thread number its place: the language stamps each access's mode with the place of
its issuing thread. Then the scopes read off the modes are those read off the thread numbers
(`RE.den_inScope_of_placesAgree`). -/
def Graph.PlacesAgree (G : Graph Md X V O) (geo : Nat → Place) : Prop :=
  ∀ e l m, G.lab e = some l → l.mode? = some m → ModeClass.place m = geo e.tid

namespace Lab

/-- the modes of the two labels are in each other's scope (`ModeClass.inScope`); false if either
has no mode -/
def inScope (l l' : Lab Md X V O) : Bool :=
  match l.mode?, l'.mode? with
  | some m, some m' => ModeClass.inScope m m'
  | _, _ => false

/-- the modes of the two labels are in each other's scope with their issuing threads at the places
`p` and `p'`: each mode's scope, at its thread's place, includes the other's; the modes' own places
are not read; false if either label has no mode -/
def inScopeAt (p p' : Place) (l l' : Lab Md X V O) : Bool :=
  match l.mode?, l'.mode? with
  | some m, some m' =>
    Place.includes (ModeClass.scope m) p p' && Place.includes (ModeClass.scope m') p' p
  | _, _ => false

/-- With the labels' modes at the places `p` and `p'`, both readings of scope agree. -/
theorem inScope_eq_inScopeAt {l l' : Lab Md X V O} {p p' : Place}
    (h : ∀ m, l.mode? = some m → ModeClass.place m = p)
    (h' : ∀ m, l'.mode? = some m → ModeClass.place m = p') :
    l.inScope l' = l.inScopeAt p p' l' := by
  unfold inScope inScopeAt
  cases hl : l.mode? with
  | none => rfl
  | some m =>
    cases hl' : l'.mode? with
    | none => rfl
    | some m' => simp only [ModeClass.inScope, h m hl, h' m' hl']

end Lab

namespace RE

/-- **In each other's scope**: the pairs of events whose labels have modes in each other's scope
(`Lab.inScope`), the places read off the modes. -/
def inScope : RE Md X V O := stat fun _ la _ lb => la.inScope lb

/-- **In each other's scope under a geometry**: `RE.inScope`, with each event's place read off its
thread number through `geo` instead of its mode. -/
def inScopeOf (geo : Nat → Place) : RE Md X V O :=
  stat fun a la b lb => la.inScopeAt (geo a.tid) (geo b.tid) lb

/-- **The places in the modes are the geometry's**: on a graph whose modes carry their threads'
places, scopes read off the modes relate the pairs that scopes read off the thread numbers do. -/
theorem den_inScope_of_placesAgree {G : Graph Md X V O} {geo : Nat → Place}
    (h : G.PlacesAgree geo) : (inScope : RE Md X V O).den G = (inScopeOf geo).den G := by
  have key : ∀ {a b : Eid} {la lb : Lab Md X V O}, G.lab a = some la → G.lab b = some lb →
      la.inScope lb = la.inScopeAt (geo a.tid) (geo b.tid) lb :=
    fun ha hb => Lab.inScope_eq_inScopeAt (h _ _ · ha) (h _ _ · hb)
  funext a b
  apply propext
  constructor
  · rintro ⟨la, lb, ha, hb, hs⟩
    exact ⟨la, lb, ha, hb, (key ha hb).symm.trans hs⟩
  · rintro ⟨la, lb, ha, hb, hs⟩
    exact ⟨la, lb, ha, hb, (key ha hb).trans hs⟩

/-- **Two events of one thread are in each other's scope** when both have modes and every mode
carries its thread's place. -/
theorem inScope_of_tid_eq {G : Graph Md X V O} {geo : Nat → Place} (h : G.PlacesAgree geo)
    {a b : Eid} {la lb : Lab Md X V O} {m m' : Md} (ha : G.lab a = some la)
    (hb : G.lab b = some lb) (hm : la.mode? = some m) (hm' : lb.mode? = some m')
    (ht : a.tid = b.tid) : (inScope : RE Md X V O).den G a b := by
  refine ⟨la, lb, ha, hb, ?_⟩
  show la.inScope lb = true
  unfold Lab.inScope
  rw [hm, hm']
  exact ModeClass.inScope_of_place_eq (by rw [h a la m ha hm, h b lb m' hb hm', ht])

/-! ## Proxies and proxy fences -/

/-- `[viaProxy p]`: the memory accesses through proxy `p` (`ModeClass.proxy`) -/
def viaProxy (p : Nat) : RE Md X V O :=
  filt fun l => l.isMem && l.md fun m => ModeClass.proxy m == p

/-- **Order bridged from proxy `p` to proxy `p'`**: `[viaProxy p] ; r ; [F] ; r ; [viaProxy p']`,
for a fence `F` whose mode bridges `p` to `p'` (`ModeClass.bridges`). `r` is the order the fence
composes with: program order, or a model's causality order. Accesses to one location through
different proxies do not act together, so a model orders them along such a path. -/
def bridgedBy (r : RE Md X V O) (p p' : Nat) : RE Md X V O :=
  seq (viaProxy p) (seq r (seq (filt fun l => l.isF && l.md fun m => ModeClass.bridges m p p')
    (seq r (viaProxy p'))))

end RE

end FVM.Concurrency
