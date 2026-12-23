import FVM.Libraries.Concurrency.Graph.Basic

/-!
# Access modes, classified

The graphs' labels carry the language's access mode `Md` (an ordering, a scope). A graph model
reads a mode only through a type class of classifiers, `ModeClass` (docs: graphs and models,
"Access modes"): whether the
access is atomic, whether it releases (on a write or a fence), acquires (on a read or a fence),
and whether it is sequentially consistent; and, on a pair of modes, whether their accesses are
**apart**: they do not act atomically together even when both are atomic (accesses of different
extents to overlapping memory, say), so in a model that synchronises through reads-from between
modes not apart (`RE.rfS`, as RC11 does), a read of a write with a mode apart from its own does not
synchronise with it, and a binding that defines races may count two such accesses to one location
as racing; none are apart by default. A model is then defined once over any `Md` with
`[ModeClass Md]`, and a language's modes are one instance of the type class.

**Ordering models** (an instruction set's) read four classifiers more, each with a default that the
other models never read: which pairs of access kinds a fence orders
(`ModeClass.orders`, by default from release, acquire and sequential consistency), whether an access
is **exclusive** (one half of a read-modify-write split into a read and a write), the access's
**syntactic dependencies** on earlier events of its thread (`ModeClass.deps`, of a `DepKind`), and
the read a split read-modify-write's write is **paired** with (`ModeClass.pair?`). The last two name
earlier events of the thread by their position (`Eid.idx`), so the relations that read them are
static (`RE.dep`, `RE.rmw`): a model that uses them stays prefix-closed, and the graph needs no
dependency relation of its own.

An instruction set whose accesses carry annotations derives `rel`, `acq` and `sc` from them;
the derivation is its model's.

**Instruction sets beyond explicit accesses** read three classifiers more (docs: graphs and models,
"Events of an instruction set"): what an event is to the instruction set (`ModeClass.kind`, an
`EventKind`: an access or fence the instruction names, an *implicit* access the machine makes for
it, such as an instruction fetch or a translation-table walk, or a *system event*, such as a cache
or TLB maintenance operation or an exception's entry); whether it is context-synchronising
(`ModeClass.contextSynchronising`); and the instruction it belongs to (`ModeClass.instruction?`).
A system event accesses no memory and orders by its mode, as a fence does: it is a fence label whose
mode has a kind other than `explicit` (`Lab.isSystem`), so the graphs need no label of their own
for it, and a model that reads fences only through the ordering classifiers ignores it. A fence
then orders events by finer classes than reads and writes (`AccKind`: device input and output,
fetches, walks, maintenance operations), read off the events' kinds (`Lab.ofKind`).

**The direction of apartness.** Whether two accesses act together does not depend on their order,
but `ModeClass` does not ask apartness to be symmetric: the law is a type class of its own,
`ModeClass.ApartSymm`, which a rule symmetric in its two accesses asks of the mode type. Without
the law, a rule reads `apart` on a write and an access that reads from it with the write's mode
first: synchronising reads-from does (`RE.rfS`), and so do the joint sources of no tearing and of
update atomicity (`Lab.jacc`, `Lab.jointSrc`), so that a joint source's reads-from is synchronising
reads-from at every mode type.

**Accesses outside coherence** (docs: graphs and models, "Accesses outside coherence"): a mode
may take no part in coherence (`ModeClass.coherent`), and an access may be a *bookkeeping* access,
which the language emits to encode an order of its model at a location the program cannot name
(`ModeClass.bookkeeping`).

**Scopes, places and proxies** (docs: graphs and models, "Scopes, places and proxies"): an
access's *scope*, its issuing thread's *place* in a hierarchy of thread groups, and its *proxy*, the
method of access (`ModeClass.scope`, `ModeClass.place`, `ModeClass.proxy`), with the proxies a
fence bridges (`ModeClass.bridges`). A language with scopes folds them into `apart`
(`Model.Scope`), so that every model that reads `apart` sees them.

Every classifier of these three groups has a default under which a language classifies as if it had
none: every event explicit and coherent, nothing context-synchronising, bookkeeping, scoped or
bridged, no instruction named, one proxy.

**Untorn accesses** (docs: graphs and models, "Accesses wider than a location"): which accesses
wider than a location do not tear (`ModeClass.untorn`), so that no tearing reads all their locations
from one write access and a binding orders a write of them alike at every location. The atomic modes
by default (`ModeClass.UntornAtomic`, which a mode type that leaves the default meets by `rfl`); a
language whose plain accesses of some sizes and alignments are single-copy atomic names their modes
untorn too.

`Lab.mapMd f` changes a label's mode type, and `ModeClass.Preserves f` says that `f` keeps the five
classifiers that are not the ordering ones (atomic, release, acquire, sequentially consistent,
apart). The model on the mapped graph is the model with each mode filter applied after `f`
(`Cat.cons_mapMd`, for every `f`); a model whose filters read only these classifiers is its own
pull-back along `f` once proved so for that model, and then gives the same verdicts on both sides.
`ModeClass.PreservesOrd f` says that `f` keeps what an ordering model reads (release, acquire,
sequentially consistent, `orders`, `excl`, `deps`, `pair?`). Each asks only what its models read, so
a map to a mode type with no dependencies still carries a model that reads no dependency.

The static label predicates the models use are here too: fences `Lab.isF`, updates `Lab.isU`
(a read-modify-write that succeeded, one event that reads and writes) and memory accesses
`Lab.isMem`; `Lab.md p`, the mode filter (false on a label without a mode); and the predicates on
the classifiers above (`Lab.kind?`, `Lab.isExplicit`, `Lab.isImplicit`, `Lab.isSystem`,
`Lab.ofKind`, `Lab.instruction?`, `Lab.isCoherent`, `Lab.isBookkeeping`).
-/

namespace FVM.Concurrency

/-- **What an event is to an instruction set** (`ModeClass.kind`), as the concurrency interface of
instruction-set specifications names its events: an access or a fence that the instruction names,
an *implicit* access, which the machine makes on the instruction's behalf, or a *system event*,
which accesses no memory. A system event is a fence label whose mode has a kind other than
`explicit` (`Lab.isSystem`). A language with no such distinction leaves every event `explicit`, the
default. -/
inductive EventKind where
  /-- an access to memory, or a fence, that the instruction names -/
  | explicit
  /-- an access that the instruction names, to a device (an input or an output) rather than to
  memory -/
  | device
  /-- an instruction fetch: an implicit read of an instruction's bytes -/
  | fetch
  /-- an access of a translation-table walk: an implicit read of a descriptor, or a write of its
  flags -/
  | walk
  /-- a cache-maintenance operation, on a data or an instruction cache -/
  | cache
  /-- a TLB-maintenance operation: an invalidation of cached translations -/
  | tlb
  /-- the entry into an exception handler: a synchronous exception, or an interrupt taken -/
  | exceptionEntry
  /-- the return from an exception handler -/
  | exceptionReturn
  /-- an event of an interrupt controller: an interrupt generated, acknowledged or completed -/
  | interrupt
  /-- a kind that the instruction set defines, numbered by it -/
  | other (n : Nat)
  deriving DecidableEq, Repr

namespace EventKind

/-- explicit: an access that the instruction names, to memory or to a device -/
def isExplicit : EventKind → Bool
  | explicit | device => true
  | _ => false

/-- implicit: an access that the machine makes for the instruction, a fetch or a walk's -/
def isImplicit : EventKind → Bool
  | fetch | walk => true
  | _ => false

/-- a maintenance operation, of a cache or of a TLB -/
def isMaintenance : EventKind → Bool
  | cache | tlb => true
  | _ => false

end EventKind

/-- **The kind of an event, as a fence orders it.** A read or a write (an update is both); and, for
an instruction set's fences, finer classes that read the event's kind (`EventKind`): device input
and output, instruction fetches, the accesses of translation-table walks, maintenance operations,
and classes of the instruction set's own. Two relations read the kinds (`RE.acc`, `RE.ofKind`):
the first takes a read or a write by its direction alone, as the models of explicit accesses do;
the second asks a read or a write to be explicit and to memory, so that its classes are disjoint but
for an update. -/
inductive AccKind where
  /-- a read -/
  | read
  /-- a write -/
  | write
  /-- a device input: a read of a device -/
  | input
  /-- a device output: a write to a device -/
  | output
  /-- an instruction fetch -/
  | fetch
  /-- an access of a translation-table walk -/
  | walk
  /-- a maintenance operation, of a cache or of a TLB -/
  | maintenance
  /-- a class that the instruction set defines: the events of kind `EventKind.other n` -/
  | other (n : Nat)
  deriving DecidableEq, Repr

/-- a read or a write, the classes of every fence; not one of an instruction set's finer classes -/
def AccKind.isMemory : AccKind → Bool
  | .read | .write => true
  | _ => false

/-- **A place**: a thread's position in a hierarchy of thread groups, outermost group first (a GPU
launch's cluster, block and warp, say). A scope names a level of it (`ModeClass.scope`). -/
abbrev Place := List Nat

/-- The kind of a syntactic dependency of an access on an earlier read of its thread (cat's `addr`,
`data`, `ctrl`). -/
inductive DepKind where
  /-- the location the access reaches is computed from the read's value -/
  | addr
  /-- the value the access writes is computed from the read's value -/
  | data
  /-- whether the access runs depends on a branch on the read's value -/
  | ctrl
  deriving DecidableEq, Repr

/-- Classifiers on access modes: what a consistency model needs to know about a mode. -/
class ModeClass (Md : Type) where
  /-- the access is atomic: it takes part in synchronisation and is not a race -/
  atomic : Md → Bool
  /-- release semantics, on a write or a fence -/
  rel : Md → Bool
  /-- acquire semantics, on a read or a fence -/
  acq : Md → Bool
  /-- sequentially consistent -/
  sc : Md → Bool
  /-- the accesses of the two modes do not act atomically together, even when both are atomic:
  reads-from from a write of the first mode to a read of the second is not synchronising reads-from
  (`RE.rfS`, through which a model such as RC11 synchronises), and a binding that defines races may
  count two such accesses to one location as racing. Of a write and an access that reads from it,
  the write's mode comes first; the order matters only for a mode type without the law
  `ModeClass.ApartSymm` (docs: graphs and models, "Access modes"). No two modes are apart by
  default. -/
  apart : Md → Md → Bool := fun _ _ => false
  /-- a fence of this mode orders the events of kind `k` before it with the events of kind `k'`
  after it (`RE.fenced`, `RE.fencedOfKind`). By default from the other classifiers, as acquire,
  release and sequentially consistent fences map onto an instruction set's, and on reads and
  writes only: a sequentially consistent fence orders every pair of them, an acquiring one the
  reads before it with every access after it, a releasing one every access before it with the
  writes after it. -/
  orders : Md → AccKind → AccKind → Bool := fun m k k' =>
    k.isMemory && k'.isMemory &&
      (sc m || (decide (k = .read) && acq m) || (decide (k' = .write) && rel m))
  /-- an exclusive access: the read or the write of a read-modify-write split into two events (a
  paired read and write, `pair?`). None by default. -/
  excl : Md → Bool := fun _ => false
  /-- the syntactic dependencies of the access: the kind and the position (`Eid.idx`) of each
  earlier event of its thread it depends on (`RE.dep`). None by default. -/
  deps : Md → List (DepKind × Nat) := fun _ => []
  /-- the read that the write of a split read-modify-write is paired with: the position (`Eid.idx`)
  of an earlier event of its thread (`RE.rmw`). None by default. -/
  pair? : Md → Option Nat := fun _ => none
  /-- what the event is to an instruction set (`EventKind`): an access or fence that the
  instruction names, an implicit access, or a system event. Every mode `explicit` by default. -/
  kind : Md → EventKind := fun _ => .explicit
  /-- the event is context-synchronising: the instructions after it in its thread are fetched and
  translated anew, in the context its effects leave (an instruction synchronisation barrier, and an
  exception's entry or return where the instruction set makes them so). None by default. -/
  contextSynchronising : Md → Bool := fun _ => false
  /-- the instruction that the event belongs to, by an identifier unique among its thread's
  instructions (the instruction's position in the thread's run, say): two events of one thread with
  one identifier are effects of one instruction (`RE.sameInstruction`). None by default. -/
  instruction? : Md → Option Nat := fun _ => none
  /-- the access takes part in coherence: the coherence axioms count its reads-from, coherence and
  from-reads edges (`RE.coherentOn`); the graph's coherence order holds its write either way. Every
  mode by default. -/
  coherent : Md → Bool := fun _ => true
  /-- a bookkeeping access: one that the language emits to encode an order of its model, at a
  location the program cannot name (a write to one reserved location for each fence of a kind,
  whose coherence order is then an order of those fences). None by default. -/
  bookkeeping : Md → Bool := fun _ => false
  /-- the scope of the access: how many levels of their places (`place`) another access's issuing
  thread must share with this one's for the scope to include it (`ModeClass.inScope`); `0`, which
  includes every thread, by default -/
  scope : Md → Nat := fun _ => 0
  /-- the issuing thread's place in a hierarchy of thread groups (`Place`); the empty place by
  default -/
  place : Md → Place := fun _ => []
  /-- the proxy: the method of access, by number; two accesses to one location through different
  proxies do not act together. `0`, one proxy for every access, by default. -/
  proxy : Md → Nat := fun _ => 0
  /-- a fence of this mode bridges proxy `p` to proxy `p'`: it orders the accesses through `p`
  before it with the accesses through `p'` after it (`RE.bridgedBy`). None by default. -/
  bridges : Md → Nat → Nat → Bool := fun _ _ _ => false
  /-- the access does not tear: wider than a location, it takes part in a race as one access, not
  as one access per location, so no tearing reads all of its locations from one write access
  (`Lab.aacc`, `Graph.NoTear`), and a binding orders a write of it alike at all of its locations
  (docs: graphs and models, "Accesses wider than a location"). The atomic modes by default
  (`ModeClass.UntornAtomic` says that a mode type keeps it); a language whose plain accesses of
  some sizes and alignments are single-copy atomic names their modes untorn too. -/
  untorn : Md → Bool := atomic

/-- **Apartness is symmetric**: a law of a mode type, which `ModeClass` does not ask. Whether two
accesses act atomically together does not depend on their order, so a rule that reads apartness,
such as which pairs of accesses race, is symmetric when the mode type has the law
(`Lab.apart_comm`), and the order in which a rule passes two modes to `apart` does not matter. A
mode type with no apart modes has it (`ModeClass.ApartSymm.of_noApart`), and so does one whose
apartness compares the two modes' extents, scopes or proxies alike. -/
class ModeClass.ApartSymm (Md : Type) [ModeClass Md] : Prop where
  /-- two modes are apart in either order -/
  apart_comm : ∀ m m' : Md, ModeClass.apart m m' = ModeClass.apart m' m

/-- **With no apart modes, apartness is symmetric.** -/
theorem ModeClass.ApartSymm.of_noApart {Md : Type} [ModeClass Md]
    (h : ∀ m m' : Md, ModeClass.apart m m' = false) : ModeClass.ApartSymm Md :=
  ⟨fun m m' => by rw [h, h]⟩

/-- **The untorn modes are the atomic ones**: FVM's default for `ModeClass.untorn`, which a mode
type that leaves the default meets by `fun _ => rfl`. It is the hypothesis "at the default" of the
statements over `ModeClass.untorn`: a statement that held of the atomic modes before the language
chose its untorn ones holds under it (`ModeClass.untorn_default`). -/
def ModeClass.UntornAtomic (Md : Type) [ModeClass Md] : Prop :=
  ∀ m : Md, ModeClass.untorn m = ModeClass.atomic m

/-- **At FVM's default (`ModeClass.UntornAtomic`), the language's untorn modes are its atomic
ones**: a statement over `ModeClass.untorn` is, at such a mode type, the former one over
`ModeClass.atomic`, by rewriting with this equation. -/
theorem ModeClass.untorn_default {Md : Type} [ModeClass Md] (h : ModeClass.UntornAtomic Md) :
    (ModeClass.untorn : Md → Bool) = ModeClass.atomic :=
  funext h

namespace Lab
variable {Md X V O : Type}

/-- fences -/
def isF : Lab Md X V O → Bool
  | fence _ => true
  | _ => false

/-- updates: one event that reads and writes (a read-modify-write that succeeded) -/
def isU : Lab Md X V O → Bool
  | upd .. => true
  | _ => false

/-- memory accesses: reads and writes -/
def isMem (l : Lab Md X V O) : Bool := l.isR || l.isW

/-- the mode of the label passes `p`; false for a label without a mode -/
def md (p : Md → Bool) (l : Lab Md X V O) : Bool := (l.mode?.map p).getD false

/-- the modes of the two labels are apart (`ModeClass.apart`, the first label's mode first); false
if either has no mode -/
def apart [ModeClass Md] (l l' : Lab Md X V O) : Bool :=
  match l.mode?, l'.mode? with
  | some m, some m' => ModeClass.apart m m'
  | _, _ => false

/-- With no apart modes, no two labels are apart. -/
theorem apart_of_noApart [ModeClass Md] (h : ∀ m m' : Md, ModeClass.apart m m' = false)
    (l l' : Lab Md X V O) : l.apart l' = false := by
  unfold apart; split
  · exact h _ _
  · rfl

/-- **Apartness of labels is symmetric** when that of modes is (`ModeClass.ApartSymm`). -/
theorem apart_comm [ModeClass Md] [ModeClass.ApartSymm Md] (l l' : Lab Md X V O) :
    l.apart l' = l'.apart l := by
  unfold apart
  cases l.mode? <;> cases l'.mode? <;> simp [ModeClass.ApartSymm.apart_comm]

/-- A filter that implies another on modes implies it on labels. -/
theorem md_mono {p q : Md → Bool} (h : ∀ m, p m = true → q m = true) (l : Lab Md X V O)
    (hl : l.md p = true) : l.md q = true := by
  cases l <;> simp_all [md, mode?]

/-- An update is a write. -/
theorem isU_isW {l : Lab Md X V O} (h : l.isU = true) : l.isW = true := by
  cases l <;> simp_all [isU, isW]

/-! ### The classifiers of instruction sets, coherence and bookkeeping, on labels -/

section Classified
variable [ModeClass Md]

/-- the kind of the event (`ModeClass.kind`); `none` for a label without a mode -/
def kind? (l : Lab Md X V O) : Option EventKind := l.mode?.map ModeClass.kind

/-- an explicit access: a read or a write that the instruction names, to memory or to a device -/
def isExplicit (l : Lab Md X V O) : Bool := l.isMem && l.md fun m => (ModeClass.kind m).isExplicit

/-- an implicit access: an instruction fetch, or an access of a translation-table walk -/
def isImplicit (l : Lab Md X V O) : Bool := l.isMem && l.md fun m => (ModeClass.kind m).isImplicit

/-- **a system event**: a fence label whose mode has a kind other than `explicit` (a cache or TLB
maintenance operation, an exception's entry or return, an interrupt controller's event) -/
def isSystem (l : Lab Md X V O) : Bool := l.isF && l.md fun m => ModeClass.kind m != .explicit

/-- **The label is of kind `k`, as a fence orders events**, read off its direction and its kind: a
read or a write explicit and to memory, a device input or output, an instruction fetch, an access of
a walk, a maintenance operation (a fence label of a maintenance kind), or the instruction set's own
class. The classes are disjoint but for an update, which is a read and a write
(`RE.ofKind`). -/
def ofKind (k : AccKind) (l : Lab Md X V O) : Bool :=
  match k with
  | .read => l.isR && l.md fun m => ModeClass.kind m == .explicit
  | .write => l.isW && l.md fun m => ModeClass.kind m == .explicit
  | .input => l.isR && l.md fun m => ModeClass.kind m == .device
  | .output => l.isW && l.md fun m => ModeClass.kind m == .device
  | .fetch => l.isR && l.md fun m => ModeClass.kind m == .fetch
  | .walk => l.isMem && l.md fun m => ModeClass.kind m == .walk
  | .maintenance => l.isF && l.md fun m => (ModeClass.kind m).isMaintenance
  | .other n => l.md fun m => ModeClass.kind m == .other n

/-- the instruction that the event belongs to (`ModeClass.instruction?`); `none` for a label without
a mode or an instruction -/
def instruction? (l : Lab Md X V O) : Option Nat := l.mode?.bind ModeClass.instruction?

/-- the two labels name one instruction (`ModeClass.instruction?`): both name one, the same -/
def sameInstruction (l l' : Lab Md X V O) : Bool :=
  l.instruction?.isSome && l.instruction? == l'.instruction?

/-- the label's mode takes part in coherence (`ModeClass.coherent`); false for a label without a
mode -/
def isCoherent (l : Lab Md X V O) : Bool := l.md ModeClass.coherent

/-- a bookkeeping access (`ModeClass.bookkeeping`) -/
def isBookkeeping (l : Lab Md X V O) : Bool := l.isMem && l.md ModeClass.bookkeeping

/-- Naming one instruction is symmetric. -/
theorem sameInstruction_comm (l l' : Lab Md X V O) :
    l.sameInstruction l' = l'.sameInstruction l := by
  unfold sameInstruction
  cases l.instruction? <;> cases l'.instruction? <;> simp [BEq.comm]

/-- Naming one instruction is transitive. -/
theorem sameInstruction_trans {l l' l'' : Lab Md X V O} (h : l.sameInstruction l' = true)
    (h' : l'.sameInstruction l'' = true) : l.sameInstruction l'' = true := by
  unfold sameInstruction at *
  simp only [Bool.and_eq_true, beq_iff_eq] at *
  exact ⟨h.1, h.2.trans h'.2⟩

/-- **With every mode explicit**, a read or a write is of kind `read` or `write` exactly when it
reads or writes: the finer reading of the kinds (`ofKind`) is then the direction alone. -/
theorem ofKind_read_of_explicit (h : ∀ m : Md, ModeClass.kind m = .explicit) (l : Lab Md X V O) :
    l.ofKind .read = l.isR := by
  cases l <;> simp [ofKind, isR, md, mode?, h]

/-- The write form of `ofKind_read_of_explicit`. -/
theorem ofKind_write_of_explicit (h : ∀ m : Md, ModeClass.kind m = .explicit) (l : Lab Md X V O) :
    l.ofKind .write = l.isW := by
  cases l <;> simp [ofKind, isW, md, mode?, h]

end Classified

/-! ### Changing the mode type -/

variable {Md' : Type}

/-- the label with its mode mapped by `f` -/
def mapMd (f : Md → Md') : Lab Md X V O → Lab Md' X V O
  | rd m x v => rd (f m) x v
  | wr m x v => wr (f m) x v
  | upd m x vr vw => upd (f m) x vr vw
  | fence m => fence (f m)
  | obs o => obs o
  | spawn t k => spawn t k
  | join t => join t
  | early t => early t
  | rejoin t => rejoin t
  | detach t => detach t
  | arrive b n k => arrive b n k
  | leave b n d => leave b n d
  | drop b n k => drop b n k

section MapMd
variable (f : Md → Md') (l : Lab Md X V O)

@[simp] theorem isR_mapMd : (l.mapMd f).isR = l.isR := by cases l <;> rfl
@[simp] theorem isW_mapMd : (l.mapMd f).isW = l.isW := by cases l <;> rfl
@[simp] theorem isU_mapMd : (l.mapMd f).isU = l.isU := by cases l <;> rfl
@[simp] theorem isF_mapMd : (l.mapMd f).isF = l.isF := by cases l <;> rfl
@[simp] theorem loc?_mapMd : (l.mapMd f).loc? = l.loc? := by cases l <;> rfl
@[simp] theorem rval?_mapMd : (l.mapMd f).rval? = l.rval? := by cases l <;> rfl
@[simp] theorem wval?_mapMd : (l.mapMd f).wval? = l.wval? := by cases l <;> rfl
@[simp] theorem spawned?_mapMd : (l.mapMd f).spawned? = l.spawned? := by
  cases l with
  | spawn t k => cases k <;> rfl
  | _ => rfl
@[simp] theorem joined?_mapMd : (l.mapMd f).joined? = l.joined? := by cases l <;> rfl
@[simp] theorem md_mapMd (p : Md' → Bool) : (l.mapMd f).md p = l.md (p ∘ f) := by cases l <;> rfl
theorem mode?_mapMd : (l.mapMd f).mode? = l.mode?.map f := by cases l <;> rfl
@[simp] theorem isMem_mapMd : (l.mapMd f).isMem = l.isMem := by cases l <;> rfl

end MapMd

/-- The apartness of two labels with their modes mapped by `f`, when `f` keeps apartness. -/
theorem apart_mapMd [ModeClass Md] [ModeClass Md'] {f : Md → Md'}
    (hf : ∀ m m', ModeClass.apart (f m) (f m') = ModeClass.apart m m') (l l' : Lab Md X V O) :
    (l.mapMd f).apart (l'.mapMd f) = l.apart l' := by
  cases l <;> cases l' <;> simp [apart, mapMd, mode?, hf]

end Lab

/-- **`f` preserves the classification** of modes by the five classifiers that are not the ordering
ones: which modes are atomic, release, acquire and are sequentially consistent, and which pairs are
apart (`ModeClass.apart`, which synchronising reads-from reads, `RE.rfS`). What an ordering model
reads besides is `ModeClass.PreservesOrd`'s. -/
structure ModeClass.Preserves {Md Md' : Type} [ModeClass Md] [ModeClass Md'] (f : Md → Md') :
    Prop where
  /-- `f` keeps which modes are atomic -/
  atomic : ModeClass.atomic ∘ f = (ModeClass.atomic : Md → Bool)
  /-- `f` keeps which modes release -/
  rel : ModeClass.rel ∘ f = (ModeClass.rel : Md → Bool)
  /-- `f` keeps which modes acquire -/
  acq : ModeClass.acq ∘ f = (ModeClass.acq : Md → Bool)
  /-- `f` keeps which modes are sequentially consistent -/
  sc : ModeClass.sc ∘ f = (ModeClass.sc : Md → Bool)
  /-- `f` keeps which pairs of modes are apart -/
  apart : ∀ m m' : Md, ModeClass.apart (f m) (f m') = ModeClass.apart m m'

/-- **`f` preserves the classification of modes that ordering models read**: which modes release,
acquire and are sequentially consistent, which pairs of access kinds a fence of each orders
(`ModeClass.orders`), which modes are exclusive, and the dependencies and the pairing each mode
cites (`ModeClass.deps`, `ModeClass.pair?`). A model whose filters read only these is its own
pull-back along `f` once proved so for that model, and then gives the same verdicts on a graph and
on its image (with `Cat.cons_mapMd`). Atomicity and apartness, which an ordering model does not
read, are `ModeClass.Preserves`'s; a map with both preserves every classifier
(`ModeClass.Preserves.toOrd`). -/
structure ModeClass.PreservesOrd {Md Md' : Type} [ModeClass Md] [ModeClass Md'] (f : Md → Md') :
    Prop where
  /-- `f` keeps which modes release -/
  rel : ModeClass.rel ∘ f = (ModeClass.rel : Md → Bool)
  /-- `f` keeps which modes acquire -/
  acq : ModeClass.acq ∘ f = (ModeClass.acq : Md → Bool)
  /-- `f` keeps which modes are sequentially consistent -/
  sc : ModeClass.sc ∘ f = (ModeClass.sc : Md → Bool)
  /-- `f` keeps which pairs of access kinds a fence of each mode orders -/
  orders : ∀ (m : Md) (k k' : AccKind), ModeClass.orders (f m) k k' = ModeClass.orders m k k'
  /-- `f` keeps which modes are exclusive -/
  excl : ModeClass.excl ∘ f = (ModeClass.excl : Md → Bool)
  /-- `f` keeps the dependencies each mode cites -/
  deps : ∀ m : Md, ModeClass.deps (f m) = ModeClass.deps m
  /-- `f` keeps the read each mode names as its pair -/
  pair? : ∀ m : Md, ModeClass.pair? (f m) = ModeClass.pair? m

/-- **A map that keeps the five non-ordering classifiers and the ordering classifiers keeps every
classifier**: the fields of `ModeClass.PreservesOrd` that `ModeClass.Preserves` has are its. -/
theorem ModeClass.Preserves.toOrd {Md Md' : Type} [ModeClass Md] [ModeClass Md'] {f : Md → Md'}
    (hf : ModeClass.Preserves f)
    (orders : ∀ (m : Md) (k k' : AccKind), ModeClass.orders (f m) k k' = ModeClass.orders m k k')
    (excl : ModeClass.excl ∘ f = (ModeClass.excl : Md → Bool))
    (deps : ∀ m : Md, ModeClass.deps (f m) = ModeClass.deps m)
    (pair? : ∀ m : Md, ModeClass.pair? (f m) = ModeClass.pair? m) : ModeClass.PreservesOrd f :=
  ⟨hf.rel, hf.acq, hf.sc, orders, excl, deps, pair?⟩

end FVM.Concurrency
