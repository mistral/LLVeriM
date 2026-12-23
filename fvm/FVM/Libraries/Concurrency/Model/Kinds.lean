import FVM.Libraries.Concurrency.Model.Cat

/-!
# Events of an instruction set

An instruction set's run logs more than the loads and stores its instructions name (docs: graphs
and models, "Events of an instruction set"): *implicit* accesses, which the machine makes on an
instruction's behalf (instruction fetches, the reads and writes of translation-table walks), and
*system events*, which access no memory (cache and TLB maintenance, an exception's entry and
return). `Model.Modes` classifies them by the event's mode (`ModeClass.kind`, an `EventKind`): a
system event is a fence label whose mode's kind is not `explicit`. This module gives the relations
a model reads them with.

* **Events by kind.** `RE.ofKind k`: the events of kind `k` (`AccKind`, `Lab.ofKind`), in classes
  that are disjoint but for an update: a read or a write must be explicit and to memory, so an
  instruction fetch, which reads, is of kind `fetch` and not `read`. `RE.acc`, which the models of
  explicit accesses read, takes a read or a write by its direction alone, and counts a fetch as a
  read. `RE.explicit`, `RE.implicit` and `RE.system` are the explicit accesses, the implicit ones
  and the system events; `RE.contextSynchronising` the context-synchronising events.
* **Fences of finer classes.** `RE.fencedOfKind k k'`: `[k] ; po ; [F] ; po ; [k']`, for a fence
  whose mode orders the events of kind `k` before it with those of kind `k'` after it
  (`ModeClass.orders`): the shape of `RE.fenced`, with the events read by `ofKind`. A fence that
  orders writes before fetches (an instruction-fetch fence) relates a write before it to a fetch
  after it; a fence that orders only reads and writes does not. It lies in `fenced`
  (`RE.fencedOfKind_sub_fenced`).
* **The events of one instruction.** `RE.sameInstruction` relates two events of one thread whose
  modes name one instruction (`ModeClass.instruction?`): the pieces of a misaligned access, an
  instruction's fetch and its data access. `RE.otherInstruction` is its complement, which the
  fragment allows because both are static, exact on prefixes. A model drops the order between the
  events of one instruction by intersecting with `otherInstruction` (`inter po otherInstruction`).
  `sameInstruction` lies in a thread, is symmetric and transitive, and with `otherInstruction`
  partitions the pairs of events of the graph (`RE.den_otherInstruction`); with no instruction
  named, the default, it is empty (`RE.not_den_sameInstruction`).

**Explicit graphs.** On a graph whose every event has the default kind (`Graph.AllExplicit`, which
every instance that leaves `kind` at its default gives, `Graph.allExplicit_of`), the new readings
are the old ones: `ofKind` is `acc` on reads and writes (`RE.den_ofKind_read`,
`RE.den_ofKind_write`), `fencedOfKind` is `fenced` on them (`RE.den_fencedOfKind`), the explicit
events are the memory accesses (`RE.den_explicit`), and no event is implicit, a system event or of
a finer class (`RE.not_den_implicit`, `RE.not_den_system`, `RE.not_den_ofKind`), so a fence order
of a finer class, such as `fencedOfKind .write .fetch`, is empty (`RE.not_den_fencedOfKind`). A
model that adds axioms on such relations to a model of explicit accesses judges these graphs as
that model does.

**Credits.** The kinds of events are those of the concurrency interface of the Sail instruction-set
specifications: explicit accesses, instruction fetches, the accesses of translation-table walks,
and cache, TLB and exception events. Instruction fetches as events of an axiomatic model, ordered
after earlier writes by cache maintenance, barriers and context synchronisation, follow B. Simner
et al., "ARMv8-A system semantics: instruction fetch in relaxed architectures", ESOP 2020; the
accesses of translation-table walks and TLB maintenance as events, B. Simner et al., "Relaxed
virtual memory in Armv8-A", ESOP 2022; an exception's entry and return, and context-synchronising
events, B. Simner et al., "Precise Exceptions in Relaxed Architectures", ISCA 2025 (docs: credits,
"Graphs and models").
-/

namespace FVM.Concurrency

variable {Md X V O : Type} [ModeClass Md]

namespace Graph

/-- **Every event explicit**: every event of `G` that has a mode has one of kind `explicit`, the
default (`ModeClass.kind`), as in the graphs of a language with no device access, no implicit
access and no system event. On such a graph the readings of the kinds are those of explicit
accesses (`RE.den_ofKind_read`, `RE.den_fencedOfKind`). -/
def AllExplicit (G : Graph Md X V O) : Prop :=
  ∀ e l m, G.lab e = some l → l.mode? = some m → ModeClass.kind m = .explicit

/-- **Every graph is explicit** under an instance that leaves `kind` at its default. -/
theorem allExplicit_of (h : ∀ m : Md, ModeClass.kind m = .explicit) (G : Graph Md X V O) :
    G.AllExplicit :=
  fun _ _ m _ _ => h m

end Graph

namespace RE

/-! ### Events by kind -/

/-- **`[k]`, by the event's kind**: the events of kind `k` as an instruction set's fence orders
them (`Lab.ofKind`). The classes are disjoint but for an update: a read or a write is of kind `read`
or `write` only when explicit and to memory, so a fetch, which `RE.acc .read` counts, is not of
kind `read`. -/
def ofKind (k : AccKind) : RE Md X V O := filt (Lab.ofKind k)

/-- **Fence order of the kinds `k` then `k'`**: `[k] ; po ; [F] ; po ; [k']`, for a fence `F` whose
mode orders the events of kind `k` before it with those of kind `k'` after it
(`ModeClass.orders`). `RE.fenced`, with the events read by their kind (`ofKind`): a fence that
orders writes before reads does not order a write before a later instruction fetch. -/
def fencedOfKind (k k' : AccKind) : RE Md X V O :=
  seq (ofKind k) (seq po (seq (filt fun l => l.isF && l.md fun m => ModeClass.orders m k k')
    (seq po (ofKind k'))))

/-- the explicit accesses: the reads and writes that an instruction names, to memory or to a
device (`Lab.isExplicit`) -/
def explicit : RE Md X V O := filt Lab.isExplicit

/-- the implicit accesses: instruction fetches and the accesses of translation-table walks
(`Lab.isImplicit`) -/
def implicit : RE Md X V O := filt Lab.isImplicit

/-- the system events: fence labels whose mode has a kind other than `explicit` (`Lab.isSystem`) -/
def system : RE Md X V O := filt Lab.isSystem

/-- the context-synchronising events (`ModeClass.contextSynchronising`), after which the
instructions of the thread are fetched and translated anew -/
def contextSynchronising : RE Md X V O := filt (Lab.md ModeClass.contextSynchronising)

/-! ### The events of one instruction -/

/-- two events of one thread whose labels name one instruction (`Lab.sameInstruction`) -/
def sameInstructionB (a : Eid) (la : Lab Md X V O) (b : Eid) (lb : Lab Md X V O) : Bool :=
  decide (a.tid = b.tid) && la.sameInstruction lb

/-- **The events of one instruction**: two events of one thread whose modes name one instruction
(`ModeClass.instruction?`), such as the pieces of a misaligned access. Static, so exact on
prefixes. -/
def sameInstruction : RE Md X V O := stat sameInstructionB

/-- **The events of different instructions**: the complement of `sameInstruction`, static. A model
drops the order between the events of one instruction by intersecting with it. -/
def otherInstruction : RE Md X V O := stat fun a la b lb => !sameInstructionB a la b lb

/-! ### Denotations -/

variable {G : Graph Md X V O}

omit [ModeClass Md] in
/-- Two filters that agree on the labels of `G` denote one relation on it. -/
private theorem den_filt_congr {p q : Lab Md X V O → Bool}
    (h : ∀ e l, G.lab e = some l → p l = q l) : (filt p).den G = (filt q).den G := by
  funext a b; apply propext
  simp only [den_filt, Graph.has]
  constructor <;> rintro ⟨rfl, l, hl, hp⟩ <;> exact ⟨rfl, l, hl, by simpa [h _ _ hl] using hp⟩

omit [ModeClass Md] in
/-- A filter that no label of `G` passes denotes the empty relation on it. -/
private theorem not_den_filt {p : Lab Md X V O → Bool} (h : ∀ e l, G.lab e = some l → p l = false)
    {a b : Eid} : ¬ (filt p).den G a b := by
  intro hab
  obtain ⟨-, l, hl, hp⟩ := den_filt.mp hab
  rw [h _ _ hl] at hp; cases hp

/-- **`ofKind` lies in `acc`**: an event of kind `k` read by its kind is one by `RE.acc`. -/
theorem ofKind_sub_acc : ∀ k : AccKind, Rel.Sub ((ofKind k : RE Md X V O).den G) ((acc k).den G)
  | .read | .write => fun _ _ hab =>
    let ⟨he, l, hl, hp⟩ := den_filt.mp hab
    den_filt.mpr ⟨he, l, hl, ((Bool.and_eq_true _ _).mp hp).1⟩
  | .input | .output | .fetch | .walk | .maintenance | .other _ => fun _ _ h => h

/-- **`fencedOfKind` lies in `fenced`.** A model that reads a fence's order by `fencedOfKind`
where another reads it by `fenced` relates no pair of events that the other does not. -/
theorem fencedOfKind_sub_fenced {k k' : AccKind} :
    Rel.Sub ((fencedOfKind k k' : RE Md X V O).den G) ((fenced k k').den G) :=
  fun _ _ ⟨c, h1, d, h2, e, h3, f, h4, h5⟩ =>
    ⟨c, ofKind_sub_acc k _ _ h1, d, h2, e, h3, f, h4, ofKind_sub_acc k' _ _ h5⟩

/-- **On an explicit graph, the reads by kind are the reads.** -/
theorem den_ofKind_read (hG : G.AllExplicit) :
    (ofKind .read : RE Md X V O).den G = (acc .read).den G :=
  den_filt_congr fun e l he => by
    have := fun m => hG e l m he
    cases l <;> simp_all [Lab.ofKind, Lab.isR, Lab.md, Lab.mode?]

/-- **On an explicit graph, the writes by kind are the writes.** -/
theorem den_ofKind_write (hG : G.AllExplicit) :
    (ofKind .write : RE Md X V O).den G = (acc .write).den G :=
  den_filt_congr fun e l he => by
    have := fun m => hG e l m he
    cases l <;> simp_all [Lab.ofKind, Lab.isW, Lab.md, Lab.mode?]

/-- On an explicit graph, `ofKind` is `acc` on reads and writes. -/
theorem den_ofKind_of_isMemory (hG : G.AllExplicit) {k : AccKind} (hk : k.isMemory = true) :
    (ofKind k : RE Md X V O).den G = (acc k).den G := by
  cases k
  case read => exact den_ofKind_read hG
  case write => exact den_ofKind_write hG
  all_goals cases hk

/-- **On an explicit graph, `fencedOfKind` is `fenced` on reads and writes**: a model of explicit
accesses written with either judges such graphs alike. -/
theorem den_fencedOfKind (hG : G.AllExplicit) {k k' : AccKind} (hk : k.isMemory = true)
    (hk' : k'.isMemory = true) : (fencedOfKind k k' : RE Md X V O).den G = (fenced k k').den G := by
  simp only [fencedOfKind, fenced, den, den_ofKind_of_isMemory hG hk,
    den_ofKind_of_isMemory hG hk']

/-- **On an explicit graph, no event is of a finer class** than a read or a write. -/
theorem not_den_ofKind (hG : G.AllExplicit) {k : AccKind} (hk : k.isMemory = false) {a b : Eid} :
    ¬ (ofKind k : RE Md X V O).den G a b :=
  not_den_filt fun e l he => by
    have := fun m => hG e l m he
    cases k <;> cases l <;>
      simp_all [AccKind.isMemory, Lab.ofKind, Lab.md, Lab.mode?, EventKind.isMaintenance]

/-- On an explicit graph, a fence orders no event of a finer class than a read or a write. -/
theorem not_den_fencedOfKind (hG : G.AllExplicit) {k k' : AccKind}
    (hk : k.isMemory = false ∨ k'.isMemory = false) {a b : Eid} :
    ¬ (fencedOfKind k k' : RE Md X V O).den G a b := by
  rintro ⟨c, h1, d, -, e, -, f, -, h5⟩
  rcases hk with hk | hk
  · exact not_den_ofKind hG hk h1
  · exact not_den_ofKind hG hk h5

/-- On an explicit graph, the explicit events are the memory accesses. -/
theorem den_explicit (hG : G.AllExplicit) :
    (explicit : RE Md X V O).den G = (filt Lab.isMem).den G :=
  den_filt_congr fun e l he => by
    have := fun m => hG e l m he
    cases l <;> simp_all [Lab.isExplicit, Lab.isMem, Lab.isR, Lab.isW, Lab.md, Lab.mode?,
      EventKind.isExplicit]

/-- On an explicit graph, no event is implicit. -/
theorem not_den_implicit (hG : G.AllExplicit) {a b : Eid} :
    ¬ (implicit : RE Md X V O).den G a b :=
  not_den_filt fun e l he => by
    have := fun m => hG e l m he
    cases l <;> simp_all [Lab.isImplicit, Lab.isMem, Lab.isR, Lab.isW, Lab.md, Lab.mode?,
      EventKind.isImplicit]

/-- On an explicit graph, no event is a system event. -/
theorem not_den_system (hG : G.AllExplicit) {a b : Eid} : ¬ (system : RE Md X V O).den G a b :=
  not_den_filt fun e l he => by
    have := fun m => hG e l m he
    cases l <;> simp_all [Lab.isSystem, Lab.isF, Lab.md, Lab.mode?]

/-- With no mode context-synchronising, the default, no event is. -/
theorem not_den_contextSynchronising (h : ∀ m : Md, ModeClass.contextSynchronising m = false)
    {a b : Eid} : ¬ (contextSynchronising : RE Md X V O).den G a b :=
  not_den_filt fun _ l _ => by cases l <;> simp [Lab.md, Lab.mode?, h]

/-! ### The events of one instruction, denoted -/

theorem den_sameInstruction {a b : Eid} : (sameInstruction : RE Md X V O).den G a b ↔
    a.tid = b.tid ∧
      ∃ la lb, G.lab a = some la ∧ G.lab b = some lb ∧ la.sameInstruction lb = true := by
  simp only [sameInstruction, den, sameInstructionB, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨la, lb, ha, hb, ht, h⟩; exact ⟨ht, la, lb, ha, hb, h⟩
  · rintro ⟨ht, la, lb, ha, hb, h⟩; exact ⟨la, lb, ha, hb, ht, h⟩

/-- **The events of one instruction are of one thread.** -/
theorem tid_eq_of_sameInstruction {a b : Eid} (h : (sameInstruction : RE Md X V O).den G a b) :
    a.tid = b.tid :=
  (den_sameInstruction.mp h).1

/-- **Naming one instruction is symmetric.** -/
theorem sameInstruction_symm {a b : Eid} (h : (sameInstruction : RE Md X V O).den G a b) :
    (sameInstruction : RE Md X V O).den G b a :=
  let ⟨ht, la, lb, ha, hb, h⟩ := den_sameInstruction.mp h
  den_sameInstruction.mpr ⟨ht.symm, lb, la, hb, ha, Lab.sameInstruction_comm la lb ▸ h⟩

/-- **Naming one instruction is transitive.** -/
theorem sameInstruction_trans {a b c : Eid} (h : (sameInstruction : RE Md X V O).den G a b)
    (h' : (sameInstruction : RE Md X V O).den G b c) :
    (sameInstruction : RE Md X V O).den G a c := by
  obtain ⟨ht, la, lb, ha, hb, h⟩ := den_sameInstruction.mp h
  obtain ⟨ht', lb', lc, hb', hc, h'⟩ := den_sameInstruction.mp h'
  rw [hb] at hb'; cases hb'
  exact den_sameInstruction.mpr ⟨ht.trans ht', la, lc, ha, hc, Lab.sameInstruction_trans h h'⟩

/-- **`otherInstruction` and `sameInstruction` partition the pairs of events** of the graph: two
events of it are of different instructions exactly when they are not of one. -/
theorem den_otherInstruction {a b : Eid} (ha : G.mem a) (hb : G.mem b) :
    (otherInstruction : RE Md X V O).den G a b ↔ ¬ (sameInstruction : RE Md X V O).den G a b := by
  obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨lb, hlb⟩ := Option.isSome_iff_exists.mp hb
  simp [otherInstruction, sameInstruction, den, hla, hlb]

/-- With no instruction named, the default, no two events are of one instruction. -/
theorem not_den_sameInstruction (h : ∀ m : Md, ModeClass.instruction? m = none) {a b : Eid} :
    ¬ (sameInstruction : RE Md X V O).den G a b := by
  rintro ⟨la, lb, -, -, hab⟩
  cases la <;> simp_all [sameInstructionB, Lab.sameInstruction, Lab.instruction?, Lab.mode?]

/-- With no instruction named, every two events of the graph are of different instructions:
intersecting with `otherInstruction` changes no relation on them. -/
theorem den_otherInstruction_of_noInstruction (h : ∀ m : Md, ModeClass.instruction? m = none)
    {a b : Eid} (ha : G.mem a) (hb : G.mem b) : (otherInstruction : RE Md X V O).den G a b :=
  (den_otherInstruction ha hb).mpr (not_den_sameInstruction h)

end RE

end FVM.Concurrency
