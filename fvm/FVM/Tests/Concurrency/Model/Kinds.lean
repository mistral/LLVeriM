import FVM.Libraries.Concurrency.Model.Kinds
import FVM.Tests.Concurrency.Model.Support

/-!
# Tests of `Model.Kinds`

A mode type for an instruction set (`IMd`): the event's kind, the classes of events a fence orders
before and after it, whether the event is context-synchronising, and the instruction it belongs to.
Labels over natural-number locations `x` (`0`) and `y` (`1`).

* **The classes of events**: `#guard`s on `Lab.ofKind`, `Lab.isExplicit`, `Lab.isImplicit`,
  `Lab.isSystem` and `Lab.sameInstruction`.
* **Self-modifying code** (`smcThr`): a thread writes `x := 1`, runs a fence, then fetches `x`,
  reading the initial `0`. The toy model `smcCat` says that a fetch a fence orders after a write
  does not read before it: forbidden with an instruction-fetch fence, allowed with a fence of reads
  and writes only, and with no fence.
* **`fenced` against `fencedOfKind`**: with a fence ordering writes before reads, the model written
  with `fenced` forbids the stale fetch (`acc .read` counts the fetch), the one written with
  `fencedOfKind` allows it; both forbid a stale explicit read.
* **The pieces of one store** (`pieceThr`): a store whose two pieces write `x` and `y`, and a
  thread that reads `y` new and `x` old. SC with the order between the events of one instruction
  dropped (`pieceCat`) allows it when the pieces name one instruction, forbids it when they name
  two.
* The lemmas on graphs of explicit events, at the tests' memory orders `Mo`.
-/

open FVM.Concurrency.Check (Allowed allowed_of_verdict not_allowed_of_verdict)

namespace FVM.Tests.Concurrency.Model.Kinds

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

/-- A mode of an instruction set: the event's kind, the classes of events a fence of this mode
orders before and after it, whether it is context-synchronising, and the instruction it belongs
to. Every access atomic, none releasing or acquiring. -/
structure IMd where
  kind : EventKind := .explicit
  before : List AccKind := []
  after : List AccKind := []
  contextSynchronising : Bool := false
  instruction? : Option Nat := none
  deriving DecidableEq, Repr

instance : ModeClass IMd where
  atomic _ := true
  rel _ := false
  acq _ := false
  sc _ := false
  orders m k k' := m.before.contains k && m.after.contains k'
  kind m := m.kind
  contextSynchronising m := m.contextSynchronising
  instruction? m := m.instruction?

abbrev IL := Lab IMd Nat Nat Empty

/-- an instruction-fetch fence: writes before it, fetches after it -/
def fetchFence : IMd := { before := [.write], after := [.fetch] }
/-- a fence of reads and writes -/
def rwFence : IMd := { before := [.read, .write], after := [.read, .write] }
/-- a fence of writes before it, reads after it -/
def wrFence : IMd := { before := [.write], after := [.read] }
/-- a TLB-maintenance event -/
def tlbMd : IMd := { kind := .tlb }
/-- an instruction synchronisation barrier: context-synchronising -/
def isbMd : IMd := { contextSynchronising := true }
/-- an instruction fetch -/
def fetchMd : IMd := { kind := .fetch }

/-! ## The classes of events

A fetch reads, so `acc .read` counts it, but its kind is `fetch`, not `read`; an explicit read is
`read` and not `fetch`. A device access is explicit, of kind `input` or `output`. A TLB-maintenance
event is a maintenance operation and a system event; a plain fence is neither. -/

#guard (Lab.rd fetchMd 0 0 : IL).ofKind .fetch && !(Lab.rd fetchMd 0 0 : IL).ofKind .read &&
  (Lab.rd fetchMd 0 0 : IL).isR
#guard (Lab.rd fetchMd 0 0 : IL).isImplicit && !(Lab.rd fetchMd 0 0 : IL).isExplicit
#guard (Lab.rd {} 0 0 : IL).ofKind .read && (Lab.rd {} 0 0 : IL).isExplicit &&
  !(Lab.rd {} 0 0 : IL).isImplicit && !(Lab.rd {} 0 0 : IL).ofKind .fetch
#guard (Lab.upd {} 0 0 1 : IL).ofKind .read && (Lab.upd {} 0 0 1 : IL).ofKind .write
#guard (Lab.rd { kind := .device } 0 0 : IL).ofKind .input &&
  !(Lab.rd { kind := .device } 0 0 : IL).ofKind .read &&
  (Lab.rd { kind := .device } 0 0 : IL).isExplicit
#guard (Lab.wr { kind := .device } 0 0 : IL).ofKind .output
#guard (Lab.wr { kind := .walk } 0 0 : IL).ofKind .walk &&
  (Lab.wr { kind := .walk } 0 0 : IL).isImplicit &&
  !(Lab.wr { kind := .walk } 0 0 : IL).ofKind .write
#guard (Lab.fence { kind := .other 3 } : IL).ofKind (.other 3) &&
  !(Lab.fence { kind := .other 3 } : IL).ofKind (.other 4)

#guard (Lab.fence tlbMd : IL).ofKind .maintenance && (Lab.fence tlbMd : IL).isSystem &&
  !(Lab.fence tlbMd : IL).isExplicit && !(Lab.fence tlbMd : IL).isImplicit
#guard !(Lab.fence {} : IL).ofKind .maintenance && !(Lab.fence {} : IL).isSystem
#guard (Lab.fence isbMd : IL).md ModeClass.contextSynchronising &&
  !(Lab.fence {} : IL).md ModeClass.contextSynchronising

#guard ModeClass.orders fetchFence .write .fetch && !ModeClass.orders rwFence .write .fetch &&
  ModeClass.orders rwFence .write .read

/-! Two pieces of one store share its instruction; another instruction's, or none, does not. The
static relation asks one thread too. -/

#guard (Lab.wr { instruction? := some 7 } 0 1 : IL).sameInstruction
  (Lab.wr { instruction? := some 7 } 1 1 : IL)
#guard !(Lab.wr { instruction? := some 7 } 0 1 : IL).sameInstruction
  (Lab.wr { instruction? := some 8 } 1 1 : IL)
#guard !(Lab.wr {} 0 1 : IL).sameInstruction (Lab.wr {} 1 1 : IL)
#guard RE.sameInstructionB ⟨1, 0⟩ (Lab.wr { instruction? := some 7 } 0 1 : IL) ⟨1, 1⟩
  (Lab.wr { instruction? := some 7 } 1 1 : IL)
#guard !RE.sameInstructionB ⟨1, 0⟩ (Lab.wr { instruction? := some 7 } 0 1 : IL) ⟨2, 0⟩
  (Lab.wr { instruction? := some 7 } 1 1 : IL)

/-! ## Self-modifying code -/

/-- Thread `0` writes `x := 0` and spawns thread `1`; thread `1` writes `x := 1`, runs the fences
`f`, then reads `x = 0` with the mode `r` (a fetch, or an explicit read). -/
def smcThr (f : List IL) (r : IMd) : List (List IL) :=
  [[.wr {} 0 0, .spawn 1], [.wr {} 0 1] ++ f ++ [.rd r 0 0]]

/-- the initial write before thread `1`'s in coherence -/
def smcCo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩)]

/-- a toy model: no event that `r` relates a write to reads before that write (`r ; fr`
irreflexive) -/
def staleCat (r : RE IMd Nat Nat Empty) : Cat IMd Nat Nat Empty :=
  { axs := [.irrefl (.seq r RE.frAll)], hb := RE.po }

/-- **A fetch that a fence orders after a write does not read before it.** -/
abbrev smcCat : Cat IMd Nat Nat Empty := staleCat (RE.fencedOfKind .write .fetch)

/-- **Forbidden with an instruction-fetch fence.** -/
theorem smc_fetchFence :
    ¬ Allowed .forbidden smcCat (smcThr [.fence fetchFence] fetchMd) smcCo :=
  not_allowed_of_verdict (by decide +kernel)

/-- **Allowed with a fence of reads and writes only.** -/
theorem smc_rwFence : Allowed .forbidden smcCat (smcThr [.fence rwFence] fetchMd) smcCo :=
  allowed_of_verdict (by decide +kernel)

/-- **Allowed with no fence.** -/
theorem smc_noFence : Allowed .forbidden smcCat (smcThr [] fetchMd) smcCo :=
  allowed_of_verdict (by decide +kernel)

/-! ## `fenced` against `fencedOfKind` -/

/-- **`fenced` counts the fetch as a read**: a fence of writes before reads forbids it. -/
theorem fenced_fetch : ¬ Allowed .forbidden (staleCat (RE.fenced .write .read))
    (smcThr [.fence wrFence] fetchMd) smcCo :=
  not_allowed_of_verdict (by decide +kernel)

/-- **`fencedOfKind` does not**: the same fence leaves the fetch free. -/
theorem fencedOfKind_fetch : Allowed .forbidden (staleCat (RE.fencedOfKind .write .read))
    (smcThr [.fence wrFence] fetchMd) smcCo :=
  allowed_of_verdict (by decide +kernel)

/-- An explicit read that the fence orders after the write does not read before it, read with
`fencedOfKind` and with `fenced` alike. -/
theorem fencedOfKind_read : ¬ Allowed .forbidden (staleCat (RE.fencedOfKind .write .read))
    (smcThr [.fence wrFence] {}) smcCo :=
  not_allowed_of_verdict (by decide +kernel)

theorem fenced_read : ¬ Allowed .forbidden (staleCat (RE.fenced .write .read))
    (smcThr [.fence wrFence] {}) smcCo :=
  not_allowed_of_verdict (by decide +kernel)

/-! ## The pieces of one store -/

/-- Thread `0` writes `x, y := 0` and spawns threads `1` and `2`; thread `1` writes `x := 1` and
`y := 1` as the pieces of one store, whose instructions are `i` and `j`; thread `2` reads `y = 1`,
then `x = 0`. -/
def pieceThr (i j : Option Nat) : List (List IL) :=
  [[.wr {} 0 0, .wr {} 1 0, .spawn 1, .spawn 2],
   [.wr { instruction? := i } 0 1, .wr { instruction? := j } 1 1],
   [.rd {} 1 1, .rd {} 0 0]]

/-- **SC without the order between the events of one instruction.** -/
def pieceCat : Cat IMd Nat Nat Empty :=
  { axs := [.acyclic (.union (.inter RE.po RE.otherInstruction) RE.com)], hb := RE.po }

/-- **Allowed when the pieces name one instruction**: nothing orders them. -/
theorem piece_one : Allowed .forbidden pieceCat (pieceThr (some 7) (some 7)) [] :=
  allowed_of_verdict (by decide +kernel)

/-- **Forbidden when they name two**: program order orders them, as under SC. -/
theorem piece_two : ¬ Allowed .forbidden pieceCat (pieceThr (some 7) (some 8)) [] :=
  not_allowed_of_verdict (by decide +kernel)

/-- The two pieces are of one instruction in the graph. -/
example : (RE.sameInstruction : RE IMd Nat Nat Empty).den (mkG (pieceThr (some 7) (some 7)) [] [])
    ⟨1, 0⟩ ⟨1, 1⟩ :=
  RE.den_sameInstruction.mpr ⟨rfl, _, _, rfl, rfl, by decide⟩

/-! ## Graphs of explicit events, at the tests' memory orders -/

example (G : Gr) : (RE.ofKind .read : RE Mo Nat Nat Empty).den G = (RE.acc .read).den G :=
  RE.den_ofKind_read (Graph.allExplicit_of (fun _ => rfl) G)

example (G : Gr) : (RE.ofKind .write : RE Mo Nat Nat Empty).den G = (RE.acc .write).den G :=
  RE.den_ofKind_write (Graph.allExplicit_of (fun _ => rfl) G)

example (G : Gr) :
    (RE.fencedOfKind .write .read : RE Mo Nat Nat Empty).den G = (RE.fenced .write .read).den G :=
  RE.den_fencedOfKind (Graph.allExplicit_of (fun _ => rfl) G) rfl rfl

example (G : Gr) (a b : Eid) :
    ¬ (RE.fencedOfKind .write .fetch : RE Mo Nat Nat Empty).den G a b :=
  RE.not_den_fencedOfKind (Graph.allExplicit_of (fun _ => rfl) G) (.inr rfl)

example (a b : Eid) : ¬ (RE.sameInstruction : RE Mo Nat Nat Empty).den G0 a b :=
  RE.not_den_sameInstruction fun _ => rfl

end FVM.Tests.Concurrency.Model.Kinds
