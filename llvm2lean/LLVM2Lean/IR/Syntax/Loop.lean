import LLVM2Lean.IR.Syntax.Wf

/-!
# The loops that owe progress

(`llvm.loop.mustprogress`, docs: termination and progress, "Loops that owe progress")

LangRef: "The `llvm.loop.mustprogress` metadata indicates that this loop is required to terminate,
unwind, or interact with the environment in an observable way" (`LangRef c46feed:8785-8789`), and
loop metadata "is implemented as metadata attached to the branch instruction in the loop latch
block" (`:8196-8198`). The front end records the flagged blocks, as written, in
`Module.mpLatches`; the loops are computed here, on the function's own edges. The claimed dominator
tree is not read: `Func.wf` checks that it is sound, not that it is exact, so a tree shallower than
the real one passes and would hide back edges. The front end's reading of the CFG is not trusted.

* `Func.backEdge fn l h`: `h` is a successor of `l` and dominates it (`Func.domCfg`: every path
  from the entry to `l` passes through `h`, decided by a forward search from the entry that never
  enters `h`). A block the entry does not reach is dominated by every block, as in the usual
  definition; the front end emits only reachable blocks.
* **A header owes progress** (`Module.mpHeaders`) when a flagged block of its function ends a back
  edge to it. A flag on a branch that ends no back edge makes nothing owe: LLVM reads the metadata
  through a loop's latches only.
* **The loop of an owing header** (`Module.mpLoop`) is LLVM's loop of that header: the natural loop
  of *all* its back edges (`Func.naturalLoop`), the header and every block that reaches the source
  of one of them without passing through the header. LLVM attaches a loop identifier only when
  every latch carries the same self-referential node (`Loop::getLoopID`); a flagged header whose
  loop has none is open (`Module.mpOpen`, recorded by the front end, `Elab.openLoopHeaders`): it
  owes under the reading with more UB only (`Module.openHeaders`, `Module.openLoop`), the others
  owe under both (`Module.mpHeaders`).

The semantics reads these sets in `IR/Progress/Loop.lean` (`loopAt`) and the violation in
`IR/Progress/Violation.lean` (`LoopMPViol`). Everything here is computed by structural recursion
on a fuel, so that `decide` evaluates it on module literals.
-/

namespace LLVM2Lean.IR
open FVM

/-- **`a` dominates `b`** in `fn`'s claimed dominator tree, walking the chain of immediate
dominators from `b` for at most `fuel` steps; a claimed dominator that does not precede its block
ends the walk, as in `Func.dominates`. Each step lowers the label, so `fuel = b` walks the whole
chain (`Func.dom_eq`). -/
def Func.domWalk (fn : Func) (a : Label) : Nat → Label → Bool
  | 0, b => a == b
  | fuel + 1, b => a == b || match fn.idomOf b with
    | some p => if p < b then fn.domWalk a fuel p else false
    | none => false

/-- `a` dominates `b` in `fn` (`Func.dominates`, by structural recursion so that small cases
reduce in the kernel). -/
def Func.dom (fn : Func) (a b : Label) : Bool := fn.domWalk a b b

theorem Func.domWalk_eq (fn : Func) (a : Label) :
    ∀ fuel b, b ≤ fuel → fn.domWalk a fuel b = fn.dominates a b
  | 0, b, h => by
    obtain rfl : b = 0 := Nat.le_zero.mp h
    rw [Func.dominates]
    simp only [domWalk]
    cases fn.idomOf 0 <;> simp
  | fuel + 1, b, h => by
    rw [Func.dominates]
    simp only [domWalk]
    cases fn.idomOf b with
    | none => rfl
    | some p =>
      simp only
      by_cases hp : p < b
      · simp only [hp, ↓reduceIte]
        rw [fn.domWalk_eq a fuel p (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hp h))]
      · simp only [hp, ↓reduceIte]

/-- **`Func.dom` is the claimed tree's dominance** `Func.dominates`. -/
theorem Func.dom_eq (fn : Func) (a b : Label) : fn.dom a b = fn.dominates a b :=
  fn.domWalk_eq a b b (Nat.le_refl b)

/-- The successors of block `l` of `fn`: the targets of its terminator's jumps. -/
def Func.succs (fn : Func) (l : Label) : List Label :=
  (fn.blocks[l]?.map fun b => b.term.jumps.map (·.target)).getD []

/-- The predecessors of each block of `fn`, one entry per jump. -/
def Func.predecessors (fn : Func) : Array (List Label) :=
  (List.range fn.blocks.size).foldl (init := Array.replicate fn.blocks.size []) fun acc p =>
    (fn.succs p).foldl (init := acc) fun acc b => acc.modify b (p :: ·)

/-- A search over the adjacency lists `preds` (the predecessors for a natural loop, the successors
for dominance) from the blocks `work`: `acc` grows by every block not yet `seen`, whose adjacent
blocks join the work list. A label outside `seen` counts as seen. -/
def Func.loopSearch (preds : Array (List Label)) :
    Nat → Array Bool → List Label → List Label → List Label
  | 0, _, acc, _ => acc
  | _ + 1, _, acc, [] => acc
  | n + 1, seen, acc, b :: work =>
    if seen[b]?.getD true then loopSearch preds n seen acc work
    else loopSearch preds n (seen.set! b true) (b :: acc) ((preds[b]?.getD []) ++ work)

/-- **The blocks of `fn` that the entry reaches without entering block `h`**: a forward search over
`fn`'s edges from block `0`, with `h` marked as seen. The fuel counts every entry the search can
push (the entry, then the successor lists of the blocks it adds, each at most once), so the search
ends before the fuel does; were it to run out, fewer blocks would be reached, which only adds back
edges. -/
def Func.reachAvoiding (fn : Func) (h : Label) : List Label :=
  let succs := (List.range fn.blocks.size).map fn.succs
  Func.loopSearch ⟨succs⟩ (1 + succs.foldl (fun n ps => n + ps.length) 0)
    ((Array.replicate fn.blocks.size false).set! h true) [] [0]

/-- **`h` dominates `l` in `fn`'s control-flow graph**: `l` is not reached from the entry once `h`
is removed. Decided on the edges, not on the claimed dominator tree (`Func.dom`), which `Func.wf`
checks only for soundness. The entry dominates every block, and every block dominates itself and
the blocks the entry does not reach. -/
def Func.domCfg (fn : Func) (h l : Label) : Bool := !(fn.reachAvoiding h).contains l

/-- **`l → h` is a back edge** of `fn`: `h` is a successor of `l` and dominates it in the
control-flow graph (`Func.domCfg`). -/
def Func.backEdge (fn : Func) (l h : Label) : Bool :=
  (fn.succs l).contains h && fn.domCfg h l

/-- The sources of the back edges to `h`: the latches of the loop of header `h`. -/
def Func.latches (fn : Func) (h : Label) : List Label :=
  (List.range fn.blocks.size).filter (fn.backEdge · h)

/-- **The natural loop of header `h` with latches `ls`**: `h` and every block that reaches a latch
without passing through `h`, by a backward search from the latches that stops at `h`. The fuel
counts every entry the search can push (the latches, then the predecessor lists of the blocks it
adds, each at most once), so the search ends before the fuel does. -/
def Func.naturalLoop (fn : Func) (h : Label) (ls : List Label) : List Label :=
  let preds := fn.predecessors
  Func.loopSearch preds (ls.length + preds.foldl (fun n ps => n + ps.length) 0)
    ((Array.replicate fn.blocks.size false).set! h true) [h] ls

/-- **The flagged headers of definition `f`**: the targets of the back edges whose source is
flagged (`Module.mpLatches`). -/
def Module.flaggedHeaders (m : Module) (f : FnId) : List Label :=
  match m.funcs[f]? with
  | none => []
  | some fn => (m.mpLatches.filterMap fun (g, l) => if g == f then some l else none).flatMap
      fun l => (fn.succs l).filter (fn.backEdge l ·)

/-- **The headers of definition `f` whose loop owes progress**: the flagged headers whose loop has a
loop identifier (not in `Module.mpOpen`). -/
def Module.mpHeaders (m : Module) (f : FnId) : List Label :=
  (m.flaggedHeaders f).filter fun h => !m.mpOpen.contains (f, h)

/-- **The flagged headers of definition `f` whose loop has no loop identifier** (`Module.mpOpen`):
whether their loop owes progress is open. -/
def Module.openHeaders (m : Module) (f : FnId) : List Label :=
  (m.flaggedHeaders f).filter fun h => m.mpOpen.contains (f, h)

/-- **The loop of header `h` of definition `f` that owes progress**: LLVM's loop of `h`, the
natural loop of all its back edges, when one of them is flagged (`mpHeaders`); empty otherwise. -/
def Module.mpLoop (m : Module) (f : FnId) (h : Label) : List Label :=
  match m.funcs[f]? with
  | some fn => if (m.mpHeaders f).contains h then fn.naturalLoop h (fn.latches h) else []
  | none => []

/-- Block `b` of definition `f` lies in the loop of header `h` that owes progress. -/
def Module.inMpLoop (m : Module) (f : FnId) (h b : Label) : Bool := (m.mpLoop f h).contains b

/-- **The loop of open header `h` of definition `f`** (`openHeaders`), as `mpLoop`; empty for any
other header. -/
def Module.openLoop (m : Module) (f : FnId) (h : Label) : List Label :=
  match m.funcs[f]? with
  | some fn => if (m.openHeaders f).contains h then fn.naturalLoop h (fn.latches h) else []
  | none => []

/-- Block `b` of definition `f` lies in the loop of open header `h`. -/
def Module.inOpenLoop (m : Module) (f : FnId) (h b : Label) : Bool := (m.openLoop f h).contains b

/-- **Some loop of the module owes progress, or may**: a flagged block ends a back edge. -/
def Module.owesLoopProgress (m : Module) : Bool :=
  (List.range m.funcs.size).any fun f => !(m.flaggedHeaders f).isEmpty

/-! ## Facts -/

/-- A block in an owing loop names an owing header. -/
theorem Module.mem_mpHeaders_of_inMpLoop {m : Module} {f : FnId} {h b : Label}
    (hb : m.inMpLoop f h b = true) : (m.mpHeaders f).contains h = true := by
  unfold Module.inMpLoop Module.mpLoop at hb
  split at hb
  · split at hb
    · assumption
    · simp at hb
  · simp at hb

/-- A block in an open loop names an open header. -/
theorem Module.mem_openHeaders_of_inOpenLoop {m : Module} {f : FnId} {h b : Label}
    (hb : m.inOpenLoop f h b = true) : (m.openHeaders f).contains h = true := by
  unfold Module.inOpenLoop Module.openLoop at hb
  split at hb
  · split at hb
    · assumption
    · simp at hb
  · simp at hb

/-- A flagged header makes the module owe loop progress (`owesLoopProgress`). -/
theorem Module.owesLoopProgress_of_mem {m : Module} {f : FnId} {h : Label}
    (hh : h ∈ m.flaggedHeaders f) : m.owesLoopProgress = true := by
  have hf : f < m.funcs.size := by
    rcases Nat.lt_or_ge f m.funcs.size with hlt | hge
    · exact hlt
    · have hnone : m.funcs[f]? = none := by simp; omega
      simp [Module.flaggedHeaders, hnone] at hh
  unfold Module.owesLoopProgress
  refine List.any_eq_true.mpr ⟨f, List.mem_range.mpr hf, ?_⟩
  cases he : m.flaggedHeaders f with
  | nil => rw [he] at hh; simp at hh
  | cons => rfl

/-- With no loop that owes progress, no block is in one. -/
theorem Module.inMpLoop_eq_false {m : Module} (hm : m.owesLoopProgress = false) (f : FnId)
    (h b : Label) : m.inMpLoop f h b = false := by
  cases hb : m.inMpLoop f h b
  · rfl
  have hh := Module.mem_mpHeaders_of_inMpLoop hb
  simp only [Module.mpHeaders, List.contains_iff_mem, List.mem_filter] at hh
  rw [Module.owesLoopProgress_of_mem hh.1] at hm; cases hm

/-- With no loop that owes progress, no block is in an open one. -/
theorem Module.inOpenLoop_eq_false {m : Module} (hm : m.owesLoopProgress = false) (f : FnId)
    (h b : Label) : m.inOpenLoop f h b = false := by
  cases hb : m.inOpenLoop f h b
  · rfl
  have hh := Module.mem_openHeaders_of_inOpenLoop hb
  simp only [Module.openHeaders, List.contains_iff_mem, List.mem_filter] at hh
  rw [Module.owesLoopProgress_of_mem hh.1] at hm; cases hm

/-- Without flagged blocks, no header is flagged. -/
theorem Module.flaggedHeaders_of_nil {m : Module} (hm : m.mpLatches = []) (f : FnId) :
    m.flaggedHeaders f = [] := by
  unfold Module.flaggedHeaders
  split
  · rfl
  · simp [hm]

/-- Without flagged blocks, no header owes progress. -/
theorem Module.mpHeaders_of_nil {m : Module} (hm : m.mpLatches = []) (f : FnId) :
    m.mpHeaders f = [] := by
  simp [Module.mpHeaders, Module.flaggedHeaders_of_nil hm]

/-- Without flagged blocks, no loop owes progress. -/
theorem Module.owesLoopProgress_of_nil {m : Module} (hm : m.mpLatches = []) :
    m.owesLoopProgress = false := by
  unfold Module.owesLoopProgress
  simp [Module.flaggedHeaders_of_nil hm]

end LLVM2Lean.IR
