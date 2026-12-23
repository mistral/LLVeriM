import LLVM2Lean.IR.Spec.MemModel.Ops
import LLVM2Lean.IR.Memory.Model.Settled

/-!
# The semantics' reads of the global part

The semantics reads the global part outside the handler with `getMem` (the record reads `fixedOf`
and `liveOf` of `IR/Spec/MemModel/Coverage.lean`). Each such read is a function of `globOf` of the
memory, so it is
the operation `readGlob` followed by that function (`getMem_bind_glob`). Under a pool the
distinction that matters is whether the rely settles the read (`IR/Memory/Model/Settled.lean`):

* **settled** (static fields: sizes, addresses, alignment, `unnamed`, `label`; escape once set):
  no other thread changes a defined value, so the read needs no switch point where it is defined
  (`size_glob`, `addrOf_glob`, `unnamedAt_glob`, `labelAt_glob`, `alignedAt_glob` give the settled
  read; `settled_statRd`, `settled_escapedRd` its settledness). Unknown code makes such a read as
  `readSettled`, an error where the read is undefined (`ViaRunOk.settled`). The semantics' reads as
  written go on from the undefined case instead: `gep`'s size of a block that does not exist
  gives poison, the flags of one read `false` (`getD false`). As they stand they are therefore
  `readGlob` followed by the read, as the reads below are; they are settled reads under the
  existence of the block they read (`statRd_getD_kept`), which is not proved
  (`IR/Memory/Model/Settled.lean`). `LLVM2Lean/Tests/IR/Logic/MemModel/Global.lean` writes `gep`'s size read,
  with an error for a block that does not exist, through `ViaRunOk.settled`;
* **not settled** (the alive set, the block count, escape read as a Boolean): the read is the
  operation `readGlob`, which a scheduler orders with the other threads' operations. The sites
  factor through the global part: an exception object's test (`excTest_glob`, `Eh.excBlock`), an
  activation's mark (`count_glob`, `pushAct`, the environment's `withLimits`), the interpreter's
  heap cap (`liveHeap_glob`, `heapFits`), `realloc`'s old block (`reallocOld_glob`) and the note of
  the pointers the environment holds (`noteHeld_glob`: `isEscaped_glob`, `moduleLevel_glob`).
-/

namespace LLVM2Lean.IR.MemInst

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.Memory MemModel

theorem run_readGlob (m : Mem) : MemModel.run (μ := Mem) Op.readGlob m = .ok (globOf m, m) := rfl

/-- `readGlob` through the lens answers the global part and leaves the state alone. -/
theorem run_memOpL_readGlob (o : Orc) (s : St) :
    (memOp stL id Op.readGlob : M Glob).run o s = .ret [] (.ok (globOf s.mem), s) := by
  rw [run_memOp, show stL.get s = s.mem from rfl, run_readGlob]
  show T.ret [] (Except.ok (globOf s.mem), stL.set (stL.get s) s) = _
  rw [stL.set_get]

/-- **A read of the global part is the operation `readGlob`**, as programs: `getMem` followed by
a continuation that reads only the memory's global part. -/
theorem getMem_bind_glob {β : Type} (k : Glob → M β) :
    (getMem >>= fun m => k (globOf m)) = (memOp stL id Op.readGlob >>= k) :=
  SemM.ext fun o s => by
    rw [run_bind_ok (run_getMem o s), run_bind_ok (run_memOpL_readGlob o s)]

/-! ## The sites that read what the rely does not settle -/

/-- An exception object's test (`Eh.excBlock`: a live block of the exception family) reads the
global part: `normLive` keeps the kind and whether the block is alive. -/
theorem excTest_glob (m : Mem) (b : BlockId) :
    (m.meta? b).map (fun k => k.kind == .heap .exc && k.live == .alive) =
      ((globOf m).blocks[b]?).map (fun k => k.kind == .heap .exc && k.live == .alive) :=
  map_meta?_glob m b _ fun k => by
    obtain ⟨_, live⟩ := k; cases live <;> rfl

/-- `realloc`'s old block, given back to the interpreter's heap cap (`Libc.lean`, `.realloc`):
its size when it is a live `malloc` block. -/
theorem reallocOld_glob (m : Mem) (b : BlockId) :
    (m.meta? b).map (fun k => if k.kind = .heap .malloc ∧ k.live = .alive then k.size else 0) =
      ((globOf m).blocks[b]?).map
        (fun k => if k.kind = .heap .malloc ∧ k.live = .alive then k.size else 0) :=
  map_meta?_glob m b _ fun k => by
    obtain ⟨_, live⟩ := k; cases live <;> simp [normLive]

/-- The block count (an activation's mark, `pushAct`, and the environment's `withLimits`). -/
theorem count_glob (m : Mem) : m.blocks.size = (globOf m).blocks.size := by
  simp [globOf]

/-- The interpreter's heap cap (`Libc.liveHeap`, read by `heapFits`) reads the global part: the
alive heap blocks and their sizes. -/
theorem liveHeap_glob (m : Mem) :
    Libc.liveHeap m = Libc.liveHeap { blocks := (globOf m).blocks, contents := ∅, frames := [] } := by
  simp only [Libc.liveHeap, globOf, Array.foldl_map]
  congr 1
  funext n k
  obtain ⟨⟨_, _, _, kind⟩, live⟩ := k
  cases kind <;> cases live <;> rfl

/-- Escape read as a Boolean (`Mem.isEscaped`) reads the global part: `normLive` keeps the flag. -/
theorem isEscaped_glob (m : Mem) (b : BlockId) :
    m.isEscaped b = (((globOf m).blocks[b]?).map (·.escaped)).getD false := by
  unfold Mem.isEscaped
  rw [map_meta?_glob m b _ fun _ => rfl]

/-- Whether a block is static (`BlockMeta.moduleLevel`, of its kind) reads the global part. -/
theorem moduleLevel_glob (m : Mem) (b : BlockId) :
    (m.meta? b).map BlockMeta.moduleLevel = ((globOf m).blocks[b]?).map BlockMeta.moduleLevel :=
  map_meta?_glob m b _ fun _ => rfl

/-- `heldIn` reads the memory only through its global part. -/
theorem heldIn_glob {mm mm' : Mem} (hg : globOf mm = globOf mm')
    (held : List (BlockId × List Root)) (b : BlockId) :
    heldIn held mm.meta? b = heldIn held mm'.meta? b := by
  unfold heldIn
  rw [recEscaped_meta, recEscaped_meta, isEscaped_glob mm, isEscaped_glob mm', hg]

/-- `rootSetsIn` reads the memory only through its global part. -/
theorem rootSetsIn_glob {mm mm' : Mem} (hg : globOf mm = globOf mm')
    (held : List (BlockId × List Root)) (q : Ptr) :
    rootSetsIn held mm.meta? q = rootSetsIn held mm'.meta? q := by
  unfold rootSetsIn
  rw [heldIn_glob hg]

/-- `heldAdd` reads the memory only through its global part (the blocks the environment can name
are the address table's, `Addrs.named`). -/
theorem heldAdd_glob {mm mm' : Mem} (hg : globOf mm = globOf mm') (named : List BlockId)
    (acts : List Act) (held : List (BlockId × List Root)) (b : BlockId) (tags : List Root) :
    heldAdd named acts mm.meta? held b tags = heldAdd named acts mm'.meta? held b tags := by
  unfold heldAdd
  rw [recEscaped_meta, recEscaped_meta, isEscaped_glob mm, isEscaped_glob mm', hg]

/-- **The note of the pointers the environment holds reads the memory only through its global
part** (`StG.noteHeld`, from `ptrtoint`'s exposure `StG.expose` and a callback's return): whether a
block escaped (`isEscaped_glob`); the blocks the environment can name are the address table's
(`Addrs.named`). Escape read as a
Boolean is not settled (`not_settled_escapedBool`): a block not escaped yet may escape, so the
read is `readGlob` followed by the note. -/
theorem noteHeld_glob (s : St) {mm mm' : Mem} (hg : globOf mm = globOf mm') (qs : List Ptr) :
    s.noteHeld mm.meta? qs = s.noteHeld mm'.meta? qs := by
  unfold StG.noteHeld
  simp only [rootSetsIn_glob hg, heldAdd_glob hg]

end LLVM2Lean.IR.MemInst
