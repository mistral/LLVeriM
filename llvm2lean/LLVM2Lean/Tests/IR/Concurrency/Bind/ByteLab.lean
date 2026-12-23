import LLVM2Lean.IR.Concurrency.Bind.ByteLab
import FVM.Libraries.Memory.Binding.DRF.Program
import FVM.Libraries.Memory.Binding.DRF.Check

/-!
# Tests of byte labels (`IR/Concurrency/Bind/ByteLab.lean`)

An atomic `i32` store's label (`Inst.label?`) expands to four byte writes at consecutive cells of
its block, each with the access's mode, group and location, and byte `i` of the value; a fence is
one fence label in its group; a size-zero access has no byte. The byte modes classify as their
access (a `singlethread` byte is plain across threads), and two atomic bytes at one cell from an
`i32` and an `i16` inside it are a mixed-size pair. Only the same bytes synchronise (`mpSame_free`,
`mpMixed_racy`), and graph-level DRF-SC applies to byte labels (`mpSc_sc`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.ByteLab

open LLVM2Lean FVM LLVM2Lean.IR

/-- Labels with no observable payload. -/
abbrev L := ILab Unit

/-- A pointer to offset 8 of block 3. -/
def p : Ptr := ⟨3, 8, []⟩

/-- The four bytes of `0x04030201`, little-endian. -/
def bs : List Byte := encode (.int 32) (.int 32 (.val 0x04030201))

/-- `store atomic i32 …, ptr p release, align 4` -/
def st : Inst := .store (.int 32) (.const (.int 32 0x04030201)) (.loc 0) 4 false
  (some ⟨.release, .system⟩)

/-- Its label, through `Inst.label?`. -/
def stLab : Option L := st.label? p [] bs .unit

#guard stLab == some (.wr (.atom .release .system) { blk := 3, off := 8, size := 4 } bs)

/-- The byte labels of the store, in group 7. -/
def stBytes : List (BLab Unit) := (stLab.map (ILab.expand 7)).getD []

#guard stBytes.length == 4
#guard stBytes == (List.range 4).map fun i =>
  .wr { md := .atom .release .system, grp := 7, acc := { blk := 3, off := 8, size := 4 }, idx := i }
    (3, 8 + i) (bs.getD i .poison)
#guard stBytes.map Concurrency.Lab.loc? == [some (3, 8), some (3, 9), some (3, 10), some (3, 11)]
#guard stBytes.filterMap Concurrency.Lab.wval? == bs
#guard bs.length == 4

/-- The example through the theorems: four labels, each at a cell of `⟨3, 8, 4⟩`. -/
example : stBytes.length = 4 := by
  simp only [stBytes, stLab, st, Inst.label?, Option.map_some, Option.getD_some]
  rw [ILab.expand_length]
  rfl

example (c : ByteLoc) (h : ∃ b ∈ stBytes, b.loc? = some c) :
    ({ blk := 3, off := 8, size := 4 } : AccLoc).Has c := by
  simp only [stBytes, stLab, st, Inst.label?, Option.map_some, Option.getD_some] at h
  obtain ⟨x, hx, hc⟩ := (ILab.expand_loc_has 7 _ c).mp h
  cases hx
  exact hc

/-- The store's bytes are the value's: `expand_wvals` at the store's label. -/
example : stBytes.filterMap Concurrency.Lab.wval? = bs := by
  simp only [stBytes, stLab, st, Inst.label?, Option.map_some, Option.getD_some]
  exact ILab.expand_wvals 7 (by decide)

-- Byte modes classify as their access.
#guard stBytes.all fun b => (b.mode?.map Concurrency.ModeClass.rel) == some true
#guard Concurrency.ModeClass.atomic
    ({ md := AccMode.atom .monotonic .singleThread, grp := 0,
       acc := { blk := 3, off := 8, size := 4 }, idx := 0 } : ByteMode) == false
#guard Concurrency.ModeClass.acq
    ({ md := AccMode.atom .acquire .system, grp := 0,
       acc := { blk := 3, off := 8, size := 4 }, idx := 0 } : ByteMode)
#guard ({ md := AccMode.atom .acquire .system, grp := 0,
          acc := { blk := 3, off := 8, size := 4 }, idx := 0 } : ByteMode).group == some 0

-- Mixed size: an atomic `i16` inside an atomic `i32`, both at cell (3, 10).
#guard ({ md := AccMode.atom .seqCst .system, grp := 1,
          acc := { blk := 3, off := 8, size := 4 }, idx := 2 } : ByteMode).mixed
  { md := .atom .monotonic .system, grp := 2, acc := { blk := 3, off := 10, size := 2 }, idx := 0 }
#guard !({ md := AccMode.atom .seqCst .system, grp := 1,
           acc := { blk := 3, off := 8, size := 4 }, idx := 2 } : ByteMode).mixed
  { md := .atom .monotonic .system, grp := 2, acc := { blk := 3, off := 8, size := 4 }, idx := 2 }
#guard !({ md := AccMode.na, grp := 1, acc := { blk := 3, off := 8, size := 4 }, idx := 2 }
    : ByteMode).mixed
  { md := .atom .monotonic .system, grp := 2, acc := { blk := 3, off := 10, size := 2 }, idx := 0 }

-- A fence: one label in its group; a size-zero access: none; a read-modify-write: one update
-- per byte.
#guard ILab.expand 5 (.fence (.atom .seqCst .system) : L) ==
  [.fence { md := .atom .seqCst .system, grp := 5, acc := { blk := 0, off := 0, size := 0 }, idx := 0 }]
#guard ILab.expand 5 (.rd .na { blk := 3, off := 8, size := 0 } [] : L) == []
#guard (ILab.expand 5 (.upd (.atom .acqRel .system) { blk := 3, off := 8, size := 2 }
    [bs[0]!, bs[1]!] [bs[2]!, bs[3]!] : L)).map (fun b => (b.rval?, b.wval?)) ==
  [(some bs[0]!, some bs[2]!), (some bs[1]!, some bs[3]!)]
-- A short list is padded with poison.
#guard (ILab.expand 5 (.rd .na { blk := 3, off := 8, size := 2 } [bs[0]!] : L)).filterMap
  Concurrency.Lab.rval? == [bs[0]!, Byte.poison]


/-! ## Synchronisation at byte labels: the same bytes only

Message passing at byte labels (`mpB`): thread `0` writes a plain `i8` data byte, then an `i32`
flag with release; thread `1` reads the flag with acquire, then the data. Each byte read reads
the byte the flag wrote at its cell. Read as an `i32` (the same bytes), every flag byte's
reads-from synchronises and the data accesses do not race (`mpSame_free`); read as an `i16`
inside it, the reads-from edges join bytes of accesses of different extents, whose modes are apart
(`ByteMode.apart_eq`), so they synchronise nothing (`RE.rfS`), and the data accesses race
(`mpMixed_racy`), as LangRef has it (`c46feed:4202-4206`, `:4260-4266`). Both graphs are
RC11-consistent (with LangRef's release sequence, `RC11.rs20`). With `seq_cst` flag accesses at the
same bytes the graph is in the fragment of the DRF-SC theorem (`ScLaws ByteMode`, `Graph.ScSync`),
which makes it SC-consistent (`sc_of_rc11`, `mpSc_sc`); at mixed sizes it is outside it
(`mpMixedSc_not_sync`). -/

section Sync
open FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Concurrency.Check
open FVM.Memory.Binding.DRF (raceFree_of_check racy_of_check scSync_of_check not_scSync_of_check)

/-- the data: an `i8` at `(4, 0)` -/
def dLoc : AccLoc := { blk := 4, off := 0, size := 1 }
/-- the flag: an `i32` at `(3, 8..11)` -/
def fLoc : AccLoc := { blk := 3, off := 8, size := 4 }
/-- an `i16` inside the flag, at `(3, 8..9)` -/
def hLoc : AccLoc := { blk := 3, off := 8, size := 2 }

/-- the byte `1` -/
def b1 : Byte := .bits 1 0
/-- the byte `0` -/
def b0 : Byte := .bits 0 0

/-- message passing at byte labels: the flag `1` written with `ow` as an `i32`, read with `orr` at
`y` -/
def mpB (ow orr : AtomicOrd) (y : AccLoc) : List (List (BLab Empty)) :=
  [ILab.expand 0 (.wr .na dLoc [b1]) ++ ILab.expand 1 (.wr (.atom ow .system) fLoc [b1, b0, b0, b0]),
    ILab.expand 2 (.rd (.atom orr .system) y ((List.replicate y.size b0).set 0 b1)) ++
      ILab.expand 3 (.rd .na dLoc [b1])]

/-- byte `i` of the flag read reads byte `i` of the flag write; the data read reads the data -/
def mpBRf (y : AccLoc) : List (Eid × Eid) :=
  (List.range y.size).map (fun i => (⟨1, i⟩, ⟨0, 1 + i⟩)) ++ [(⟨1, y.size⟩, ⟨0, 0⟩)]

/-- the flag read as an `i32`: the same bytes -/
abbrev mpSame : Graph ByteMode ByteLoc Byte Empty :=
  mkG (mpB .release .acquire fLoc) (mpBRf fLoc) []
/-- the flag read as an `i16` inside it: mixed sizes -/
abbrev mpMixed : Graph ByteMode ByteLoc Byte Empty :=
  mkG (mpB .release .acquire hLoc) (mpBRf hLoc) []

theorem mpSame_rc11 : (RC11.cat20 : Cat ByteMode ByteLoc Byte Empty).cons .forbidden mpSame :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem mpMixed_rc11 : (RC11.cat20 : Cat ByteMode ByteLoc Byte Empty).cons .forbidden mpMixed :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **The same bytes synchronise**: no race. -/
theorem mpSame_free : mpSame.RaceFree RC11.rs11 ∧ mpSame.RaceFree RC11.rs20 :=
  ⟨raceFree_of_check (by decide +kernel) (by decide +kernel),
    raceFree_of_check (by decide +kernel) (by decide +kernel)⟩

/-- **Mixed sizes do not synchronise**: the data accesses race. -/
theorem mpMixed_racy : ¬ mpMixed.RaceFree RC11.rs11 ∧ ¬ mpMixed.RaceFree RC11.rs20 :=
  ⟨racy_of_check (by decide +kernel) (by decide +kernel),
    racy_of_check (by decide +kernel) (by decide +kernel)⟩

/-- message passing with `seq_cst` flag accesses at the same bytes -/
abbrev mpSc : Graph ByteMode ByteLoc Byte Empty :=
  mkG (mpB .seqCst .seqCst fLoc) (mpBRf fLoc) []

/-- **Graph-level DRF-SC on byte labels** (`sc_of_rc11`, with `ScLaws ByteMode`): the graph is in
the fragment, race-free and RC11-consistent, hence SC-consistent. -/
theorem mpSc_sc : (SC.cat : Cat ByteMode ByteLoc Byte Empty).cons .forbidden mpSc :=
  sc_of_rc11 rs20_ok (wfB_iff.mp (by decide +kernel))
    (cons_of_check (by decide +kernel) (by decide +kernel)) (scSync_of_check (by decide +kernel))
    (raceFree_of_check (by decide +kernel) (by decide +kernel))

/-- **Mixed-size `seq_cst` accesses are outside the fragment.** -/
theorem mpMixedSc_not_sync :
    ¬ (mkG (mpB .seqCst .seqCst hLoc) (mpBRf hLoc) [] : Graph ByteMode ByteLoc Byte Empty).ScSync :=
  not_scSync_of_check (by decide +kernel)

end Sync

end LLVM2Lean.Tests.IR.Concurrency.Bind.ByteLab
