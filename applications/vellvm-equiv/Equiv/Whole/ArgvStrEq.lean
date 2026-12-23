import Equiv.Whole.MemF6InitArgvHigh

/-!
# `ArgvStrEq`: L's entry state on two names

`ArgvFileIndep6` (`GlueF6FullNoArgc`) compares two LLVM2Lean runs of the same module, entered with
`argv[0]` naming `"todo"` and `file`, at `oracleOf6` (which ignores the name). This file gives the
relation between the two entry states and proves it holds at the entry.

**`ArgvStrEq sb`** (`MemStrEq`): the states are equal except their memories, and the memories are
equal except
* the string block `sb`'s size (`len + 1`) and bytes,
* `mark`, which is read only through `hwm` (equal) and `NewestVacant`'s test against the newest
  block (the same answer). `sb` is not the newest block.

**Layout: identity off the string block, no renaming.** Block ids are
`m.blocks.size` (`Mem.newBlock`), whatever the size. At `oracleOf6`, `argvSetupL`'s two answers are
`argvLow` and `argvLow + 2^33` (`initAns6_argv`). After `initModule` every alive range lies below
`argvLow` (`lowOcc_initModule`), so `Mem.place` keeps `argvLow` for the string block
(`admissible_high`). `FileOk` (`len < 2^32`) keeps its end below `argvLow + 2^33`, so the array block
is at `argvLow + 2^33` in both runs. After it, `hwm = argvLow + 2^33 + 16` in both runs.

**Main results.**
* `argvSetupL_high`: `argvSetupL file` from a `LowOcc` state at those two answers, in closed form
  (`setupMem`).
* `setupMem_strEq`: the two closed forms are `MemStrEq` at the string block.
* `mainSetupL_strEq`: at an `initAns6` oracle, with an argc `@main`, `mainSetupL` on two `FileOk`
  names gives the same call target (the same `argv` pointer) and `ArgvStrEq` states.

Still to do: (ii) the bridge `accessBlk_ne_argvStr6`,
(iii) preservation of `ArgvStrEq` along the `"todo"` run's lock-step, (iv) `ArgvFileIndep6`.
-/
open LLVM2Lean FVM LLVM2Lean.IR
namespace Equiv.Whole.ArgvStrEq
open Equiv.Whole.MemF6InitArgvHigh
open Equiv.Whole.F6 (argvLow)
open Equiv.Whole (FileOk)
open Equiv.Ops.MemInvInitF4 Equiv.Whole.RelF6Entry
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The record `allocGlobal` gives a block. -/
def gMeta (size al : Nat) (ro : Bool) (c : Nat) : BlockMeta :=
  { size := size, align := al, addr := BitVec.ofNat 64 c,
    kind := if ro then .const else .global, live := .alive }

/-- `newBlock`'s memory. -/
def pushG (m : Mem) (k : BlockMeta) : Mem := { m with blocks := m.blocks.push k, mark := m.hwm }

/-- **`allocGlobal` at an admissible answer**, in closed form. -/
theorem allocGlobal_ok_at {m : Mem} {size al c : Nat} {ro : Bool}
    (hA : Layout.Admissible Mem.layout m.occupied size (max al 1) c) :
    m.allocGlobal size al ro c = .ok (⟨m.blocks.size, 0, []⟩, pushG m (gMeta size al ro c)) := by
  unfold Mem.allocGlobal Mem.alloc
  rw [place_eq_of_admissible hA]
  rfl


/-- **Two memories equal except the string block `sb`**: the same records but `sb`'s size, the same
bytes off `sb`, and the same fields other than the block records, the bytes and the mark. `sb` is not
the newest block. The marks may differ, but give the same high-water mark (`hwm`, which `place`
reads) and the same answer to `NewestVacant`'s test against the newest block (`lifetime`'s only
other read of the mark). -/
structure MemStrEq (sb : BlockId) (m m' : Mem) : Prop where
  rest : m' = { m with blocks := m'.blocks, contents := m'.contents, mark := m'.mark }
  size : m'.blocks.size = m.blocks.size
  notNewest : sb + 1 < m.blocks.size
  meta_ne : ∀ b, b ≠ sb → m'.meta? b = m.meta? b
  meta_sb : ∃ k k', m.meta? sb = some k ∧ m'.meta? sb = some k' ∧ k' = { k with size := k'.size }
  bytes_ne : ∀ key : BlockId × Nat, key.1 ≠ sb → m'.contents[key]? = m.contents[key]?
  hwm : m'.hwm = m.hwm
  mark : ∀ k, m.blocks.back? = some k → (m.mark ≤ k.addr.toNat ↔ m'.mark ≤ k.addr.toNat)

/-- **`ArgvStrEq sb s s'`**: the states are equal but for their memories, which are `MemStrEq sb`. -/
structure ArgvStrEq (sb : BlockId) (s s' : St) : Prop where
  rest : s' = s.setMem s'.mem
  mem : MemStrEq sb s.mem s'.mem

/-- `argvSetupL`'s memory after both blocks, from the answers `a0` (string) and `a1` (array). -/
def setupMem (m : Mem) (file : String) (a0 a1 : Nat) : Mem :=
  let m1 := pushG m (gMeta (file.toUTF8.toList.length + 1) 8 false a0)
  let m1w := m1.writeBytes m.blocks.size 0 (Equiv.Ops.MemInvLateExamples.strBytes file)
  let mB := pushG m1w (gMeta 16 8 false a1)
  mB.writeBytes (m.blocks.size + 1) 0
    (encode .ptr (.ptr (.val ⟨m.blocks.size, 0, []⟩)) ++ List.replicate 8 (Byte.ofBits 0))

/-- **The two names' closed forms are `MemStrEq`** at the string block. -/
theorem setupMem_strEq (m : Mem) (f1 f2 : String) (h1 : f1.toUTF8.toList.length < 2 ^ 32)
    (h2 : f2.toUTF8.toList.length < 2 ^ 32) :
    MemStrEq m.blocks.size (setupMem m f1 argvLow (argvLow + 2 ^ 33))
      (setupMem m f2 argvLow (argvLow + 2 ^ 33)) := by
  have hL : Equiv.Whole.F6.argvLow = 2 ^ 46 := rfl
  refine ⟨rfl, by simp [setupMem, pushG], by simp [setupMem, pushG], fun b hb => ?_, ?_, fun key hk => ?_, ?_, ?_⟩
  · simp only [setupMem, pushG, Mem.meta?, Array.getElem?_push, Array.size_push,
      Mem.blocks_writeBytes]
    split <;> simp_all
  · simp only [setupMem, pushG, Mem.meta?, Array.getElem?_push, Array.size_push,
      Mem.blocks_writeBytes]
    simp [gMeta]
  · simp only [setupMem, pushG, Mem.writeBytes, Mem.getElem?_writeList]
    obtain ⟨k1, k2⟩ := key
    simp only at hk
    by_cases e : k1 = m.blocks.size + 1 <;> simp [e, hk]
  · simp only [setupMem, pushG, Mem.hwm, Array.back?_push, gMeta, Mem.writeBytes]
    simp only [BitVec.toNat_ofNat, hL]
    omega
  · intro k hk
    simp only [setupMem, pushG, Array.back?_push, Mem.writeBytes] at hk
    cases hk
    simp only [setupMem, pushG, Mem.hwm, Array.back?_push, gMeta, Mem.writeBytes]
    simp only [BitVec.toNat_ofNat, hL]
    omega

/-- `liftMem` of a successful memory operation. -/
theorem run_liftMem_ok {α : Type} {f : Mem → Except Outcome (α × Mem)} {o : Orc} {s : St} {a : α} {m : Mem}
    (h : f s.mem = .ok (a, m)) : (liftMem f : M α).run o s = .ret [] (.ok a, s.setMem m) := by
  rw [run_liftMem, h]

/-- **`argvSetupL`'s run** from its two allocations' results. -/
theorem argvSetupL_run [Who] (file : String) (o : Orc) (s : St) {str arr : Ptr} {m1 mB : Mem}
    (e1 : s.mem.allocGlobal (file.toUTF8.toList.length + 1) 8 false (o.int s.ticks.int) = .ok (str, m1))
    (e2 : (m1.writeBytes str.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes file)).allocGlobal 16 8 false
      (o.int (s.ticks.int + 1)) = .ok (arr, mB)) :
    (Equiv.Sim.L.argvSetupL file : M Val).run o s =
      .ret [] (.ok (.ptr (.val arr)), (HasTicks.bump (HasTicks.bump s .int) .int).setMem
        (mB.writeBytes arr.blk 0 (encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0)))) := by
  unfold Equiv.Sim.L.argvSetupL
  dsimp only
  rw [SemM.run_bind_ok (x := (FVM.chooseInt : M Nat)) rfl, T.prepend_nil]
  rw [SemM.run_bind_ok (run_liftMem_ok (s := HasTicks.bump s .int) e1), T.prepend_nil]
  rw [SemM.run_bind_ok (by rw [run_memWrite]), T.prepend_nil]
  rw [SemM.run_bind_ok (x := (FVM.chooseInt : M Nat)) rfl, T.prepend_nil]
  generalize hs1 : StG.setMem (StG.setMem (HasTicks.bump s ChoiceKind.int) m1) _ = s1
  have ht : s1.ticks.int = s.ticks.int + 1 := by
    rw [← hs1, St.ticks_setMem, St.ticks_setMem, F6OracleTick.ticks_bump_int]
  have hm : (HasTicks.bump s1 .int).mem = m1.writeBytes str.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes file) := by
    rw [← hs1]; rfl
  have hq : ∀ x : St, o.get ChoiceKind.int (HasTicks.tick x ChoiceKind.int) = o.int x.ticks.int := fun _ => rfl
  simp only [hq]
  rw [SemM.run_bind_ok (run_liftMem_ok (s := HasTicks.bump s1 .int) (by rw [hm, ht]; exact e2)), T.prepend_nil]
  rw [SemM.run_bind_ok (by rw [run_memWrite]), T.prepend_nil, SemM.run_pure]
  subst hs1; rfl

/-- **`argvSetupL` above a low memory at `argv`'s two answers**: from a state whose alive ranges
lie below `argvLow` and whose next two integer answers are `argvLow` and `argvLow + 2^33`, the
memory after `argvSetupL file` is `setupMem` at those answers, for any `file` with `FileOk`. -/
theorem argvSetupL_high [Who] (file : String) (o : Orc) (s : St) (hl : LowOcc s.mem)
    (hF : file.toUTF8.toList.length < 2 ^ 32)
    (h0 : o.int s.ticks.int = argvLow) (h1 : o.int (s.ticks.int + 1) = argvLow + 2 ^ 33) :
    (Equiv.Sim.L.argvSetupL file : M Val).run o s =
      .ret [] (.ok (.ptr (.val ⟨s.mem.blocks.size + 1, 0, []⟩)),
        (HasTicks.bump (HasTicks.bump s .int) .int).setMem
          (setupMem s.mem file argvLow (argvLow + 2 ^ 33))) := by
  have hL : argvLow = 2 ^ 46 := rfl
  have e1 := allocGlobal_ok_at (ro := false) (al := 8) (size := file.toUTF8.toList.length + 1)
    (admissible_high hl (Nat.le_refl _) (by rw [hL] <;> omega) (by rw [hL] <;> omega) (by rw [hL] <;> omega))
  have hlow1 : LowOccAt (argvLow + 2 ^ 33)
      ((pushG s.mem (gMeta (file.toUTF8.toList.length + 1) 8 false argvLow)).writeBytes
        s.mem.blocks.size 0 (Equiv.Ops.MemInvLateExamples.strBytes file)) := by
    refine lowOccAt_snoc hl (by omega) (r := ⟨argvLow, file.toUTF8.toList.length + 1⟩)
      (by simp only; omega) ?_
    rw [occupied_writeBytes]
    unfold pushG
    rw [Equiv.Sim.L.occupied_push]
    simp [gMeta, BlockMeta.range, hL]
  have e2 := allocGlobal_ok_at (ro := false) (al := 8) (size := 16)
    (admissible_high hlow1 (Nat.le_refl _) (by rw [hL] <;> omega) (by rw [hL] <;> omega) (by rw [hL] <;> omega))
  rw [argvSetupL_run file o s (by rw [h0]; exact e1) (by rw [h1]; exact e2)]
  have hs : (pushG s.mem (gMeta (file.toUTF8.toList.length + 1) 8 false argvLow)).blocks.size =
      s.mem.blocks.size + 1 := by simp [pushG]
  simp only [Mem.blocks_writeBytes, hs]
  rfl


/-- **`argvSetupL` on two names gives `ArgvStrEq`** at the string block (`s.mem.blocks.size`), from
a state below `argvLow` whose next two integer answers are `argvLow` and `argvLow + 2^33`. -/
theorem argvSetupL_strEq [Who] (o : Orc) (s : St) (hl : LowOcc s.mem) (f1 f2 : String)
    (hF1 : FileOk f1) (hF2 : FileOk f2)
    (h0 : o.int s.ticks.int = argvLow) (h1 : o.int (s.ticks.int + 1) = argvLow + 2 ^ 33) :
    ∃ sA sB, (Equiv.Sim.L.argvSetupL f1 : M Val).run o s =
        .ret [] (.ok (.ptr (.val ⟨s.mem.blocks.size + 1, 0, []⟩)), sA) ∧
      (Equiv.Sim.L.argvSetupL f2 : M Val).run o s =
        .ret [] (.ok (.ptr (.val ⟨s.mem.blocks.size + 1, 0, []⟩)), sB) ∧
      ArgvStrEq s.mem.blocks.size sA sB :=
  ⟨_, _, argvSetupL_high f1 o s hl hF1 h0 h1, argvSetupL_high f2 o s hl hF2 h0 h1,
    ⟨rfl, setupMem_strEq s.mem f1 f2 hF1 hF2⟩⟩


/-- `mainSetupL` from the runs of its two parts. -/
theorem mainSetupL_run {m : Module} {f : FnId} {file : String} {o : Orc} {s1 sA : St} {l : List Event}
    {v : Val}
    (hi : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), s1))
    (ha : (letI : Who := Who.main; (Equiv.Sim.L.argvSetupL file : M Val)).run o s1 = .ret [] (.ok v, sA)) :
    (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret l (.ok ⟨.fn f, [.int 32 (.val 1), v], [], {}⟩, sA) := by
  letI : Who := Who.main
  unfold Equiv.Sim.L.mainSetupL
  rw [SemM.run_bind, hi]
  simp only [T.ret_bind]
  rw [bind_assoc, SemM.run_bind, ha]
  simp


open Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes in
/-- **The entry on two names**: at an oracle whose first answers are `initAns6` (as `oracleOf6`'s),
with `@main : i32 (i32, ptr)`, if `initModule` succeeds then `mainSetupL` on any two names with
`FileOk` succeeds with the same call target (the same `argv` pointer) and `ArgvStrEq`-related
states, at the string block. -/
theorem mainSetupL_strEq {q : mcfg dtyp} {m : Module} (hM : Equiv.Ops.MemInvInitF4.ModF4 q m)
    {s0 : Vellvm.Semantics.InterpretationStack.FusedS}
    (hbad : ¬ Equiv.Whole.F6.BadPlaceInit q s0) (hGP : Equiv.Whole.GlueF4.GenvPin q s0)
    {f : FnId} {fn : Func} (hmi : Equiv.Whole.mainIdx m = some f)
    (hf : m.funcs[f]? = some fn) (hty : fn.ty = Equiv.Whole.F6OracleTick.argcTy) {o : Orc}
    (ho : ∀ j (hj : j < (Equiv.Whole.F6.initAns6 m s0).length),
      o.int j = (Equiv.Whole.F6.initAns6 m s0)[j])
    {l : List Event} {s1 : St}
    (hi : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), s1))
    (f1 f2 : String) (hF1 : FileOk f1) (hF2 : FileOk f2) :
    ∃ v sA sB, (Equiv.Sim.L.mainSetupL m f f1 : M CallTarget).run o St.init =
        .ret l (.ok ⟨.fn f, [.int 32 (.val 1), v], [], {}⟩, sA) ∧
      (Equiv.Sim.L.mainSetupL m f f2 : M CallTarget).run o St.init =
        .ret l (.ok ⟨.fn f, [.int 32 (.val 1), v], [], {}⟩, sB) ∧
      ArgvStrEq s1.mem.blocks.size sA sB := by
  letI : Who := Who.main
  have hlow := lowOcc_initModule hM.globals hbad hGP ho (Equiv.Ops.MemInvInitF4.heval_of hM) hi
  have ht : s1.ticks.int = 0 + Equiv.Whole.F6OracleTick.initTicks m := by
    have := (Equiv.Whole.F6OracleTick.kt_initModule_tick m 0).run (o := o) (s := St.init) rfl
    rw [hi] at this; exact this
  rw [Nat.zero_add] at ht
  obtain ⟨c0, c1⟩ := initAns6_argv hmi hf hty s0 ho
  obtain ⟨sA, sB, hA, hB, hE⟩ := argvSetupL_strEq o s1 hlow f1 f2 hF1 hF2 (by rw [ht, c0])
    (by rw [ht, c1])
  exact ⟨_, sA, sB, mainSetupL_run hi hA, mainSetupL_run hi hB, hE⟩

end Equiv.Whole.ArgvStrEq