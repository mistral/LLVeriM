import Equiv.Sim.InstrF3
import Equiv.Bridge.MemExamples

/-!
# `ExcusedRest`: an instance and a mutation per disjunct

A 4-byte, 4-aligned stack block `1` holds Vellvm's allocation `1` at base `4096` (`μ1`: 4 bytes in
Vellvm). `ok` is an access of 4 bytes at offset 0, align 4, which no disjunct excuses (the mutation
of every instance below); each instance changes one thing so that exactly the named D-entry applies.
-/

namespace Equiv.Sim.InstrF3.ExcusedExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory
open Equiv.Bridge (MemMap)
open LLVM2Lean.IR (BlockMeta Mem)

/-- An alive 4-byte stack block, 4-aligned. -/
def kA : BlockMeta := { size := 4, align := 4, addr := 4096, kind := .stack, live := .alive }
/-- The map: allocation 1 at block 1 from base 4096, 4 bytes in Vellvm. -/
def μ1 : MemMap := MemMap.ofList [(1, 1, 4096)] [(1, 4)] []
/-- The map with Vellvm's allocation 3 bytes (an `i24`, D-0026). -/
def μ3 : MemMap := MemMap.ofList [(1, 1, 4096)] [(1, 3)] []

/-- Mutation of every instance: an in-range, aligned 4-byte read of an alive block is not excused. -/
theorem ok_not_excused : ¬ BlockExcused μ1 1 kA 0 4 4 false := by decide
/-- … nor is the write. -/
theorem ok_write_not_excused : ¬ BlockExcused μ1 1 kA 0 4 4 true := by decide

/-- D-0045 (`differences/D-0045.ll`): an offset below 0. -/
theorem d0045_neg : BlockExcused μ1 1 kA (-4) 4 4 false := by decide
/-- D-0045 (`differences/D-0045.ll`): an offset at `2^64`. -/
theorem d0045_big : BlockExcused μ1 1 kA (2 ^ 64) 4 4 false := by decide
/-- D-0001 (`differences/D-0001.ll`): a dead block. -/
theorem d0001 : BlockExcused μ1 1 { kA with live := .dead } 0 4 4 false := by decide
/-- D-0021 (`differences/D-0021.ll`): a block hidden by a `tail` call. -/
theorem d0021 : BlockExcused μ1 1 { kA with hidden := true } 0 4 4 false := by decide
/-- D-0009 (`differences/D-0009.ll`): offset 2 at alignment 4. -/
theorem d0009 : BlockExcused μ1 1 kA 2 2 4 false := by decide
/-- D-0009 (`differences/D-0009.ll`), mutation: offset 2 at alignment 2 is aligned. -/
theorem d0009_mut : ¬ BlockExcused μ1 1 kA 2 2 2 false := by decide
/-- D-0008 (`differences/D-0008.ll`): a write to a constant. -/
theorem d0008 : BlockExcused μ1 1 { kA with kind := .const } 0 4 4 true := by decide
/-- D-0008 (`differences/D-0008.ll`), mutation: a read of a constant is not excused. -/
theorem d0008_mut : ¬ BlockExcused μ1 1 { kA with kind := .const } 0 4 4 false := by decide
/-- D-0026 (`differences/D-0026.ll`): 4 bytes of LLVM2Lean's block, 3 of Vellvm's allocation. -/
theorem d0026 : BlockExcused μ3 1 kA 0 4 4 false := by decide
/-- D-0026 (`differences/D-0026.ll`), mutation: 3 bytes fit in both. -/
theorem d0026_mut : ¬ BlockExcused μ3 1 kA 0 3 1 false := by decide
/-- D-0041 (`differences/D-0041.ll`): a function's block. -/
theorem d0041 : BlockExcused μ1 1 { kA with kind := .func, size := 0 } 0 4 4 false := by decide
/-- D-0044 (`differences/D-0044.ll`): a zero-byte access. -/
theorem d0044 : BlockExcused μ1 1 kA 0 0 4 false := by decide

/-- A memory with the null block and `kA` at block 1. -/
def m1 : Mem := { Mem.empty with blocks := #[BlockMeta.null, kA] }
/-- The same with block 1 dead. -/
def m1d : Mem := { Mem.empty with blocks := #[BlockMeta.null, { kA with live := .dead }] }

/-- `%p`. -/
def xp : raw_id := .Name (string.ofString "p")
/-- Locals with `%p` at Vellvm's address 4096 of allocation 1. -/
def l1 : local_env :=
  Maps.add xp (Equiv.Ops.vptr ((4096 : Z), some [1])) Maps.empty

/-- `align 4`. -/
def al4 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))

/-- `load i32, ptr %p, align 4`. -/
def ldP (anns : List (annotation dtyp)) : (instr_id × instr dtyp) × Equiv.Corr.VMd :=
  ((.IId (.Name (string.ofString "v")),
    .INSTR_Load (.DTYPE_Base (.DTYPE_I 32)) (Equiv.Ops.ptrT, .EXP_Ident (.ID_Local xp)) anns), [])

theorem atom_p : atomVal3 l1 (some Equiv.Ops.ptrT) (.EXP_Ident (.ID_Local xp)) =
    some (Equiv.Ops.vptr ((4096 : Z), some [1])) := by
  simp only [atomVal3, Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal, l1,
    Equiv.Sim.RMLaw.lookup_add_eq]

/-- Instance: the `load` through `%p` of the dead block is excused (D-0001), at any Vellvm state. -/
theorem load_dead_excused (σ : Equiv.Bridge.VState) : ExcusedRest μ1 σ m1d l1 (ldP [al4]) :=
  ⟨_, atom_p, Or.inr (Or.inl ⟨4096, 1, 1, 4096, _, rfl, rfl, rfl, by decide⟩)⟩

/-- Mutation: the same `load` from the alive block is not excused. -/
theorem load_alive_not_excused (σ : Equiv.Bridge.VState) :
    ¬ ExcusedRest μ1 σ m1 l1 (ldP [al4]) := by
  rintro ⟨a, ha, h0 | ⟨addr, aid, b, base, k, rfl, hι, hk, hx⟩ | ⟨al, p, hal, rfl, hp, -⟩⟩
  · exact absurd h0 (by decide +kernel)
  rotate_left
  · rw [atom_p] at ha; cases ha
    have hal' : Vellvm.Utils.ListUtil.find_option ann_align [al4] = some _ := rfl
    rw [hal'] at hal; cases hal
    exact absurd hp (by decide +kernel)
  have ha' : atomVal3 l1 (some Equiv.Ops.ptrT) (.EXP_Ident (.ID_Local xp)) =
      some (Equiv.Ops.vptr ((4096 : Z), some [1])) := atom_p
  rw [ha'] at ha
  cases ha
  have hι' : μ1.ι.blockOf 1 = some (1, 4096) := by decide
  rw [hι'] at hι; cases hι
  have hk' : m1.meta? 1 = some kA := rfl
  rw [hk'] at hk; cases hk
  exact absurd hx (by decide +kernel)


/-! ## `getelementptr` (`GepExcused`, D-0007) -/

/-- `i64 k` as an F3 index atom. -/
def ix (k : Nat) : dtyp × exp dtyp :=
  (.DTYPE_Base (.DTYPE_I 64), .EXP_Integer (.IntDecimal (.Pos (Nat.toDigits 10 k |>.foldr
    (fun c acc => match c with
      | '0' => .D0 acc | '1' => .D1 acc | '2' => .D2 acc | '3' => .D3 acc | '4' => .D4 acc
      | '5' => .D5 acc | '6' => .D6 acc | '7' => .D7 acc | '8' => .D8 acc | _ => .D9 acc)
    .Nil))))

/-- `getelementptr inbounds i32, ptr %p, i64 k` (D-0007's shape). -/
def gepP (k : Nat) : (instr_id × instr dtyp) × Equiv.Corr.VMd :=
  ((.IId (.Name (string.ofString "q")),
    .INSTR_Op (.OP_GetElementPtr (mk_gep_flags true false false) (.DTYPE_Base (.DTYPE_I 32))
      (Equiv.Ops.ptrT, .EXP_Ident (.ID_Local xp)) [ix k])), [])

/-- Vellvm's steps of `i32` by `i64 k`: `[(k, 4)]`. -/
theorem steps_i32 (k : Z) (hk : Vellvm.Semantics.Operations.Gep.gep_index
      (DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr k))) = some k) :
    Vellvm.Semantics.Operations.Gep.gep_steps (.DTYPE_Base (.DTYPE_I 32))
      [DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr k))] =
      .raise_ret (some [(k, 4)]) := by
  rw [Equiv.Ops.steps_int _ _ _ _ _ hk, Equiv.Ops.steps_h_nil]
  have h4 : Z.of_N (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp (.DTYPE_Base (.DTYPE_I 32))) = 4 := by
    decide +kernel
  rw [h4]; rfl

/-- Instance (D-0007): `inbounds` by 5 `i32`s from the 4-byte block leaves it (offset 20 > 4). -/
theorem gep_out_excused (σ : Equiv.Bridge.VState) : ExcusedRest μ1 σ m1 l1 (gepP 5) := by
  refine ⟨_, [DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr 5))], atom_p, by rfl,
    Or.inl ⟨rfl, 4096, 1, 1, 4096, kA, [(5, 4)], rfl, rfl, rfl,
      steps_i32 5 (by decide +kernel), Or.inr (by decide +kernel)⟩⟩

/-- Mutation: `inbounds` by 1 `i32` ends at the block's end (offset 4 = size), not excused. -/
theorem gep_end_not_excused (σ : Equiv.Bridge.VState) : ¬ ExcusedRest μ1 σ m1 l1 (gepP 1) := by
  rintro ⟨a, vs, ha, hvs, ⟨-, addr, aid, b, base, k, steps, rfl, hι, hk, hst, hx⟩ |
    ⟨-, -, addr, steps, rfl, -⟩⟩
  rotate_left
  · rw [atom_p] at ha; cases ha
  rw [atom_p] at ha; cases ha
  have hvs' : [ix 1].mapM (fun (t, x) => atomVal3 l1 (some t) x) =
      some [DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr 1))] := by rfl
  rw [hvs'] at hvs; cases hvs
  have hι' : μ1.ι.blockOf 1 = some (1, 4096) := by decide
  rw [hι'] at hι; cases hι
  have hk' : m1.meta? 1 = some kA := rfl
  rw [hk'] at hk; cases hk
  have hst' : Vellvm.Semantics.Operations.Gep.gep_steps (.DTYPE_Base (.DTYPE_I 32))
      [DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr 1))] =
      .raise_ret (some [(1, 4)]) := steps_i32 1 (by decide +kernel)
  rw [hst'] at hst; cases hst
  exact absurd hx (by decide +kernel)

/-! ## `getelementptr inbounds` off a null-derived pointer (`GepExcused`'s second disjunct, G3)

`%q = getelementptr i8, ptr null, i64 5` (flagless) gives Vellvm's `(5, some [])` and LLVM2Lean's
block-0 pointer at offset 5. Then `%r = getelementptr inbounds i8, ptr %q, i64 k`: Vellvm gives
`(5 + k, some [])`, LLVM2Lean poison for `k ≠ 0`. -/

/-- `%q`. -/
def xq : raw_id := .Name (string.ofString "q")
/-- Locals with `%q` at address `n` with empty provenance. -/
def lq (n : Z) : local_env := Maps.add xq (Equiv.Ops.vptr (n, some [])) Maps.empty

/-- `getelementptr <fl> i8, ptr %q, i64 k`. -/
def gepQ (fl : gep_flags) (k : Nat) : (instr_id × instr dtyp) × Equiv.Corr.VMd :=
  ((.IId (.Name (string.ofString "r")),
    .INSTR_Op (.OP_GetElementPtr fl (.DTYPE_Base (.DTYPE_I 8))
      (Equiv.Ops.ptrT, .EXP_Ident (.ID_Local xq)) [ix k])), [])

theorem atom_q (n : Z) : atomVal3 (lq n) (some Equiv.Ops.ptrT) (.EXP_Ident (.ID_Local xq)) =
    some (Equiv.Ops.vptr (n, some [])) := by
  simp only [atomVal3, Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal, lq,
    Equiv.Sim.RMLaw.lookup_add_eq]

/-- Vellvm's steps of `i8` by `i64 k`: `[(k, 1)]`. -/
theorem steps_i8 (k : Z) (hk : Vellvm.Semantics.Operations.Gep.gep_index
      (DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr k))) = some k) :
    Vellvm.Semantics.Operations.Gep.gep_steps (.DTYPE_Base (.DTYPE_I 8))
      [DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr k))] =
      .raise_ret (some [(k, 1)]) := by
  rw [Equiv.Ops.steps_int _ _ _ _ _ hk, Equiv.Ops.steps_h_nil]
  have h1 : Z.of_N (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp (.DTYPE_Base (.DTYPE_I 8))) = 1 := by
    decide +kernel
  rw [h1]; rfl

/-- Instance (G3): `inbounds` by 1 off `(5, some [])` is excused. -/
theorem gep_null5_excused (σ : Equiv.Bridge.VState) (m : Mem) :
    ExcusedRest μ1 σ m (lq 5) (gepQ (mk_gep_flags true false false) 1) :=
  ⟨_, [DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr 1))], atom_q 5, by rfl,
    Or.inr ⟨rfl, by decide +kernel, 5, [(1, 1)], rfl, by decide +kernel,
      steps_i8 1 (by decide +kernel)⟩⟩

/-- Control (G3): the same off `null` itself (address 0) is not excused: poison on both sides. -/
theorem gep_null0_not_excused (σ : Equiv.Bridge.VState) (m : Mem) :
    ¬ ExcusedRest μ1 σ m (lq 0) (gepQ (mk_gep_flags true false false) 1) := by
  rintro ⟨a, vs, ha, -, ⟨-, addr, aid, b, base, k, steps, rfl, -⟩ | ⟨-, -, addr, steps, rfl, h0, -⟩⟩
  · rw [atom_q] at ha; cases ha
  · rw [atom_q] at ha; cases ha; exact h0 rfl

/-- Control (G3): the flagless `gep` off `(5, some [])` is not excused (both sides give 6). -/
theorem gep_null5_noflag_not_excused (σ : Equiv.Bridge.VState) (m : Mem) :
    ¬ ExcusedRest μ1 σ m (lq 5) (gepQ (mk_gep_flags false false false) 1) := by
  rintro ⟨a, vs, ha, -, ⟨hf, -⟩ | ⟨hf, -⟩⟩ <;> cases hf

/-- Control (G3): `inbounds` by 0 off `(5, some [])` is not excused (all-zero indices). -/
theorem gep_null5_zero_not_excused (σ : Equiv.Bridge.VState) (m : Mem) :
    ¬ ExcusedRest μ1 σ m (lq 5) (gepQ (mk_gep_flags true false false) 0) := by
  rintro ⟨a, vs, ha, hvs, ⟨-, addr, aid, b, base, k, steps, rfl, -⟩ | ⟨-, hz, -⟩⟩
  · rw [atom_q] at ha; cases ha
  · have hvs' : [ix 0].mapM (fun (t, x) => atomVal3 (lq 5) (some t) x) =
        some [DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr 0))] := by rfl
    rw [hvs'] at hvs; cases hvs
    exact absurd hz (by decide +kernel)

/-! ## D-0044 at the instruction: a zero-byte `store` through `null` -/

/-- `store T zeroinitializer, ptr null`. -/
def stNull (dt : dtyp) : (instr_id × instr dtyp) × Equiv.Corr.VMd :=
  ((.IVoid 0, .INSTR_Store (dt, .EXP_Zero_initializer) (Equiv.Ops.ptrT, .EXP_Null) []), [])

/-- Instance (D-0044): a `store {}` through `null` is excused, at any memory. -/
theorem store_empty_null_excused (σ : Equiv.Bridge.VState) (m : Mem) :
    ExcusedRest μ1 σ m l1 (stNull (.DTYPE_Struct false [])) :=
  ⟨_, rfl, Or.inl (by decide +kernel)⟩

/-- Mutation: a `store i32` through `null` is not excused (`null` is no allocation's pointer:
it is UB on both sides, alternative 2). -/
theorem store_i32_null_not_excused (σ : Equiv.Bridge.VState) :
    ¬ ExcusedRest μ1 σ m1 l1 (stNull (.DTYPE_Base (.DTYPE_I 32))) := by
  rintro ⟨a, ha, h0 | ⟨addr, aid, b, base, k, rfl, -⟩ | ⟨al, p, hal, -⟩⟩
  · exact absurd h0 (by decide +kernel)
  · cases ha
  · cases hal

/-! ## D-0050 (`VAlignFails`)

`%p = alloca {i8}` has no `align`: Vellvm places it at its declared alignment 1 (here at the odd
address 4097), LLVM2Lean at the preferred alignment 8 (`kA8`, offset 0). `load i8, ptr %p, align 8`
is then UB in Vellvm only (`assert_alignment`), and LLVM2Lean's `alignsAt 8` holds. -/

/-- LLVM2Lean's block of `alloca {i8}`: 1 byte, preferred alignment 8. -/
def kA8 : BlockMeta := { size := 1, align := 8, addr := 4096, kind := .stack, live := .alive }
/-- The map: allocation 1 at block 1, Vellvm's base 4097, 1 byte. -/
def μ8 : MemMap := MemMap.ofList [(1, 1, 4097)] [(1, 1)] []
/-- A memory with `kA8` at block 1. -/
def m8 : Mem := { Mem.empty with blocks := #[BlockMeta.null, kA8] }
/-- Locals with `%p` at Vellvm's odd address 4097 of allocation 1. -/
def l8 : local_env :=
  Maps.add xp (Equiv.Ops.vptr ((4097 : Z), some [1])) Maps.empty

/-- `align 8`, `align 1`. -/
def al8 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))
def al1 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))

/-- `load i8, ptr %p, <anns>`. -/
def ldI8 (anns : List (annotation dtyp)) : (instr_id × instr dtyp) × Equiv.Corr.VMd :=
  ((.IId (.Name (string.ofString "v")),
    .INSTR_Load (.DTYPE_Base (.DTYPE_I 8)) (Equiv.Ops.ptrT, .EXP_Ident (.ID_Local xp)) anns), [])

theorem atom_p8 : atomVal3 l8 (some Equiv.Ops.ptrT) (.EXP_Ident (.ID_Local xp)) =
    some (Equiv.Ops.vptr ((4097 : Z), some [1])) := by
  simp only [atomVal3, Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal, l8,
    Equiv.Sim.RMLaw.lookup_add_eq]

/-- LLVM2Lean's side is defined: the block is not excused (offset 0, 1 byte, `alignsAt 8`). -/
theorem kA8_not_excused : ¬ BlockExcused μ8 1 kA8 0 1 8 false := by decide

/-- Instance: `load i8, ptr %p, align 8` at Vellvm's address 4097 is excused by `VAlignFails`. -/
theorem load_align8_excused (σ : Equiv.Bridge.VState) : ExcusedRest μ8 σ m8 l8 (ldI8 [al8]) :=
  ⟨_, atom_p8, Or.inr (Or.inr ⟨_, _, rfl, rfl, by decide +kernel, fun h => by cases h⟩)⟩

/-- Mutation: the same `load` at `align 1` is not excused (Vellvm's check passes, and LLVM2Lean's
block is not excused). -/
theorem load_align1_not_excused (σ : Equiv.Bridge.VState) :
    ¬ ExcusedRest μ8 σ m8 l8 (ldI8 [al1]) := by
  rintro ⟨a, ha, h0 | ⟨addr, aid, b, base, k, rfl, hι, hk, hx⟩ | ⟨al, p, hal, rfl, hp, -⟩⟩
  · exact absurd h0 (by decide +kernel)
  · rw [atom_p8] at ha; cases ha
    have hι' : μ8.ι.blockOf 1 = some (1, 4097) := by decide
    rw [hι'] at hι; cases hι
    have hk' : m8.meta? 1 = some kA8 := rfl
    rw [hk'] at hk; cases hk
    exact absurd hx (by decide +kernel)
  · rw [atom_p8] at ha; cases ha
    have hal' : Vellvm.Utils.ListUtil.find_option ann_align [al1] = some _ := rfl
    rw [hal'] at hal; cases hal
    exact absurd hp (by decide +kernel)

/-- Mutation (R2): the same misaligned `align 8` access through an empty-provenance pointer
(`(4097, some [])`, a `getelementptr` off `null`) is not `VAlignFails`. LLVM2Lean's block 0 makes it
UB on both sides, which is `CodeSim3`'s alternative 2 (`store_sim3`, `load_sim3'`), not an excuse. -/
theorem nullprov_not_vAlignFails : ¬ VAlignFails (Equiv.Ops.vptr ((4097 : Z), some [])) [al8] := by
  rintro ⟨al, p, -, hp, -, hne⟩
  cases hp; exact hne rfl

/-- ... while Vellvm's own check does fail there (the instance's address, without provenance). -/
theorem nullprov_misaligned :
    Vellvm.Semantics.Interfaces.Pointer.ptr_aligned_to ((4097 : Z), (some [] : Option (List N)))
      (Z.to_N (Vellvm.Semantics.Attributes.denote_int_syntax
        (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))) = false := by decide +kernel

/-! ## `MemBoundFails`' address disjunct and `VAddrBound.zero` -/

section VAddr

open Vellvm.Semantics.Implementations.Memory (mkMemoryStack memory_empty frame_empty heap_empty
  read_byte_raw_mem MemoryModelPrimitivesV)

attribute [local instance] MemoryModelPrimitivesV

/-- Vellvm's initial state: no byte. -/
def σ0 : Equiv.Bridge.VState := Vellvm.Semantics.Interfaces.Memory.initial_state
/-- A state whose greatest key is `2^62`. -/
def σHi : Equiv.Bridge.VState :=
  { σ0 with state_memory_stack := (mkMemoryStack (Vellvm.Utils.IntMaps.add (Z.ofInt (2 ^ 62))
      (Vellvm.Semantics.MemoryBytes.poison_memory_byte, (some 1 : Option N)) memory_empty)
      frame_empty heap_empty) }
/-- A state with a byte at address 0. -/
def σNull : Equiv.Bridge.VState :=
  { σ0 with state_memory_stack := (mkMemoryStack (Vellvm.Utils.IntMaps.add (Z.ofInt 0)
      (Vellvm.Semantics.MemoryBytes.poison_memory_byte, (some 1 : Option N)) memory_empty)
      frame_empty heap_empty) }

/-- `%a = alloca i8`. -/
def aI8 : (instr_id × instr dtyp) × Equiv.Corr.VMd :=
  ((.IId (.Name (string.ofString "a")), .INSTR_Alloca (.DTYPE_Base (.DTYPE_I 8)) []), [])

/-- Instance: an `alloca i8` above a key at `2^62` reaches the address bound (third disjunct). -/
theorem alloca_hi_fails : MemBoundFails σHi Maps.empty aI8 :=
  ⟨1, rfl, Or.inr (Or.inr (by rw [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel))⟩

/-- Mutation: the same `alloca` at the initial state breaks no bound. -/
theorem alloca_init_ok : ¬ MemBoundFails σ0 Maps.empty aI8 := by
  rintro ⟨n, hn, h⟩
  cases hn
  rw [← Equiv.Bridge.MemExamples.nextKey_eq] at h
  revert h; decide +kernel

/-- Instance of `VAddrBound.zero`: the initial state has no byte at 0. -/
theorem zero_init : read_byte_raw_mem σ0.state_memory_stack.Memory_stack_memory (Z.ofInt 0) = none := by
  decide +kernel

/-- Mutation: a byte at address 0 breaks it. -/
theorem zero_null_bad :
    read_byte_raw_mem σNull.state_memory_stack.Memory_stack_memory (Z.ofInt 0) ≠ none := by
  decide +kernel

end VAddr

end Equiv.Sim.InstrF3.ExcusedExamples
