import Equiv.Whole.LibIOPuts
import Equiv.Whole.GlueF4
/-!
# `puts`' string, case by case

`RelF4.call_step4_puts`'s `hstr3` splits the string `puts(@g)` reads into three cases. Here, from
the facts of each byte between the argument and the end of its object (offset in range,
`AccessOk`, no padding, no pointer fragment, LLVM2Lean's read check), under `MemRel`:

* `puts_byte_case`: each byte loads on both sides as the same `i8`, or Vellvm's `i8` load answers a
  non-`i8` value (poison) and keeps the state;
* `puts_scan`: the scan of those bytes either meets a zero inside the object, a non-`i8` byte before
  any zero, or no zero at all;
* `puts_string_cases`: the two together, with Vellvm's loads in `Loads`/`strByteLoad` form
  (`strByteLoad_runsTo`), the inputs of `StrOk`, `GlueF4.BadPutsByte` and `PutsStrNoZero`.
-/
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
namespace Equiv.Whole.PutsStrF4

/-- **The scan of `puts`' string** (`puts_string_cases`'s combinatorial core): given, for each of
the `N` bytes from the argument to the object's end, either an `i8` value `y` with `P i y` or a bad
byte `Bad i`, the string either ends at a zero inside the object, reaches a bad byte before any
zero, or has no zero within the object. -/
theorem puts_scan (P : Nat → BitVec 8 → Prop) (Bad : Nat → Prop) :
    ∀ (N : Nat), (∀ i < N, (∃ y, P i y) ∨ Bad i) →
    (∃ xs : List (BitVec 8), xs.length < N ∧ (∀ y ∈ xs, y ≠ 0#8) ∧
        ∀ i ≤ xs.length, P i ((xs ++ [0#8]).getD i 0#8)) ∨
      (∃ k < N, (∀ j < k, ∃ y, y ≠ 0#8 ∧ P j y) ∧ Bad k) ∨
      (∃ xs : List (BitVec 8), xs.length = N ∧ (∀ y ∈ xs, y ≠ 0#8) ∧
        ∀ i < N, P i (xs.getD i 0#8))
  | 0, _ => .inr (.inr ⟨[], rfl, by simp, by simp⟩)
  | N + 1, h => by
    rcases puts_scan P Bad N (fun i hi => h i (by omega)) with
      ⟨xs, hl, hnz, hP⟩ | ⟨k, hk, hj, hB⟩ | ⟨xs, hl, hnz, hP⟩
    · exact .inl ⟨xs, by omega, hnz, hP⟩
    · exact .inr (.inl ⟨k, by omega, hj, hB⟩)
    · rcases h N (by omega) with ⟨y, hy⟩ | hB
      · by_cases hy0 : y = 0#8
        · subst hy0
          refine .inl ⟨xs, by omega, hnz, fun i hi => ?_⟩
          rcases Nat.lt_or_eq_of_le hi with hi | hi
          · have := hP i (by omega)
            rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
              ← List.getD_eq_getElem?_getD]
          · subst hi; rw [← hl] at hy
            simpa [List.getD_eq_getElem?_getD] using hy
        · refine .inr (.inr ⟨xs ++ [y], by simp [hl], ?_, fun i hi => ?_⟩)
          · intro z hz; rcases List.mem_append.1 hz with hz | hz
            · exact hnz z hz
            · simp at hz; subst hz; exact hy0
          · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | hi
            · have := hP i hi
              rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                ← List.getD_eq_getElem?_getD]
            · obtain rfl : i = xs.length := by omega
              rw [← hl] at hy
              simpa [List.getD_eq_getElem?_getD] using hy
      · refine .inr (.inl ⟨N, by omega, fun j hj => ?_, hB⟩)
        refine ⟨xs.getD j 0#8, hnz _ ?_, hP j hj⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp

open Equiv.Whole.RunHypF3 in
/-- **One byte of `puts`' string, Vellvm's `strByteLoad`**: where Vellvm's `i8` load at byte `j` of
`(a, pr)` answers `v` and keeps the state, `GlueF4.strByteLoad` runs to `v` (as `idx_run`). -/
theorem strByteLoad_runsTo (F : FTab) (a : Z) (pr : Option (List N)) (j : Nat) (s : FusedS)
    (v : dvalue)
    (hL : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
        (Equiv.Ops.vptr (Z.ofInt (a.toInt + (j : Int)), pr)))) s.1 = Ret (s.1, v)) :
    RunsTo F (Equiv.Whole.GlueF4.strByteLoad (a, pr) (Z.of_nat j)) s v s := by
  intro T O r _ k
  have hp : ptr_byte_offset (a, pr) (Z.of_nat j) =
      Vellvm.Semantics.EOU.raise_ret (Z.ofInt (a.toInt + (j : Int)), pr) := by
    simp only [ptr_byte_offset, Equiv.Bridge.byte_alloc_size]
    show Vellvm.Semantics.EOU.raise_ret _ = _
    congr 2
    apply Z.toInt_inj
    simp [Z.toInt_ofInt, Z.toInt_of_N, Vellvm.Semantics.Interfaces.IPtr.to_Z,
      Equiv.Bridge.Num.Z_of_nat_toInt]
    rfl
  unfold Equiv.Whole.GlueF4.strByteLoad
  have hz : (Vellvm.Semantics.Interfaces.IPtr.from_Z (Z.of_nat j) : Vellvm.Semantics.EOU.EOU Z) =
      Vellvm.Semantics.EOU.raise_ret (Z.of_nat j) := rfl
  rw [hz]
  simp only [EOU_to_itree, pure_bind]
  rw [hp]
  simp only [pure_bind]
  show TauTo (r.run (ITree.bind (Vis (memE (Load (DTYPE_Base (DTYPE_I 8))
    (Equiv.Ops.vptr (Z.ofInt (a.toInt + (j : Int)), pr)))) Ret) k) s) _
  have := Run_vis_mem r _ k s s.1 v hL
  simpa using this

open Equiv.Ops Equiv.Bridge LLVM2Lean.IR in
/-- **One byte of `puts`' string, both sides** (`load_agree_scalar` at `i8`): where the byte's access
is covered (`AccessOk`, no padding, no fragment) and LLVM2Lean's read check passes, either both
sides load the same `i8`, or Vellvm's load answers a value that is not an `i8` (poison), keeping
its state. LLVM2Lean does not refuse the load (`Fixed.loadRefusal_of_allBits`). -/
theorem puts_byte_case (μ : MemMap) (s : VState) (m : Mem) (h : MemRel μ s m)
    (addr : Z) (aid : N) (b : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hacc : AccessOk m (blockPtr b addr base) 1 1 (μ.size aid) false)
    (hnopad : μ.pad b (blockPtr b addr base).off.toNat = false)
    (hnf : ∀ p i as, Byte.frag p i as ∉ m.readBytes b (blockPtr b addr base).off.toNat 1)
    (k : BlockMeta) (hck : m.check (blockPtr b addr base) 1 1 .read = .ok k) :
    (∃ w : BitVec 8, m.loadU (.int 8) (.val (blockPtr b addr base)) 1 = .ok (.int 8 (.val w)) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s =
        Ret (s, DVALUE_Base (DVALUE_I 8 (Int.ofBV 8 w)))) ∨
    (∃ d, Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s = Ret (s, d) ∧
      Equiv.Whole.GlueF4.isI8 d = false) := by
  have h1 : (Ty.int 8).storeSize = 1 := rfl
  have H := load_agree_scalar μ s m h (.DTYPE_I 8) (.int 8) (TyRel.int 8)
    (Or.inl ⟨8, rfl, by decide⟩) rfl (storeSizeAgree_int 8) (by rw [h1]; decide) addr aid b base hι hoff 1
    (by rw [h1]; exact hacc)
    (fun i hi => by rw [h1] at hi; have : i = 0 := by omega
                    subst this; simpa using hnopad) (by rw [h1]; exact hnf)
  rw [memM_interp_eq_runMemE]
  have hok : ∃ v, m.loadU (.int 8) (.val (blockPtr b addr base)) 1 = .ok v := by
    rw [loadU_val _ _ _ _ rfl, h1, hck]
    have hnf' := frag_not_mem_bytesOf m k (blockPtr b addr base) 1 hnf
    have hr := read_core μ s m h addr aid b base hι (by omega) hoff.2 1 1 (by omega) hacc
      (fun i hi => by have : i = 0 := by omega
                      subst this; simpa using hnopad)
    rw [hck] at hr
    revert hr
    generalize runMemE (read_bytes (addr, some [aid]) (N.ofNat 1)) s = r
    intro hr
    cases hr with
    | val a _ hh =>
      obtain ⟨s', vbs⟩ := a
      obtain ⟨-, -, hlv, hll, hrel, -⟩ := hh
      have hall : Bytes.AllBits (m.bytesOf k (blockPtr b addr base) 1) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨v, pm, he, -⟩ := byte_val (hrel i (by omega) hi) (fun p j as h => hnf' p j as (h ▸ hx))
        exact ⟨v, pm, he⟩
      simp only [Except.bind]
      rw [Fixed.loadRefusal_of_allBits hall]
      exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := hok
  rw [hv] at H
  revert H
  generalize runMemE (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s = r
  intro H
  cases H with
  | val a _ hv' =>
    obtain ⟨σ, d⟩ := a
    obtain ⟨rfl, -, hvr⟩ := hv'
    cases hvr with
    | int _ x =>
      refine .inl ⟨Int.toBV 8 x, hv, ?_⟩
      rw [Int.ofBV_toBV]; rfl
    | poison _ t ht =>
      exact .inr ⟨_, rfl, rfl⟩

open Equiv.Whole.RunHypF3 in
/-- A global identifier evaluates to its binding (as `BadLogGlobalsExamples.evalTo_global`). -/
theorem evalTo_global {F : FTab} {t : Option dtyp} {x : raw_id} {s : FusedS} {v : dvalue}
    (h : Maps.lookup x (globals s) = some v) : EvalTo F t (EXP_Ident (ID_Global x)) s v := by
  intro T O r _ k
  rw [Equiv.Sim.Call.denote_exp'_global]
  simp only [bind_vis, bind_ret_l]
  exact r.gread x _ s v h

open Equiv.Ops Equiv.Bridge LLVM2Lean.IR in
/-- **`puts`' string, case by case** (GAP puts-string-cases' scan). Given the facts of each of the
`N` bytes from the argument `blockPtr bk addr base` to the end of its object (offset in range,
`AccessOk`, no padding, no pointer fragment, LLVM2Lean's read check), under `MemRel`:
* (i) the bytes up to a zero inside the object load as the same `i8`s on both sides (`StrOk`'s
  per-byte conjunct, `loads_rel`'s premise);
* (ii) a byte before any zero loads on Vellvm's side as a value that is not an `i8` (poison), the
  bytes before it as non-zero `i8`s (`GlueF4.BadPutsByte`'s loads, `strByteLoad`);
* (iii) no byte of the object is zero, and every byte loads as the same `i8` on both sides
  (`PutsStrNoZero`'s loads). -/
theorem puts_string_cases (F : Equiv.Whole.RunHypF3.FTab) (μ : MemMap) (s : FusedS) (m : Mem) (h : MemRel μ s.1 m)
    (addr : Z) (aid : N) (bk : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (bk, base))
    (kk : BlockMeta) (N : Nat)
    (hbyte : ∀ i < N,
      (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
      AccessOk m ((blockPtr bk addr base).add i) 1 1 (μ.size aid) false ∧
      μ.pad bk ((blockPtr bk addr base).add i).off.toNat = false ∧
      (∀ p j as, Byte.frag p j as ∉ m.readBytes bk ((blockPtr bk addr base).add i).off.toNat 1) ∧
      m.check ((blockPtr bk addr base).add i) 1 1 .read = .ok kk) :
    (∃ xs : List (BitVec 8), xs.length < N ∧ (∀ y ∈ xs, y ≠ 0#8) ∧
      ∀ i ≤ xs.length,
        (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
        AccessOk m ((blockPtr bk addr base).add i) 1 1 (μ.size aid) false ∧
        μ.pad bk ((blockPtr bk addr base).add i).off.toNat = false ∧
        (∀ p j as, Byte.frag p j as ∉ m.readBytes bk ((blockPtr bk addr base).add i).off.toNat 1) ∧
        m.loadU (.int 8) (.val ((blockPtr bk addr base).add i)) 1 =
          .ok (.int 8 (.val ((xs ++ [0#8]).getD i 0#8)))) ∨
    (∃ k < N, (∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
        Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat j))
          s (DVALUE_Base (DVALUE_I 8 b)) s ∧
        Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false) ∧
      ∃ d, Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat k))
          s d s ∧ Equiv.Whole.GlueF4.isI8 d = false) ∨
    (∃ xs : List (BitVec 8), xs.length = N ∧ (∀ y ∈ xs, y ≠ 0#8) ∧
      Equiv.Whole.LibIOF4.Puts.Loads s.1 addr (some [aid]) 0
        (xs.map (fun y : BitVec 8 => Equiv.Bridge.Int.ofBV 8 y)) ∧
      ∀ i < N, m.loadU (.int 8) (.val ((blockPtr bk addr base).add i)) 1 =
        .ok (.int 8 (.val (xs.getD i 0#8)))) := by
  -- the Vellvm load of byte `i`
  let VL : Nat → dvalue → Prop := fun i d =>
    Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
        (vptr (Z.ofInt (addr.toInt + (i : Int)), some [aid])))) s.1 = Ret (s.1, d)
  let P : Nat → BitVec 8 → Prop := fun i y =>
    m.loadU (.int 8) (.val ((blockPtr bk addr base).add i)) 1 = .ok (.int 8 (.val y)) ∧
      VL i (DVALUE_Base (DVALUE_I 8 (Int.ofBV 8 y)))
  let Bad : Nat → Prop := fun i => ∃ d, VL i d ∧ Equiv.Whole.GlueF4.isI8 d = false
  have hcase : ∀ i < N, (∃ y, P i y) ∨ Bad i := by
    intro i hi
    obtain ⟨hoff, hacc, hpad, hnf, hck⟩ := hbyte i hi
    have hoff' : 0 ≤ (Z.ofInt (addr.toInt + i)).toInt - base.toInt ∧
        (Z.ofInt (addr.toInt + i)).toInt - base.toInt < 2 ^ 64 := by
      rw [Z.toInt_ofInt]; exact hoff
    rw [← Equiv.Whole.LibIOF4.Puts.blockPtr_add] at hacc hpad hnf hck
    rcases puts_byte_case μ s.1 m h _ aid bk base hι hoff' hacc hpad hnf kk hck with
      ⟨w, hl, hv⟩ | ⟨d, hv, hd⟩
    · refine .inl ⟨w, ?_, hv⟩
      rw [← Equiv.Whole.LibIOF4.Puts.blockPtr_add]; exact hl
    · exact .inr ⟨d, hv, hd⟩
  rcases puts_scan P Bad N hcase with ⟨xs, hl, hnz, hP⟩ | ⟨k, hk, hj, d, hv, hd⟩ |
      ⟨xs, hl, hnz, hP⟩
  · refine .inl ⟨xs, hl, hnz, fun i hi => ?_⟩
    obtain ⟨hoff, hacc, hpad, hnf, -⟩ := hbyte i (by omega)
    exact ⟨hoff, hacc, hpad, hnf, (hP i hi).1⟩
  · refine .inr (.inl ⟨k, hk, fun j hjk => ?_, d, strByteLoad_runsTo F addr _ k s d hv, hd⟩)
    obtain ⟨y, hy0, -, hv⟩ := hj j hjk
    exact ⟨_, strByteLoad_runsTo F addr _ j s _ hv, Equiv.Whole.LibIOF4.Puts.ne_zero_eq y hy0⟩
  · refine .inr (.inr ⟨xs, hl, hnz, ?_, fun i hi => (hP i hi).1⟩)
    refine Equiv.Whole.LibIOF4.Puts.loads_of s.1 addr _ _ 0 fun i hi => ?_
    simp only [List.length_map] at hi
    have e : addr.toInt + ((0 : Z).toInt + (i : Int)) = addr.toInt + (i : Int) := by
      rw [show (0 : Z).toInt = 0 from rfl, Int.zero_add]
    rw [e]
    have := (hP i (by omega)).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    rw [List.getElem_map]; exact this

end Equiv.Whole.PutsStrF4
