import Equiv.Whole.RunHypG7wAddrF6
import Equiv.Whole.RunHypTplF6G7w
import Equiv.Whole.FnF4AggI64RunHypInv
import Equiv.Whole.OpRunsToF6

/-!
# `MallocAligned16` on `g7w_memcpy.ll` from the entry layout

`RunHypG7wAddrF6.MallocAligned16` is `AddrAdmissible`'s `malloc` arm on `g7w_memcpy.ll`: at the
`malloc(i64 8)` (index 6 of the entry block), Vellvm's address `nk8` is a multiple of 16. Vellvm places
a block at the greatest key plus one, rounded up to the alignment (`F6Mutations.nextKey_of_top`), so
the fact needs the greatest key exactly, not a `KeysBelow` bound. This file carries it through the
entry block with the template (`RunHypTplF6.reach6_tpl`), table `mallocI16`:

* `KeyTop M t`: `t` is a key of `M` and every key is at most `t`.
* `TopAt M k` (`TopOk k`): the range of the greatest key before index `k`: 44..51 at `k = 0`, 48..55
  after `%a = alloca i32, align 4` (rounded up to 4, plus 4 bytes), exactly 63 after
  `%s = alloca ptr, align 8` (any such top rounds up to 56, bytes 56..63), and 63 through the
  `ptrtoint`, `inttoptr`, `store` and first `llvm.memcpy`, which keep the key set.
* Step lemmas: `keyTop_alloc` (`allocSt`, `MainEntryF4.read_alloc`), `conv_run_mem` (an impure
  conversion keeps the memory, `OpRunsToF6.OpRun.mem` with `F6MemKeep.keepsSame_conv`),
  `store_keyTop` (`F6MemTyping.store_run5`, `KeepsOwn`) and `memcpy_keyTop`
  (`FnF4AggI64RunHypInv.intrCall_runsTo_inv`, `memcpy_intr_keepsOP`); `step_top` combines them over
  `g7w_code`.
* `m16_jump`: every successor block of the layout has no code, so a jump never re-enters the entry
  block and the table holds vacuously there.
* **`mallocAligned16_of_entry`**: `MallocAligned16` from `EntryTop51`. At index 6 the greatest key is
  63, so the address is `alignTo 64 8 = 64`, and `16 ∣ 64`.

**Named obligation `EntryTop51`**: at `@main`'s entry (after `build_global_environment` and the
varargs block), the greatest key of Vellvm's memory is between 44 and 51 (`TopAt … 0`; expected:
exactly 51): the expected layout puts the 12-byte varargs
block (alignment 1) at 40..51 above the global environment's blocks. This value is the one consistent
with Vellvm's `malloc` landing at 64; it needs the exact
`build_global_environment` memory (`MemF3InitF4ConstExamples.genv_C` style), not a `KeysBelow`
bound, and is a premise here, not proved.

**Rule 6**: `badPlace_of_top55`: with greatest key 55 at the `malloc` (e.g. one `alloca` of 8 bytes
fewer), the address is 56, not 16-aligned, and the position is a `BadPlace`
(`F6Mutations.badPlace_malloc8`). So the table's exact top matters, not only a bound.

Standard axioms only.
-/

namespace Equiv.Whole.RunHypG7wMallocF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.MemIntrReachedF6 Equiv.Whole.RunHypF6G7wStatic Equiv.Whole.RunHypG7wFactsF6
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId sId c8 nk8)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE i1 memcpyS yId qId allocSt nkS npS szT)
open Equiv.Whole.LdstReachedF6 (aId)
open Equiv.Whole.RunHypTplF6
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- `t` is the greatest key of `M`. -/
def KeyTop (M : @memory ParamsV) (t : Int) : Prop :=
  read_byte_raw_mem M (Z.ofInt t) ≠ none ∧ 0 ≤ t ∧ ∀ k, read_byte_raw_mem M k ≠ none → k.toInt ≤ t

/-- Vellvm's next key at `al` above the greatest key `t`. -/
theorem nk_of_keyTop {st : FusedS} {t : Int} (h : KeyTop (Equiv.Ops.memV st.1) t) (al : N) :
    (nkS st al).toInt = (LLVM2Lean.IR.alignTo (t.toNat + 1) al.toNat : Nat) := by
  have := Equiv.Whole.F6Mutations.nextKey_of_top (Equiv.Ops.memV st.1) al (Z.ofInt t) h.1
    (by rw [Z.toInt_ofInt]; exact h.2.1) (fun k hk => by rw [Z.toInt_ofInt]; exact h.2.2 k hk)
  rw [Z.toInt_ofInt] at this
  exact this

/-- **An `alloca` of `n > 0` bytes placed at `nk`** makes `nk + n - 1` the greatest key. -/
theorem keyTop_alloc {st : FusedS} {t : Int} (h : KeyTop (Equiv.Ops.memV st.1) t) (id : raw_id) (ty : dtyp)
    (al : N) (n : Nat) (hn : szT ty = n) (h0 : 0 < n) (nk : Nat)
    (hnk : LLVM2Lean.IR.alignTo (t.toNat + 1) al.toNat = nk) (t' : Int) (ht : (nk : Int) + n - 1 = t') :
    KeyTop (Equiv.Ops.memV (allocSt st id ty al).1) t' := by
  subst ht
  have e := nk_of_keyTop h al
  rw [hnk] at e
  have hle := LLVM2Lean.IR.le_alignTo (t.toNat + 1) al.toNat
  rw [hnk] at hle
  have hr : ∀ z, read_byte_raw_mem (Equiv.Ops.memV (allocSt st id ty al).1) z ≠ none →
      (nk ≤ z.toInt ∧ z.toInt < nk + n) ∨ read_byte_raw_mem (Equiv.Ops.memV st.1) z ≠ none := by
    intro z hz
    change read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack _ _ _ _)) _ ≠ _ at hz
    rw [Equiv.Ops.MainEntryF4.read_alloc] at hz
    split at hz
    · rename_i hh
      have hl := Equiv.Ops.MainEntryF4.alloc_bytes_len ty
      have e' : (Vellvm.Semantics.Handlers.next_key_with_alignment
          st.1.state_memory_stack.Memory_stack_memory al).toInt = nk := e
      left; dsimp only [szT] at hn; omega
    · exact .inr hz
  obtain ⟨mb, hm⟩ := Equiv.Whole.F6PtrMixRun.read_allocSt_in st id ty al (n - 1) (by omega)
  refine ⟨?_, by omega, fun k hk => ?_⟩
  · have : Z.ofInt ((nkS st al).toInt + ((n - 1 : Nat) : Int)) = Z.ofInt ((nk : Int) + n - 1) := by
      congr 1; omega
    rw [← this, hm]; simp
  · rcases hr k hk with hk | hk
    · omega
    · have := h.2.2 k hk; omega

open Equiv.Whole.OpRunsToF6 in
/-- **An impure conversion (`ptrtoint`/`inttoptr`) keeps Vellvm's memory state.** -/
theorem conv_run_mem {F : FTab} {id : raw_id} {ct : impure_conversion} {t t' : dtyp} {a : exp dtyp}
    {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr} {s s' : FusedS}
    (ha : Equiv.Corr.atomD5 [] a = true)
    (hrun : RunsTo F (denote_instr ((IId id, INSTR_Op (OP_Conversion (CONV_Impure ct) t a t')), md) va) s () s') :
    s'.1 = s.1 := by
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  rw [denote_instr_op, bind_bind, VRun_bind] at h0
  obtain ⟨⟨s1, v⟩, hev, hk⟩ := Equiv.Whole.RelF4.tauTo_bind_ret_inv4 h0
  simp only [lwrite_eq, bind_vis, bind_ret_l, VRun_write, VRun_ret] at hk
  have hst := Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv
    (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv hk)))
  simp only [Prod.mk.injEq, and_true] at hst
  have hop : OpRun F (denote_exp' none (OP_Conversion (CONV_Impure ct) t a t')) := by
    rw [Equiv.Sim.InstrF6Ptr.denote_exp'_convImpure]
    exact (OpRun.atom5 (dt := t) ha).bind fun w => OpRun.mem _ (Equiv.Whole.F6MemKeep.keepsSame_conv ct t w t')
  obtain ⟨rfl, -⟩ := hop s s1 v hev
  rw [← hst]; rfl

/-- `OwnEq` keeps the key set, hence the greatest key. -/
theorem keyTop_ownEq {σ σ' : Equiv.Bridge.VState} {t : Int} (hO : Equiv.Ops.OwnEq σ σ')
    (h : KeyTop (Equiv.Ops.memV σ) t) : KeyTop (Equiv.Ops.memV σ') t := by
  have e : ∀ z, read_byte_raw_mem (Equiv.Ops.memV σ') z ≠ none ↔ read_byte_raw_mem (Equiv.Ops.memV σ) z ≠ none := by
    intro z
    have := hO.2 z
    constructor <;> intro hz hn
    · rw [hn, Option.map_none] at this; exact hz (Option.map_eq_none_iff.1 this)
    · rw [hn, Option.map_none] at this; exact hz (Option.map_eq_none_iff.1 this.symm)
  exact ⟨(e _).2 h.1, h.2.1, fun k hk => h.2.2 k ((e k).1 hk)⟩

/-- **A `store` keeps the greatest key.** -/
theorem store_keyTop {F : FTab} {v p : exp dtyp} {t : dtyp} {n : int_ast} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr} {s s' : FusedS} {top : Int}
    (hv : Equiv.Corr.atomD5 [] v = true) (hp : Equiv.Corr.atomD5 [] p = true)
    (hrun : RunsTo F (denote_instr ((IVoid n, INSTR_Store (t, v) (DTYPE_Base DTYPE_Pointer, p) anns), md) va) s () s')
    (h : KeyTop (Equiv.Ops.memV s.1) top) : KeyTop (Equiv.Ops.memV s'.1) top := by
  obtain ⟨w, a, σ', -, hr, rfl⟩ := Equiv.Whole.F6MemTyping.store_run5 F [] n t v p anns md va s s' hv hp hrun
  have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Store t a w)) := by
    simp only [handle_memoryM]; keeps_own
  exact keyTop_ownEq (hk _ _ _ hr) h

/-- **An `llvm.memcpy` call keeps the greatest key.** -/
theorem memcpy_keyTop {F : FTab} {gl : List global_id} {id : instr_id} {args : List ((dtyp × exp dtyp) × List param_attr)}
    {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr} {s s' : FusedS} {top : Int}
    (ha : (args.all fun p => Equiv.Corr.tatomD4 gl p.fst && p.snd.all Equiv.Corr.immargD) = true)
    (hmd : metadata_range md = none)
    (hrun : RunsTo F (denote_instr ((id, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name memcpyS)))
      args [] []), md) va) s () s')
    (h : KeyTop (Equiv.Ops.memV s.1) top) : KeyTop (Equiv.Ops.memV s'.1) top := by
  obtain ⟨dvs, σ', v, hh, rfl⟩ := Equiv.Whole.FnF4AggI64RunHypInv.intrCall_runsTo_inv F gl id _ _ _ md va
    .Intr_memcpy Equiv.Ops.heap_names_intrinsic.2.2.1 (.inl rfl) ha hmd s s' hrun
  obtain ⟨hO, -⟩ := Equiv.Whole.FnF4AggI64RunHypInv.memcpy_intr_keepsOP _ _ _ _ _ _ hh
  have e : (Equiv.Sim.Call.callWrite id v (σ', s.2)).1 = σ' := by cases id <;> rfl
  rw [e]
  exact keyTop_ownEq hO h

/-- The range of the greatest key before index `k` of the entry block (`k ≤ 6`): `[44, 51]` at the
entry, `[48, 55]` after the `i32` block, exactly 63 after the `ptr` block. -/
def TopOk : Nat → Int → Prop
  | 0, t => 44 ≤ t ∧ t ≤ 51
  | 1, t => 48 ≤ t ∧ t ≤ 55
  | _, t => t = 63

/-- The table's fact at index `k`: some greatest key in `TopOk k`. -/
def TopAt (M : @memory ParamsV) (k : Nat) : Prop := ∃ t, TopOk k t ∧ KeyTop M t

theorem alignTo4_range (n : Nat) (h0 : 45 ≤ n) (h1 : n ≤ 52) :
    51 ≤ LLVM2Lean.IR.alignTo n (N.toNat 4) + 3 ∧ LLVM2Lean.IR.alignTo n (N.toNat 4) + 3 ≤ 55 := by
  rw [show N.toNat 4 = 4 from rfl]
  unfold LLVM2Lean.IR.alignTo; simp only [Nat.succ_ne_zero, ite_false]; omega

theorem alignTo8_range (n : Nat) (h0 : 49 ≤ n) (h1 : n ≤ 56) : LLVM2Lean.IR.alignTo n 8 = 56 := by
  unfold LLVM2Lean.IR.alignTo; simp only [Nat.succ_ne_zero, ite_false]; omega

set_option maxRecDepth 10000 in
/-- No instruction of the entry block carries `!range` metadata. -/
theorem g7w_md : ∀ i ∈ g7wB0.blk_code, metadata_range i.2 = none := by decide +kernel

set_option maxRecDepth 10000 in
/-- **One step of the entry block before the `malloc`** moves the greatest key from `topAt k` to
`topAt (k + 1)`. -/
theorem step_top {F : FTab} {k : Nat} {i : VInstrT} {c : code dtyp}
    {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr} {s s' : FusedS}
    (hd : g7wB0.blk_code.drop k = i :: c) (hk : k + 1 ≤ 6) (hrun : RunsTo F (denote_instr i va) s () s')
    (h : TopAt (Equiv.Ops.memV s.1) k) : TopAt (Equiv.Ops.memV s'.1) (k + 1) := by
  obtain ⟨t, ht, hT⟩ := h
  have hmd : metadata_range i.2 = none := g7w_md i (by
    have : i ∈ g7wB0.blk_code.drop k := by rw [hd]; exact List.mem_cons_self
    exact List.mem_of_mem_drop this)
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  rw [hblk] at hd
  rcases k with _ | _ | _ | _ | _ | _ | k
  · simp only [List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    rw [Equiv.Whole.F6RunHypInst.alloca_res (al := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrun]
    have hr := alignTo4_range (t.toNat + 1) (by simp only [TopOk] at ht; omega) (by simp only [TopOk] at ht; omega)
    exact ⟨_, ⟨by omega, by omega⟩, keyTop_alloc hT aId i32 4 4 (by decide +kernel) (by decide) _ rfl _ rfl⟩
  · simp only [List.drop_succ_cons, List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    rw [Equiv.Whole.F6RunHypInst.alloca_res (al := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) hrun]
    have hr := alignTo8_range (t.toNat + 1) (by simp only [TopOk] at ht; omega) (by simp only [TopOk] at ht; omega)
    exact ⟨63, rfl, keyTop_alloc hT sId ptrT 8 8 (by decide +kernel) (by decide) 56 hr _ (by decide)⟩
  · simp only [List.drop_succ_cons, List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    rw [conv_run_mem (by decide +kernel) hrun]; exact ⟨t, ht, hT⟩
  · simp only [List.drop_succ_cons, List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    rw [conv_run_mem (by decide +kernel) hrun]; exact ⟨t, ht, hT⟩
  · simp only [List.drop_succ_cons, List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact ⟨t, ht, store_keyTop (by decide +kernel) (by decide +kernel) hrun hT⟩
  · simp only [List.drop_succ_cons, List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact ⟨t, ht, memcpy_keyTop (gl := [gdId]) (by decide +kernel) hmd hrun hT⟩
  · omega

open Equiv.Whole.RunHypTplF6G7w (g7wLayout)

/-- The table: in the entry block, before the `malloc`, the greatest key is in `TopOk k`. -/
def mallocI16 (b : block dtyp) (k : Nat) (x : VPos) : Prop :=
  b = g7wB0 → k ≤ 6 → TopAt (Equiv.Ops.memV x.st.1) k

/-- **The named obligation**: the greatest key of Vellvm's memory at `@main`'s entry is between 44
and 51 (expected: exactly 51). -/
def EntryTop51 : Prop :=
  ∀ F fv a s0 x0, VMainEntry (lower g7wP) F fv a s0 x0 → RunHypF3.ArgsPin a →
    GlueF4.PinF4 (lower g7wP) F s0 a → TopAt (Equiv.Ops.memV x0.st.1) 0

theorem m16_entry (h : EntryTop51) : TplEntry g7wLayout mallocI16 :=
  fun F fv a s0 x0 he ha hP _ _ => h F fv a s0 x0 he ha hP

theorem m16_instr : TplInstr g7wLayout mallocI16 := by
  intro F b k x i c s' log' _ _ _ hd hI hrun _ _ hb hk
  subst hb
  exact step_top hd hk hrun (hI rfl (by omega))

theorem m16_lib : TplLib g7wLayout mallocI16 := by
  intro F b k x i c n s' log' _ _ _ hd hI _ hrun _ _ hb hk
  subst hb
  exact step_top hd hk hrun (hI rfl (by omega))

set_option maxRecDepth 10000 in
/-- The terminators are F5 terminators. -/
theorem g7w_termOk : ∀ b ∈ [g7wB0, g7wB1, g7wB2], Equiv.Corr.termOkD5 [] b.blk_term.1.2 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
/-- Every successor of every block has no code. -/
theorem g7w_succ_empty : ∀ b ∈ [g7wB0, g7wB1, g7wB2], ∀ t ∈ Equiv.Corr.termSuccs b.blk_term.1.2,
    (match RM.find t (ocfg_map (blks (df_instrs g7wDf))) with
     | some b' => b'.blk_code.length == 0 | none => true) = true := by
  decide +kernel

/-- A jump lands on a code-free block, never back in the entry block. -/
theorem m16_jump : TplJump g7wLayout mallocI16 := by
  intro F b k x tgt b' s' s'' hb _ _ _ _ _ _ hrun hfind _ _
  refine ⟨?_, fun hb' _ => ?_⟩
  · have hm := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hfind
    show b' ∈ [g7wB0, g7wB1, g7wB2]
    rw [← g7w_blks.1]
    exact hm
  exfalso
  have hs := Equiv.Whole.F6Typing.jump_succ (g7w_termOk b hb) hrun
  have := g7w_succ_empty b hb tgt hs
  simp only [g7wLayout] at hfind
  rw [hfind, hb'] at this
  simp only [g7w_len] at this
  exact absurd this (by decide)

/-- **The `malloc` arm from the entry layout**: if `@main`'s entry memory has greatest key in 44..51, Vellvm's
`malloc(i64 8)` address in `g7w_memcpy.ll` is 64, a multiple of 16. -/
theorem mallocAligned16_of_entry (h : EntryTop51) : RunHypG7wAddrF6.MallocAligned16 := by
  intro F x hR hc
  obtain ⟨-, -, b, hb, k, -, hck, hI⟩ :=
    reach6_tpl g7wLayout mallocI16 (m16_entry h) m16_instr m16_lib m16_jump F x hR
  rw [hc] at hck
  have hl : (g7wB0.blk_code.drop 6).length = 5 := by rw [List.length_drop, g7w_len]
  have hbB : b = g7wB0 := by
    simp only [g7wLayout, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · rfl
    · rw [hck, g7w_blks.2.1] at hl; simp at hl
    · rw [hck, g7w_blks.2.2] at hl; simp at hl
  subst hbB
  have hk : k = 6 := by
    have := congrArg List.length hck
    rw [List.length_drop, List.length_drop, g7w_len] at this
    omega
  subst hk
  obtain ⟨t, ht, hT⟩ := hI rfl (Nat.le_refl _)
  simp only [TopOk] at ht
  subst ht
  have e := nk_of_keyTop hT 8
  have e2 : (nk8 x.st).toInt = (nkS x.st 8).toInt := rfl
  rw [e2, e]
  decide

/-- **Mutation (rule 6)**: had the greatest key at the `malloc` been 55 (e.g. an entry top of 43, or an
`alloca` block 8 bytes smaller), Vellvm's `malloc(i64 8)` address would be 56, not 16-aligned, and
the position a `BadPlace` (`F6Mutations.badPlace_malloc8`). -/
theorem badPlace_of_top55 (F : FTab) (x : VPos) (hc : x.top.code = g7wB0.blk_code.drop 6)
    (hT : KeyTop (Equiv.Ops.memV x.st.1) 55) : BadPlace F x := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  rw [hblk] at hc
  refine Equiv.Whole.F6Mutations.badPlace_malloc8 F x hId m7 _ hc ?_
  have e := nk_of_keyTop hT 8
  have e2 : (nk8 x.st).toInt = (nkS x.st 8).toInt := rfl
  rw [e2, e]
  decide

end Equiv.Whole.RunHypG7wMallocF6
