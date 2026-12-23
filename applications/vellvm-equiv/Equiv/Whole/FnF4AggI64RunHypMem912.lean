import Equiv.Whole.FnF4AggI64RunHypPos
import Equiv.Whole.AllocF4Off8
import Equiv.Whole.PutsF4Run
import Equiv.Whole.FreeF4Lemmas

/-!
# The runs of `@h0`'s instructions 9 to 12 (`mem_step_9..12`)

Helpers for `FnF4AggI64RunHypInv.mem_step_9..12` (part of `H0Mem`). They do not mention
`H0Inv`, so `FnF4AggI64RunHypInv` imports this file.

* `h0_drop`: `@h0`'s code from instruction `k`, with the `load`'s metadata plain (`loadMdNone`).
* `step_gep`: a `VStep4` at `%d = getelementptr inbounds i8, ptr %h6, i64 n` writes only `%d`
  (the run is `RunHypF3Pairs.gep1_step`, pinned by `AllocF4Off8.step_det`).
* `step_store_i8`: a `VStep4` at `store i8 c, ptr %y, align 1` through an owned byte keeps the
  locals and the heap map and every byte's owner (`OwnEq`, by `keeps_own`).
* `step_load_i8`: a `VStep4` at `%d = load i8, ptr %y, align 1` through an owned byte writes only
  `%d` and keeps the memory (`load_i8_total`: an `i8` load of one byte always returns).
* `ownEq_owned` / `ownEq_live`: owned bytes and live heap starts survive `OwnEq`.
-/

namespace Equiv.Whole.FnF4AggI64RunHypMem912

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4AggI64RunHypPos
open ITree Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.MemoryBytes Vellvm.Semantics.EOU
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- Every bit list converts (`map_monad memory_bit_to_bit` returns). -/
theorem bits_ret (bits : List memory_bit) : ∃ o, Vellvm.Utils.ListUtil.map_monad (m := EOUP) memory_bit_to_bit bits = raise_ret o := by
  induction bits with
  | nil => exact ⟨_, rfl⟩
  | cons b bs ih =>
    obtain ⟨o, ho⟩ := ih
    show ∃ o, bind (m := EOUP) (memory_bit_to_bit b) (fun x =>
      bind (m := EOUP) (Vellvm.Utils.ListUtil.map_monad (m := EOUP) memory_bit_to_bit bs) fun xs => pure (x :: xs)) = _
    rw [ho]; cases b <;> cases o <;> exact ⟨_, rfl⟩

/-- Every byte converts to an integer or poison. -/
theorem byteZ_ret (mb : memory_byte) : ∃ o, memory_byte_to_Z mb = raise_ret o := by
  cases mb with
  | BYTE_Mixed bits =>
    obtain ⟨o, ho⟩ := bits_ret bits
    show ∃ o, bind (m := EOUP) _ _ = _
    rw [ho]; cases o <;> exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

/-- **An `i8` load of one byte always returns** (a value or poison). -/
theorem load_i8_total (mb : memory_byte) : ∃ d, memory_bytes_to_dvalue [mb] (DTYPE_Base (DTYPE_I 8)) = .raise_ret d := by
  obtain ⟨o, ho⟩ := byteZ_ret mb
  have h1 : ((Npos 8).modulo 8).eqb 0 = true := by decide +kernel
  have h2 : (Vellvm.Semantics.Implementations.Sizeof.round_up_to_eight (Npos 8)).div 8 = 1 := by decide +kernel
  simp [memory_bytes_to_dvalue, memory_bytes_to_dvalue_base, absorb_pois, Vellvm.Semantics.EOU.catch_pois,
    memory_bytes_to_int, h1, h2,
    Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base]
  cases o with
  | none =>
    have hm : Vellvm.Utils.ListUtil.map_monad (m := EOUP) memory_byte_to_Z (Vellvm.Utils.ListUtil.take 1 [mb]) =
        raise_ret none := by
      show bind (m := EOUP) (memory_byte_to_Z mb) _ = _
      rw [ho]; rfl
    rw [hm]; exact ⟨_, rfl⟩
  | some z =>
    have hm : Vellvm.Utils.ListUtil.map_monad (m := EOUP) memory_byte_to_Z (Vellvm.Utils.ListUtil.take 1 [mb]) =
        raise_ret (some [z]) := by
      show bind (m := EOUP) (memory_byte_to_Z mb) _ = _
      rw [ho]; rfl
    rw [hm]; exact ⟨_, rfl⟩


/-- A byte owned by `i` stays owned by `i` across `OwnEq`. -/
theorem ownEq_owned {σ σ' : state} (h : Equiv.Ops.OwnEq σ σ') {z : Z} {i : N}
    (ho : ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ) z = some (mb, some i)) :
    ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ') z = some (mb, some i) := by
  obtain ⟨mb, hm⟩ := ho
  have e := h.2 z
  unfold Equiv.Ops.memV at hm e ⊢
  rw [hm] at e
  cases h' : read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ')) z with
  | none => rw [h'] at e; cases e
  | some p => rw [h'] at e; obtain ⟨mb', o⟩ := p; simp at e; subst e; exact ⟨mb', rfl⟩

/-- A live heap start survives `OwnEq`. -/
theorem ownEq_live {σ σ' : state} (h : Equiv.Ops.OwnEq σ σ') {a : Z} {i : N}
    (hL : LiveHeapStart σ a i) : LiveHeapStart σ' a i :=
  (FreeF4Lemmas.liveHeapStart_ownEq h a i).2 hL

/-- The `i64` constant of a `gep` index. -/
def dvI (d : Decimal.uint) : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos d)))))

theorem atom_dec (d : Decimal.uint) (l : Vellvm.Semantics.Handlers.Local.local_env) :
    atomVal l (some i64) (dec d) = some (dvI d) := rfl

set_option maxRecDepth 100000 in
/-- The code of `@h0` from instruction `k`, with the `load`'s metadata (`%v9`) plain. -/
theorem h0_drop {va : Option _} {fr : VFrm} {k : Nat}
    (hc : fr.code = (entryFrm h0Df h0B0 va).code.drop k) :
    ∃ m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 i15 i16 i17 i18,
    fr.code = ([((IId (Name (string% "p1")), iP1), m1), ((IVoid 0, iSt1), m2), ((IId (Name (string% "v2")), iV2), m3),
      ((IId (Name (string% "v3")), INSTR_Op (OP_IBinop (ibinop.Mul false false) i64 (EXP_Ident (ID_Local (Name (string% "a0")))) (EXP_Ident (ID_Local (Name (string% "a0")))))), m4),
      ((IId (Name (string% "p4")), iP4), m5), ((IVoid 1, iSt4), m6), ((IId (Name (string% "v5")), iV5), m7),
      ((IId (Name (string% "h6")), iH6), m8), ((IVoid 2, iCpy), m9), ((IId (Name (string% "q7")), iQ7), m10),
      ((IVoid 3, iSt7), m11), ((IId (Name (string% "q8")), iQ8), m12), ((IId (Name (string% "v9")), iV9), m13),
      ((IVoid 4, iFree), m14), i15, i16, i17, i18] : code dtyp).drop k ∧
    Equiv.Corr.loadMdNone m13 = true := by
  rw [hc, show (entryFrm h0Df h0B0 va).code = h0B0.blk_code from rfl]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, by decide +kernel⟩

/-- **The `gep` from `%h6`**: `%d = getelementptr inbounds i8, ptr %h6, i64 n` with `n ≤ 8` and `%h6` a
pointer at `0 < a ≤ 1000` steps only to the frame with `%d` written. -/
theorem step_gep {q : mcfg dtyp} {F : FTab} {fr : VFrm} {cs : List VCaller} {s : FusedS}
    {log : N → Option LogE} {y : VPos} {d : raw_id} {n : Decimal.uint} {md : List (metadata dtyp)}
    {c : code dtyp} (nn : Int)
    (hc : fr.code = ((IId d, INSTR_Op (OP_GetElementPtr gepIB i8 (ptrT, EXP_Ident (ID_Local (Name (string% "h6"))))
      [(i64, dec n)])), md) :: c)
    (hn : RunHypF3Pairs.isSteps1 nn (Vellvm.Semantics.Operations.Gep.gep_steps i8 [dvI n]) = true)
    (hnn : 0 ≤ nn ∧ nn ≤ 8) (ht : Vellvm.Semantics.Operations.Gep.gep_trunc_violated gepIB [dvI n] = false)
    {a : Z} {pr : _}
    (hl : Maps.lookup (Name (string% "h6")) (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, pr))))
    (h0 : 0 < a.toInt) (h1 : a.toInt ≤ 1000) (h : VStep4 q F ⟨fr, cs, s, log⟩ y) :
    ∃ v, y = ⟨{ fr with code := c }, cs, withLocals s (Maps.add d v (locals s)), log⟩ := by
  obtain ⟨k, sz, hst, hk, hsz⟩ := RunHypF3Pairs.steps1_of nn _ hn
  obtain ⟨a', -, rq⟩ := RunHypF3Pairs.gep1_step F d _ gepIB i8 i64 _ md fr.va s _ (atom_dec n) k sz hst
    ht (by omega) hsz (by omega) a pr hl h0 h1
  exact ⟨_, AllocF4Off8.step_det hc rfl rfl (fun _ _ _ _ hl => hl) rq h⟩

/-- **The `store i8` through an owned byte** steps only to the frame with the same locals and a
memory with the same heap map and byte owners. -/
theorem step_store_i8 {q : mcfg dtyp} {F : FTab} {fr : VFrm} {cs : List VCaller} {s : FusedS}
    {log : N → Option LogE} {y : VPos} {nv : int_ast} {ve : exp dtyp} {yI : raw_id} {md : List (metadata dtyp)}
    {c : code dtyp} {dv : dvalue_base} (hv : ∀ l, atomVal l (some i8) ve = some (DVALUE_Base dv))
    (hc : fr.code = ((IVoid nv, INSTR_Store (i8, ve) (ptrT, EXP_Ident (ID_Local yI)) [al Decimal.Nil.D1]), md) :: c)
    {a : Z} {i : N}
    (hl : Maps.lookup yI (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, some [i]))))
    (ho : ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s.1) (Z.ofInt (a.toInt + (0 : Nat))) = some (mb, some i))
    (h : VStep4 q F ⟨fr, cs, s, log⟩ y) :
    ∃ σ', Equiv.Ops.OwnEq s.1 σ' ∧ y = ⟨{ fr with code := c }, cs, (σ', s.2), log⟩ := by
  have hss : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i8).toNat = 1 := by decide +kernel
  obtain ⟨σ', hst⟩ := RunHypF3Reach.store_base (DTYPE_I 8) dv s.1 a i (fun j hj => by
    rw [hss] at hj
    obtain rfl : j = 0 := by omega
    exact ho)
  have hk : ∀ (dt : dtyp) (p v : dvalue),
      Equiv.Ops.KeepsOwn (handle_memoryM (Vellvm.Semantics.LLVMEvents.Store dt p v)) := by
    intro dt p v; simp only [handle_memoryM]; keeps_own
  refine ⟨σ', hk _ _ _ _ _ () (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst), ?_⟩
  exact AllocF4Off8.step_det hc rfl rfl (fun _ _ _ _ hl => hl) (RunHypF3Reach.store_step F nv i8 ptrT ve
    (EXP_Ident (ID_Local yI)) [al Decimal.Nil.D1] md fr.va s _ (a, some [i]) σ' (hv _) hl
    (fun msg => RunHypF3Pairs.halK a _ _ 1 rfl (by simp) msg) hst) h

/-- **The `load i8` through an owned byte** steps only to the frame with `%d` written and the same
memory. -/
theorem step_load_i8 {q : mcfg dtyp} {F : FTab} {fr : VFrm} {cs : List VCaller} {s : FusedS}
    {log : N → Option LogE} {y : VPos} {d yI : raw_id} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : fr.code = ((IId d, INSTR_Load i8 (ptrT, EXP_Ident (ID_Local yI)) [al Decimal.Nil.D1]), md) :: c)
    (hmd : Equiv.Corr.loadMdNone md = true) {a : Z} {i : N}
    (hl : Maps.lookup yI (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, some [i]))))
    (ho : ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s.1) (Z.ofInt (a.toInt + (0 : Nat))) = some (mb, some i))
    (h : VStep4 q F ⟨fr, cs, s, log⟩ y) :
    ∃ v, y = ⟨{ fr with code := c }, cs, withLocals s (Maps.add d v (locals s)), log⟩ := by
  obtain ⟨mb, hm⟩ := ho
  obtain ⟨v, hd⟩ := load_i8_total mb
  have hmem := PutsF4Examples.load_i8_byte s.1 a i mb v hm hd
  exact ⟨v, AllocF4Off8.step_det hc rfl rfl (fun _ _ _ _ hl => hl) (RunHypF3frExamples.load_step F d i8 ptrT
    (EXP_Ident (ID_Local yI)) [al Decimal.Nil.D1] md fr.va s _ v s.1 hmd hl
    (RunHypF3Pairs.halK a _ _ 1 rfl (by simp) _) hmem) h⟩

end Equiv.Whole.FnF4AggI64RunHypMem912
