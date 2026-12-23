import Equiv.Whole.AASinkExamples
import Equiv.Whole.AARelocWitnessF6Adm
import Equiv.Whole.FnF4PtrLocalObsCallee

/-!
# Reached sink positions on the per-arm programs

On Vellvm's real run (`Reach6`) of `AARelocWitnessF6`'s programs, each failing program reaches a
position where `AASink.BadAddrObs S` holds, for every `S` holding the relocated block. The
control reaches its `free` and the free arm does not fire there.

- `free0_q_reach_addrObs` (mutation, arm 4 `BadAddrObsFree`): `free0_q.ll` runs `malloc(8)`
  twice (`%p`, `%q`), stores through `%q`, computes `%z = %q - 56`, and reaches
  `call void @free(ptr %z)`. The freed pointer has `%q`'s provenance and Vellvm address
  `base(%q) - 56`, which is not `%q`'s logged base. Vellvm returns `i32 7` (the `free` of address
  `0` is a no-op); LLVM2Lean is UB at every oracle.
- `exact_reach_addrObs` (mutation, arm 1 `BadAddrObsHead`): `exact.ll` reaches `%a = ptrtoint ptr %q`
  after its two `malloc(8)`s; the address only flows into `lshr exact` and a branch, never to the
  output, and the sink fires at the `ptrtoint`.
- `icmp_adj_reach_addrObs` (mutation, arm 1 `BadAddrObsHead`, pointer `icmp`): `icmp_adj.ll` reaches
  `%c = icmp eq ptr %q, %e` with `%e = %p + 8`; `%q` is the second `malloc(8)` block. Vellvm returns
  `1` (the blocks are adjacent), LLVM2Lean `0`.
- `free0_ctl_free_not_addrObsFree` (control): `free0_ctl.ll` reaches `call void @free(ptr %q)`
  after its store and load. The freed pointer is `%q`'s logged base, so the free arm fails at every
  `S`. Both sides return `i32 7`.

The sink positions are stated over every `S` that contains the block's allocation id; the
statement fixes `S` (the relocated set). No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.AARelocSinkF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Numeric
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
open Equiv.Whole.AASinkExamples (mLog mallocPos vstep6_malloc8 lookup_malloc8 lookup_malloc8_ne np8_malloc8)
open Equiv.Whole.AARelocWitnessF6 Equiv.Whole.AARelocWitnessF6Adm
open Equiv.Whole.RunHypF3Reach (i32 al4 hal4)
open Equiv.Whole.FnF4PtrExamples (vI)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev zId : raw_id := Name (string% "z")
abbrev vId : raw_id := Name (string% "v")
abbrev c7 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7))
abbrev freeE : exp dtyp := EXP_Ident (ID_Global (Name (string% "free")))
/-- `-56`. -/
abbrev n56 : int_syntax := Number.IntDecimal (Decimal.Neg (Decimal.D5 (Decimal.D6 Decimal.Nil)))

/-- `store i32 7, ptr %q, align 4`. -/
abbrev storeQ7 (m : List (metadata dtyp)) : VInstrT :=
  ((IVoid 0, INSTR_Store (i32, c7) (ptrT, EXP_Ident (ID_Local qId)) [al4]), m)
/-- `%z = getelementptr i8, ptr %q, i64 -56`. -/
abbrev gepZ (m : List (metadata dtyp)) : VInstrT :=
  ((IId zId, INSTR_Op (OP_GetElementPtr gep_no_flags (DTYPE_Base (DTYPE_I 8)) (ptrT, EXP_Ident (ID_Local qId))
    [(DTYPE_Base (DTYPE_I 64), EXP_Integer n56)])), m)
/-- `call void @free(ptr %y)`. -/
abbrev freeI (n : int_ast) (y : raw_id) (m : List (metadata dtyp)) : VInstrT :=
  ((IVoid n, INSTR_Call (DTYPE_Base DTYPE_Void, freeE) [((ptrT, EXP_Ident (ID_Local y)), [])] [] []), m)
/-- `%v = load i32, ptr %q, align 4`. -/
abbrev loadV (m : List (metadata dtyp)) : VInstrT :=
  ((IId vId, INSTR_Load i32 (ptrT, EXP_Ident (ID_Local qId)) [al4]), m)

/-! ## `store i32 7` and its read-back -/

/-- The 4 bytes of Vellvm's `i32 7`. -/
def bs7 : List Vellvm.Semantics.MemoryBytes.memory_byte :=
  (List.range 4).map fun j => Equiv.Ops.baseGen (DVALUE_I 32 (Integers.repr 32 7)) (N.ofNat j)

theorem ser7 : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes i32 (vI 7) none = raise_ret bs7 := by
  rw [Equiv.Ops.base_to_bytes, FnF4PtrLocalObsCallee.ss4]; rfl

open Vellvm.Semantics.MemoryBytes in
theorem dec7 : memory_bytes_to_dvalue bs7 i32 = raise_ret (vI 7) := by
  have h1 : ((Npos 32).modulo 8).eqb 0 = true := by decide +kernel
  have h2 : (Vellvm.Semantics.Implementations.Sizeof.round_up_to_eight (Npos 32)).div 8 = 4 := by decide +kernel
  rw [Equiv.Sim.memory_bytes_to_dvalue_base_eq]
  simp [h1, h2, memory_bytes_to_dvalue_base, absorb_pois,
    Vellvm.Semantics.EOU.catch_pois, Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base,
    memory_bytes_to_int, bs7]
  with_unfolding_all rfl

/-- The memory after `store i32 7` through `(addr, aid)`. -/
def mem7 (σ : state) (addr : Z) (aid : N) : state :=
  Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aid addr.toInt bs7)

theorem store7 (σ : state) (addr : Z) (aid : N)
    (hown : ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (addr.toInt + i)) = some (mb, some aid)) :
    memM_interp (E := MCFGEbot) (handle_memoryM (Store i32 (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) (vI 7))) σ =
      Ret (mem7 σ addr aid, ()) := by
  rw [Equiv.Ops.memM_interp_eq_runMemE]
  have e : Equiv.Ops.runMemE (handle_memoryM (Store i32 (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) (vI 7))) σ =
      Equiv.Ops.runMemE (write_bytes (addr, some [aid]) bs7) σ := by
    simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind,
      Equiv.Ops.runMemE_lift, ser7]
    rfl
  rw [e, Equiv.Ops.runMemE_write_bytes σ addr aid bs7 (by intro i hi; exact hown i (by simpa [bs7] using hi))]
  rfl

theorem load7 (σ : state) (addr : Z) (aid : N) :
    memM_interp (E := MCFGEbot) (handle_memoryM (Load i32 (DVALUE_Base (DVALUE_Pointer (addr, some [aid])))))
      (mem7 σ addr aid) = Ret (mem7 σ addr aid, vI 7) := by
  have hrd : ∀ i : Nat, (hi : i < 4) → read_byte_raw_mem (Equiv.Ops.memV (mem7 σ addr aid)) (Z.ofInt (addr.toInt + i)) =
      some (bs7[i]'(by simp [bs7]; exact hi), some aid) := by
    intro i hi
    show read_byte_raw_mem (Equiv.Ops.setRange (Equiv.Ops.memV σ) aid addr.toInt bs7) _ = _
    rw [Equiv.Ops.find_setRange, dite_eq_left_of_eq_true (eq_true (by rw [Z.toInt_ofInt]; simp [bs7]; omega))]
    congr 3
    rw [Z.toInt_ofInt]; omega
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV (mem7 σ addr aid)) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi; rw [FnF4PtrLocalObsCallee.ss4] at hi; exact ⟨_, hrd i hi⟩
  obtain ⟨vbs, hl, hv, hr⟩ := Equiv.Ops.runMemE_read_bytes (mem7 σ addr aid) addr aid _ hown
  have hvbs : vbs = bs7 := by
    apply List.ext_getElem
    · rw [hl, FnF4PtrLocalObsCallee.ss4]; rfl
    · intro i h1 h2
      have h := hv i (by rw [← hl]; exact h1)
      rw [hrd i (by rw [hl, FnF4PtrLocalObsCallee.ss4] at h1; exact h1)] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
  rw [Equiv.Ops.memM_interp_eq_runMemE]
  show EOU_to_itree (Equiv.Ops.runMemE (handle_memoryM (Load i32 (Equiv.Ops.vptr (addr, some [aid])))) (mem7 σ addr aid)) = _
  rw [Equiv.Ops.load_run, hr, hvbs]
  show EOU_to_itree ((fun v => (mem7 σ addr aid, v)) <$> Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue bs7 i32) = _
  rw [dec7]; rfl

theorem lit7 (l : Vellvm.Semantics.Handlers.local_env) : atomVal l (some i32) c7 = some (vI 7) := rfl

/-- The bytes of the second `malloc(8)` block are owned by it right after the call. -/
theorem own_malloc8 (st : FusedS) (y : raw_id) (i : Nat) (hi : i < 4) :
    ∃ mb, read_byte_raw_mem (Equiv.Ops.memV (malloc8St st y).1) (Z.ofInt ((nk8 st).toInt + i)) = some (mb, some (np8 st)) :=
  ⟨_, Equiv.Bridge.read_allocHeap_in _ (np8 st) (nk8 st) bytes8 i (by rw [bytes8_len]; omega)⟩

/-- **`store i32 7, ptr %q`** through a pointer to a fresh `malloc(8)` block. -/
theorem storeQ7_step (F : FTab) (m : List (metadata dtyp)) (va : Option _) (st : FusedS) (s : FusedS)
    (hs : Equiv.Ops.memV s.1 = Equiv.Ops.memV (malloc8St st qId).1)
    (hq : Maps.lookup qId (locals s) = some (DVALUE_Base (DVALUE_Pointer (nk8 st, some [np8 st])))) :
    RunsTo F (denote_instr (storeQ7 m) va) s () (mem7 s.1 (nk8 st) (np8 st), s.2) := by
  have hd : (8:Int) ∣ (nk8 st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  intro T O r hr k
  exact RunHypF3Reach.store_step F 0 i32 ptrT c7 (EXP_Ident (ID_Local qId)) [al4] m va s (vI 7)
    (nk8 st, some [np8 st]) _ (lit7 _) hq (hal4 _ _ (Int.dvd_trans ⟨2, rfl⟩ hd))
    (store7 s.1 (nk8 st) (np8 st) (fun i hi => by rw [hs]; exact own_malloc8 st qId i hi)) r hr k

/-! ## `getelementptr i8, ptr %q, i64 -56` -/

open Vellvm.Semantics.Operations.Gep (gep_steps) in
def stepsN56 : EOUP (List (Z × Z)) → Bool
  | raise_ret (some [(k, sz)]) => k.toInt * sz.toInt == -56
  | _ => false
def dvN56 : dvalue :=
  match Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n56 with
  | raise_ret v => v
  | _ => DVALUE_Base DVALUE_Poison
theorem n56_ret : RunHypF3Reach.isRetM63 (Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n56) = true := by
  decide +kernel
theorem n56_steps : stepsN56 (Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Base (DTYPE_I 8)) [dvN56]) = true := by
  decide +kernel
theorem atom_n56 (l : _) : atomVal l (some (DTYPE_Base (DTYPE_I 64))) (EXP_Integer n56) = some dvN56 := by
  have h := n56_ret
  show (match Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n56 with
      | raise_ret v => some v
      | _ => none) = some dvN56
  unfold dvN56
  revert h
  generalize Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n56 = r
  cases r <;> simp [RunHypF3Reach.isRetM63]
theorem gep_n56 (a : Z) (pr : _) : ∃ a',
    Vellvm.Semantics.Operations.Gep.eval_gep gep_no_flags (DTYPE_Base (DTYPE_I 8)) (DVALUE_Base (DVALUE_Pointer (a, pr)))
      [dvN56] = raise_ret (DVALUE_Base (DVALUE_Pointer (a', pr))) ∧ a'.toInt = a.toInt - 56 := by
  rw [Equiv.Ops.eval_gep_noflags]
  have h := n56_steps
  revert h
  generalize Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Base (DTYPE_I 8)) [dvN56] = r
  intro h
  match r, h with
  | raise_ret (some [(k, sz)]), h =>
    simp only [stepsN56, beq_iff_eq] at h
    refine ⟨_, rfl, ?_⟩
    show (a + _).toInt = _
    rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt]
    simp [Equiv.Ops.vsum, h]; omega

/-- **`%z = getelementptr i8, ptr %q, i64 -56`**: `%q`'s address minus 56, `%q`'s provenance. -/
theorem gepZ_step (F : FTab) (md : List (metadata dtyp)) (va : Option _) (s : FusedS)
    (a : Z) (pr : _) (hx : Maps.lookup qId (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, pr)))) :
    ∃ a', a'.toInt = a.toInt - 56 ∧
      RunsTo F (denote_instr (gepZ md) va) s ()
        (withLocals s (Maps.add zId (DVALUE_Base (DVALUE_Pointer (a', pr))) (locals s))) := by
  obtain ⟨a', hg, ha'⟩ := gep_n56 a pr
  refine ⟨a', ha', ?_⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, RunHypF3Reach.denote_exp'_gep, bind_bind]
  refine (VRun_atom r (some ptrT) (EXP_Ident (ID_Local qId)) _ s _ hx).trans ?_
  simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_atom r _ _ _ s _ (atom_n56 _)).trans ?_
  rw [hg, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

theorem isFree_freeE : GlueF4.isFreeExp freeE = true := by decide +kernel

theorem headFree_freeI (x : VPos) (n : int_ast) (y : raw_id) (m : List (metadata dtyp)) (c : code dtyp)
    (hc : x.top.code = freeI n y m :: c) : GlueF4.headFree x = some (ptrT, EXP_Ident (ID_Local y)) := by
  unfold GlueF4.headFree; rw [hc]; simp only [isFree_freeE, ite_true]

theorem zId_ne_qId : zId ≠ qId := by decide +kernel
theorem vId_ne_qId : vId ≠ qId := by decide +kernel

/-! ## `free0_q.ll`: the mutation -/

set_option maxRecDepth 10000 in
theorem free0_q_code : ∃ m1 m2 mS mG mF c, free0_qB0.blk_code =
    mallocI8 pId m1 :: mallocI8 qId m2 :: storeQ7 mS :: gepZ mG :: freeI 1 zId mF :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨_, _, _, _, _, _, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

set_option maxRecDepth 100000 in
/-- **Mutation** (arm 4, `BadAddrObsFree`): on Vellvm's run of
`free0_q.ll`, `call void @free(ptr %z)` is reached with `%z = %q - 56`. The freed pointer has the
provenance of `%q`'s `malloc(8)` block, logged at its Vellvm base, and its address is that base
minus 56, not the base. The free arm fires at every `S` that holds the block. -/
theorem free0_q_reach_addrObs : ∃ F x aid, Reach6 free0_qP F x ∧
    (∃ base, x.log aid = some (mLog base)) ∧ ∀ S : N → Prop, S aid → BadAddrObs S F x := by
  obtain ⟨hdf, hfind, hargs, -⟩ := free0_q_facts
  obtain ⟨m1, m2, mS, mG, mF, c, hcode, hm1, hm2⟩ := free0_q_code
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry free0_qP free0_qM free0_qDf free0_qB0
    modF4_free0_q (by rw [lower_free0_q]; decide +kernel) (by rw [lower_free0_q]; decide +kernel)
    (by rw [lower_free0_q]; decide +kernel) (by rw [lower_free0_q]; decide +kernel)
    (by rw [lower_free0_q, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold free0_qDf free0_qV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: storeQ7 mS :: gepZ mG :: freeI 1 zId mF :: c := by
    rw [hx, hcode]
  have st1 := vstep6_malloc8 (lower free0_qP) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: storeQ7 mS :: gepZ mG :: freeI 1 zId mF :: c)
  have st2 := vstep6_malloc8 (lower free0_qP) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (storeQ7 mS :: gepZ mG :: freeI 1 zId mF :: c)
  have hq2 : Maps.lookup qId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x1.st, some [np8 x1.st]))) :=
    lookup_malloc8 _ _
  have hlog : x2.log (np8 x1.st) = some (mLog (nk8 x1.st)) := by
    show (if _ = _ then _ else _) = _
    simp only [↓reduceIte]
  have hR2 : Reach6 free0_qP F x2 := Reach6.steps hR (.step st1 (.step st2 (.refl _)))
  have hs2 : Equiv.Ops.memV x2.st.1 = Equiv.Ops.memV (malloc8St x1.st qId).1 := rfl
  have hc2 : x2.top.code = storeQ7 mS :: gepZ mG :: freeI 1 zId mF :: c := rfl
  have hrS0 : RunsTo F (denote_instr (storeQ7 mS) x2.top.va) x2.st () (mem7 x2.st.1 (nk8 x1.st) (np8 x1.st), x2.st.2) :=
    storeQ7_step F mS x2.top.va x1.st x2.st hs2 hq2
  clear_value x2
  generalize x1.st = st1 at hq2 hlog hrS0
  generalize nk8 st1 = base at hq2 hlog hrS0
  generalize np8 st1 = aid at hq2 hlog hrS0 ⊢
  obtain ⟨top, cs, s, log⟩ := x2
  -- the store
  have hrS : RunsTo F (denote_instr (storeQ7 mS) top.va) s () (mem7 s.1 base aid, s.2) := hrS0
  let s3 : FusedS := (mem7 s.1 base aid, s.2)
  have st3 := vstep6_instr (q := lower free0_qP) top _ (gepZ mG :: freeI 1 zId mF :: c) cs s s3
    log log hc2 rfl hrS rfl ⟨rfl, rfl⟩ rfl
  -- the gep
  have hq3 : Maps.lookup qId (locals s3) = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) := hq2
  have hG := gepZ_step F mG top.va s3 base (some [aid]) hq3
  obtain ⟨a', h⟩ := hG
  have ha' := h.1
  have hrG : RunsTo F (denote_instr (gepZ mG) top.va) s3 ()
      (withLocals s3 (Maps.add zId (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) (locals s3))) := h.2
  let s4 := withLocals s3 (Maps.add zId (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) (locals s3))
  have st4 := vstep6_instr (q := lower free0_qP) { top with code := gepZ mG :: freeI 1 zId mF :: c } _
    (freeI 1 zId mF :: c) cs s3 s4 log log rfl rfl hrG rfl ⟨rfl, rfl⟩ rfl
  let x4 : VPos := ⟨{ top with code := freeI 1 zId mF :: c }, cs, s4, log⟩
  have hR4 : Reach6 free0_qP F x4 :=
    Reach6.steps hR2 (.step st3 (.step st4 (.refl _)))
  refine ⟨F, x4, aid, hR4, ⟨_, hlog⟩, fun S hS => .inr (.inr (.inr
    ⟨ptrT, EXP_Ident (ID_Local zId), (a', some [aid]), aid, headFree_freeI x4 1 zId mF c rfl,
      fun r _ k => VRun_atom r _ _ k _ _ (Equiv.Sim.RMLaw.lookup_add_eq _ _ _), ?_,
      by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hS⟩))⟩
  intro le hl heq
  rw [hlog] at hl; cases hl
  have := congrArg Z.toInt heq
  simp only at this
  omega

/-! ## `free0_ctl.ll`: the control -/

set_option maxRecDepth 10000 in
theorem free0_ctl_code : ∃ m1 m2 mS mL mF c, free0_ctlB0.blk_code =
    mallocI8 pId m1 :: mallocI8 qId m2 :: storeQ7 mS :: loadV mL :: freeI 1 qId mF :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none ∧ Equiv.Corr.loadMdNone mL = true := by
  refine ⟨_, _, _, _, _, _, rfl, ?_, ?_, ?_⟩ <;> with_unfolding_all rfl

set_option maxRecDepth 100000 in
/-- **Control** (arm 4): on Vellvm's run of `free0_ctl.ll`,
`call void @free(ptr %q)` is reached after the store and the load. The freed pointer is `%q`'s
`malloc(8)` block at its logged base, so `BadAddrObsFree` fails there at every `S`, in particular
at any `S` holding the block. Both sides return `i32 7`. -/
theorem free0_ctl_free_not_addrObsFree : ∃ F x aid, Reach6 free0_ctlP F x ∧
    GlueF4.headFree x = some (ptrT, EXP_Ident (ID_Local qId)) ∧
    (∃ base, x.log aid = some (mLog base) ∧
      EvalTo F (some ptrT) (EXP_Ident (ID_Local qId)) x.st (DVALUE_Base (DVALUE_Pointer (base, some [aid])))) ∧
    ∀ S : N → Prop, ¬ BadAddrObsFree S F x := by
  obtain ⟨hdf, hfind, hargs, -⟩ := free0_ctl_facts
  obtain ⟨m1, m2, mS, mL, mF, c, hcode, hm1, hm2, hmL⟩ := free0_ctl_code
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry free0_ctlP free0_ctlM free0_ctlDf free0_ctlB0
    modF4_free0_ctl (by rw [lower_free0_ctl]; decide +kernel) (by rw [lower_free0_ctl]; decide +kernel)
    (by rw [lower_free0_ctl]; decide +kernel) (by rw [lower_free0_ctl]; decide +kernel)
    (by rw [lower_free0_ctl, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold free0_ctlDf free0_ctlV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: storeQ7 mS :: loadV mL :: freeI 1 qId mF :: c := by
    rw [hx, hcode]
  have st1 := vstep6_malloc8 (lower free0_ctlP) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: storeQ7 mS :: loadV mL :: freeI 1 qId mF :: c)
  have st2 := vstep6_malloc8 (lower free0_ctlP) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (storeQ7 mS :: loadV mL :: freeI 1 qId mF :: c)
  have hq2 : Maps.lookup qId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x1.st, some [np8 x1.st]))) :=
    lookup_malloc8 _ _
  have hd : (8:Int) ∣ (nk8 x1.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  have hlog : x2.log (np8 x1.st) = some (mLog (nk8 x1.st)) := by
    show (if _ = _ then _ else _) = _
    simp only [↓reduceIte]
  have hR2 : Reach6 free0_ctlP F x2 := Reach6.steps hR (.step st1 (.step st2 (.refl _)))
  have hc2 : x2.top.code = storeQ7 mS :: loadV mL :: freeI 1 qId mF :: c := rfl
  have hrS0 : RunsTo F (denote_instr (storeQ7 mS) x2.top.va) x2.st () (mem7 x2.st.1 (nk8 x1.st) (np8 x1.st), x2.st.2) :=
    storeQ7_step F mS x2.top.va x1.st x2.st rfl hq2
  clear_value x2
  generalize x1.st = st1 at hq2 hlog hrS0 hd
  generalize nk8 st1 = base at hq2 hlog hrS0 hd
  generalize np8 st1 = aid at hq2 hlog hrS0 ⊢
  obtain ⟨top, cs, s, log⟩ := x2
  -- the store
  have hrS : RunsTo F (denote_instr (storeQ7 mS) top.va) s () (mem7 s.1 base aid, s.2) := hrS0
  let σ3 := mem7 s.1 base aid
  let s3 : FusedS := (σ3, s.2)
  have st3 := vstep6_instr (q := lower free0_ctlP) top _ (loadV mL :: freeI 1 qId mF :: c) cs s s3
    log log hc2 rfl hrS rfl ⟨rfl, rfl⟩ rfl
  -- the load
  have hq3 : Maps.lookup qId (locals s3) = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) := hq2
  have hrL : RunsTo F (denote_instr (loadV mL) top.va) s3 () (withLocals (σ3, s3.2) (Maps.add vId (vI 7) (locals s3))) :=
    Equiv.Whole.RunHypF3frExamples.load_step F vId i32 ptrT (EXP_Ident (ID_Local qId)) [al4] mL
      top.va s3 _ (vI 7) σ3 hmL hq3 (hal4 _ _ (Int.dvd_trans ⟨2, rfl⟩ hd) _) (load7 _ _ _)
  let s4 := withLocals (σ3, s3.2) (Maps.add vId (vI 7) (locals s3))
  have st4 := vstep6_instr (q := lower free0_ctlP) { top with code := loadV mL :: freeI 1 qId mF :: c } _
    (freeI 1 qId mF :: c) cs s3 s4 log log rfl rfl hrL rfl ⟨rfl, rfl⟩ rfl
  let x4 : VPos := ⟨{ top with code := freeI 1 qId mF :: c }, cs, s4, log⟩
  have hR4 : Reach6 free0_ctlP F x4 :=
    Reach6.steps hR2 (.step st3 (.step st4 (.refl _)))
  have hq4 : Maps.lookup qId (locals x4.st) = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) := by
    show Maps.lookup qId (Maps.add vId _ (locals s3)) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ vId_ne_qId]; exact hq3
  have hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local qId)) x4.st
      (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) :=
    fun r _ k => VRun_atom r _ _ k _ _ hq4
  have hhf := headFree_freeI x4 1 qId mF c rfl
  refine ⟨F, x4, aid, hR4, hhf, ⟨_, hlog, hev⟩, fun S => ?_⟩
  rintro ⟨t, e, a, aid', hh, hv, hne, hp, -⟩
  rw [hhf] at hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hv
  injection this with this
  injection this with this
  subst this
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨-, rfl⟩ := hp
  exact hne _ hlog rfl

end Equiv.Whole.AARelocSinkF6

/-! ## `exact.ll` and `icmp_adj.ll`: the head arm -/

namespace Equiv.Whole.AARelocSinkF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
open Equiv.Whole.AASinkExamples (mLog mallocPos vstep6_malloc8 lookup_malloc8 lookup_malloc8_ne np8_malloc8
  p2i aId p2i_addrObs)
open Equiv.Whole.AARelocWitnessF6 Equiv.Whole.AARelocWitnessF6Adm
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option maxRecDepth 10000 in
theorem exact_code : ∃ m1 m2 m3 c, exactB0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: p2i aId qId m3 :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨_, _, _, _, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

set_option maxRecDepth 100000 in
/-- **Mutation** (arm 1 `BadAddrObsHead`, the `ptrtoint` → `lshr exact` class): on Vellvm's run of
`exact.ll`, `%a = ptrtoint ptr %q` is reached and reads the address of the
second `malloc(8)` block. The address never reaches the return value: `lshr exact %a, 4` is poison
iff the base is not 16-aligned, and the branch on `icmp eq (shl s 4), %a` is UB in Vellvm (base
8 mod 16) and `ret 1` in LLVM2Lean. The sink fires at the `ptrtoint` itself, at every `S` that
holds the block, so a premise on returned or printed values alone would miss this program. -/
theorem exact_reach_addrObs : ∃ F x aid, Reach6 exactP F x ∧
    (∃ base, x.log aid = some (mLog base)) ∧ ∀ S : N → Prop, S aid → BadAddrObs S F x := by
  obtain ⟨hdf, hfind, hargs, -⟩ := exact_facts
  obtain ⟨m1, m2, m3, c, hcode, hm1, hm2⟩ := exact_code
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry exactP exactM exactDf exactB0
    modF4_exact (by rw [lower_exact]; decide +kernel) (by rw [lower_exact]; decide +kernel)
    (by rw [lower_exact]; decide +kernel) (by rw [lower_exact]; decide +kernel)
    (by rw [lower_exact, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold exactDf exactV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: p2i aId qId m3 :: c := by rw [hx, hcode]
  have st1 := vstep6_malloc8 (lower exactP) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: p2i aId qId m3 :: c)
  have st2 := vstep6_malloc8 (lower exactP) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (p2i aId qId m3 :: c)
  refine ⟨F, x2, np8 x1.st, Reach6.steps hR (.step st1 (.step st2 (.refl _))), ⟨nk8 x1.st, ?_⟩, fun S hS =>
    p2i_addrObs F x2 aId qId m3 c rfl _ _ (lookup_malloc8 _ _) hS⟩
  show (if _ = _ then _ else _) = _
  simp only [↓reduceIte]

end Equiv.Whole.AARelocSinkF6

/-! ## `icmp_adj.ll`: the pointer-`icmp` mutation -/

namespace Equiv.Whole.AARelocSinkF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
open Equiv.Whole.AASinkExamples (mLog mallocPos vstep6_malloc8 lookup_malloc8 lookup_malloc8_ne np8_malloc8)
open Equiv.Whole.AARelocWitnessF6 Equiv.Whole.AARelocWitnessF6Adm
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

abbrev eId : raw_id := Name (string% "e")
abbrev cId : raw_id := Name (string% "c")
/-- `8`. -/
abbrev n8 : int_syntax := Number.IntDecimal (Decimal.Pos (Decimal.D8 Decimal.Nil))
/-- `%e = getelementptr i8, ptr %p, i64 8`. -/
abbrev gepE (m : List (metadata dtyp)) : VInstrT :=
  ((IId eId, INSTR_Op (OP_GetElementPtr gep_no_flags (DTYPE_Base (DTYPE_I 8)) (ptrT, EXP_Ident (ID_Local pId))
    [(DTYPE_Base (DTYPE_I 64), EXP_Integer n8)])), m)
/-- `%c = icmp eq ptr %q, %e`. -/
abbrev icmpQE (m : List (metadata dtyp)) : VInstrT :=
  ((IId cId, INSTR_Op (OP_ICmp false icmp.Eq ptrT (EXP_Ident (ID_Local qId)) (EXP_Ident (ID_Local eId)))), m)

open Vellvm.Semantics.Operations.Gep (gep_steps) in
def stepsN8 : EOUP (List (Z × Z)) → Bool
  | raise_ret (some [(k, sz)]) => k.toInt * sz.toInt == 8
  | _ => false
def dvN8 : dvalue :=
  match Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n8 with
  | raise_ret v => v
  | _ => DVALUE_Base DVALUE_Poison
theorem n8_ret : RunHypF3Reach.isRetM63 (Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n8) = true := by
  decide +kernel
theorem n8_steps : stepsN8 (Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Base (DTYPE_I 8)) [dvN8]) = true := by
  decide +kernel
theorem atom_n8 (l : _) : atomVal l (some (DTYPE_Base (DTYPE_I 64))) (EXP_Integer n8) = some dvN8 := by
  have h := n8_ret
  show (match Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n8 with
      | raise_ret v => some v
      | _ => none) = some dvN8
  unfold dvN8
  revert h
  generalize Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) n8 = r
  cases r <;> simp [RunHypF3Reach.isRetM63]
theorem gep_n8 (a : Z) (pr : _) : ∃ a',
    Vellvm.Semantics.Operations.Gep.eval_gep gep_no_flags (DTYPE_Base (DTYPE_I 8)) (DVALUE_Base (DVALUE_Pointer (a, pr)))
      [dvN8] = raise_ret (DVALUE_Base (DVALUE_Pointer (a', pr))) ∧ a'.toInt = a.toInt + 8 := by
  rw [Equiv.Ops.eval_gep_noflags]
  have h := n8_steps
  revert h
  generalize Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Base (DTYPE_I 8)) [dvN8] = r
  intro h
  match r, h with
  | raise_ret (some [(k, sz)]), h =>
    simp only [stepsN8, beq_iff_eq] at h
    refine ⟨_, rfl, ?_⟩
    show (a + _).toInt = _
    rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt]
    simp [Equiv.Ops.vsum, h]

/-- **`%e = getelementptr i8, ptr %p, i64 8`**: `%p`'s address plus 8, `%p`'s provenance. -/
theorem gepE_step (F : FTab) (md : List (metadata dtyp)) (va : Option _) (s : FusedS)
    (a : Z) (pr : _) (hx : Maps.lookup pId (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, pr)))) :
    ∃ a', a'.toInt = a.toInt + 8 ∧
      RunsTo F (denote_instr (gepE md) va) s ()
        (withLocals s (Maps.add eId (DVALUE_Base (DVALUE_Pointer (a', pr))) (locals s))) := by
  obtain ⟨a', hg, ha'⟩ := gep_n8 a pr
  refine ⟨a', ha', ?_⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, RunHypF3Reach.denote_exp'_gep, bind_bind]
  refine (VRun_atom r (some ptrT) (EXP_Ident (ID_Local pId)) _ s _ hx).trans ?_
  simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_atom r _ _ _ s _ (atom_n8 _)).trans ?_
  rw [hg, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

theorem eId_ne_qId : eId ≠ qId := by decide +kernel

set_option maxRecDepth 10000 in
theorem icmp_adj_code : ∃ m1 m2 mG mC c, icmp_adjB0.blk_code =
    mallocI8 pId m1 :: mallocI8 qId m2 :: gepE mG :: icmpQE mC :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨_, _, _, _, _, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

set_option maxRecDepth 100000 in
/-- **Mutation** (arm 1 `BadAddrObsHead`, pointer `icmp`; `icmp_adj.ll`): on Vellvm's run,
`%c = icmp eq ptr %q, %e` is reached, with `%e = %p + 8`. Its first
operand `%q` has the provenance of the second `malloc(8)` block, logged at its Vellvm base. Vellvm
places the two blocks 8 bytes apart and returns `1`; LLVM2Lean places `%q` elsewhere and returns `0`.
The sink fires at the `icmp`, at every `S` that holds `%q`'s block. -/
theorem icmp_adj_reach_addrObs : ∃ F x aid, Reach6 icmp_adjP F x ∧
    (∃ base, x.log aid = some (mLog base)) ∧ ∀ S : N → Prop, S aid → BadAddrObs S F x := by
  obtain ⟨hdf, hfind, hargs, -⟩ := icmp_adj_facts
  obtain ⟨m1, m2, mG, mC, c, hcode, hm1, hm2⟩ := icmp_adj_code
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry icmp_adjP icmp_adjM icmp_adjDf icmp_adjB0
    modF4_icmp_adj (by rw [lower_icmp_adj]; decide +kernel) (by rw [lower_icmp_adj]; decide +kernel)
    (by rw [lower_icmp_adj]; decide +kernel) (by rw [lower_icmp_adj]; decide +kernel)
    (by rw [lower_icmp_adj, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold icmp_adjDf icmp_adjV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: gepE mG :: icmpQE mC :: c := by
    rw [hx, hcode]
  have st1 := vstep6_malloc8 (lower icmp_adjP) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: gepE mG :: icmpQE mC :: c)
  have st2 := vstep6_malloc8 (lower icmp_adjP) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (gepE mG :: icmpQE mC :: c)
  have hq2 : Maps.lookup qId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x1.st, some [np8 x1.st]))) :=
    lookup_malloc8 _ _
  have hp2 : Maps.lookup pId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x.st, some [np8 x.st]))) := by
    show Maps.lookup pId (locals (malloc8St x1.st qId)) = _
    rw [lookup_malloc8_ne _ _ _ (by decide +kernel)]
    exact lookup_malloc8 _ _
  have hlog : x2.log (np8 x1.st) = some (mLog (nk8 x1.st)) := by
    show (if _ = _ then _ else _) = _
    simp only [↓reduceIte]
  have hR2 : Reach6 icmp_adjP F x2 := Reach6.steps hR (.step st1 (.step st2 (.refl _)))
  have hc2 : x2.top.code = gepE mG :: icmpQE mC :: c := rfl
  clear_value x2
  generalize x1.st = st1 at hq2 hlog
  generalize nk8 st1 = base at hq2 hlog
  generalize np8 st1 = aid at hq2 hlog ⊢
  generalize nk8 x.st = bp at hp2
  generalize np8 x.st = ap at hp2
  obtain ⟨top, cs, s, log⟩ := x2
  have hG := gepE_step F mG top.va s bp (some [ap]) hp2
  obtain ⟨a', h⟩ := hG
  have hrG : RunsTo F (denote_instr (gepE mG) top.va) s ()
      (withLocals s (Maps.add eId (DVALUE_Base (DVALUE_Pointer (a', some [ap]))) (locals s))) := h.2
  let s3 := withLocals s (Maps.add eId (DVALUE_Base (DVALUE_Pointer (a', some [ap]))) (locals s))
  have st3 := vstep6_instr (q := lower icmp_adjP) top _ (icmpQE mC :: c) cs s s3
    log log hc2 rfl hrG rfl ⟨rfl, rfl⟩ rfl
  let x3 : VPos := ⟨{ top with code := icmpQE mC :: c }, cs, s3, log⟩
  have hR3 : Reach6 icmp_adjP F x3 := Reach6.steps hR2 (.step st3 (.refl _))
  have hq3 : Maps.lookup qId (locals s3) = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) := by
    show Maps.lookup qId (Maps.add eId _ (locals s)) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ eId_ne_qId]; exact hq2
  refine ⟨F, x3, aid, hR3, ⟨_, hlog⟩, fun S hS => .inl
    ⟨(ptrT, EXP_Ident (ID_Local qId)), _, base, aid, ?_,
      fun r _ k => VRun_atom r _ _ k _ _ hq3, by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hS,
      not_headICmpSelf_icmp (x := x3) rfl (fun h => eId_ne_qId (by cases h))⟩⟩
  show (ptrT, EXP_Ident (ID_Local qId)) ∈ headAddrObs x3
  simp [headAddrObs, x3]

end Equiv.Whole.AARelocSinkF6
