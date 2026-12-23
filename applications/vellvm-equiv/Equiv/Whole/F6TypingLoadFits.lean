import Equiv.Whole.F6TypingOpFits
import Equiv.Whole.UBFreeF4VecPadOnlyMem

/-!
# A loaded value fits its type

`memBytes_fits`: Vellvm's deserialiser `memory_bytes_to_dvalue dbs dt` returns a value that fits
`dt` (`F6Typing.fitsD`) at every F5 register type (`Equiv.Corr.tyD5`), whatever the bytes are.
* a base read is `DVALUE_I`/`DVALUE_Float`/`DVALUE_Double`/`DVALUE_Pointer` at its own type, or
  `poison` (`absorb_pois`);
* a packed vector of non-byte-sized integers unpacks to `DVALUE_I` or `poison` elements
  (`packed_bits_to_dvalue`; `tyD5` has no `b` vector);
* an aggregate is `poison_of_dtyp`, or `canonicalize_agg` of fields/elements read at their own
  types (`OpFits.fits_canon_struct`, `OpFits.fits_canon_arr`, already on localsfit).

`load_fits` lifts this to Vellvm's memory handler, and `loadFitsLeaf` proves the leaf
`LoadFitsLeaf` (F6TypingLocalsFit.lean): F5's `instrOkD5` for the load (a reachable block's
instruction of the frame's definition, `Reach4.codeSuffix`) gives `memTyD5 t`, an `atomD5` address
and source-position metadata, and `load_run5` reads the run as the handler's read followed by the
write of the load's local.
-/

namespace Equiv.Whole.F6Typing

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.EOU

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

theorem fitsD_packed (m : positive) (bits : List memory_bit) :
    fitsD (DTYPE_Base (DTYPE_I m)) (packed_bits_to_dvalue (DTYPE_I m) m bits) = true := by
  unfold packed_bits_to_dvalue; simp only; split <;> rfl

theorem fitsDA_packed (m : positive) : ∀ (n : Nat) (bits : List memory_bit),
    fitsDA (DTYPE_Base (DTYPE_I m)) (packed_bits_to_elts (DTYPE_I m) m n bits) = true
  | 0, _ => rfl
  | n + 1, bits => by
    rw [packed_bits_to_elts]; simp only [fitsDA, Bool.and_eq_true]
    exact ⟨fitsD_packed m _, fitsDA_packed m n _⟩

theorem fitsD_base {dbs : List memory_byte} {b : dtyp_base} {x : dvalue_base}
    (ht : Equiv.Corr.tyD5 (DTYPE_Base b) = true) (h : memory_bytes_to_dvalue_base dbs b = raise_ret x) :
    fitsD (DTYPE_Base b) (DVALUE_Base x) = true := by
  cases b with
  | DTYPE_I sz =>
    simp only [memory_bytes_to_dvalue_base, absorb_pois, catch_pois] at h
    obtain ⟨y, -, hy⟩ := Equiv.Whole.RelF4.eou_bind_ret h
    cases y <;> cases hy <;> rfl
  | DTYPE_Pointer =>
    simp only [memory_bytes_to_dvalue_base, absorb_pois, catch_pois] at h
    obtain ⟨y, -, hy⟩ := Equiv.Whole.RelF4.eou_bind_ret h
    cases y <;> cases hy <;> rfl
  | DTYPE_FP fp =>
    cases fp <;> simp [Equiv.Corr.tyD5] at ht <;>
      simp only [memory_bytes_to_dvalue_base, absorb_pois, catch_pois] at h <;>
      (obtain ⟨y, -, hy⟩ := Equiv.Whole.RelF4.eou_bind_ret h; cases y <;> cases hy <;> rfl)
  | _ => simp [Equiv.Corr.tyD5] at ht

/-- **A deserialised value fits its type**, at every F5 register type. -/
theorem memBytes_fits_gen : ∀ (dbs : List memory_byte) (dt : dtyp), Equiv.Corr.tyD5 dt = true →
    ∀ v, memory_bytes_to_dvalue dbs dt = raise_ret v → fitsD dt v = true := by
  intro dbs dt
  induction dbs, dt using memory_bytes_to_dvalue.induct
    (motive1 := fun np pad off dts dbs => Equiv.Corr.tyD5L dts = true → ∀ vs,
      memory_bytes_to_dvalue.list_memory_bytes_to_dvalue np pad off dts dbs = raise_ret vs →
        fitsDL dts vs = true)
    (motive3 := fun np s t n off dbs => Equiv.Corr.tyD5 t = true → ∀ vs,
      memory_bytes_to_dvalue.array_elts_to_dvalue np s t n off dbs = raise_ret vs →
        fitsDA t vs = true)
    (motive4 := fun np s t ssz n off dbs => Equiv.Corr.tyD5 t = true → ∀ vs,
      memory_bytes_to_dvalue.array_elts_to_dvalue_go np s t ssz n off dbs = raise_ret vs →
        fitsDA t vs = true)
  with
  | case1 =>
    rename_i h; rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def] at h; cases h
    rfl
  | case2 np pad off dbs dt dts _ _ _ _ _ _ ihf ihr =>
    rename_i ht vs h
    simp only [Equiv.Corr.tyD5L, Bool.and_eq_true] at ht
    rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def] at h
    simp only at h
    obtain ⟨f, hf, h⟩ := Equiv.Whole.RelF4.eou_bind_ret h
    obtain ⟨r, hr, h⟩ := Equiv.Whole.RelF4.eou_bind_ret h
    cases h
    simp only [fitsDL, Bool.and_eq_true]
    refine ⟨?_, ihr ht.2 r hr⟩
    rcases Equiv.Whole.RelF4.ite_ret hf with rfl | hf
    · exact fitsD_poison _
    · exact ihf ht.1 f hf
  | case3 dbs b =>
    intro ht v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only at h
    cases hb : memory_bytes_to_dvalue_base (Vellvm.Utils.ListUtil.take (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Base b)) dbs) b with
    | raise_ret x =>
      rw [hb] at h; cases h
      exact fitsD_base ht hb
    | _ => rw [hb] at h; cases h
  | case4 dbs vec sz t off hps =>
    intro _ v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases h; exact fitsD_poison _
  | case5 dbs vec sz t off b rest tb m hpk hps =>
    intro ht v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps, hpk] at h
    cases h
    refine OpFits.fits_canon_arr (OpFits.fitsDA_iff.1 ?_)
    unfold packed_vector_type at hpk
    split at hpk
    · rename_i _ _ u heq
      cases heq
      cases u with
      | DTYPE_I m' =>
        simp only at hpk; split at hpk
        · cases hpk
        · cases hpk; exact fitsDA_packed _ _ _
      | DTYPE_B m' => simp [Equiv.Corr.tyD5] at ht
      | _ => cases hpk
    · cases hpk
  | case6 dbs vec sz t off b rest hpk _ hps ih =>
    intro ht v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps, hpk] at h
    obtain ⟨es, hes, h⟩ := Equiv.Whole.RelF4.eou_bind_ret h
    cases h
    exact OpFits.fits_canon_arr (OpFits.fitsDA_iff.1 (ih (tyD5_arr ht) es hes))
  | case7 dbs pk fs off hps =>
    intro _ v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases h; exact fitsD_poison _
  | case8 dbs pk fs off b rest _ hps ih =>
    intro ht v h
    have hts : Equiv.Corr.tyD5L fs = true := by
      cases pk
      · simpa [Equiv.Corr.tyD5] using ht
      · simp [Equiv.Corr.tyD5] at ht
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases hl : memory_bytes_to_dvalue.list_memory_bytes_to_dvalue off
        (if pk = true then none else some (Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment fs)) 0 fs dbs with
    | raise_ret es =>
      rw [hl] at h
      cases h
      exact OpFits.fits_canon_struct (ih hts es hl)
    | _ => rw [hl] at h; cases h
  | case9 np st t n off dbs _ ih =>
    rename_i ht vs h
    exact ih ht vs (by unfold memory_bytes_to_dvalue.array_elts_to_dvalue at h; exact h)
  | case10 =>
    rename_i h; rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def] at h; cases h
    rfl
  | case11 np st t ssz off dbs n ihe ihr =>
    rename_i ht vs h
    rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def] at h
    simp only at h
    obtain ⟨f, hf, h⟩ := Equiv.Whole.RelF4.eou_bind_ret h
    obtain ⟨r, hr, h⟩ := Equiv.Whole.RelF4.eou_bind_ret h
    cases h
    simp only [fitsDA, Bool.and_eq_true]
    refine ⟨?_, ihr ht r hr⟩
    rcases Equiv.Whole.RelF4.ite_ret hf with rfl | hf
    · exact fitsD_poison _
    · exact ihe ht f hf

/-- `memBytes_fits_gen` with implicit arguments. -/
theorem memBytes_fits {dbs : List memory_byte} {dt : dtyp} {v : dvalue}
    (ht : Equiv.Corr.tyD5 dt = true) (h : memory_bytes_to_dvalue dbs dt = raise_ret v) :
    fitsD dt v = true :=
  memBytes_fits_gen dbs dt ht v h

open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Interfaces.Memory in
/-- **A returning `load` gives a value that fits its type** (Vellvm's memory handler, at an F5
register type). -/
theorem load_fits {dt : dtyp} {a : dvalue} {σ σ' : Equiv.Bridge.VState} {v : dvalue}
    (ht : Equiv.Corr.tyD5 dt = true)
    (h : Equiv.Ops.runMemE (handle_memoryM (Load dt a)) σ = .raise_ret (σ', v)) :
    fitsD dt v = true := by
  simp only [handle_memoryM] at h
  split at h
  · simp only [read_dvalue, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind,
      Equiv.Ops.runMemE_lift] at h
    obtain ⟨⟨σ1, bs⟩, -, h⟩ := Equiv.Whole.RelF4.eou_bind_ret h
    cases hm : memory_bytes_to_dvalue bs dt with
    | raise_ret w =>
      rw [hm] at h; cases h
      exact memBytes_fits ht hm
    | _ => rw [hm] at h; cases h
  · cases h

open Vellvm.Syntax.LLVMAst Vellvm.Semantics.Denotation Vellvm.Semantics.LLVMEvents
  Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.InterpretationStack Equiv.Sim.VInstr
  Equiv.Whole.RunHypF3 in
/-- **A returning `load` at an F5 address atom**: `UBFreeF4VecPadOnly.MemStep.load_run` with
`atomD5` for `atomD4` (the address's run keeps the state, `KeepS.atom5`). -/
theorem load_run5 (F : FTab) (gl : List global_id) (id : raw_id) (t pt : dtyp) (p : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (s s' : FusedS)
    (hmd : Equiv.Corr.loadMdNone md = true) (hp : Equiv.Corr.atomD5 gl p = true)
    (hrun : RunsTo F (denote_instr ((IId id, INSTR_Load t (pt, p) anns), md) va) s () s') :
    ∃ a σ' v, Equiv.Ops.runMemE (handle_memoryM (Load t a)) s.1 = .raise_ret (σ', v) ∧
      s' = withLocals (σ', s.2) (Maps.add id v (locals s)) := by
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => ITree.Ret ())
  rw [Equiv.Sim.InstrF3.denote_instr_load id t pt p anns md va hmd, ITree.bind_bind] at h0
  obtain ⟨s1, a, h1, h2⟩ := Equiv.Whole.RelF4.vrun_bind_ret (by simpa only [VRunner, VRun_ret] using h0)
  cases Equiv.Whole.WalkLeafF5.KeepS.atom5 (mcfg_ctx F) gl pt p hp s s1 a h1
  change TauTo ((VRunner (mcfg_ctx F) Unit).run _ s) _ at h2
  refine ⟨a, ?_⟩
  rcases Equiv.Sim.InstrF3.assert_alignment_cases a anns (Equiv.Sim.InstrF3.loadAlignMsg md) with hal | hal <;>
    rw [hal, ITree.bind_bind] at h2
  · rw [VRun_EOU_ret] at h2
    simp only [VRunner] at h2
    rw [ITree.bind_bind, Equiv.Sim.InstrF3.load_eq, ITree.bind_vis, VRun_mem_bind,
      Equiv.Ops.memM_interp_eq_runMemE] at h2
    generalize hR : Equiv.Ops.runMemE (handle_memoryM (Load t a)) s.1 = R at h2
    cases R with
    | raise_ret r =>
      obtain ⟨σ', v⟩ := r
      simp only [EOU_to_itree, ITree.pure_eq, ITree.bind_ret_l, lwrite_eq, ITree.bind_vis] at h2
      have h3 := TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h2))
      rw [VRun_write] at h3
      simp only [VRun_ret] at h3
      have := TauTo.ret_ret (TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h3)))
      cases this
      exact ⟨σ', v, rfl, rfl⟩
    | _ =>
      simp only [EOU_to_itree, raise, raiseUB, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast',
        ITree.trigger, ITree.bind_vis, ITree.bind_bind] at h2
      exact (TauTo.not_vis_ret h2).elim
  · rw [VRun_EOU_ub] at h2
    simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, ITree.bind_vis] at h2
    exact (TauTo.not_vis_ret h2).elim

/-! ## The leaf `LoadFitsLeaf` -/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG Vellvm.Semantics.Denotation in
/-- **`LoadFitsLeaf`**. The load is an instruction
of a reachable block of the frame's definition, so F5's `instrOkD5` gives its type `memTyD5 t`
(hence `tyD5 t`), its address an `atomD5` atom and its metadata source positions only
(`loadMdNone`). The run is then the address's state-keeping evaluation, the alignment check, the
memory handler's read and the write of `id` (`UBFreeF4VecPadOnly.MemStep.load_run` at `atomD5`),
and `load_fits` gives the read value's fit. -/
theorem loadFitsLeaf : LoadFitsLeaf := by
  intro p m F x id t pt pe anns md c s' _ hp _ h6 hT hcode hrun
  have hD : Equiv.Corr.f5frD? false (Equiv.Corr.lower p) = true :=
    Equiv.Corr.lower_F5 p (hp.elim Equiv.Fragment.InF4.inF5 fun h => h)
  obtain ⟨d, hd, hbm, -, -, -⟩ := hT
  obtain ⟨b, pre, hb, hbc⟩ :=
    (Equiv.Whole.PrefixLockCodeSuffix.Reach4.codeSuffix (Equiv.Whole.F6.reach4_of_reach6 h6)).1
  rw [hbm, Equiv.Whole.CallGlue.findBlock_ocfg_map] at hb
  have hvb : b ∈ blks (df_instrs d) := List.mem_of_find?_eq_some hb
  have hi : ((IId id, INSTR_Load t (pt, pe) anns), md) ∈ b.blk_code := by rw [hbc, hcode]; simp
  obtain ⟨hok, hpos⟩ := Equiv.Whole.InF5Facts.instrOkD5_of_f5frD hD hd hvb hi
  simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hmt, -⟩, hat⟩, -⟩ := hok
  obtain ⟨a, σ', v, hR, rfl⟩ := load_run5 F _ id t pt pe anns md x.top.va x.st s'
    (Equiv.Whole.UBFreeF4VecPadOnly.MemStep.loadMdNone_of_posOnly md hpos) hat hrun
  exact ⟨v, load_fits (tyD5_of_memTyD5 t hmt) hR, rfl⟩

end Equiv.Whole.F6Typing
