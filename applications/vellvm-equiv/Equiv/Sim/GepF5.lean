import Equiv.Sim.MemF5Helpers
import Equiv.Sim.InstrF4Mem

/-!
# F5's `getelementptr` helpers

`InstrF5.gep_sim5A` is `InstrF4Mem.gep_sim4A` at F5's memory types (`memTyD5`: F4's and `float`/
`double` leaves). The F3/F4 helpers it calls take `memTyD`/`memTyL`; this file proves their twins
at `memTyD5`/`memTyL5`, with the originals' proofs (a `float`/`double` leaf is a scalar: no `gep`
step goes into it, and its store size is positive):

* `allocSize_pos_of_memTyL5`, `fieldOffsetsFrom_ge5`, `memTyLL_get5`, `walkE_zero5`,
  `termsE_zero5` (InstrF3LoadGep.lean, section NF);
* `memTyDL_get5`, `steps_h_bound5`, `gep_steps_bound5` (GepSizeF3.lean);
* `gepOk_of_wf5` (InstrF3LoadGep.lean), `gep_core5` (InstrF4Mem.lean).

Each is its original with `memTyD`/`memTyL` replaced by the F5 predicate (and the
callees by their twins). `gep_sim5A4` is `gep_sim4A`'s proof at `memTyD5`;
`InstrF5.gep_sim5A` adds the count.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.InstrF4Mem
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomD4 isGlobalD)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg)
open FVM (Orc)
set_option autoImplicit false

namespace Equiv.Sim.GepF5

attribute [local instance] IPZ IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## All-zero `gep` terms at `memTyL5` (InstrF3LoadGep, section NF) -/

section NF
open LLVM2Lean.IR

/-- `memTyL_storeSize_pos` at F5. -/
theorem memTyL5_storeSize_pos {t : Ty} (h : Equiv.Corr.memTyL5 t = true) : 0 < t.storeSize := by
  have := Equiv.Sim.MemF5Helpers.memTyL5_bits_pos t h
  simp only [Ty.storeSize, LLVM2Lean.IR.Layout.storeSize]; omega

theorem allocSize_pos_of_memTyL5 {t : Ty} (h : Equiv.Corr.memTyL5 t = true) : 0 < t.allocSize := by
  have := memTyL5_storeSize_pos h
  have := LLVM2Lean.IR.le_alignTo t.layout.storeSize t.layout.align
  simp only [Ty.allocSize, Layout.allocSize, Ty.storeSize] at *; omega

theorem fieldOffsetsFrom_ge5 : ∀ (fs : List Ty) (off n o : Nat), Equiv.Corr.memTyL5L fs = true →
    (Ty.fieldOffsetsFrom false fs off)[n]? = some o → off + n ≤ o
  | [], _, _, _, _, h => by simp [Ty.fieldOffsetsFrom] at h
  | t :: ts, off, n, o, hm, h => by
    simp only [Equiv.Corr.memTyL5L, Bool.and_eq_true] at hm
    have hp := allocSize_pos_of_memTyL5 hm.1
    have ha := LLVM2Lean.IR.le_alignTo off (t.fieldAlign false)
    cases n with
    | zero => simp [Ty.fieldOffsetsFrom] at h; omega
    | succ n =>
      simp only [Ty.fieldOffsetsFrom, List.getElem?_cons_succ] at h
      have := fieldOffsetsFrom_ge5 ts _ n o hm.2 h
      omega

theorem memTyLL_get5 : ∀ (fs : List Ty) (n : Nat) (e : Ty), Equiv.Corr.memTyL5L fs = true →
    fs[n]? = some e → Equiv.Corr.memTyL5 e = true
  | [], _, _, _, h => by simp at h
  | t :: ts, n, e, hm, h => by
    simp only [Equiv.Corr.memTyL5L, Bool.and_eq_true] at hm
    cases n with
    | zero => simp at h; subst h; exact hm.1
    | succ n => exact memTyLL_get5 ts n e hm.2 (by simpa using h)

theorem walkE_zero5 : ∀ (t : Ty) (is ts : List Int), Equiv.Corr.memTyL5 t = true →
    Equiv.Ops.walkE t is = .ok ts → (∀ x ∈ ts, x = 0) → ∀ i ∈ is, i = 0
  | _, [], _, _, _, _ => by simp
  | t, i :: is, ts, hm, h, h0 => by
    match t, hm with
    | .arr n e, hm =>
      simp only [Equiv.Corr.memTyL5, Bool.and_eq_true] at hm
      simp only [Equiv.Ops.walkE] at h
      cases hw : Equiv.Ops.walkE e is with
      | error _ => rw [hw] at h; cases h
      | ok ts' =>
        rw [hw] at h; cases h
        have hp := allocSize_pos_of_memTyL5 hm.2
        have hi : i * e.allocSize = 0 := h0 _ (by simp)
        have : i = 0 := by
          rcases Int.mul_eq_zero.mp hi with h | h
          · exact h
          · omega
        intro j hj; simp at hj; rcases hj with rfl | hj
        · exact this
        · exact walkE_zero5 e is ts' hm.2 hw (fun x hx => h0 x (by simp [hx])) j hj
    | .vec n (.int w), hm =>
      simp only [Equiv.Corr.memTyL5, Bool.and_eq_true] at hm
      simp only [Equiv.Ops.walkE] at h
      cases hw : Equiv.Ops.walkE (.int w) is with
      | error _ => rw [hw] at h; cases h
      | ok ts' =>
        rw [hw] at h; cases h
        have hp := memTyL5_storeSize_pos (t := .int w) (by simpa [Equiv.Corr.memTyL5] using hm.2)
        have hi : i * (Ty.int w).storeSize = 0 := h0 _ (by simp)
        have : i = 0 := by
          rcases Int.mul_eq_zero.mp hi with h | h
          · exact h
          · omega
        intro j hj; simp at hj; rcases hj with rfl | hj
        · exact this
        · exact walkE_zero5 (.int w) is ts' (by simpa [Equiv.Corr.memTyL5] using hm.2) hw
            (fun x hx => h0 x (by simp [hx])) j hj
    | .struct false fs, hm =>
      simp only [Equiv.Corr.memTyL5, Bool.and_eq_true] at hm
      simp only [Equiv.Ops.walkE] at h
      rcases h1 : fs[i.toNat]? with _ | e <;> rcases h2 : (Ty.fieldOffsets false fs)[i.toNat]? with _ | o <;>
        simp only [h1, h2] at h
      · cases h
      · cases h
      · cases h
      by_cases hi0 : 0 ≤ i
      · simp only [hi0, ite_true] at h
        cases hw : Equiv.Ops.walkE e is with
        | error _ => rw [hw] at h; cases h
        | ok ts' =>
          rw [hw] at h; cases h
          have ho : (o : Int) = 0 := h0 _ (by simp)
          have hge := fieldOffsetsFrom_ge5 fs 0 i.toNat o hm.2 h2
          have : i = 0 := by omega
          intro j hj; simp at hj; rcases hj with rfl | hj
          · exact this
          · exact walkE_zero5 e is ts' (memTyLL_get5 fs _ e hm.2 h1) hw
              (fun x hx => h0 x (by simp [hx])) j hj
      · simp only [hi0, ite_false] at h; cases h
    | .int _, hm | .fp _, hm => simp [Equiv.Ops.walkE] at h
    | .struct true _, hm | .void, hm | .byte _, hm | .ptr _, hm =>
      simp [Equiv.Corr.memTyL5] at hm
    | .vec _ .void, hm | .vec _ (.byte _), hm | .vec _ (.fp _), hm | .vec _ (.ptr _), hm
    | .vec _ (.vec _ _), hm | .vec _ (.arr _ _), hm | .vec _ (.struct _ _), hm =>
      simp [Equiv.Corr.memTyL5] at hm

theorem termsE_zero5 {t : Ty} {is ts : List Int} (hm : Equiv.Corr.memTyL5 t = true)
    (h : Equiv.Ops.termsE t is = .ok ts) (h0 : ∀ x ∈ ts, x = 0) : is.all (· == 0) = true := by
  rw [List.all_eq_true]; intro i hi; simp only [beq_iff_eq]
  cases is with
  | nil => simp at hi
  | cons i0 is =>
    simp only [Equiv.Ops.termsE] at h
    cases hw : Equiv.Ops.walkE t is with
    | error _ => rw [hw] at h; cases h
    | ok ts' =>
      rw [hw] at h; cases h
      have hp := allocSize_pos_of_memTyL5 hm
      have hi0 : i0 * t.allocSize = 0 := h0 _ (by simp)
      have : i0 = 0 := by
        rcases Int.mul_eq_zero.mp hi0 with h | h
        · exact h
        · omega
      simp at hi; rcases hi with rfl | hi
      · exact this
      · exact walkE_zero5 t is ts' hm hw (fun x hx => h0 x (by simp [hx])) i hi
end NF

/-! ## The step bound at `memTyD5` (GepSizeF3) -/

section Bound
open Vellvm.Semantics.Implementations.Sizeof (Store_size_dtyp Dtyp_alignment)
open Vellvm.Semantics.Interfaces.Sizeof (alloc_size_dtyp store_size_dtyp pad_to)
open Vellvm.Semantics.Operations.Gep (gep_steps gep_steps_h gep_index)
open Equiv.Ops
open Equiv.Corr (memTyD5 memTyD5L gepSizeD)
open Equiv.Corr.GepSizeF3

theorem memTyDL_get5 : ∀ (ds : List dtyp) (n : Nat) (e : dtyp), memTyD5L ds = true → ds[n]? = some e →
    memTyD5 e = true
  | [], _, _, _, he => by simp at he
  | d :: ds, 0, e, h, he => by simp only [memTyD5L, Bool.and_eq_true] at h; simp at he; exact he ▸ h.1
  | d :: ds, n + 1, e, h, he => by
    simp only [memTyD5L, Bool.and_eq_true] at h; exact memTyDL_get5 ds n e h.2 (by simpa using he)

theorem steps_h_bound5 : ∀ (dt : dtyp) (vs : List dvalue), GepPathOk dt vs →
    memTyD5 dt = true → (Store_size_dtyp dt).toNat < 2 ^ 63 →
    ∀ steps, gep_steps_h dt vs = .raise_ret (some steps) → StepsBound steps := by
  intro dt vs hp
  induction hp with
  | nil dt =>
    intro _ _ steps h; rw [steps_h_nil] at h; cases h; intro s hs; cases hs
  | poison dt vs hix _ =>
    intro _ _ steps h; rw [steps_h_poison dt vs hix] at h; cases h
  | arr vec n e sz i vs hix hpe ih =>
    intro hd hs steps h
    obtain ⟨k, hk, hkv⟩ := gep_index_int sz i
    rw [steps_h_arr vec n e sz i vs hix k hk, eoup_map] at h
    split at h <;> try cases h
    rename_i steps' h'
    have hk' : -2 ^ 63 ≤ k.toInt ∧ k.toInt < 2 ^ 63 := hkv ▸ idx64_range _
    refine bound_cons hk' ?_
    cases vec
    · simp only [memTyD5, Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
      apply ih hd.2 _ steps' h'
      rw [store_arr] at hs
      have := store_le_alloc e
      have : (alloc_size_dtyp e).toNat ≤ n.toNat * (alloc_size_dtyp e).toNat :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd.1)
      omega
    · -- a vector's element is an integer: no further step
      have hb : ∃ b, e = .DTYPE_Base b := by
        unfold memTyD5 at hd; split at hd <;> simp_all
      obtain ⟨b, rfl⟩ := hb
      cases hpe with
      | nil => rw [steps_h_nil] at h'; cases h'; intro s hs; cases hs
      | poison _ _ _ hsh => rcases hsh with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | struct p dts i e vs hdt _ _ ih =>
    intro hd hs steps h
    obtain ⟨off, hoff⟩ := Equiv.Ops.gep_struct_field_some p dts _ e hdt
    rw [steps_h_struct32 p dts i vs off e hoff, eoup_map] at h
    split at h <;> try cases h
    rename_i steps' h'
    cases p
    · simp only [memTyD5, Bool.and_eq_true] at hd
      have hoff' := gep_struct_field_eq false dts _ e hdt
      rw [hoff] at hoff'; cases hoff'
      have h1 := field_end_le false dts _ e hdt
      have h2 := store_struct_ge dts
      have h3 := store_le_alloc e
      refine bound_cons ⟨?_, ?_⟩ (ih (memTyDL_get5 dts _ e hd.2 hdt) (by omega) steps' h')
      · rw [Equiv.Bridge.Num.Z_of_N_toInt]; omega
      · rw [Equiv.Bridge.Num.Z_of_N_toInt]; omega
    · simp [memTyD5] at hd

/-- **Step bound**: on a source type of F3 (`memTyD5`) whose store size is
below `2^63` (`gepSizeD`), every step of a `getelementptr` both sides walk (`GepOk`) has an index
in the signed 64-bit range. Array and vector steps carry the `i64`-truncated index (`gep_index`);
a struct step carries the field offset, which is at most the struct's store size. -/
theorem gep_steps_bound5 {dt : dtyp} {vs : List dvalue} {steps : List (Z × Z)}
    (hd : memTyD5 dt = true) (hs : gepSizeD dt = true) (hok : GepOk dt vs)
    (h : gep_steps dt vs = .raise_ret (some steps)) : StepsBound steps := by
  obtain ⟨v, vs', rfl, hv, hp⟩ := hok
  have hs' : (Store_size_dtyp dt).toNat < 2 ^ 63 := of_decide_eq_true hs
  rcases hv with ⟨sz, i, rfl⟩ | rfl
  · obtain ⟨k, hk, hkv⟩ := gep_index_int sz i
    rw [steps_int dt sz i vs' k hk, eoup_map] at h
    split at h <;> try cases h
    rename_i steps' h'
    exact bound_cons (hkv ▸ idx64_range _) (steps_h_bound5 dt vs' hp hd hs' steps' h')
  · rw [steps_poison] at h; cases h



end Bound

/-! ## `gepOk_of_wf` and `gep_core4` at `memTyD5` -/

section Block
variable [Who]

omit [Who] in
/-- **`gepOk_of_wf`** (formerly a named gap): LLVM2Lean's `shapeOk` (`Ty.gepPathOk` on the
constant field numbers) and the layouts agreeing (`LayoutAgree`) give Vellvm's `GepOk` on the index
values: the first index is an integer or poison (`GepIdxRel`), a struct index is an `i32` constant
below `2^31` naming a field (`fieldIdx_val`), an array or vector index is any integer or poison
(`gepPathOk_of_wf`). `hidx` (from `gep_idxs3`) gives the shape of a local index's value. -/
theorem gepOk_of_wf5 {m : Module} {sc : Equiv.Corr.Scope} {l : local_env} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {idxs : List (dtyp × exp dtyp)} {is : List (Nat × LLVM2Lean.IR.Opd)} {vs : List dvalue}
    {js : List ((w : Nat) × LLVM2Lean.IR.PVal w)}
    (hlay : Equiv.Ops.LayoutAgree dt t) (_hd : Equiv.Corr.memTyD5 dt = true)
    (hIs : Equiv.Corr.GepIdxsRel m sc idxs is)
    (hvs : idxs.mapM (fun (t, x) => atomVal3 l (some t) x) = some vs)
    (hidx : LLVM2Lean.IR.ListRel Equiv.Ops.GepIdxRel vs js)
    (hpath : t.gepPathOk ((is.drop 1).map (·.2.fieldIdx?)) = true) (hne : idxs ≠ []) :
    Equiv.Ops.GepOk dt vs := by
  cases hIs with
  | nil => exact absurd rfl hne
  | @cons sz e o es os _ hr =>
    simp only [List.mapM_cons, bind_pure_comp] at hvs
    cases hv1 : atomVal3 l (some (.DTYPE_Base (.DTYPE_I sz))) e with
    | none => simp [hv1] at hvs
    | some v =>
    cases hv2 : es.mapM (fun (t, x) => atomVal3 l (some t) x) with
    | none => simp [hv1, hv2] at hvs
    | some vs' =>
    simp [hv1, hv2] at hvs; subst hvs
    cases hidx with
    | cons hv hj =>
    refine ⟨v, vs', rfl, ?_, gepPathOk_of_wf hlay.1 hlay.2 hr hv2 hj (by simpa using hpath)⟩
    cases hv with
    | int sz' i => exact .inl ⟨sz', i, rfl⟩
    | poison => exact .inr rfl

section GB5
open Vellvm.Semantics.Operations.Gep (eval_gep gep_steps gep_offset)
open LLVM2Lean.IR (PPtr PVal Outcome)


/-- **The core of F4's `getelementptr`** (`gep_core3` with `AddrCase4`): on an address of `addr_opd4` and indices both sides
walk (`GepOk`), a `gep` `GepExcused` does not excuse gives related results (`ResultRel.Strict`),
and LLVM2Lean's pointer is never provenance-free. -/
theorem gep_core5 {μ : MemMap} {σ : VState} {s : St} {fl : gep_flags} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {a : dvalue} {w : PPtr} {vs : List dvalue} {js : List ((w : Nat) × PVal w)} (o : Orc)
    (hM : MemF3 μ σ s.mem) (hlay : Equiv.Ops.LayoutAgree dt t)
    (hidx : LLVM2Lean.IR.ListRel Equiv.Ops.GepIdxRel vs js) (hok : Equiv.Ops.GepOk dt vs)
    (hd : Equiv.Corr.memTyD5 dt = true)
    (hbnd : ∀ steps, Vellvm.Semantics.Operations.Gep.gep_steps dt vs = .raise_ret (some steps) →
      ∀ s ∈ steps, -2^63 ≤ s.1.toInt ∧ s.1.toInt < 2^63)
    (hc : AddrCase4 μ s.mem a w) (hne : ¬ GepExcused μ s.mem fl dt a vs) :
    Equiv.Ops.ResultRel.Strict μ.ι Equiv.Ops.ptrT (Vellvm.Semantics.Operations.Gep.eval_gep fl dt a vs)
      ((Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) s).map .ptr) ∧
    ∀ q, Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) s = .ok q →
      Equiv.Whole.RelF3.valNoprov (.ptr q) = false := by
  refine ⟨?_, fun q hq => ?_⟩
  rotate_left
  · 
    have hP : ProvOut (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) := by
      rcases hc with ⟨-, rfl⟩ | ⟨addr, -, rfl⟩ | ⟨addr, aid, b, base, -, -, rfl, -⟩
      · exact provOut_gep_poison _ _ _
      · exact provOut_gep _ _ _ _
      · exact provOut_gep _ _ _ _
    have := hP.2 o s q hq
    cases q with
    | noprov a r so st => exact (this a r so st rfl).elim
    | _ => rfl
  rcases gep_setup hlay hidx hok with ⟨hsn, hbn⟩ |
    ⟨steps, bits, hsteps, hb, hts, hus, hS4, hS6, hZimp⟩
  · rw [gep_poisonL' o s _ t js hbn w]
    rcases hc with ⟨rfl, -⟩ | ⟨addr, rfl, -⟩ | ⟨addr, aid, b, base, rfl, -⟩
    · simp only [eval_gep]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
    · rw [eval_gep_cases, hsn]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
    · rw [eval_gep_cases, hsn]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
  rcases hc with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hι, rfl, hlive⟩
  · rw [gep_poisonL o s _ t js bits _ _ hb hts hus]
    simp only [eval_gep]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
  · by_cases hz : (bits.map (·.1)).all (· == 0) = true
    · exact gep_allZero_strict o s μ.ι fl dt t _ _ (.nullBlock addr) vs js hidx steps bits hsteps hb hts hus
        hS4 hS6 (hZimp hz) hz
    by_cases hfl : (fl.gep_inbounds || fl.gep_nusw || fl.gep_nuw) = true
    · have hazV : (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0) = false := by
        rw [allZero_rel vs js bits hidx hb]; exact Bool.eq_false_iff.mpr hz
      by_cases hin : fl.gep_inbounds = true
      · have ha0 : addr.toInt = 0 := by
          refine Classical.byContradiction fun h0 => hne (.inr ⟨hin, hazV, addr, steps, rfl, h0, hsteps⟩)
        obtain rfl : addr = 0 := Equiv.Bridge.Num.Z_toInt_inj (by rw [ha0]; rfl)
        by_cases hnz : ∃ k sz, (k, sz) ∈ steps ∧ k.toInt * sz.toInt ≠ 0
        · have h := Equiv.Ops.gep_inbounds_null_poison o s μ.ι (Equiv.Corr.gepTr fl) hin dt t hlay (some [])
            vs js hidx hok steps hsteps hnz
          have e : Equiv.Ops.vflags (Equiv.Corr.gepTr fl) = fl := by cases fl; rfl
          rw [e] at h
          have e0 : (⟨0, BitVec.ofInt 64 (0 : Z).toInt, []⟩ : LLVM2Lean.IR.Ptr) = LLVM2Lean.IR.Ptr.null := rfl
          rw [e0, h.1, h.2]
          exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
        · refine absurd (termsE_zero5 (Equiv.Corr.tyRel_memTyL5 (Equiv.Bridge.toTy?_sound hlay.1) hd) hts
            (fun x hx => ?_)) hz
          simp only [List.mem_map] at hx
          obtain ⟨⟨k, sz⟩, hs, rfl⟩ := hx
          exact Classical.byContradiction fun h => hnz ⟨k, sz, hs, h⟩
      · exact gep_null_noinb_strict o s μ.ι fl (Bool.eq_false_iff.mpr hin) (by simpa [hin] using hfl)
          dt t addr vs js hidx steps bits hsteps hb hts hus hS4 (hbnd steps hsteps) (Bool.eq_false_iff.mpr hz)
    · obtain rfl : fl = Vellvm.Syntax.LLVMAst.gep_no_flags := by
        rcases fl with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all <;> rfl
      exact Equiv.Ops.gep_agree_strict o s μ.ι dt t hlay _ _ (.nullBlock addr) vs js hidx hok
  · by_cases hz : (bits.map (·.1)).all (· == 0) = true
    · exact gep_allZero_strict o s μ.ι fl dt t _ _ (.alloc addr aid b base hι) vs js hidx steps bits hsteps
        hb hts hus hS4 hS6 (hZimp hz) hz
    by_cases hfl : (fl.gep_inbounds || fl.gep_nusw || fl.gep_nuw) = true
    · obtain ⟨k, hk, -⟩ := hlive.meta hι
      have hbase := hM.vab.base aid b base k hι hk
      have hazV : (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0) = false := by
        rw [allZero_rel vs js bits hidx hb]; exact Bool.eq_false_iff.mpr hz
      have hin : Equiv.Whole.RunHypF3.gepInObject fl.gep_nuw (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
          (addr.toInt - base.toInt) k.size steps = true := by
        cases hg : Equiv.Whole.RunHypF3.gepInObject fl.gep_nuw (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
          (addr.toInt - base.toInt) k.size steps
        · exact (hne (.inl ⟨hfl, addr, aid, b, base, k, steps, rfl, hι, hk, hsteps, .inr hg⟩)).elim
        · rfl
      rw [hazV] at hin
      simp only [Equiv.Whole.RunHypF3.gepInObject, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hin
      obtain ⟨⟨⟨hoff1, hoff2⟩, hts'⟩, hus'⟩ := hin
      have hpart : ∀ j ≤ steps.length,
          0 ≤ addr.toInt - base.toInt + (Vellvm.Semantics.Operations.Gep.gep_offset (steps.take j)).toInt ∧
          addr.toInt - base.toInt + (Vellvm.Semantics.Operations.Gep.gep_offset (steps.take j)).toInt ≤ k.size := by
        intro j hj
        rw [Equiv.Ops.gep_offset_toInt, ← Equiv.Ops.tterm_take_sum]
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · simp only [List.take_zero, List.sum_nil, Int.add_zero]; exact ⟨hoff1, hoff2⟩
        · have hm := partialSums_take (steps.map Equiv.Ops.tterm) j hj1 (by simpa using hj)
          have := hts' _ hm
          simpa using this
      have hnuwIdx : (Equiv.Corr.gepTr fl).nuw = true → ∀ s ∈ steps, 0 ≤ s.1.toInt ∨ s.2.toInt ≠ 1 := by
        intro hnuw s0 hs0
        refine Classical.byContradiction fun hcon0 => ?_
        have hcon : s0.1.toInt < 0 ∧ s0.2.toInt = 1 := by
          simp only [not_or, Int.not_le, ne_eq, Decidable.not_not] at hcon0; exact hcon0
        have hu := hus'.resolve_left (by simp only [Equiv.Corr.gepTr] at hnuw; simp [hnuw])
        have hnn : ∀ y ∈ steps.map (fun (x : Z × Z) => x.1.toInt % 2 ^ 64 * x.2.toInt), 0 ≤ y := by
          intro y hy
          simp only [List.mem_map] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact Int.mul_nonneg (Int.emod_nonneg _ (by decide)) (hS6 x hx)
        obtain ⟨p, hp, hle⟩ := mem_le_psum _ hnn (s0.1.toInt % 2 ^ 64 * s0.2.toInt)
          (List.mem_map.mpr ⟨s0, hs0, rfl⟩)
        have h1 := hu p hp
        have hk0 := (hS4 s0 hs0).1
        rw [hcon.2, Int.mul_one] at hle
        have : s0.1.toInt % 2 ^ 64 = s0.1.toInt + 2 ^ 64 := by omega
        omega
      have := Equiv.Ops.gep_flags_in_object_memRel o s μ σ hM.inv.rel (Equiv.Corr.gepTr fl) dt t hlay addr aid b base hι
        k hk hbase ⟨hoff1, hoff2⟩ vs js hidx hok steps hsteps hpart hnuwIdx
      have e : Equiv.Ops.vflags (Equiv.Corr.gepTr fl) = fl := by cases fl; rfl
      rw [e] at this
      exact this
    · obtain rfl : fl = Vellvm.Syntax.LLVMAst.gep_no_flags := by
        rcases fl with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all <;> rfl
      exact Equiv.Ops.gep_agree_strict o s μ.ι dt t hlay _ _ (.alloc addr aid b base hι) vs js hidx hok


end GB5

/-- **`getelementptr` at F5** (`InstrF4Mem.gep_sim4A` at `memTyD5`, its proof with the helpers'
F5 twins). -/
theorem gep_sim5A4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {fl : gep_flags} {dt : dtyp} {e : exp dtyp}
    {idxs : List (dtyp × exp dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs) i)
    (hF : Equiv.Corr.memTyD5 dt = true ∧ atomD4 e = true ∧ idxs.isEmpty = false ∧
      idxs.all (fun (ti, j) => Equiv.Corr.intTyD ti && Equiv.Corr.atomD3 j) = true ∧
      Equiv.Corr.gepSizeD dt = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ []) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Op (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md)]
      [i] := by
  have hne : idxs ≠ [] := by rintro rfl; simp at hF
  cases hI with
  | @gep _ _ _ _ t p is ht hO hIs => ?_
  have hok : Equiv.Corr.memTyD5 dt = true ∧ atomD4 e = true ∧
      idxs.all (fun (ti, i) => Equiv.Corr.intTyD ti && Equiv.Corr.atomD3 i) = true :=
    ⟨hF.1, hF.2.1, hF.2.2.2.1⟩
  obtain ⟨hwo, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok () :=
    hwo (p, _) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hci : ∀ q ∈ is, LLVM2Lean.IR.Opd.check m Γ q.2 (.int q.1) = .ok () := fun q hq =>
    hwo _ (by simp only [LLVM2Lean.IR.Inst.opdTys, List.mem_cons, List.mem_map]; exact .inr ⟨q, hq, rfl⟩)
  have hsh' : t.sized = true ∧ t.gepPathOk ((is.drop 1).map (·.2.fieldIdx?)) = true := by
    simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
    exact ⟨hsh.1, by simpa [List.map_drop] using hsh.2.2⟩
  have hlay := Equiv.Sim.MemF5Helpers.layAgree_of5 ht hok.1 hsh'.1
  obtain ⟨av, w, hav, hpw, hcase, -⟩ := addr_opd4 o hE hO hok.2.1 hL hxa hG hgo hc
  obtain ⟨vs, js, hvs, hjs, hidx⟩ := gep_idxs3 hE hIs hok.2.2 hci
  have hgok := gepOk_of_wf5 hlay hok.1 hIs hvs hidx hsh'.2 hne
  by_cases hex : GepExcused μ s.mem fl dt av vs
  · exact excused4A_here hE hM hL hfr ⟨av, vs, hav, hvs, hex⟩
  obtain ⟨hrel, hnp⟩ := gep_core5 o hM hlay hidx hgok hok.1
    (fun _ h => gep_steps_bound5 hF.1 hF.2.2.2.2 hgok h) hcase hex
  have hV : ∀ {T : Type} (va : Option _) (kv : Unit → CFGtop T),
      ITree.bind (denote_code [((.IId x, .INSTR_Op (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md)] va) kv =
        ITree.bind (denote_instr ((.IId x, .INSTR_Op (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md) va)
          (fun _ => kv ()) := by
    intro T va kv
    rw [denote_code_cons, bind_bind]
    simp only [denote_code_nil, bind_ret_l]
  have hL2 := fun call tm rest =>
    blockStep_gep4 cfg m call f fn lb tm ρ rest (Equiv.Corr.gepTr fl) t p is w js o s hpw hjs
  generalize hR : Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) s = R at hrel hnp hL2
  generalize hGe : Vellvm.Semantics.Operations.Gep.eval_gep fl dt av vs = G at hrel
  cases R with
  | error e' =>
    simp only [Except.map] at hrel
    generalize hE' : (Except.error e' : Except LLVM2Lean.IR.Outcome Val) = E at hrel
    cases hrel with
    | ub msg why =>
      cases hE'
      refine .inr (.inl ⟨msg, why, s, ?_, ?_⟩)
      · intro T O r _hU _hI va kv st h1 h2 h3
        rw [hV va kv]
        exact VRun4_gep_ub r x fl dt e idxs md va _ st av vs msg (by rw [h2, h3]; exact hav)
          (by rw [h2]; exact hvs) hGe
      · intro call tm rest
        simp only [List.singleton_append]
        exact hL2 call tm rest
    | oom msg =>
      cases hE'
      exact absurd hGe (eval_gep_ne_oom fl dt av vs hgok msg)
    | val => cases hE'
  | ok q =>
    simp only [Except.map] at hrel
    generalize hE' : (Except.ok (Val.ptr q) : Except LLVM2Lean.IR.Outcome Val) = E at hrel
    cases hrel with
    | ub => cases hE'
    | oom => cases hE'
    | val v w' hval =>
      cases hE'
      have hE2 := Equiv.Sim.Instr.EnvRel.push hE hx Equiv.Bridge.TyRel.ptr hval
      refine .inl ⟨μ, Maps.add x v l, ρ.push (.ptr q), σ, s, MemMap.Le.refl _, ?_, hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [codeSlots, slotOf, Inst.resultTy] using hE2
      · exact hL.add (fun _ p hp => gep_ptrIn4 hcase hGe p hp) (hnp q rfl)
      · exact AllocaNew.refl _ _ _ _
      · exact AllocaFresh.single (fun _ _ h => by cases h)
      · exact CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩)
            (fun _ fr h b hb => ⟨fr, h, hb⟩)
      · intro fs fr h; exact ⟨fr, h⟩
      · exact LFrameStep.refl hfr
      · intro T O r va kv st h1 h2 h3
        rw [hV va kv]
        have := VRun4_gep_ok r x fl dt e idxs md va (fun _ => kv ()) st av v vs (by rw [h2, h3]; exact hav)
          (by rw [h2]; exact hvs) hGe
        rw [h2] at this
        subst h1
        exact this
      · intro call tm rest
        simp only [List.singleton_append]
        exact hL2 call tm rest
      · -- the new local's leaves carry the base's allocation (`eval_gep_prov`)
        refine CodeFrag4.add (fun _ addr' aid' hp => ?_)
        rcases hcase with ⟨rfl, -⟩ | ⟨a0, rfl, -⟩ | ⟨a0, aid0, b0, base0, rfl, -, -, -⟩
        · simp only [Vellvm.Semantics.Operations.Gep.eval_gep] at hGe; cases hGe; cases hp
        · rcases Equiv.Sim.InstrF3.eval_gep_prov hGe with rfl | ⟨a', rfl⟩
          · cases hp
          · cases hp
        · rcases Equiv.Sim.InstrF3.eval_gep_prov hGe with rfl | ⟨a', rfl⟩
          · cases hp
          · cases hp
            exact addr_leaf4 hO hxa hG hgo hav



end Block

end Equiv.Sim.GepF5
