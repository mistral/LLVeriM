import Equiv.Whole.RelF4
import Equiv.Whole.WalkSideF4
import Equiv.Sim.InstrF4Mem
import Equiv.Sim.NoFrag4Code
import Equiv.Ops.MemInvInitF4A
import Equiv.Whole.RelF3Lock
import Equiv.Ops.AddrsKeep
import Equiv.Whole.NoFragPres
import Equiv.Whole.OsKeep4

/-!
# One non-call code step of the walk, `walk_step4_instr'`

`RelF4.walk_step4_instr` (its statement, verbatim, as `walk_step4_instr'`; `RelF4` cannot import
the code-step files). The head instruction of `x`'s code is neither a user call nor an intrinsic
call, so it is an `alloca`, a `load`, a `store` or an operation (`InstRel`). The step:

* **dispatch** (`instr_sim4A`, proved): the head's `InstRel` case picks the code-step lemma, in the
  all-callee form `CodeSim4A` (`R_F4`'s `MidBlockF4` quantifies over every callee):
  `InstrF4Mem.load_sim4A`/`store_sim4A`/`gep_sim4A` (proved), `alloca_sim4` (proved), and
  `op_sim4` (proved: pointer-free operands are F3's operation, `op_sim4_ptrFree`; otherwise
  `select`/`extractvalue`/`insertvalue` with LocalsLive4's heap/global pointers and `@g` operands,
  `*_sim4_ptr`, as `op_sim3_ptr`);
* **premises** from `MidBlockF4`/`InvF4` (`WalkSideF4`): `LocalsLive4` (`instrLive4_of_liveF4`),
  `instrOkD4` (`instrOk_walk4`), `argv` unused (`argvFree_walk4`), SSA (`WalkSideF3.nodup_walk3`,
  read on the masked scope: `filterMap_mask_sublist`), the head's `InstRel` on the masked scope
  (`instRel_mask`, through `expInstRel_mask`), and the F4 address
  premises `GlobalOpd` (`globalOpd_walk4`, proved) and `NoFrag4` (`noFrag4_walk4`, proved from `InvF4`'s
  `NoFrag4` conjunct and the block relations' `addrs` conjunct);
* **the three outcomes**: UB on both sides (proved, `walk_step3`'s composition with `CodeSim4A`'s
  `globals st = genv` antecedent from `FramesV`); excused (`excusedI4_excusedV4`: the stack part proved by
  `excusedI3_bad4`; addresses through heap pointers are `excused4_heap` (proved),
  through `@g`/global pointers the named gap `excused4_global`); ok (`walk_ok4`, proved: `MidBlockF4`/`InvF4`
  rebuilt after the step, `walk_step3`'s ok branch with `LocalsLiveF4`'s heap/global clauses and
  `GlobalsLive4.mono`).
-/

namespace Equiv.Whole.RelF4

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L codeSlots slotOf CodeRel InstRel
  ExpInstRel)
open Equiv.Ops (MemInv PtrFragCanon)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.Scope (vblockOf)
open Equiv.Sim.InstrF3 (CodeSim3 NotArgv)
open Equiv.Sim.InstrF4Mem (CodeSim4A CodeOk4A NoFrag4 GlobalOpd)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Atoms -/

/-- An F4 atom at `ptr` related to an LLVM2Lean operand is an address atom of `InstrF4Mem`
(`LocalsLive4.atomD4`: an F3 atom or `@g`). -/
theorem atomD4_of_opdRel_ptr {m : Module} {sc : Equiv.Corr.Scope} {gl : List global_id}
    {e : exp dtyp} {o : LLVM2Lean.IR.Opd}
    (h : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e o)
    (_ha : Equiv.Corr.atomD4 gl e = true) : Equiv.Sim.LocalsLive4.atomD4 e = true := by
  cases h with
  | loc => rfl
  | const hc =>
    cases hc <;> rfl

/-- An operand at an integer type is an F3 atom (a local, or an integer, `undef`, `poison` or
`zeroinitializer` literal): a `getelementptr`'s indices. -/
theorem atomD3_of_opdRel_int {m : Module} {sc : Equiv.Corr.Scope} {sz : positive}
    {e : exp dtyp} {o : LLVM2Lean.IR.Opd}
    (h : Equiv.Corr.OpdRel m sc (.DTYPE_Base (.DTYPE_I sz)) e o) : Equiv.Corr.atomD3 e = true := by
  cases h with
  | loc => rfl
  | const hc =>
    cases hc <;> rfl

theorem gepIdxs_atomD3 {m : Module} {sc : Equiv.Corr.Scope} :
    ∀ {es : List (dtyp × exp dtyp)} {os : List (Nat × LLVM2Lean.IR.Opd)},
    Equiv.Corr.GepIdxsRel m sc es os →
    es.all (fun (ti, _) => Equiv.Corr.intTyD ti) = true →
    es.all (fun (ti, j) => Equiv.Corr.intTyD ti && Equiv.Corr.atomD3 j) = true
  | _, _, .nil, _ => rfl
  | _, _, .cons hO hR, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1, atomD3_of_opdRel_int hO⟩, gepIdxs_atomD3 hR h.2⟩

section
open Equiv.Corr

/-- `memTyD` on every written type of a homogeneous literal. -/
theorem memTyDL_of_all {de : dtyp} (hd : memTyD de = true) :
    ∀ {fs : List (dtyp × exp dtyp)}, (∀ x ∈ fs, x.1 = de) → memTyDL (fs.map Prod.fst) = true
  | [], _ => rfl
  | f :: fs, h => by
    simp only [List.map_cons, memTyDL, Bool.and_eq_true]
    exact ⟨h f (by simp) ▸ hd, memTyDL_of_all hd (fun x hx => h x (by simp [hx]))⟩

mutual
/-- No `@g` in a constant at a memory type (`ConstRel.global` is at `ptr`): `atomD4` is `atomD3`. -/
theorem atomD3_of_constRel4 {m} {gl : List global_id} : ∀ {dt e c}, ConstRel m dt e c →
    memTyD dt = true → atomD4 gl e = true → atomD3 e = true
  | _, _, _, .int, _, _ | _, _, _, .bool, _, _ | _, _, _, .null, _, _
  | _, _, _, .undef _, _, _ | _, _, _, .poison _, _, _ | _, _, _, .zero _ _, _, _ => by
      simp [atomD3, atomD]
  | _, _, _, .struct hdts hcs, hd, ha => by
      subst hdts
      simp only [atomD4, atomD3, memTyD, Bool.and_eq_true] at ha hd ⊢
      exact atomD3L_of_constsRel4 hcs hd.2 ha
  | _, _, _, .packedStruct _ _, hd, _ => by simp [memTyD] at hd
  | _, _, _, .array (de := de) _ hx _ _ hcs, hd, ha | _, _, _, .cstring (de := de) _ hx _ hcs, hd, ha => by
      simp only [atomD4, atomD3, memTyD, Bool.and_eq_true] at ha hd ⊢
      exact atomD3L_of_constsRel4 hcs (memTyDL_of_all hd.2 hx) ha
  | _, _, _, .vector (de := de) ht hx _ hcs, hd, ha => by
      have hde : memTyD de = true := by
        cases ht <;> simp_all [memTyD]
      simp only [atomD4, atomD3] at ha ⊢
      exact atomD3L_of_constsRel4 hcs (memTyDL_of_all hde hx) ha
  | _, _, _, .fp _ _, hd, _ | _, _, _, .func _ _, hd, _
  | _, _, _, .global _ _, hd, _ | _, _, _, .decl _ _ _, hd, _ => by simp [memTyD] at hd
  | _, _, _, .splat _ _ _ _, _, ha => by simp [atomD4, atomD] at ha
theorem atomD3L_of_constsRel4 {m} {gl : List global_id} : ∀ {fs cs}, ConstsRel m fs cs →
    memTyDL (fs.map Prod.fst) = true → atomD4L gl fs = true → atomD3L fs = true
  | _, _, .nil, _, _ => rfl
  | _, _, .cons h hs, hd, ha => by
      simp only [List.map_cons, memTyDL, atomD4L, atomD3L, Bool.and_eq_true] at hd ha ⊢
      exact ⟨⟨ha.1.1, atomD3_of_constRel4 h hd.1 ha.1.2⟩, atomD3L_of_constsRel4 hs hd.2 ha.2⟩
end

end

/-- A stored value of an F4 `store` is an F3 atom. Its type passes
`memTyD` (integers, arrays and structures of them; no `ptr`, `memTyOk 4`), and `@g` is related only
at `ptr` (`ConstRel.global`), so no `@g` occurs in it (by recursion on `ConstRel`/`ConstsRel`). -/
theorem atomD3_of_atomD4_memTy {m : Module} {sc : Equiv.Corr.Scope} {gl : List global_id}
    {dt : dtyp} {e : exp dtyp} {o : LLVM2Lean.IR.Opd}
    (h : Equiv.Corr.OpdRel m sc dt e o) (hd : Equiv.Corr.memTyD dt = true)
    (ha : Equiv.Corr.atomD4 gl e = true) : Equiv.Corr.atomD3 e = true := by
  cases h with
  | loc => rfl
  | const hc => exact atomD3_of_constRel4 hc hd ha

/-! ## The masked scope (D-0019) -/

/-- An operation that mentions no dead local keeps its relation on the
masked scope (`opdRel_mask`/`gepIdxsRel_mask` in each of `ExpInstRel`'s cases). -/
theorem expInstRel_mask {m : Module} {sc : Equiv.Corr.Scope} {dead : List local_id}
    {e : exp dtyp} {i : Inst}
    (hnm : ∀ x ∈ dead, Equiv.Corr.mentionsD x e = false) (h : ExpInstRel m sc e i) :
    ExpInstRel m (maskSc dead sc) e i := by
  have M := fun {dt e o} (h1 : ∀ x ∈ dead, Equiv.Corr.mentionsD x e = false) (h2 : Equiv.Corr.OpdRel m sc dt e o) =>
    opdRel_mask h1 h2
  cases h with
  | bin h1 h2 =>
    simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hnm
    exact .bin (M (fun x hx => (hnm x hx).1) h1) (M (fun x hx => (hnm x hx).2) h2)
  | icmp ht h1 h2 =>
    simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hnm
    exact .icmp ht (M (fun x hx => (hnm x hx).1) h1) (M (fun x hx => (hnm x hx).2) h2)
  | cast hc ht1 ht2 h1 =>
    exact .cast hc ht1 ht2 (M (fun x hx => by simpa [Equiv.Corr.mentionsD] using hnm x hx) h1)
  | select ht1 ht2 h1 h2 h3 =>
    simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hnm
    exact .select ht1 ht2 (M (fun x hx => (hnm x hx).1.1) h1) (M (fun x hx => (hnm x hx).1.2) h2)
      (M (fun x hx => (hnm x hx).2) h3)
  | freeze ht h1 => exact .freeze ht (M (fun x hx => by simpa [Equiv.Corr.mentionsD] using hnm x hx) h1)
  | vbin h1 h2 =>
    simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hnm
    exact .vbin (M (fun x hx => (hnm x hx).1) h1) (M (fun x hx => (hnm x hx).2) h2)
  | extractValue ht h1 hi =>
    exact .extractValue ht (M (fun x hx => by simpa [Equiv.Corr.mentionsD] using hnm x hx) h1) hi
  | insertValue ht1 ht2 h1 h2 hi =>
    simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hnm
    exact .insertValue ht1 ht2 (M (fun x hx => (hnm x hx).1) h1) (M (fun x hx => (hnm x hx).2) h2) hi
  | extractElement ht h1 h2 =>
    simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hnm
    exact .extractElement ht (M (fun x hx => (hnm x hx).1) h1) (M (fun x hx => (hnm x hx).2) h2)
  | insertElement ht1 ht2 h1 h2 h3 =>
    simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hnm
    exact .insertElement ht1 ht2 (M (fun x hx => (hnm x hx).1.1) h1)
      (M (fun x hx => (hnm x hx).1.2) h2) (M (fun x hx => (hnm x hx).2) h3)
  | shuffleVector ht h1 h2 hmk =>
    simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hnm
    exact .shuffleVector ht (M (fun x hx => (hnm x hx).1.1) h1) (M (fun x hx => (hnm x hx).1.2) h2) hmk
  | gep ht h1 hi =>
    simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hnm
    exact .gep ht (M (fun x hx => (hnm x hx).1) h1) (gepIdxsRel_mask (fun x hx => (hnm x hx).2) hi)
  | fbin h1 h2 h3 h4 h5 h6 =>
    simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hnm
    exact .fbin h1 h2 h3 h4 (M (fun x hx => (hnm x hx).1) h5) (M (fun x hx => (hnm x hx).2) h6)
  | fneg h1 h2 h3 => exact .fneg h1 h2 (M (fun x hx => by simpa [Equiv.Corr.mentionsD] using hnm x hx) h3)
  | fcmp h1 h2 h5 h6 =>
    simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hnm
    exact .fcmp h1 h2 (M (fun x hx => (hnm x hx).1) h5) (M (fun x hx => (hnm x hx).2) h6)
  | fpext h1 h2 => exact .fpext h1 (M (fun x hx => by simpa [Equiv.Corr.mentionsD] using hnm x hx) h2)
  | fptrunc h1 h2 h3 =>
    exact .fptrunc h1 h2 (M (fun x hx => by simpa [Equiv.Corr.mentionsD] using hnm x hx) h3)
  | fptoi h1 h2 h3 => exact .fptoi h1 h2 (M (fun x hx => by simpa [Equiv.Corr.mentionsD] using hnm x hx) h3)
  | itofp h1 h2 h3 => exact .itofp h1 h2 (M (fun x hx => by simpa [Equiv.Corr.mentionsD] using hnm x hx) h3)
  | bitcastF h1 h2 h3 h4 =>
    exact .bitcastF h1 h2 h3 (M (fun x hx => by simpa [Equiv.Corr.mentionsD] using hnm x hx) h4)


/-- **The head instruction on the masked scope**: `InstRel` transfers when the instruction mentions
no dead local (`Corr.noDead_of_f4frD`) and an `alloca` has no element count (`allocaAnnD`). -/
theorem instRel_mask {m : Module} {sc : Equiv.Corr.Scope} {dead : List local_id}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {i : Inst}
    (hnm : ∀ x ∈ dead, Equiv.Corr.instrMentionsD x ins = false)
    (hcnt : ∀ dt anns, ins = INSTR_Alloca dt anns →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (h : InstRel m sc id ins md i) : InstRel m (maskSc dead sc) id ins md i := by
  cases h with
  | op hE =>
    exact .op (expInstRel_mask (fun x hx => by simpa [Equiv.Corr.instrMentionsD] using hnm x hx) hE)
  | call hc =>
    refine .call (callRel_mask (fun x hx => ?_) hc)
    have := hnm x hx
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
    exact this.2
  | alloca ht hann hcount hal =>
    have h0 := hcnt _ _ rfl
    rw [h0] at hcount
    cases hcount
    refine .alloca ht hann ?_ hal
    rw [h0]; exact .none
  | load ht hann hp hal hmd =>
    exact .load ht hann (opdRel_mask (fun x hx => by
      simpa [Equiv.Corr.instrMentionsD] using hnm x hx) hp) hal hmd
  | store ht hann hvo hp hal =>
    have h1 : ∀ x ∈ dead, Equiv.Corr.mentionsD x _ = false ∧ Equiv.Corr.mentionsD x _ = false :=
      fun x hx => by
        have := hnm x hx
        simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
        exact this
    exact .store ht hann (opdRel_mask (fun x hx => (h1 x hx).1) hvo)
      (opdRel_mask (fun x hx => (h1 x hx).2) hp) hal

/-! ## `opOkD4` on operands without `@g`: F3's operation (for `op_sim4`'s case A) -/

section OpF4
open Equiv.Corr

mutual
/-- An F4 atom with no pointer leaf is an F3 atom (`@g` and `null` are pointer leaves). -/
theorem atomD3_of_noPtrLeaf4 (gl : List global_id) : (e : exp dtyp) → atomD4 gl e = true →
    noPtrLeafD e = true → atomD3 e = true
  | EXP_Struct fs, h, hp | EXP_Array fs, h, hp | EXP_Vector fs, h, hp | EXP_Cstring fs, h, hp => by
    simp only [atomD4, noPtrLeafD, atomD3] at h hp ⊢; exact atomD3L_of_noPtrLeaf4 gl fs h hp
  | EXP_Zero_initializer, _, _ => rfl
  | EXP_Null, _, hp => by simp [noPtrLeafD] at hp
  | EXP_Ident (ID_Global _), _, hp => by simp [noPtrLeafD] at hp
  | e, h, hp => by
    cases e <;> first
      | (simp_all [atomD4, atomD3]; done)
      | (simp only [atomD4, atomD3, noPtrLeafD] at h hp ⊢; exact atomD3L_of_noPtrLeaf4 gl _ h hp)
      | (simp [noPtrLeafD] at hp; done)
      | (rename_i x; cases x <;> first | (simp [atomD3, atomD]; done) | (simp [noPtrLeafD] at hp))
termination_by e => sizeOf e
theorem atomD3L_of_noPtrLeaf4 (gl : List global_id) : (fs : List (dtyp × exp dtyp)) →
    atomD4L gl fs = true → noPtrLeafDL fs = true → atomD3L fs = true
  | [], _, _ => rfl
  | (t, e) :: r, h, hp => by
    simp only [atomD4L, noPtrLeafDL, atomD3L, Bool.and_eq_true] at h hp ⊢
    exact ⟨⟨h.1.1, atomD3_of_noPtrLeaf4 gl e h.1.2 hp.1.2⟩, atomD3L_of_noPtrLeaf4 gl r h.2 hp.2⟩
termination_by fs => sizeOf fs
end

/-- F4's atom at a pointer-free type, with `opdPtrOkD`, is an F3 atom. -/
theorem atomD3_of_opd4 {gl : List global_id} {t : dtyp} {e : exp dtyp} (ha : atomD4 gl e = true)
    (hp : opdPtrOkD (t, e) = true) (hf : ptrFreeD t = true) : atomD3 e = true := by
  simp only [opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hp
  rcases hp with (hp | hp) | ⟨-, hn⟩
  · revert hp hf; unfold ptrD; split <;> simp [ptrFreeD]
  · revert hp; unfold isLocalD; split <;> simp [atomD3, atomD]
  · exact atomD3_of_noPtrLeaf4 gl e ha hn

theorem tatomD3_of_opd4 {gl : List global_id} {x : dtyp × exp dtyp} (ha : tatomD4 gl x = true)
    (hp : opdPtrOkD x = true) (hf : ptrFreeD x.1 = true) : tatomD3 x = true := by
  obtain ⟨t, e⟩ := x
  simp only [tatomD4, tatomD3, Bool.and_eq_true] at ha ⊢
  exact ⟨ha.1, atomD3_of_opd4 ha.2 hp hf⟩

/-- **An F4 operation on pointer-free operands is an F3 operation.** -/
theorem opOkD3_of_opOkD4 {gl : List global_id} {op : exp dtyp} (hF : opOkD4 false gl op = true)
    (hP : ∀ x ∈ opOpdsD op, opdPtrOkD x = true)
    (hf : ∀ x ∈ opOpdsD op, ptrFreeD x.1 = true) : opOkD3 false op = true := by
  have A : ∀ x ∈ opOpdsD op, atomD4 gl x.2 = true → atomD3 x.2 = true :=
    fun x h ha => atomD3_of_opd4 (t := x.1) ha (hP _ h) (hf _ h)
  have T : ∀ x ∈ opOpdsD op, tatomD4 gl x = true → tatomD3 x = true :=
    fun x h ha => tatomD3_of_opd4 ha (hP _ h) (hf _ h)
  unfold opOkD4 at hF; unfold opOkD3
  simp only [Bool.or_eq_true] at hF ⊢
  rcases hF with h | h
  · exact .inl h
  right
  split at h <;> simp only [opOpdsD, List.forall_mem_cons] at A T hf <;>
    simp only [Bool.and_eq_true] at h ⊢ <;> simp_all [Equiv.Sim.InstrF3.ptrFreeD_of_ptrD]

end OpF4

/-! ## The named gaps in the code steps of F4 -/

section Block
variable [Who]

omit [Who] in
/-- **`alloca` keeps `LocalsLive4`** (`InstrF3.LocalsLive.alloca` for F4's pointers): the old
locals' pointers through `LocalsLive4.mono` (the step adds a fresh stack block and keeps every
record), the new local is a live stack pointer. -/
theorem localsLive4_alloca {μ : MemMap} {m m' : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {size al c : Nat} {q : LLVM2Lean.IR.Ptr} {aid : N} {addr : Z} {n : Nat}
    {ρ : Env} (h : LocalsLive4 μ m ex l ρ) (hle : μ.Le (μ.extend aid q.blk addr n))
    (hpadG : ∀ b o, μ.pad b o = true → ∃ k, m.meta? b = some k ∧ k.kind ≠ .stack)
    (hL : m.alloca size al false c = .ok (q, m')) (x : local_id) :
    LocalsLive4 (μ.extend aid q.blk addr n) m' ex
      (Maps.add x (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))) l) (ρ.push (.ptr (.val q))) := by
  have hfresh := (LLVM2Lean.IR.Mem.alloca_fresh hL).2.1
  have hmeta : ∀ b k, m.meta? b = some k → m'.meta? b = some k := by
    intro b k hk
    have hne : b ≠ q.blk := fun he => by rw [he, hfresh] at hk; cases hk
    rw [LLVM2Lean.IR.Mem.meta?_alloca hL hne]; exact hk
  obtain ⟨fr, frs, x0, hf, -, -, -, hm'⟩ := LLVM2Lean.IR.Mem.alloca_eq_ok hL
  have hfr : ∀ fr0 ∈ m.frames, ∀ b ∈ fr0.blks, ∃ fr' ∈ m'.frames, b ∈ fr'.blks := by
    intro fr0 h0 b hb
    rw [hf] at h0
    rcases List.mem_cons.mp h0 with rfl | h0
    · exact ⟨{ fr0 with blks := m.blocks.size :: fr0.blks }, by rw [hm']; simp, List.mem_cons_of_mem _ hb⟩
    · exact ⟨fr0, by rw [hm']; simp [h0], hb⟩
  refine (h.mono hle (Equiv.Sim.LocalsLive4.MetaKeep4.of_eq hmeta) hfr).add
    (fun _ p hp => .inl ?_) (by simp [Equiv.Whole.RelF3.valNoprov])
  cases hp
  obtain ⟨-, -, k, hk, -, -, hks, hkl, hkh, -⟩ := LLVMKit.MemOps.alloca_new hL
  refine ⟨addr, aid, q.blk, addr, k, rfl, by simp [Equiv.Bridge.MemMap.extend], hk, hks,
    by simpa using hkl, hkh, ?_, fun o => ?_⟩
  · have := (LLVM2Lean.IR.Mem.alloca_fresh hL).2.2.2
    cases hh : m'.frames with
    | nil => rw [hh] at this; simp at this
    | cons f0 fs0 => rw [hh] at this; exact ⟨f0, by simp, by simpa using this⟩
  · show μ.pad q.blk o = false
    cases hp : μ.pad q.blk o
    · rfl
    · obtain ⟨k0, hk0, -⟩ := hpadG _ _ hp; rw [hfresh] at hk0; cases hk0

open Equiv.Sim.InstrF3 in
/-- **F4's `alloca`** (proved): `InstrF3.alloca_sim3`'s proof with `LocalsLive4`: the new local is
a fresh stack pointer, the other locals' heap and global pointers are kept (`localsLive4_alloca`:
`LocalsLive4.mono`, the step adds a stack block and changes no record); the bound's excuse is
`ExcusedI4`'s F3 disjunct. -/
theorem alloca_sim4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : Equiv.Bridge.VState} {s : St} {x : local_id} {dt : dtyp}
    {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hb : cfg.budget = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc (.IId x) (.INSTR_Alloca dt anns) md i)
    (hF : Equiv.Corr.memTyD dt = true ∧ anns.all Equiv.Corr.allocaAnnD = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    (hM : Equiv.Sim.InstrF3.MemF3 μ σ s.mem) {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Alloca dt anns), md)] [i] := by
  -- the instruction
  cases hI with
  | alloca ht hann hcount hal => ?_
  have hok : Equiv.Corr.memTyD dt = true ∧ anns.all Equiv.Corr.allocaAnnD = true := hF
  have hne := Equiv.Corr.numElems_none hok.2
  rw [hne] at hcount
  cases hcount
  rename_i t a
  have hsh := (Equiv.Sim.Instr.Inst.wf_ok hw).2
  simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  obtain ⟨hsz, hpow⟩ := hsh
  obtain ⟨hlay, hst⟩ := layEq_of ht hok.1 hsz
  have hvoid : t ≠ .void := by rintro rfl; simp [LLVM2Lean.IR.Ty.sized] at hsz
  have hv := Equiv.Ops.AllocaAux.dtyp_eqb_void ht hvoid
  -- the bound
  by_cases hbad : MemBoundFails σ l ((.IId x, .INSTR_Alloca dt anns), md)
  · exact .inr (.inr ⟨[], [], _, [], [_], μ, l, ρ, σ, s, rfl, rfl, rfl,
      Equiv.Sim.InstrF4Mem.CodeOk4A.refl hE hM hL hfr, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
      .inl (.inl hbad)⟩)
  have hcnt : allocaCountV l anns = some 1 := by simp [allocaCountV, hne]
  simp only [MemBoundFails, hcnt, Option.some.injEq, exists_eq_left', not_or, Nat.not_lt] at hbad
  obtain ⟨hV, hAl, hKey⟩ := hbad
  have hpos : a ≠ 0 := by rintro rfl; simp [LLVM2Lean.IR.isPow2] at hpow
  -- LLVM2Lean's alignment is within `PlaceOk.B`
  have hAl' : LLVM2Lean.IR.alignOr t a ≤ Equiv.Ops.PlaceOk.B := by
    simp only [LLVM2Lean.IR.alignOr, hpos, ite_false]
    unfold Equiv.Corr.AlignRel at hal
    unfold Equiv.Whole.RunHypF3.declAlign Vellvm.Semantics.Attributes.explicit_alignment at hAl
    revert hal hAl
    cases Vellvm.Utils.ListUtil.find_option ann_align anns with
    | some y =>
      intro hal hAl
      simp only [Vellvm.Numeric.Rocqlib.option_map, Option.getD_some, Equiv.Bridge.Num.Z_to_N_toNat,
        Vellvm.Semantics.Attributes.denote_int_syntax] at hAl
      simp only [Equiv.Corr.litInt] at hal
      omega
    | none =>
      intro hal hAl
      simp only [List.mem_singleton] at hal
      subst hal
      simp only [Vellvm.Numeric.Rocqlib.option_map, Option.getD_none] at hAl
      rw [hlay.2] at hAl
      have := prefAlign_le t
      have hB : (8 : Nat) ≤ Equiv.Ops.PlaceOk.B := by decide
      omega
  -- the step
  have h1 : N.toNat 1 = 1 := rfl
  rw [h1, Nat.one_mul] at hV
  have hss : Equiv.Ops.StoreSizeAgree dt t := hlay.1
  have hmax : t.allocSize < LLVM2Lean.IR.Mem.maxAlloc := by
    have h2 := Equiv.Ops.LiveBound.allocSize_le_two_mul_storeSize t
    have h3 : Equiv.Ops.LiveBound.BV = 2 ^ 21 := by decide
    unfold Equiv.Ops.StoreSizeAgree at hss
    simp only [LLVM2Lean.IR.Mem.maxAlloc]
    omega
  have hMc := hM.charged (cfg.cost.alloca (LLVM2Lean.IR.allocaStatic lb (.const (.int 32 1))) t.allocSize)
  have hoom := Equiv.Ops.LiveBound.alloca_ne_oom_of_V μ σ _ hMc.inv.rel hMc.inv.wf hMc.sb hMc.nc dt t hss 1
    false (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) (by rw [h1, Nat.one_mul]; exact hV) hAl'
  have hS := Equiv.Ops.LiveBound.MemInv.alloca_sb' μ σ _ hMc.inv hMc.sb dt t ht hvoid hss 1
    (Vellvm.Semantics.Attributes.explicit_alignment anns) (LLVM2Lean.IR.alignOr t a)
    (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) hfr (by rw [h1, Nat.one_mul]; exact hmax)
    (by intro h; apply hoom; revert h; cases LLVM2Lean.IR.Mem.alloca _ _ _ _ _ <;> simp [Except.map])
  rw [h1, Nat.one_mul, Nat.one_mul] at hS
  generalize hr : Equiv.Ops.runMemE (handle_memoryM (Alloca dt 1 (Vellvm.Semantics.Attributes.explicit_alignment anns))) σ = R at hS
  generalize hLc : LLVM2Lean.IR.Mem.alloca _ t.allocSize (LLVM2Lean.IR.alignOr t a) false _ = L at hS
  cases hS with
  | ub _ _ => rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ hv] at hr; cases hr
  | oom _ => rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ hv] at hr; cases hr
  | val a' b hab =>
    obtain ⟨σ', v⟩ := a'
    obtain ⟨q, m2⟩ := b
    obtain ⟨μ', hle, hinv, hsb, hval, aid, addr, haid, hμ', hv'⟩ := hab
    have hE' := Equiv.Sim.Instr.EnvRel.push (Equiv.Sim.IotaMono.EnvRel.mono hle.ptrLe hE) hx
      Equiv.Bridge.TyRel.ptr hval
    refine .inl ⟨μ', Maps.add x v l, ρ.push (.ptr (.val q)), σ', _, hle, ?_,
      ⟨hinv, hsb, Equiv.Ops.LiveBound.NoCopy.alloca hMc.nc hLc,
        Equiv.Ops.PtrFragCanon.alloca hMc.inv.rel hMc.canon hle dt 1 _ hv hr hLc,
        hμ' ▸ VAddrBound.alloca hMc.vab hMc.inv.rel.mapped hv hss (hv' ▸ hr) hLc haid (by
          simpa [h1] using hKey),
        MemF3.nofrag_alloca hMc.inv.wf hMc.nofrag hLc, ?_⟩, ?_, ?_,
      fun y t0 an0 md0 a0 aid0 hm hl => ?_, ?_,
      VFrameStep.alloca hv hr, LFrameStep.alloca hLc, ?_, ?_⟩
    · simpa [codeSlots, slotOf, Inst.resultTy] using hE'
    · -- `padG`: `μ.pad` is unchanged and the old records stay
      intro b0 o0 hp0
      rw [hμ'] at hp0
      obtain ⟨k0, hk0, hs0⟩ := hMc.padG b0 o0 hp0
      have hne : b0 ≠ q.blk := fun he => by
        rw [he, (LLVM2Lean.IR.Mem.alloca_fresh hLc).2.1] at hk0; cases hk0
      exact ⟨k0, show m2.meta? b0 = some k0 by rw [LLVM2Lean.IR.Mem.meta?_alloca hLc hne]; exact hk0, hs0⟩
    · subst hμ' hv'
      exact localsLive4_alloca (m := LLVM2Lean.IR.MemInst.charged s.mem _) hL hle hMc.padG hLc x
    · -- `AllocaNew`: the one new aid is this `alloca`'s
      intro aid0 b0 base0 h0 h0'
      rw [hμ'] at h0'
      by_cases ha : aid0 = aid
      · subst ha
        simp only [MemMap.extend, Option.some.injEq, Prod.mk.injEq] at h0'
        obtain ⟨rfl, rfl⟩ := h0'
        obtain ⟨-, -, ⟨ad, hk⟩, hfr'⟩ := LLVM2Lean.IR.Mem.alloca_fresh hLc
        refine ⟨x, dt, anns, md, _, List.mem_singleton_self _, ?_, hk, rfl, rfl, rfl, rfl,
          ?_, ?_, ?_, ?_⟩
        · rw [hv', Equiv.Sim.RMLaw.lookup_add]; simp
        · cases hh : m2.frames.head? with
          | none => simp [hh] at hfr'
          | some fr => exact ⟨fr, by simpa using hh, by simpa [hh] using hfr'⟩
        · rw [hμ']; simp only [MemMap.extend, ite_true]; exact hss.symm
        · show _ ∣ LLVM2Lean.IR.alignOr t a
          simp only [LLVM2Lean.IR.alignOr, hpos, ite_false]
          have e : ∀ n : Nat, n = a → n ∣ a := fun n h => h ▸ Nat.dvd_refl _
          unfold Equiv.Corr.AlignRel at hal
          unfold Equiv.Whole.RunHypF3.declAlign Vellvm.Semantics.Attributes.explicit_alignment
          revert hal
          cases Vellvm.Utils.ListUtil.find_option ann_align anns with
          | some y =>
            intro hal
            simp only [Vellvm.Numeric.Rocqlib.option_map, Option.getD_some, Equiv.Bridge.Num.Z_to_N_toNat,
              Vellvm.Semantics.Attributes.denote_int_syntax]
            simp only [Equiv.Corr.litInt] at hal
            apply e; omega
          | none =>
            intro hal
            simp only [List.mem_singleton] at hal
            subst hal
            simp only [Vellvm.Numeric.Rocqlib.option_map, Option.getD_none]
            exact declAlign_dvd_prefAlign ht hok.1 hsz
        · show 0 < LLVM2Lean.IR.alignOr t a
          simp only [LLVM2Lean.IR.alignOr, hpos, ite_false]; omega
      · simp only [MemMap.extend, ha, ite_false] at h0'; rw [h0] at h0'; cases h0'
    · -- `AllocaFresh`: `x` holds the fresh `aid`, unmapped by `μ` (`MemInv.alloca_sb'`)
      simp only [List.mem_singleton, Prod.mk.injEq, instr_id.IId.injEq] at hm
      obtain ⟨⟨rfl, -⟩, -⟩ := hm
      rw [hv', Equiv.Sim.RMLaw.lookup_add] at hl
      simp only [ite_true, Option.some.injEq, dvalue.DVALUE_Base.injEq,
        dvalue_base.DVALUE_Pointer.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hl
      obtain ⟨-, rfl⟩ := hl
      exact haid
    · -- `CodeKeep`: only `x` is defined; old records stay; the top frame gains the new block
      refine CodeKeep.add (fun b0 k0 hk0 => ?_) (fun fr0 h0 b0 hb0 => ?_)
        (fun hna => absurd rfl (hna dt anns))
      · have hk0' : (LLVM2Lean.IR.MemInst.charged s.mem (cfg.cost.alloca (LLVM2Lean.IR.allocaStatic lb (.const (.int 32 1))) t.allocSize)).meta? b0 = some k0 := hk0
        have hne : b0 ≠ q.blk := fun he => by
          rw [he, (LLVM2Lean.IR.Mem.alloca_fresh hLc).2.1] at hk0'; cases hk0'
        show m2.meta? b0 = some k0
        rw [LLVM2Lean.IR.Mem.meta?_alloca hLc hne]; exact hk0'
      · obtain ⟨fr, frs, x0, hf, -, -, -, hm'⟩ := LLVM2Lean.IR.Mem.alloca_eq_ok hLc
        have hf' : s.mem.frames = fr :: frs := hf
        rw [hf'] at h0; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h0
        subst h0
        exact ⟨_, by rw [hm']; rfl, List.mem_cons_of_mem _ hb0⟩
    · intro T O r va kv st hs1 hs2 _
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      have := VRun_alloca1 r x dt anns md va (fun _ => kv ()) st σ' v hne (by rw [hs1]; exact hr)
      rw [hs2] at this; exact this
    · refine ⟨fun call tm rest => ?_, ?_, ?_, ?_⟩
      · simp only [List.singleton_append]
        exact blockStep_alloca1 cfg m call f fn lb tm ρ rest o s t a hb hmax q m2 hLc
      · -- `alloca` writes no byte (`byteAt_alloca`); `charged` keeps the contents
        intro b0 o0 q0 j0 as0 h0
        exact (LLVMKit.MemOps.byteAt_alloca hLc b0 o0).symm.trans h0
      · -- the one new aid lands on the fresh block, which reads as poison
        intro aid0 e h0 h0' o0 q0 j0 as0 hf
        rw [hμ'] at h0'
        by_cases ha : aid0 = aid
        · subst ha
          simp only [MemMap.extend, ite_true, Option.some.injEq] at h0'
          subst h0'
          have := LLVMKit.MemOps.byteAt_alloca_self hMc.inv.wf hLc o0
          rw [LLVMKit.MemOps.byteAt_alloca hLc] at this
          have hp0 : s.mem.byteAt q.blk o0 = LLVM2Lean.IR.Byte.poison := this
          simp only at hf
          rw [hp0] at hf
          simp [LLVM2Lean.IR.Byte.poison] at hf
        · simp only [MemMap.extend, ha, ite_false] at h0'; rw [h0] at h0'; cases h0'
      · -- the new local's leaf is the new stack block; old locals stay
        obtain ⟨-, -, k, hk, -, -, hks, -⟩ := LLVMKit.MemOps.alloca_new hLc
        intro y u hy hey addr' aid' hu
        rw [hv', Equiv.Sim.RMLaw.lookup_add] at hy
        by_cases hxy : x = y
        · subst hxy
          simp only [ite_true, Option.some.injEq] at hy
          subst hy
          cases hu
          refine .inr (.inr (.inl fun b0 base0 hb0 => ?_))
          rw [hμ'] at hb0
          simp only [MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at hb0
          obtain ⟨rfl, -⟩ := hb0
          exact ⟨k, hk, hks⟩
        · simp only [hxy, ite_false] at hy
          exact .inl ⟨y, u, addr', hy, hey, hu⟩

open Equiv.Sim.InstrF3 in
/-- **`op_sim4`, case A**: every operand type is pointer-free, so the operation is F3's
(`opOkD3_of_opOkD4`) and F2's (`opOkD2_of_opOkD3`), and its result has no pointer leaf
(`op_sim3_ptrFree` with `LocalsLive4` and `CodeSim4A`). -/
theorem op_sim4_ptrFree {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : Equiv.Bridge.VState} {s : St} {x : local_id} {op : exp dtyp}
    {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : ExpInstRel m sc op i)
    (hF : Equiv.Corr.opOkD4 false gl op = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hM : Equiv.Sim.InstrF3.MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD op, Equiv.Corr.opdPtrOkD y = true)
    (hf : ∀ y ∈ Equiv.Corr.opOpdsD op, Equiv.Corr.ptrFreeD y.1 = true) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op op), md)] [i] := by
  have hF2 := opOkD2_of_opOkD3 (opOkD3_of_opOkD4 hF hP hf) hP hf
  have hNP := resultTy_noPtr hI hF2 hf
  obtain ⟨sl, hst⟩ := Equiv.Sim.CodeCall.stepI_op' hI cfg f fn lb ρ
  obtain ⟨r, y, dt, hop, hex, hty, hrel, hoom⟩ :=
    Equiv.Sim.InstrF2.instr_sim2 (H := LLVM2Lean.IR.Mem) cfg.fp sl hE hI hF2 hw
  have hstep : ∀ (w : Val), y = .ok w → ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ ([i] ++ rest))).run o s =
        (blockStep (instsB cfg m call f fn lb t (ρ.push w) rest)).run o s := by
    intro w hy call t rest; subst hy
    simp only [List.singleton_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
    rw [Equiv.Sim.Instr.exec_tgt_op hI ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
  cases hrel with
  | oom => exact absurd rfl hoom
  | ub msg why =>
    refine .inr (.inl ⟨msg, why, s, fun r _ _ va kv st _ h2 _ => ?_, fun call t rest => ?_⟩)
    · rw [denote_code_cons, bind_bind, denote_instr_op, bind_bind]
      refine (Equiv.Sim.InstrF2.VRun_op2 r op _ st _ (h2 ▸ hop)).trans ?_
      rw [VRun_EOU_ub]; exact .refl _
    · simp only [List.singleton_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
      rw [Equiv.Sim.Instr.exec_tgt_op hI ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
  | val v w hv =>
    obtain ⟨hv1, hv2⟩ := noPtr_of_valRel hv hty hNP
    have hE2 := EnvRel.push hE hx hty hv
    refine .inl ⟨μ, Maps.add x v l, ρ.push w, σ, s, MemMap.Le.refl _, ?_, hM,
      hL.add (fun _ p hp => (hv1 p hp).elim) hv2, AllocaNew.refl _ _ _ _,
      AllocaFresh.single (fun _ _ h => by cases h), CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩) (fun _ fr h b hb => ⟨fr, h, hb⟩),
      fun fs fr h => ⟨fr, h⟩, LFrameStep.refl hfr, fun r va kv st h1 h2 _ => ?_, hstep w rfl,
      Equiv.Sim.InstrF4Mem.CodeFrag4.add (fun _ _ _ hp => (hv1 _ hp).elim)⟩
    · simpa [codeSlots, slotOf, Inst.resultTy] using hE2
    · have hl1 : Equiv.Sim.InstrF2.instrLocals2 (locals st) ((IId x, INSTR_Op op), md) =
          some (Maps.add x v l) := by
        simp [Equiv.Sim.InstrF2.instrLocals2, h2, hop]
      rw [denote_code_cons, bind_bind]
      refine (Equiv.Sim.InstrF2.VRun_instr2 r _ va _ st _ hl1).trans ?_
      rw [denote_code_nil, bind_ret_l]
      have : withLocals st (Maps.add x v l) = withLocals (σ, st.2) (Maps.add x v l) := by
        subst h1; rfl
      rw [this]; exact .refl _

/-! ### `op_sim4`, case B: `select`/`extractvalue`/`insertvalue` with a `ptr` part

F3's case B (`InstrF3.select_sim3_ptr` etc.) with F4's operands: a pointer operand may be `@g`
(`addr_opd4`; LLVM2Lean evaluates it through the address table, `EvalsTo`, not `pure`), and a
local may hold a heap or global pointer (`LivePtr4`). -/

section CaseB4
open Equiv.Sim.InstrF3

/-- **An F4 operand** (`InstrF3.opd_sim3` with `@g`): its Vellvm value (`atomVal4`), LLVM2Lean's
value (`EvalsTo`), related, with every pointer leaf `LivePtr4` and no provenance-free pointer. -/
theorem opd_sim4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {dt : dtyp} {e : exp dtyp} {oc : LLVM2Lean.IR.Opd} {t : LLVM2Lean.IR.Ty}
    (o : Orc) {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc dt e oc)
    (ha : Equiv.Corr.tatomD4 gl (dt, e) = true) (hp : Equiv.Corr.opdPtrOkD (dt, e) = true)
    (ht : TyRel dt t) (hc : LLVM2Lean.IR.Opd.check m Γ oc t = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e) :
    ∃ (dv : dvalue) (w : Val), Equiv.Sim.LocalsLive4.atomVal4 l genv (some dt) e = some dv ∧
      Equiv.Sim.InstrF4Mem.EvalsTo ρ oc o s w ∧ ValRel μ.ι dt dv w ∧
      (∀ p, PtrIn p dv → Equiv.Sim.LocalsLive4.LivePtr4 μ s.mem p) ∧
      Equiv.Whole.RelF3.valNoprov w = false := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
    have htt : t' = t := by
      simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
      have hc' : t' = t ∧ t.sized = true := by simpa [LLVM2Lean.IR.req] using hc
      exact hc'.1
    subst htt
    obtain rfl := TyRel.inj ht' ht
    have hex : ex ≠ some x := fun h => hxa x h rfl
    exact ⟨dv, w, by simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2,
        atomVal, hl],
      Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ), hv,
      fun p hp => hL.1 x dv hl hex p hp,
      hL.2 _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ))⟩
  | const hK =>
    simp only [Equiv.Corr.opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hp
    rcases hp with (hp | hp) | ⟨hpf, hnl⟩
    · obtain rfl : dt = .DTYPE_Base .DTYPE_Pointer := by
        unfold Equiv.Corr.ptrD at hp; split at hp <;> simp_all
      cases ht
      have ha4 : Equiv.Sim.LocalsLive4.atomD4 e = true := by
        cases hK <;> simp [Equiv.Sim.LocalsLive4.atomD4, Equiv.Sim.LocalsLive4.isGlobalD,
          Equiv.Corr.atomD3, Equiv.Corr.atomD]
      obtain ⟨a, w, hav, hev, halt, -⟩ :=
        Equiv.Sim.InstrF4Mem.addr_opd4 o hE (.const hK) ha4 hL hxa hG hgo hc
      refine ⟨a, .ptr w, hav, hev, ?_⟩
      rcases halt with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩
      · exact ⟨ValRel.poison _ (.ptr 0) rfl, fun _ h => (by cases h), rfl⟩
      · exact ⟨.ptr _ _ (.nullBlock addr), fun p h => .inr (.inr (.inr (by cases h; rfl))), rfl⟩
      · exact ⟨.ptr _ _ (.alloc addr aid b base hb), fun p h => by cases h; exact hlv.live4, rfl⟩
    · cases hK <;> simp [Equiv.Corr.isLocalD] at hp
    · have hty : Equiv.Corr.tyD2 dt = true := by
        simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at ha
        exact Equiv.Corr.tyD2_of_ptrFree _ ha.1 hpf
      have ha2 : Equiv.Corr.atomD2 e = true := by
        simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at ha
        exact Equiv.Corr.atomD2_of_noPtrLeaf _ (atomD3_of_noPtrLeaf4 gl _ ha.2 hnl) hnl
      obtain ⟨dv, w, h1, h2, h3⟩ :=
        Equiv.Sim.InstrF2.const_sim2 (H := LLVM2Lean.IR.Mem) (ι := μ.ι) (l := l) hK ha2 hty
      obtain ⟨hn1, hn2⟩ := noPtr_of_valRel h3 ht (tyNoPtr_of_ptrFree ht hpf)
      have hav3 : atomVal3 l (some dt) e = some dv := by
        cases e <;> first | exact h1 | simp [Equiv.Corr.noPtrLeafD] at hnl
      have hav : Equiv.Sim.LocalsLive4.atomVal4 l genv (some dt) e = some dv := by
        cases e with
        | EXP_Ident i =>
          cases i with
          | ID_Global _ => simp [Equiv.Corr.noPtrLeafD] at hnl
          | ID_Local _ => exact hav3
        | _ => exact hav3
      exact ⟨dv, w, hav, Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (by simpa [LLVM2Lean.IR.Opd.eval] using h2),
        h3, fun p hp => (hn1 p hp).elim, hn2⟩

/-- **Where an F4 operand's allocation leaves come from** (`CodeFrag4.add`'s premise):
a leaf of a local other than `ex` (`NotArgv`), or `@g`'s allocation at `s.addrs` (`addr_leaf4`); a
pointer-free operand has no leaf (`noPtr_of_valRel`). -/
theorem opd_leaf4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {dt : dtyp} {e : exp dtyp} {oc : LLVM2Lean.IR.Opd} {t : LLVM2Lean.IR.Ty}
    (o : Orc) {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc dt e oc)
    (ha : Equiv.Corr.tatomD4 gl (dt, e) = true) (hp : Equiv.Corr.opdPtrOkD (dt, e) = true)
    (ht : TyRel dt t) (hc : LLVM2Lean.IR.Opd.check m Γ oc t = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    {dv : dvalue} (hav : Equiv.Sim.LocalsLive4.atomVal4 l genv (some dt) e = some dv)
    {addr : Z} {aid : N} (hpi : PtrIn (addr, some [aid]) dv) :
    (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
    (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
      m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
      μ.ι.blockOf aid = some (pl.blk, base)) := by
  obtain ⟨dv', w, hav', -, hr, -, -⟩ := opd_sim4 o hE hO ha hp ht hc hL hxa hG hgo
  rw [hav] at hav'; cases hav'
  have hO0 := hO
  cases hO with
  | loc hx =>
    rename_i x lvl
    refine .inl ⟨x, dv, addr, ?_, fun h => hxa x h rfl, hpi⟩
    simpa [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal] using hav
  | const hK =>
    simp only [Equiv.Corr.opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hp
    rcases hp with (hp | hp) | ⟨hpf, -⟩
    · obtain rfl : dt = .DTYPE_Base .DTYPE_Pointer := by
        unfold Equiv.Corr.ptrD at hp; split at hp <;> simp_all
      cases ht
      cases hr with
      | ptr _ _ _ => cases hpi; exact Equiv.Sim.InstrF4Mem.addr_leaf4 hO0 hxa hG hgo hav
      | poison _ _ _ => cases hpi
    · cases hK <;> simp [Equiv.Corr.isLocalD] at hp
    · exact absurd hpi ((noPtr_of_valRel hr ht (tyNoPtr_of_ptrFree ht hpf)).1 _)

/-- **The end of an F4 operation** (`InstrF3.op_finish3` with `LocalsLive4`, the `globals`
antecedent, and LLVM2Lean's operands read under the continuation, `EvalsTo`). -/
theorem op_finish4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : Equiv.Bridge.VState} {s : St} {x : local_id} {op : exp dtyp}
    {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : ExpInstRel m sc op i)
    (hx : x ∉ sc.filterMap id)
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (res : Vellvm.Semantics.EOU.EOU dvalue) (y : Except LLVM2Lean.IR.Outcome Val) (dt : dtyp)
    (hV : ∀ {T O : Type} (r : Runner T O) (k : dvalue → CFGtop T) (st : FusedS), locals st = l →
      globals st = genv →
      TauTo (r.run (ITree.bind (denote_exp' none op) k) st) (r.run (ITree.bind (EOU_to_itree res) k) st))
    (hex : ∀ (sl : LLVM2Lean.IR.I2PSlice) {β : Type} (k : Val → M β),
      ((Inst.exec ρ i [] cfg.fp sl : M Val) >>= k).run o s = ((LLVM2Lean.IR.liftExcept y : M Val) >>= k).run o s)
    (hty : TyRel dt i.resultTy) (hrel : Equiv.Ops.ResultRel.Strict μ.ι dt res y) (hoom : y ≠ .error .oom)
    (hprov : ∀ v w, res = .raise_ret v → y = .ok w →
      (∀ p, PtrIn p v → Equiv.Sim.LocalsLive4.LivePtr4 μ s.mem p) ∧
      Equiv.Whole.RelF3.valNoprov w = false)
    (hfrag : ∀ v w, res = .raise_ret v → y = .ok w → ∀ addr aid, PtrIn (addr, some [aid]) v →
      (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
      (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
        m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
        μ.ι.blockOf aid = some (pl.blk, base))) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op op), md)] [i] := by
  obtain ⟨sl, hst⟩ := Equiv.Sim.CodeCall.stepI_op' hI cfg f fn lb ρ
  have hstep : ∀ (w : Val), y = .ok w → ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ ([i] ++ rest))).run o s =
        (blockStep (instsB cfg m call f fn lb t (ρ.push w) rest)).run o s := by
    intro w hy call t rest; subst hy
    simp only [List.singleton_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
    rw [Equiv.Sim.Instr.exec_tgt_op hI ρ [] cfg.fp sl m.target, hex sl]; simp
  cases hrel with
  | oom => exact absurd rfl hoom
  | ub msg why =>
    refine .inr (.inl ⟨msg, why, s, fun r _ _ va kv st _ h2 h3 => ?_, fun call t rest => ?_⟩)
    · rw [denote_code_cons, bind_bind, denote_instr_op, bind_bind]
      refine (hV r _ st h2 h3).trans ?_
      rw [VRun_EOU_ub]; exact .refl _
    · simp only [List.singleton_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
      rw [Equiv.Sim.Instr.exec_tgt_op hI ρ [] cfg.fp sl m.target, hex sl]; simp
  | val v w hv =>
    obtain ⟨hv1, hv2⟩ := hprov v w rfl rfl
    have hE2 := EnvRel.push hE hx hty hv
    refine .inl ⟨μ, Maps.add x v l, ρ.push w, σ, s, MemMap.Le.refl _, ?_, hM,
      hL.add (fun _ => hv1) hv2, AllocaNew.refl _ _ _ _,
      AllocaFresh.single (fun _ _ h => by cases h), CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩) (fun _ fr h b hb => ⟨fr, h, hb⟩),
      fun fs fr h => ⟨fr, h⟩, LFrameStep.refl hfr, fun r va kv st h1 h2 h3 => ?_, hstep w rfl,
      Equiv.Sim.InstrF4Mem.CodeFrag4.add (fun _ addr aid hp => hfrag v w rfl rfl addr aid hp)⟩
    · simpa [codeSlots, slotOf, Inst.resultTy] using hE2
    · rw [denote_code_cons, bind_bind, denote_instr_op, bind_bind]
      refine (hV r _ st h2 h3).trans ?_
      rw [VRun_EOU_ret, bind_bind, lwrite_eq, bind_vis]
      refine (r.write _ _ _ st).trans (.of_eq ?_)
      simp only [bind_ret_l, h2, denote_code_nil]
      have : withLocals st (Maps.add x v l) = withLocals (σ, st.2) (Maps.add x v l) := by
        subst h1; rfl
      rw [this]

end CaseB4

section CaseB4b
open Equiv.Sim.InstrF3 Equiv.Corr

theorem select_sim4_ptr {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {dc dt : dtyp} {c e1 e2 : exp dtyp}
    {ρ : Env} {σ : Equiv.Bridge.VState} {s : St} {x : local_id} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_Select [] (dc, c) (dt, e1) (dt, e2)) i) (hF : Equiv.Corr.opOkD4 false gl (.OP_Select [] (dc, c) (dt, e1) (dt, e2)) = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → mentionsD y (.OP_Select [] (dc, c) (dt, e1) (dt, e2)) = false)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_Select [] (dc, c) (dt, e1) (dt, e2)), Equiv.Corr.opdPtrOkD y = true)
    (hG : GlobalsLive4 μ m genv s) (hgo : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_Select [] (dc, c) (dt, e1) (dt, e2)), GlobalOpd m y.2) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op (.OP_Select [] (dc, c) (dt, e1) (dt, e2))), md)] [i] := by
  have hI0 := hI
  cases hI with
  | @select _ _ _ _ _ ct t c' a b htc ht hc h1 h2 =>
  obtain ⟨hops, hshape⟩ := Inst.wf_ok hw
  have hF' : ((Equiv.Corr.i1TyD dc = true ∨ Equiv.Corr.vecI1D dc = true) ∧ Equiv.Corr.atomD4 gl c = true) ∧
      Equiv.Corr.tatomD4 gl (dt, e1) = true ∧ Equiv.Corr.tatomD4 gl (dt, e2) = true := by
    simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_nil,
      Bool.true_and] at hF
    rcases hF with ⟨⟨⟨hi, hac⟩, hx1⟩, hx2⟩ | ⟨⟨⟨hcty, hac⟩, hx1⟩, hx2⟩
    · exact ⟨⟨.inl hi, Equiv.Corr.atomD4_of_atomD3 gl _
          (Equiv.Corr.atomD3_of_atomD2 _ (Equiv.Corr.atomD2_of_atomD hac))⟩,
        Equiv.Corr.tatomD4_of_tatomD3 gl (Equiv.Corr.LowerF3.tatomD3_of_intAtomD hx1),
        Equiv.Corr.tatomD4_of_tatomD3 gl (Equiv.Corr.LowerF3.tatomD3_of_intAtomD hx2)⟩
    · exact ⟨⟨hcty, hac⟩, hx1, hx2⟩
  obtain ⟨⟨hcty, hac⟩, hx1, hx2⟩ := hF'
  have hpc := hP (dc, c) (by simp [Equiv.Corr.opOpdsD])
  have hgc := hgo (dc, c) (by simp [Equiv.Corr.opOpdsD])
  have hac4 : Equiv.Corr.tatomD4 gl (dc, c) = true := by
    simp only [Equiv.Corr.tatomD4, Bool.and_eq_true]
    refine ⟨?_, hac⟩
    rcases hcty with h | h
    · unfold Equiv.Corr.i1TyD at h; split at h <;> first | (unfold Equiv.Corr.tyD3; rfl) | cases h
    · unfold Equiv.Corr.vecI1D at h; split at h
      · unfold Equiv.Corr.i1TyD at h; split at h <;> first | (unfold Equiv.Corr.tyD3; rfl) | cases h
      · cases h
  have hp1 := hP (dt, e1) (by simp [Equiv.Corr.opOpdsD])
  have hp2 := hP (dt, e2) (by simp [Equiv.Corr.opOpdsD])
  have hcc := hops (c', ct) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hc1 := hops (a, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hc2 := hops (b, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hna : ∀ e', (e' = c ∨ e' = e1 ∨ e' = e2) → NotArgv ex e' := fun e' he' =>
    NotArgv.of_not_mentions fun y hy => by
      have := hxa y hy; rcases he' with rfl | rfl | rfl <;> simp_all [mentionsD]
  obtain ⟨v1, x1, hv1, he1, hr1, hl1, hn1⟩ := opd_sim4 o hE h1 hx1 hp1 ht hc1 hL (hna _ (.inr (.inl rfl))) hG (hgo (dt, e1) (by simp [Equiv.Corr.opOpdsD]))
  obtain ⟨v2, x2, hv2, he2, hr2, hl2, hn2⟩ := opd_sim4 o hE h2 hx2 hp2 ht hc2 hL (hna _ (.inr (.inr rfl))) hG (hgo (dt, e2) (by simp [Equiv.Corr.opOpdsD]))
  have fin : ∀ (vc : dvalue) (xc : Val), Equiv.Sim.LocalsLive4.atomVal4 l genv (some dc) c = some vc →
      Equiv.Sim.InstrF4Mem.EvalsTo ρ c' o s xc →
      Equiv.Ops.ResultRel.Strict μ.ι dt (Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2)
        (LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t xc x1 x2) →
      (∀ v w, Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2 = .raise_ret v →
        LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t xc x1 x2 = .ok w →
        (∀ p, PtrIn p v → Equiv.Sim.LocalsLive4.LivePtr4 μ s.mem p) ∧
        Equiv.Whole.RelF3.valNoprov w = false) →
      (∀ v w, Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2 = .raise_ret v →
        LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t xc x1 x2 = .ok w →
        ∀ addr aid, PtrIn (addr, some [aid]) v →
        (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
        (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
          m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
          μ.ι.blockOf aid = some (pl.blk, base))) →
      CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s
        [((.IId x, .INSTR_Op (.OP_Select [] (dc, c) (dt, e1) (dt, e2))), md)] [.select ct t c' a b] := by
    intro vc xc hvc hec hrel hprov hfrag
    refine op_finish4 cfg f fn lb o genv hE hI0 hx hL hM hfr _ _ dt
      (fun r k st hst hgs => ?_) (fun sl β k => ?_) (by simpa [LLVM2Lean.IR.Inst.resultTy] using ht) hrel
      (Equiv.Sim.InstrF2.NoOom.select _ _ _ _) hprov hfrag
    · rw [Equiv.Sim.VInstr.denote_exp'_select, bind_bind]
      refine (Equiv.Sim.InstrF4Mem.VRun_atom4 r _ c _ st vc (by rw [hst, hgs]; exact hvc)).trans ?_
      rw [bind_bind]
      refine (Equiv.Sim.InstrF4Mem.VRun_atom4 r _ e1 _ st v1 (by rw [hst, hgs]; exact hv1)).trans ?_
      rw [bind_bind]
      refine (Equiv.Sim.InstrF4Mem.VRun_atom4 r _ e2 _ st v2 (by rw [hst, hgs]; exact hv2)).trans ?_
      exact .refl _
    · simp only [LLVM2Lean.IR.Inst.exec, bind_assoc]
      rw [hec, he1, he2, Equiv.Ops.select_MG_all]
  rcases hcty with hi1 | hv1c
  · obtain rfl : dc = .DTYPE_Base (.DTYPE_I 1) := by
      unfold Equiv.Corr.i1TyD at hi1; split at hi1 <;> first | rfl | cases hi1
    obtain ⟨vc, xc, hvc, hec, hrc, -, -⟩ := opd_sim4 o hE hc
      hac4 hpc htc hcc hL (hna _ (.inl rfl)) hG hgc
    refine fin vc xc hvc hec
      (Equiv.Sim.InstrF2.select_agree_all μ.ι dt t ht vc v1 v2 xc x1 x2 hrc hr1 hr2)
      (fun v w hv hw' => ?_) (fun v w hv hw' addr aid hp' => ?_)
    rotate_left
    · rcases (select_i1_prov hrc hv hw').1 with rfl | rfl | hn
      · exact opd_leaf4 o hE h1 hx1 hp1 ht hc1 hL (hna _ (.inr (.inl rfl)))
          hG (hgo (dt, e1) (by simp [Equiv.Corr.opOpdsD])) hv1 hp'
      · exact opd_leaf4 o hE h2 hx2 hp2 ht hc2 hL (hna _ (.inr (.inr rfl)))
          hG (hgo (dt, e2) (by simp [Equiv.Corr.opOpdsD])) hv2 hp'
      · exact absurd hp' (hn _)
    obtain ⟨hpv, hpw⟩ := select_i1_prov hrc hv hw'
    refine ⟨fun p hp' => ?_, ?_⟩
    · rcases hpv with rfl | rfl | hn
      · exact hl1 p hp'
      · exact hl2 p hp'
      · exact absurd hp' (hn p)
    · rcases hpw with rfl | rfl | rfl
      · exact hn1
      · exact hn2
      · exact poisonFill_noprov t
  · obtain ⟨n, rfl⟩ : ∃ n, dc = Equiv.Ops.vecI n 1 := by
      unfold Equiv.Corr.vecI1D at hv1c; split at hv1c
      · rename_i n t0
        unfold Equiv.Corr.i1TyD at hv1c; split at hv1c <;> first | exact ⟨n, rfl⟩ | cases hv1c
      · cases hv1c
    obtain ⟨vc, xc, hvc, hec, hrc, -, -⟩ := opd_sim4 o hE hc
      hac4 hpc htc hcc hL (hna _ (.inl rfl)) hG hgc
    cases htc with | vec _ _ _ htc' => cases htc' with | int _ =>
    have hsh := hshape
    simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at hsh
    split at hsh
    case isFalse => cases hsh
    rename_i hsz
    obtain ⟨hsz, hbl | hbl⟩ := hsz
    · cases hbl
    cases ht with
    | vec n' dt0 t0 ht0 => ?_
    | _ => simp [LLVM2Lean.IR.Ty.boolLike] at hbl
    simp only [LLVM2Lean.IR.Ty.boolLike, LLVM2Lean.IR.Ty.vec.injEq] at hbl
    obtain rfl := Equiv.Bridge.Num.N_toNat_inj hbl.1.symm
    have hne : dtyp_is_empty (.DTYPE_Array true n' dt0) = false := by
      simp only [LLVM2Lean.IR.Ty.sized, Bool.and_eq_true, decide_eq_true_eq] at hsz
      obtain ⟨hpos, hsc⟩ := hsz
      have h0 : N.eqb n' 0 = false := by
        cases n' with
        | N0 => simp at hpos
        | Npos => rfl
      cases ht0 <;> simp_all [dtyp_is_empty, LLVM2Lean.IR.Ty.isScalar]
    have hpf : Equiv.Corr.ptrFreeD (.DTYPE_Array true n' dt0) = true := by
      have h := hx1
      simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at h
      cases ht0 <;> simp_all [Equiv.Corr.tyD3, Equiv.Corr.ptrFreeD]
    have hrel := Equiv.Ops.select_agree_vec μ.ι n' dt0 t0 ht0 hne vc v1 v2 xc x1 x2 hrc hr1 hr2
    have hnpv : ∀ v w, Vellvm.Semantics.Operations.Select.eval_select vc (.DTYPE_Array true n' dt0) v1 v2 = .raise_ret v →
        LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) (.vec n'.toNat t0) xc x1 x2 = .ok w →
        (∀ p, ¬ PtrIn p v) ∧ Equiv.Whole.RelF3.valNoprov w = false := by
      intro v w hv hw'
      have hrel' := hrel
      rw [hv, hw'] at hrel'
      cases hrel' with
      | val _ _ hvw =>
        exact noPtr_of_valRel hvw (TyRel.vec n' dt0 t0 ht0)
          (tyNoPtr_of_ptrFree (TyRel.vec n' dt0 t0 ht0) hpf)
    refine fin vc xc hvc hec hrel (fun v w hv hw' => ?_) (fun v w hv hw' _ _ hp' => ?_)
    · have hnp := hnpv v w hv hw'
      exact ⟨fun p hp' => absurd hp' (hnp.1 p), hnp.2⟩
    · exact absurd hp' ((hnpv v w hv hw').1 _)

/-- **`extractvalue` from an aggregate with a `ptr` part.** -/
theorem extractValue_sim4_ptr {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {dt : dtyp} {e : exp dtyp} {idxs : List Vellvm.Syntax.LLVMAst.int_syntax}
    {ρ : Env} {σ : Equiv.Bridge.VState} {s : St} {x : local_id} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_ExtractValue (dt, e) idxs) i) (hF : Equiv.Corr.opOkD4 false gl (.OP_ExtractValue (dt, e) idxs) = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → mentionsD y (.OP_ExtractValue (dt, e) idxs) = false)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_ExtractValue (dt, e) idxs), Equiv.Corr.opdPtrOkD y = true)
    (hG : GlobalsLive4 μ m genv s) (hgo : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_ExtractValue (dt, e) idxs), GlobalOpd m y.2) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op (.OP_ExtractValue (dt, e) idxs)), md)] [i] := by
  have hI0 := hI
  cases hI with
  | @extractValue _ _ _ t a is ht h1 hi =>
  obtain ⟨hops, hshape⟩ := Inst.wf_ok hw
  have ha : Equiv.Corr.tatomD4 gl (dt, e) = true := by
    simpa [Equiv.Corr.opOkD4, Equiv.Corr.opOkD] using hF
  have hp := hP (dt, e) (by simp [Equiv.Corr.opOpdsD])
  have hc1 := hops (a, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  obtain ⟨v1, x1, hv1, he1, hr1, hl1, hn1⟩ := opd_sim4 o hE h1 ha hp ht hc1 hL
    (NotArgv.of_not_mentions fun y hy => by simpa [mentionsD] using hxa y hy) hG
    (hgo (dt, e) (by simp [Equiv.Corr.opOpdsD]))
  have hsh := hshape
  simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  split at hsh
  case isFalse => cases hsh
  rename_i hsz
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hsz
  obtain ⟨t', htp⟩ := hsz.2
  obtain ⟨dt', hpd, hrt⟩ := Equiv.Sim.InstrF2.pathTy_of_path? is ht htp
  have hrel := Equiv.Ops.extract_agree μ.ι hr1 (Equiv.Corr.idxRel_of_lit hi) hpd
  refine op_finish4 cfg f fn lb o genv hE hI0 hx hL hM hfr _ _ dt'
    (fun r k st hst hgs => ?_) (fun sl β k => ?_) (by simpa [LLVM2Lean.IR.Inst.resultTy, htp] using hrt) hrel
    (Equiv.Sim.InstrF2.NoOom.extractValue _ _) (fun v w hv hw' => ⟨fun p hp' => hl1 p
      (extract_ptrIn _ _ _ _ hv hp'), extractValue_noprov _ _ _ hw' hn1⟩)
    (fun v w hv _ addr aid hp' => opd_leaf4 o hE h1 ha hp ht hc1 hL
      (NotArgv.of_not_mentions fun y hy => by simpa [mentionsD] using hxa y hy) hG
      (hgo (dt, e) (by simp [Equiv.Corr.opOpdsD])) hv1 (extract_ptrIn _ _ _ _ hv hp'))
  · rw [Equiv.Sim.InstrF2.denote_exp'_extractvalue, bind_bind]
    refine (Equiv.Sim.InstrF4Mem.VRun_atom4 r _ e _ st v1 (by rw [hst, hgs]; exact hv1)).trans ?_
    exact .refl _
  · simp only [LLVM2Lean.IR.Inst.exec, bind_assoc]
    rw [he1, Equiv.Ops.extractValue_MG]

/-- **`insertvalue` with an aggregate or element type that has a `ptr` part.** -/
theorem insertValue_sim4_ptr {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {dt det : dtyp} {e v : exp dtyp} {idxs : List Vellvm.Syntax.LLVMAst.int_syntax}
    {ρ : Env} {σ : Equiv.Bridge.VState} {s : St} {x : local_id} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_InsertValue (dt, e) (det, v) idxs) i) (hF : Equiv.Corr.opOkD4 false gl (.OP_InsertValue (dt, e) (det, v) idxs) = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → mentionsD y (.OP_InsertValue (dt, e) (det, v) idxs) = false)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_InsertValue (dt, e) (det, v) idxs), Equiv.Corr.opdPtrOkD y = true)
    (hG : GlobalsLive4 μ m genv s) (hgo : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_InsertValue (dt, e) (det, v) idxs), GlobalOpd m y.2) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op (.OP_InsertValue (dt, e) (det, v) idxs)), md)] [i] := by
  have hI0 := hI
  cases hI with
  | @insertValue _ _ _ _ _ t et a xo is ht hte h1 h2 hi =>
  obtain ⟨hops, hshape⟩ := Inst.wf_ok hw
  have hF' : Equiv.Corr.tatomD4 gl (dt, e) = true ∧ Equiv.Corr.tatomD4 gl (det, v) = true := by
    simpa [Equiv.Corr.opOkD4, Equiv.Corr.opOkD] using hF
  have hp1 := hP (dt, e) (by simp [Equiv.Corr.opOpdsD])
  have hp2 := hP (det, v) (by simp [Equiv.Corr.opOpdsD])
  have hc1 := hops (a, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hc2 := hops (xo, et) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hgv := hgo (det, v) (by simp [Equiv.Corr.opOpdsD])
  have hlf2 := fun {dv : dvalue} => opd_leaf4 (dv := dv) o hE h2 hF'.2 hp2 hte hc2 hL
    (NotArgv.of_not_mentions fun y hy => by have := hxa y hy; simp_all [mentionsD]) hG hgv
  obtain ⟨v1, x1, hv1, he1, hr1, hl1, hn1⟩ := opd_sim4 o hE h1 hF'.1 hp1 ht hc1 hL
    (NotArgv.of_not_mentions fun y hy => by have := hxa y hy; simp_all [mentionsD]) hG
    (hgo (dt, e) (by simp [Equiv.Corr.opOpdsD]))
  obtain ⟨v2, x2, hv2, he2, hr2, hl2, hn2⟩ := opd_sim4 o hE h2 hF'.2 hp2 hte hc2 hL
    (NotArgv.of_not_mentions fun y hy => by have := hxa y hy; simp_all [mentionsD]) hG
    (hgo (det, v) (by simp [Equiv.Corr.opOpdsD]))
  have hsh := hshape
  simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  split at hsh
  case isFalse => cases hsh
  rename_i hsz
  simp only [Bool.and_eq_true, beq_iff_eq] at hsz
  obtain ⟨dt', hpd, hrt⟩ := Equiv.Sim.InstrF2.pathTy_of_path? is ht hsz.2
  obtain rfl := TyRel.inj hrt hte
  have hrel := Equiv.Ops.insert_agree μ.ι hr1 hr2 (Equiv.Corr.idxRel_of_lit hi) hpd
  refine op_finish4 cfg f fn lb o genv hE hI0 hx hL hM hfr _ _ dt
    (fun r k st hst hgs => ?_) (fun sl β k => ?_) (by simpa [LLVM2Lean.IR.Inst.resultTy] using ht) hrel
    (Equiv.Sim.InstrF2.NoOom.insertValue _ _ _) (fun r w hv hw' => ⟨fun p hp' =>
      (insert_ptrIn _ _ _ _ _ hv hp').elim (hl1 p) (hl2 p), insertValue_noprov _ _ _ _ hw' hn1 hn2⟩)
    (fun r w hv _ addr aid hp' => (insert_ptrIn _ _ _ _ _ hv hp').elim
      (opd_leaf4 o hE h1 hF'.1 hp1 ht hc1 hL
        (NotArgv.of_not_mentions fun y hy => by have := hxa y hy; simp_all [mentionsD]) hG
        (hgo (dt, e) (by simp [Equiv.Corr.opOpdsD])) hv1)
      (hlf2 hv2))
  · rw [Equiv.Sim.InstrF2.denote_exp'_insertvalue, bind_bind]
    refine (Equiv.Sim.InstrF4Mem.VRun_atom4 r _ e _ st v1 (by rw [hst, hgs]; exact hv1)).trans ?_
    rw [bind_bind]
    refine (Equiv.Sim.InstrF4Mem.VRun_atom4 r _ v _ st v2 (by rw [hst, hgs]; exact hv2)).trans ?_
    exact .refl _
  · simp only [LLVM2Lean.IR.Inst.exec, bind_assoc]
    rw [he1, he2, Equiv.Ops.insertValue_MG]

end CaseB4b

/-- **An F4 operation other than `getelementptr`** (`InstrF3.op_sim3` with
`LocalsLive4` and `@g` operands, `opOkD4`; `hP` is `op_sim3`'s: no aggregate constant with a pointer
leaf, `WalkSideF4.opdPtrOk_walk4`). By `CodeFrag4.add`, `CodeSim4A`'s ok alternative includes
`CodeFrag4`, via `InstrF4Mem.CodeFrag4.add`: an op's pointer leaves are an operand's, a non-`ex` local by
`hxa` or `@g` as in `addr_leaf4` (`opOkD4` has no `inttoptr`); proved per case by `opd_leaf4` through
`op_finish4`'s `hfrag`. -/
theorem op_sim4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : Equiv.Bridge.VState} {s : St} {x : local_id} {op : exp dtyp}
    {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : ExpInstRel m sc op i)
    (hF : Equiv.Corr.opOkD4 false gl op = true)
    (hg : ∀ fl dt pe idxs, op ≠ .OP_GetElementPtr fl dt pe idxs)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → Equiv.Corr.mentionsD y op = false)
    (hG : GlobalsLive4 μ m genv s) (hgo : ∀ y ∈ Equiv.Corr.opOpdsD op, GlobalOpd m y.2)
    (hM : Equiv.Sim.InstrF3.MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD op, Equiv.Corr.opdPtrOkD y = true) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op op), md)] [i] := by
  by_cases hf : ∀ y ∈ Equiv.Corr.opOpdsD op, Equiv.Corr.ptrFreeD y.1 = true
  · exact op_sim4_ptrFree cfg f fn lb o genv hE hI hF hx hw hL hM hfr hP hf
  have hI' := hI
  open Equiv.Sim.InstrF3 Equiv.Corr in
  cases hI with
  | select => exact select_sim4_ptr cfg f fn lb o genv hE hI' hF hx hw hL hxa hM hfr hP hG hgo
  | extractValue => exact extractValue_sim4_ptr cfg f fn lb o genv hE hI' hF hx hw hL hxa hM hfr hP hG hgo
  | insertValue => exact insertValue_sim4_ptr cfg f fn lb o genv hE hI' hF hx hw hL hxa hM hfr hP hG hgo
  | gep => exact absurd rfl (hg _ _ _ _)
  | insertElement h1 h2 =>
    exfalso; apply hf
    simp [opOkD4, opOkD, opOpdsD] at hF ⊢
    exact ⟨ptrFreeD_of_vecIntD hF.1.1.1.1, ptrFreeD_of_tyRel_vec h1 h2 hF.1.1.1.1, rfl⟩
  | @cast conv dfrom dto e _ _ _ _ _ hc =>
    exfalso; apply hf
    simp only [opOpdsD, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    rcases conv with ⟨c⟩ | ⟨c⟩ <;> try (cases c)
    all_goals simp [opOkD4, opOkD] at hF
    all_goals (try rcases hF with hF | hF) <;> (try rcases hF with hF | hF) <;> simp_all [ptrFreeD_of_intTyD, ptrFreeD_of_vecIntD]
  | _ =>
    exfalso; apply hf
    simp [opOkD4, opOkD, opOpdsD] at hF ⊢
    all_goals (try rcases hF with hF | hF) <;> (try rcases hF with hF | hF) <;> simp_all [ptrFreeD_of_intTyD, ptrFreeD_of_vecIntD, ptrFreeD]

/-- **One F4 instruction that is not a call** (the dispatch of `walk_step4_instr'`): the head's
`InstRel` case picks `alloca_sim4`, `InstrF4Mem.load_sim4A`/`store_sim4A`/`gep_sim4A` or
`op_sim4`, with their premises read from `instrOkD4`. -/
theorem instr_sim4A {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : Equiv.Bridge.VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {i : Inst} (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {names libs : List function_id} {gl : List global_id} {ha : Bool}
    (hb : cfg.budget = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md i)
    (hnc : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs)
    (hF : Equiv.Corr.instrOkD4 false names libs gl ha (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y ins = false)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ y ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m y.2)
    (hP : ∀ y ∈ Equiv.Corr.instrOpdsD ins, Equiv.Corr.opdPtrOkD y = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ σ s.mem) (hNF : NoFrag4 μ s ex l) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [i] := by
  have hx : ∀ x, id = .IId x → x ∉ sc.filterMap _root_.id := by
    intro x hid hm; subst hid
    simp only [List.filterMap_append, slotOf, List.filterMap_cons, List.filterMap_nil] at hN
    exact (List.nodup_append.1 hN).2.2 x hm x (by simp) rfl
  cases hI with
  | call _ => exact absurd rfl (hnc _ _ _ _ _)
  | alloca ht hann hcount hal =>
    rename_i dt anns _ _ _ _
    have hF' : Equiv.Corr.memTyD dt = true ∧ anns.all Equiv.Corr.allocaAnnD = true := by
      simpa [Equiv.Corr.instrOkD4] using hF
    exact alloca_sim4 cfg f fn lb o genv hb hE (.alloca ht hann hcount hal) hF' (hx _ rfl) hw hM hL
      hA hVf hfr
  | load ht hann hp hal hmd =>
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
    obtain ⟨⟨⟨hd, -⟩, hat⟩, hacc⟩ := hF
    exact Equiv.Sim.InstrF4Mem.load_sim4A cfg f fn lb o genv hE (.load ht hann hp hal hmd)
      ⟨hd, atomD4_of_opdRel_ptr hp hat, hacc⟩ (hx _ rfl) hw hL
      (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
        simpa [Equiv.Corr.instrMentionsD] using hxa y hy))
      hG (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hM hNF hA hVf hfr
  | store ht hann hvo hp hal =>
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
    obtain ⟨⟨⟨⟨hd, hav⟩, -⟩, hat⟩, hacc⟩ := hF
    exact Equiv.Sim.InstrF4Mem.store_sim4A cfg f fn lb o genv hE (.store ht hann hvo hp hal)
      ⟨hd, atomD3_of_atomD4_memTy hvo hd hav, atomD4_of_opdRel_ptr hp hat, hacc⟩ hw hL
      (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
        have := hxa y hy
        simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
        exact this.2))
      hG (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hM hA hVf hfr
  | @op x e _ _ hER =>
    simp only [Equiv.Corr.instrOkD4] at hF
    by_cases hg : ∃ fl dt pe idxs, e = .OP_GetElementPtr fl dt pe idxs
    · obtain ⟨fl, dt, ⟨pt, pe⟩, idxs, rfl⟩ := hg
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Bool.false_or, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨⟨⟨hd, hpt⟩, hat⟩, hne⟩, hall⟩, hsz⟩ := hF
      have hpt' : pt = .DTYPE_Base .DTYPE_Pointer := by
        cases pt <;> simp_all [Equiv.Corr.ptrD]
        rename_i b; cases b <;> simp_all
      subst hpt'
      cases hER with
      | gep ht hO hIs =>
      have hint : idxs.all (fun (ti, _) => Equiv.Corr.intTyD ti) = true := by
        rw [List.all_eq_true] at hall ⊢
        intro y hy
        have := hall y hy
        simp only [Bool.and_eq_true] at this
        exact this.1
      exact Equiv.Sim.InstrF4Mem.gep_sim4A cfg f fn lb o genv hE (.gep ht hO hIs)
        ⟨hd, atomD4_of_opdRel_ptr hO hat, by simpa using hne, gepIdxs_atomD3 hIs hint, hsz⟩
        (hx _ rfl) hw hL
        (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
          have := hxa y hy
          simp only [Equiv.Corr.instrMentionsD, Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at this
          exact this.1))
        hG (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD, Equiv.Corr.opOpdsD])) hM hfr
    · exact op_sim4 cfg f fn lb o genv hE hER hF
        (fun fl dt pe idxs h => hg ⟨fl, dt, pe, idxs, h⟩) (hx _ rfl) hw hL
        (fun y hy => by simpa [Equiv.Corr.instrMentionsD] using hxa y hy) hG
        (fun y hy => hgo y (by simpa [Equiv.Corr.instrOpdsD] using hy)) hM hfr
        (fun y hy => hP y (by simpa [Equiv.Corr.instrOpdsD] using hy))

end Block

/-! ## The masked scope's SSA -/

theorem filterMap_mask_sublist (dead : List local_id) :
    ∀ sc : Equiv.Corr.Scope, ((maskSc dead sc).filterMap _root_.id).Sublist (sc.filterMap _root_.id)
  | [] => .slnil
  | none :: sc => by
    simpa [maskSc] using filterMap_mask_sublist dead sc
  | some y :: sc => by
    have ih := filterMap_mask_sublist dead sc
    by_cases hy : dead.contains y = true
    · simp only [maskSc, List.map_cons, Option.bind_some, hy, ite_true, List.filterMap_cons,
        id] at ih ⊢
      exact ih.cons _
    · simp only [maskSc, List.map_cons, Option.bind_some, hy, List.filterMap_cons,
        id] at ih ⊢
      exact ih.cons_cons _

/-! ## The walk's F4 premises (named gaps) -/

/-! ### `GlobalOpd` at a walk position -/
section
open Equiv.Corr

theorem mem_of_atomD4_glob {gl : List global_id} {g : global_id}
    (h : atomD4 gl (EXP_Ident (ID_Global g)) = true) : g ∈ gl := by
  simpa [atomD4] using h

theorem opd_glob_of_instrOkD4_false {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {id : instr_id} {ins : instr dtyp} (hok : instrOkD4 false names libs gl ha (id, ins) = true)
    {y : dtyp × exp dtyp} (hy : y ∈ instrOpdsD ins) {g : global_id}
    (hg : y.2 = EXP_Ident (ID_Global g)) : g ∈ gl := by
  obtain ⟨t, e⟩ := y
  simp only at hg; subst hg
  cases id <;> cases ins <;> simp only [instrOkD4, instrOpdsD, callOkD4] at hok hy
  case IId.INSTR_Op op =>
    unfold opOkD4 at hok
    cases op <;> simp only [opOpdsD, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hy <;>
      (try simp at hy)
    case OP_Conversion conv _ _ _ =>
      obtain ⟨rfl, rfl⟩ := hy
      cases conv with
      | CONV_Pure c => cases c <;> simp_all [opOkD, atomD, atomD4]
      | _ => simp_all [opOkD]
    case OP_GetElementPtr _ _ p idxs =>
      simp only [opOkD, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hok
      rcases hy with rfl | hy
      · exact mem_of_atomD4_glob hok.1.1.1.2
      · exact mem_of_atomD4_glob (hok.1.2 _ hy).2
    all_goals
      first
      | (obtain rfl | rfl | rfl := hy <;> simp_all [opOkD, atomD, atomD4, tatomD4, intAtomD])
      | (obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := hy <;> simp_all [opOkD, atomD, atomD4, tatomD4, intAtomD])
      | (obtain rfl | rfl := hy <;> simp_all [opOkD, atomD, atomD4, tatomD4, intAtomD])
      | (obtain rfl := hy; simp_all [opOkD, atomD, atomD4, tatomD4, intAtomD])
  all_goals first
    | (simp at hok; done)
    | (simp at hy; done)
    | skip
  all_goals simp at hy
  · obtain ⟨pa, hmem⟩ := hy
    rename_i fn _ _ _
    obtain ⟨ft, fe⟩ := fn
    revert hok; split
    · simp only [Bool.and_eq_true, List.all_eq_true]
      intro hok
      rename_i heq
      injection heq with _ h2; subst h2
      have := (hok.1.1.1.1.1.2 _ hmem).1
      simp only [tatomD4, Bool.and_eq_true] at this
      exact mem_of_atomD4_glob this.2
    · simp
  · subst hy; simp only [Bool.and_eq_true] at hok; exact mem_of_atomD4_glob hok.1.2
  · obtain ⟨pa, hmem⟩ := hy
    rename_i fn _ _ _
    obtain ⟨ft, fe⟩ := fn
    revert hok; split
    · simp only [Bool.and_eq_true, List.all_eq_true]
      intro hok
      rename_i heq
      injection heq with _ h2; subst h2
      have := (hok.1.1.1.1.1.2 _ hmem).1
      simp only [tatomD4, Bool.and_eq_true] at this
      exact mem_of_atomD4_glob this.2
    · simp
  · simp only [Bool.and_eq_true] at hok
    rcases hy with rfl | rfl
    · exact mem_of_atomD4_glob hok.1.1.1.2
    · exact mem_of_atomD4_glob hok.1.2


/-- **`opd_glob_of_instrOkD4_false` at any `fr`**: a `freeze`'s operand is an
`atomD4 gl` (the arm `fr && tyD2 x.1 && atomD4 gl x.2`); any other instruction is F4's
(`WalkSideF4.instrOkD4_false_of_nofrz`). -/
theorem opd_glob_of_instrOkD4 {fr : Bool} {names libs : List function_id} {gl : List global_id}
    {ha : Bool} {id : instr_id} {ins : instr dtyp} (hok : instrOkD4 fr names libs gl ha (id, ins) = true)
    {y : dtyp × exp dtyp} (hy : y ∈ instrOpdsD ins) {g : global_id}
    (hg : y.2 = EXP_Ident (ID_Global g)) : g ∈ gl := by
  by_cases hf : ∃ x, ins = INSTR_Op (OP_Freeze x)
  · obtain ⟨x, rfl⟩ := hf
    simp only [instrOpdsD, opOpdsD, List.mem_singleton] at hy; subst hy
    cases id with
    | IVoid _ => simp [instrOkD4] at hok
    | IId _ =>
      simp only [instrOkD4, opOkD4, opOkD, Bool.or_eq_true, Bool.and_eq_true] at hok
      rcases hok with hok | hok
      · simp [hg, intAtomD, atomD] at hok
      · exact mem_of_atomD4_glob (hg ▸ hok.2)
  · exact opd_glob_of_instrOkD4_false
      (WalkSideF4.instrOkD4_false_of_nofrz hok (fun x hx => hf ⟨x, hx⟩)) hy hg

theorem forall2_left' {α β} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Equiv.Corr.Forall2 R as bs) {a : α} (ha : a ∈ as) : ∃ b ∈ bs, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hr⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem globalOpd_of_mem {ws : List FnWit} {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hC : CorrWith ws q m) {g : raw_id} (hs : g ∈ globNamesD q) :
    Equiv.Sim.InstrF4Mem.GlobalOpd m (EXP_Ident (ID_Global g)) := by
  intro _ c hc
  simp only [globNamesD, List.mem_map] at hs
  obtain ⟨vg, hvg, hid⟩ := hs
  obtain ⟨gl, hgl, hr⟩ := forall2_left' hC.globals hvg
  have hgn := hr.1; rw [hid] at hgn; subst hgn
  have hs' : string.ofString gl.name = string.ofString gl.name := rfl
  have hnd := hC.2.2.2.2.2.2.1
  have hgm : gl.name ∈ m.globals.toList.map (·.name) := List.mem_map.2 ⟨gl, hgl, rfl⟩
  cases hc with
  | global _ _ => exact ⟨_, rfl⟩
  | @func _ f fn hf hn =>
    have heq : fn.name = gl.name := ofString_inj (hn.trans hs'.symm)
    have hfm : fn.name ∈ m.funcs.toList.map (·.name) :=
      List.mem_map.2 ⟨fn, Array.mem_toList_iff.2 (Array.mem_of_getElem? hf), rfl⟩
    rw [heq] at hfm
    rw [List.nodup_append] at hnd
    exact absurd rfl (hnd.2.2 _ (List.mem_append_left _ hgm) _ hfm)
  | @decl _ d dc hd hn _ =>
    have heq : dc.name = gl.name := ofString_inj (hn.trans hs'.symm)
    have hdm : dc.name ∈ m.decls.toList.map (·.name) :=
      List.mem_map.2 ⟨dc, Array.mem_toList_iff.2 (Array.mem_of_getElem? hd), rfl⟩
    rw [heq] at hdm
    rw [List.nodup_append, List.nodup_append] at hnd
    exact absurd rfl (hnd.1.2.2 _ hgm _ hdm)
end

/-- **Proved**: the head instruction's `@g` operands name global variables
(`GlobalOpd`): `atomX 4` admits `@g` only for a global of the module (`InF4D`'s `atomD4 gl`, `gl`
the global names), and names are unique across globals, functions and declarations
(`f4frD?`'s `nodupD`), so `ConstRel` at `ptr` picks `.global g 0`.
-/
theorem globalOpd_walk4 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL}
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label}
    {vb : VBlock} (hvb : vblockOf w d lb = some vb) {pre c : code dtyp} {id : instr_id}
    {ins : instr dtyp} {md : Equiv.Corr.VMd} (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) :
    ∀ y ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m y.2 := by
  intro y hy
  obtain ⟨t, e⟩ := y
  cases e
  case EXP_Ident i =>
    cases i
    case ID_Global g =>
      exact globalOpd_of_mem hC
        (opd_glob_of_instrOkD4 (WalkSideF4.instrOk_walk4 hD hH hvb hcodeV) hy rfl)
    all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
  all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h

/-- **`NoFrag4` at a walk position**: `InvF4`'s 4th conjunct is
`NoFrag4` at `cl.s0.setMem s.mem`, which differs from `s` only in the address table, read by the
global clause. `ha` (LLVM2Lean's table is the segment entry's: only `initModule` writes `addrs`) moves
it to `s` (`NoFragPres.noFrag4_of_invNoFrag`). -/
theorem noFrag4_walk4 {μ : MemMap} {x : VPos} {cl : Equiv.Whole.GlueF1.SegL} {ρ : Env} {s : St}
    {ex : Option local_id}
    (hinv : InvF4 μ ex x cl ρ s.mem) (ha : s.addrs.globals = cl.s0.addrs.globals) :
    NoFrag4 μ s ex (locals x.st) :=
  Equiv.Whole.NoFragPres.noFrag4_of_invNoFrag hinv.2.2.2.1 (fun _ _ h => ha ▸ h)

/-- **Global/const blocks have a positive alignment at a walk position**
(`excused4_global`'s `hKA`): `InvF4`'s `BlockSane4` conjunct (`BlockSane4.align_pos`) gives
`0 < k.align` at every block `μ` maps, so in particular at a global or constant one. -/
theorem globalAlign_walk4 {μ : MemMap} {q : mcfg dtyp} {d : VDef} {x : VPos}
    {cl : Equiv.Whole.GlueF1.SegL} {ρ : Env} {s : St} {fr : Bool} (_hD : Equiv.Corr.f4frD? fr q = true)
    (hinv : InvF4 μ (Equiv.Corr.argvOf d) x cl ρ s.mem) :
    ∀ aid b r k, μ.ι.blockOf aid = some (b, r) → s.mem.meta? b = some k →
      (k.kind = .global ∨ k.kind = .const) → 0 < k.align :=
  fun _ _ _ _ hb hk _ => hinv.2.2.2.2.2.align_pos hb hk
/-- **LLVM2Lean's global slots agree with the segment entry's** (`noFrag4_ok4`'s `hA`): `GlobalsInv`
at `cl.s0` and `GlobalsLive4` at the walk state `s` relate the same Vellvm pointer (`genv`'s, under the
global's name, `CorrWith.globals`) to `s0`'s and `s`'s slot, and `PtrRel.alloc` fixes the block. -/
theorem addrs_glob_of_inv {ws : List FnWit} {q : mcfg dtyp} {m : Module} {μ : MemMap}
    {genv : rmap dvalue} {s0 s : St} (hC : CorrWith ws q m) (hG : GlobalsInv μ q genv s0)
    (hGL : GlobalsLive4 μ m genv s) :
    ∀ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr), m.globals[g]? = some gl →
      s.addrs.globals[g]? = some pl → s0.addrs.globals[g]? = some pl := by
  intro g gl pl hgl hpl
  obtain ⟨pv, pl', hv, hpl', hr, hGP⟩ := hGL g gl hgl
  rw [hpl] at hpl'; cases hpl'
  have hlen := Equiv.Ops.MemInvInitF4.Forall2_length hC.globals
  have hgl' : m.globals.toList[g]? = some gl := by simpa using hgl
  have hlt : g < q.m_globals.length := by
    rw [hlen]; exact (List.getElem?_eq_some_iff.1 hgl').1
  obtain ⟨vg, hvg⟩ : ∃ vg, q.m_globals[g]? = some vg := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hrel := Equiv.Ops.MemInvInitF4.forall2_getElem? hC.globals hvg hgl'
  obtain ⟨pv0, pl0, hv0, hpl0, hr0⟩ := hG g vg hvg
  have e : RM.find vg.g_ident genv = Maps.lookup (raw_id.Name (string.ofString gl.name)) genv := by
    rw [hrel.1]; rfl
  rw [e, hv] at hv0; cases hv0
  obtain ⟨addr, aid, b, base, k, rfl, hb, -⟩ := hGP
  cases hr with
  | alloc _ _ _ _ hb1 =>
    cases hr0 with
    | alloc _ _ _ _ hb2 =>
      rw [hb1] at hb2; cases hb2; exact hpl0

/-- **Proved**:
`InvF4`'s `NoFrag4` conjunct across one F4 code step that is not a call (`walk_ok4`), by
`NoFrag4Code.noFrag4_step` from `CodeOk4A`'s `CodeFrag4` conjunct (each
`*_sim4A` records that it adds no fragment byte, maps new aids onto fragment-free blocks and makes
pointer leaves only as `LeafOk` allows). `hA` (`addrs_glob_of_inv`) moves a global's slot from the
walk state to `s0`, whose `addrs` `InvF4` reads. Read at the segment's entry state `cl.s0` with the
current memory, as `InvF4` reads it. Per `InstRel` case, from `NoFragPres.invNoFrag_step` and
`NoFrag4Code`'s step instances (`noFrag4_add`, `_gep`, `_store`, `_alloca`): F4 stores only at
`memTyD` (no `ptr`), so the step adds no fragment byte; a new pointer leaf is an operand local's,
`@g`'s or the new `alloca`'s (`LeafOk`). `CodeOk4A` does not record the bytes, so the instruction
(`hI`, `hF`) is a premise, and so is `hxa`: the instruction does not mention `ex`
(`WalkSideF4.argvFree_walk4`), else a copy of `argv` would point into its fragment block. -/
theorem noFrag4_ok4 {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : rmap dvalue} {μ : MemMap} {sc scI : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id}
    {l : local_env} {ρ : Env} {σ : Equiv.Bridge.VState} {s s0 : St} {id : instr_id}
    {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst} {names libs : List function_id}
    {gl : List global_id} {ha : Bool}
    (hI : InstRel m scI id ins md iL)
    (hF : Equiv.Corr.instrOkD4 false names libs gl ha (id, ins) = true)
    (hnc : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y ins = false)
    (hN : NoFrag4 μ (s0.setMem s.mem) ex l)
    (hA : ∀ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr), m.globals[g]? = some gl →
      s.addrs.globals[g]? = some pl → s0.addrs.globals[g]? = some pl)
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [iL] μ' l' ρ' σ' s') :
    NoFrag4 μ' (s0.setMem s'.mem) ex l' := by
  obtain ⟨hle, -, hMF', -, -, -, -, -, -, -, -, hB, hfresh, hleaf⟩ := hok
  refine Equiv.Sim.NoFrag4Code.noFrag4_step hN hle rfl hB (fun b k hk hks => hMF'.nofrag b k hk hks)
    hfresh ?_
  intro y v hy hey addr aid hp
  rcases hleaf y v hy hey addr aid hp with h | ⟨g, gl, pl, base, hg, hpl, hb⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨g, pl, base, hA g gl pl hg hpl, hb⟩)
  · exact .inr (.inr h)

/-- **`NoFrag4` across one F4 code step that is not a call, at the walk state**
(`walk_step4_instr'`): from the step's `CodeOk4A` alone. `CodeFrag4` gives no new fragment byte,
fresh aids on fragment-free blocks and `LeafOk` leaves; `MemF3.nofrag` the fragment-free stack;
`AddrsKeep.addrs_of_instsB_eq'` (the instruction is not a call, `hcI`, in block `lb`, `hb`) the
globals' table. Unlike `noFrag4_ok4` it reads `NoFrag4` at the walk state `s` itself, not at
`s0.setMem`. -/
theorem noFrag4_instr {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : rmap dvalue} {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id}
    {l : local_env} {ρ : Env} {σ : Equiv.Bridge.VState} {s : St} {pre : code dtyp}
    {iL : Inst} {b : Block}
    (hN : NoFrag4 μ s ex l) (hcI : ∀ c, iL ≠ .call c) (hb : fn.blocks[lb]? = some b)
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m f fn lb o genv μ sc Γ ex l ρ σ s pre [iL] μ' l' ρ' σ' s') :
    NoFrag4 μ' s' ex l' := by
  obtain ⟨hle, -, hMF', -, -, -, -, -, -, -, hrun, hB, hfresh, hleaf⟩ := hok
  have ha : s'.addrs = s.addrs :=
    @Equiv.Ops.AddrsKeep.addrs_of_instsB_eq' Who.main {} m f fn lb b ρ ρ' iL o s s' hcI hb hrun
  refine Equiv.Sim.NoFrag4Code.noFrag4_step hN hle (by rw [ha]) hB
    (fun b k hk hks => hMF'.nofrag b k hk hks) hfresh ?_
  intro y v hy hey addr aid hp
  rcases hleaf y v hy hey addr aid hp with h | ⟨g, gl, pl, base, hg, hpl, hb'⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨g, pl, base, hpl, hb'⟩)
  · exact .inr (.inr h)

/-- **`NoFrag4` across a `malloc`/`free`/`llvm.mem*` call site** (the library form of
`noFrag4_instr` for `walk_step4_lib`). `CodeOk4`, the ok case of `MallocSim4.mallocCall_sim4`/
`FreeSim4.freeCall_sim4`/`MemIntrSim4.memIntr_sim4`, records no bytes, so `CodeFrag4` and the globals' table (`hg`; a
library call is a call, so `AddrsKeep.addrs_of_instsB_eq'` does not apply) are premises. They are owed
by those call-site lemmas: `NoFrag4Mem`'s `noNewFrag_free`/`_memmove`, `byteAt_malloc`. -/
theorem noFrag4_lib {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : rmap dvalue} {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id}
    {l : local_env} {ρ : Env} {σ : Equiv.Bridge.VState} {s : St} {pre : code dtyp}
    {isp : List Inst}
    (hN : NoFrag4 μ s ex l)
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      Equiv.Sim.CodeSim4.CodeOk4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s')
    (hfr : Equiv.Sim.InstrF4Mem.CodeFrag4 m μ μ' s s' ex l l')
    (hg : s'.addrs.globals = s.addrs.globals) :
    NoFrag4 μ' s' ex l' := by
  obtain ⟨hle, -, hMF', -⟩ := hok
  obtain ⟨hB, hfresh, hleaf⟩ := hfr
  refine Equiv.Sim.NoFrag4Code.noFrag4_step hN hle hg hB
    (fun b k hk hks => hMF'.nofrag b k hk hks) hfresh ?_
  intro y v hy hey addr aid hp
  rcases hleaf y v hy hey addr aid hp with h | ⟨g, gl, pl, base, hg, hpl, hb'⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨g, pl, base, hpl, hb'⟩)
  · exact .inr (.inr h)

/-- **Proved**: `InvF4`'s `CalleeKeep4` conjunct across one F4 code step that is not a call
(`walk_ok4`): `CodeFrag4`'s `NoNewFrag` and `CodeKeep`'s kept records. The step writes no fragment
byte (`store` at `memTyD`, `alloca`'s poison bytes: `NoFrag4Code.noFrag4_store`/`_alloca`'s
`NoNewFrag` facts), keeps `addrs` (`AddrsKeep.addrs_of_instsB_eq`; read through `setMem` here, so
`rfl`) and frees or hides no global or constant block (`free` is a library call, not an `InstRel`
step). Composed with the conjunct before the step (`NoNewFrag.trans`). -/
theorem calleeKeep4_ok4 {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : rmap dvalue} {μ : MemMap} {sc scI : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id}
    {l : local_env} {ρ : Env} {σ : Equiv.Bridge.VState} {s s0 : St} {id : instr_id}
    {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst} {names libs : List function_id}
    {gl : List global_id} {ha : Bool}
    (hI : InstRel m scI id ins md iL)
    (hF : Equiv.Corr.instrOkD4 false names libs gl ha (id, ins) = true)
    (hnc : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs)
    (hK : GlueF4.CalleeKeep4 s0 (s0.setMem s.mem))
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [iL] μ' l' ρ' σ' s') :
    GlueF4.CalleeKeep4 s0 (s0.setMem s'.mem) := by
  obtain ⟨-, -, -, -, -, -, hK', -, -, -, -, hB, -, -⟩ := hok
  refine ⟨fun b o q j as h => hK.1 b o q j as (hB b o q j as h), rfl, ?_⟩
  intro b k hk hg hl hh
  obtain ⟨k', hk', hkk, hl', hh'⟩ := hK.2.2 b k hk hg hl hh
  exact ⟨k', hK'.2.1 b k' hk', hkk, hl', hh'⟩

/-- **Proved**: `InvF4`'s `BlockSane4` conjunct across one F4 code step that is not a call
(`walk_ok4`). A block `μ` already mapped keeps its record (`CodeKeep`'s second conjunct, with
`MemRel.mapped` for the record before the step); a block the step maps fresh is an `alloca`'s stack
block, visible and with a positive alignment (`AllocaNew`). -/
theorem blockSane4_ok4 {μ μ' : MemMap} {mem mem' : Mem} {pre : code dtyp} {l' : local_env}
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, mem.meta? b = some k)
    (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ mem) (hle : μ.Le μ')
    (hnew : Equiv.Sim.InstrF3.AllocaNew μ μ' mem' pre l')
    (hmeta : ∀ b k, mem.meta? b = some k → mem'.meta? b = some k) :
    Equiv.Sim.BlockSane4.BlockSane4 μ' mem' := by
  intro aid b base k hb hk
  cases h0 : μ.ι.blockOf aid with
  | none =>
    obtain ⟨-, -, -, -, k', -, -, hk', hstk, -, hh, -, -, -, -, hpos⟩ := hnew aid b base h0 hb
    rw [hk] at hk'; cases hk'
    exact ⟨hpos, fun _ _ => hh, fun _ hf => by rw [hstk] at hf; cases hf⟩
  | some e =>
    have he := hle.ι _ _ h0; rw [hb] at he; cases he
    obtain ⟨k0, hk0⟩ := hmap aid b base h0
    have := hmeta _ _ hk0; rw [hk] at this; cases this
    exact hBK aid b base k h0 hk0

/-- `calleeKeep4_lib` from `NoNewFrag` alone (`CodeFrag4`'s first clause), for `malloc`, whose new
heap leaf is outside `CodeFrag4`'s leaf clause (its `NoFrag4` is `NoFrag4Mem.noFrag4_malloc`). -/
theorem calleeKeep4_lib' {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : rmap dvalue} {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id}
    {l : local_env} {ρ : Env} {σ : Equiv.Bridge.VState} {s s0 : St} {pre : code dtyp}
    {isp : List Inst}
    (hK : GlueF4.CalleeKeep4 s0 (s0.setMem s.mem))
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      Equiv.Sim.CodeSim4.CodeOk4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s')
    (hB : ∀ b o q j as, s'.mem.byteAt b o = .frag q j as → s.mem.byteAt b o = .frag q j as) :
    GlueF4.CalleeKeep4 s0 (s0.setMem s'.mem) := by
  obtain ⟨-, -, -, -, -, -, hK', -⟩ := hok
  refine ⟨fun b o q j as h => hK.1 b o q j as (hB b o q j as h), rfl, ?_⟩
  intro b k hk hg hl hh
  obtain ⟨k', hk', hkk, hl', hh'⟩ := hK.2.2 b k hk hg hl hh
  rcases hK'.2.1 b k' hk' with h | ⟨⟨fam, hf⟩, -, -⟩
  · exact ⟨k', h, hkk, hl', hh'⟩
  · rcases hg with hg | hg <;> rw [← hkk, hf] at hg <;> cases hg

/-- **`CalleeKeep4` across a `malloc`/`free`/`llvm.mem*` call site** (the library form
of `calleeKeep4_ok4` for `walk_step4_lib`, next to `noFrag4_lib`). `NoNewFrag` is `CodeFrag4`'s first
clause, which the call-site lemmas owe (as for `noFrag4_lib`); the global blocks' records are
`CodeOk4`'s `CodeKeep`; the globals' table is read through `setMem`, so `rfl`. -/
theorem calleeKeep4_lib {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : rmap dvalue} {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id}
    {l : local_env} {ρ : Env} {σ : Equiv.Bridge.VState} {s s0 : St} {pre : code dtyp}
    {isp : List Inst}
    (hK : GlueF4.CalleeKeep4 s0 (s0.setMem s.mem))
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      Equiv.Sim.CodeSim4.CodeOk4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s')
    (hfr : Equiv.Sim.InstrF4Mem.CodeFrag4 m μ μ' s s' ex l l') :
    GlueF4.CalleeKeep4 s0 (s0.setMem s'.mem) :=
  calleeKeep4_lib' hK hok hfr.1

/-- `noFrag4_resume4` with the call's result bound to a pointer-free value (F4's calls return
integers or nothing). -/
theorem noFrag4_resume4_add {μ μ' : MemMap} {s1 s2 : St} {ex : Option local_id} {l : local_env}
    {m : Mem} {ρ : Env} (hN : NoFrag4 μ s1 ex l) (hLL : LocalsLive4 μ m ex l ρ) (hle : μ.Le μ')
    (hK : GlueF4.CalleeKeep4 s1 s2) {x : local_id} {v : dvalue}
    (hv : ∀ p, ¬ Equiv.Sim.InstrF3.PtrIn p v) : NoFrag4 μ' s2 ex (Maps.add x v l) :=
  Equiv.Sim.NoFrag4Code.noFrag4_add_noPtr (noFrag4_resume4 hN hLL hle hK) hv

/-! ### `excusedI4_excusedV4`: an F4 excuse at the head is an excused Vellvm segment

The stack part is `RelF3Excused`'s argument (`access_case_of`/`gep_case_of`) at F4's invariant
`LiveF4`: when the head's address operand is a local holding a stack pointer, `LocalsLiveF4`'s
allocation clause gives its logged live stack block (`StackAt`). An address through `@g` or a local
holding a global/const or heap pointer is `excused4_global`/`excused4_heap`: `RunF3On4` reads `Bad`
at the log overlaid with the globals and `HeapAid` carries `(x.log aid).isSome`. -/

/-- The address operand of an F4 `load`/`store`/`getelementptr`. -/
def headAddr4 : instr dtyp → Option (exp dtyp)
  | INSTR_Load _ (_, e) _ => some e
  | INSTR_Store _ (_, e) _ => some e
  | INSTR_Op (OP_GetElementPtr _ _ (_, e) _) => some e
  | _ => none

theorem atomVal4_of_not_global {l : local_env} {genv : rmap dvalue} {t : Option dtyp}
    {e : exp dtyp} (h : Equiv.Sim.LocalsLive4.isGlobalD e = false) :
    Equiv.Sim.LocalsLive4.atomVal4 l genv t e = Equiv.Sim.InstrF3.atomVal3 l t e := by
  cases e <;> try rfl
  rename_i i
  cases i
  · simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
  · rfl

open Equiv.Whole.RelF3Excused in
/-- **`excusedI3_bad` at F4's instructions** (`instrOkD4`), with the address's stack block given by
`StackAt` instead of F3's `LocalsLive` pair. -/
theorem excusedI3_bad4 {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem} {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {post : code dtyp}
    (hc : y.top.code = vi :: post) (hF : Equiv.Corr.instrOkD4 false names libs gl ha vi.1 = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ y.st.1 m)
    (hP0 : ∀ i v, Maps.lookup i (locals y.st) = some v →
      ∀ p ∈ Equiv.Whole.RelF3.dvPtrs v, (∃ aid, p.2 = some [aid]) ∨ p.2 = some [])
    (hLM : Equiv.Whole.RelF3.LogMatch μ y m)
    (hSt : ∀ e, headAddr4 vi.1.2 = some e → StackAt μ y m e)
    (hkpos : StackAlignPos μ m) (hlpos : LogAlignPos y.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned y.log)
    (hE : Equiv.Sim.InstrF3.ExcusedI3 μ y.st.1 m (locals y.st) vi) :
    Equiv.Whole.RunHypF3.Bad F y := by
  rcases hE with hE | hE
  · have hF3 : Equiv.Corr.instrOkD3 false [] ha vi.1 = true := by
      obtain ⟨⟨iid, i⟩, md⟩ := vi
      cases iid <;> cases i <;> simp only [Equiv.Sim.InstrF3.MemBoundFails] at hE
      simpa [Equiv.Corr.instrOkD3, Equiv.Corr.instrOkD4] using hF
    exact Or.inr (Or.inr (Or.inr (memBoundFails_bad F hc hF3 hE)))
  obtain ⟨⟨iid, i⟩, md⟩ := vi
  cases i with
  | INSTR_Load t pe anns =>
    obtain ⟨pt, e⟩ := pe
    cases iid with
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
    | IId id =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨hmt, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hh : Equiv.Whole.RunHypF3.headAccess y =
            some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e) := by
          simp [Equiv.Whole.RunHypF3.headAccess, hc, Equiv.Ops.ptrT]
        exact access_case_of (F := F) (w := false) hh hmt hok hM hP0 hLM (hSt e rfl)
          hkpos hlpos hLA hE
      | _ => simp [Equiv.Corr.ptrD] at hpt
  | INSTR_Store tv pe anns =>
    obtain ⟨t, v⟩ := tv
    obtain ⟨pt, e⟩ := pe
    cases iid with
    | IId _ => simp [Equiv.Corr.instrOkD4] at hF
    | IVoid id =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨⟨hmt, -⟩, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hh : Equiv.Whole.RunHypF3.headAccess y =
            some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e) := by
          simp [Equiv.Whole.RunHypF3.headAccess, hc, Equiv.Ops.ptrT]
        exact access_case_of (F := F) (w := true) hh hmt hok hM hP0 hLM (hSt e rfl)
          hkpos hlpos hLA hE
      | _ => simp [Equiv.Corr.ptrD] at hpt
  | INSTR_Op op =>
    cases op with
    | OP_GetElementPtr fl t pe idxs =>
      obtain ⟨pt, e⟩ := pe
      cases iid with
      | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
      | IId id =>
        simp only [Equiv.Corr.instrOkD4, Equiv.Corr.opOkD4, Bool.or_eq_true,
          Bool.and_eq_true] at hF
        have hpt : Equiv.Corr.ptrD pt = true := by
          rcases hF with hF | hF
          · simp [Equiv.Corr.opOkD] at hF
          · exact hF.1.1.1.1.2
        cases pt with
        | DTYPE_Base b =>
          cases b <;> simp [Equiv.Corr.ptrD] at hpt
          exact Or.inr (Or.inl (gep_case_of (F := F) hc hM hLM (hSt e rfl) hE))
        | _ => simp [Equiv.Corr.ptrD] at hpt
    | _ => simp [Equiv.Sim.InstrF3.ExcusedRest] at hE
  | _ => simp [Equiv.Sim.InstrF3.ExcusedRest] at hE

/-! ### Heap copies of `RelF3Excused`'s access/gep cases (`excused4_heap`)

`RelF3Excused.access_bad`/`access_case_of`/`gep_case_of` read a live logged *stack* block
(`StackAt`). At a heap block (`HeapAt`) the facts come from `HeapAid`'s log conjunct, `LogMatch`
and `HeapLogged` (not hidden, positive alignment, Vellvm's size at most the block's); the block is
not dead (`HeapNotDead`) but may be freed, which no `BlockExcused` disjunct other than
range/size/zero-size reads, so `access_bad_heap` does not assume it alive. -/

/-- **The address operand `e`, a local holding a one-allocation pointer, is into a logged heap
block** that is not hidden, has a positive alignment and a size at least Vellvm's, and whose family
is `malloc` (`BlockSane4.heap_malloc`; `BlockMeta.readOnly` covers `.heap .libRO`,
`IR/Memory/Mem.lean:220-221`). -/
def HeapAt (μ : MemMap) (y : VPos) (m : LLVM2Lean.IR.Mem) (e : exp dtyp) : Prop :=
  ∀ x addr aid, e = EXP_Ident (ID_Local x) →
    Maps.lookup x (Equiv.Sim.VInstr.locals y.st) = some (Equiv.Ops.vptr (addr, some [aid])) →
    ∃ le b k fam, y.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ m.meta? b = some k ∧
      k.kind = .heap fam ∧ k.hidden = false ∧ 0 < k.align ∧ μ.size aid ≤ k.size ∧ fam = .malloc

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (Bad headAccess EvalTo ptrOf LogE) in
/-- `RelF3Excused.access_bad` at a heap block: `k.live ≠ .dead` in place of alive (a freed block
is excused only by range, size or a zero-byte access), and `readOnly`/`func` refuted by the kind
(`.heap .malloc`, `hfam`). -/
theorem access_bad_heap {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem} {t du : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)}
    {addr : Z} {aid : N} {le : LogE} {b : LLVM2Lean.IR.BlockId} {k : LLVM2Lean.IR.BlockMeta}
    {fam : Fam} {w : Bool}
    (hh : headAccess y = some (t, Equiv.Whole.RunHypF3.accAlign t anns, du, e))
    (hv : EvalTo F (some du) e y.st (Equiv.Ops.vptr (addr, some [aid])))
    (hlog : y.log aid = some le) (_hbo : μ.ι.blockOf aid = some (b, le.base))
    (_hk : m.meta? b = some k) (hnd : k.live ≠ .dead) (hhid : k.hidden = false)
    (hheap : k.kind = .heap fam) (hfam : fam = .malloc)
    (hsz : le.size.toNat = μ.size aid)
    (hla : ∀ al ∈ [1, 2, 4, 8], al ∣ le.align.toNat → al ∣ k.align)
    (hbase : 0 < le.base.toInt)
    (hacc : Equiv.Sim.InstrF3.accAlign t anns ∈ [1, 2, 4, 8])
    (hn : 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat)
    (hkpos : 0 < k.align)
    (hE : Equiv.Sim.InstrF3.BlockExcused μ aid k (addr.toInt - le.base.toInt)
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat
      (Equiv.Sim.InstrF3.accAlign t anns) w) :
    Bad F y := by
  have hp : ptrOf (Equiv.Ops.vptr (addr, some [aid])) = some (addr, aid) := by
    simp [ptrOf, Equiv.Bridge.VPtr.aid?]
  generalize hoff : addr.toInt - le.base.toInt = off at hE
  have hrange : ¬ (0 ≤ off ∧ off < 2 ^ 64) → Bad F y := by
    intro hr
    by_cases h0 : 0 ≤ off
    · refine Or.inl (Or.inl ⟨t, _, du, e, _, addr, aid, hh, hv, hp, ?_⟩)
      intro ⟨_, h2⟩; apply hr; omega
    · refine Or.inl (Or.inr ⟨t, _, du, e, _, addr, aid, le, hh, hv, hp, hlog, ?_⟩)
      simp only [Equiv.Whole.RunHypF3.inAlloc, hoff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact Or.inl h0
  rcases hE with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | h | h
  · exact hrange h
  · exact absurd h hnd
  · rw [hhid] at h; cases h
  · by_cases hr : 0 ≤ off ∧ off < 2 ^ 64
    · refine Or.inr (Or.inr (Or.inl ⟨t, _, du, e, _, addr, aid, le, hh, hv, hp, hlog, ?_⟩))
      intro ⟨h1, h2⟩
      apply h
      have hk1 : Equiv.Sim.InstrF3.accAlign t anns ∣ k.align := hla _ hacc h1
      refine ⟨hkpos, Nat.mod_eq_zero_of_dvd hk1, ?_⟩
      rw [BitVec.toNat_ofInt]
      have hoffn : ((off.toNat : Nat) : Int) = off := Int.toNat_of_nonneg hr.1
      have e1 : (off % ((2 ^ 64 : Nat) : Int)).toNat = off.toNat := by
        rw [Int.emod_eq_of_lt hr.1 (by simpa using hr.2)]
      rw [e1]
      apply Nat.mod_eq_zero_of_dvd
      have : (Equiv.Sim.InstrF3.accAlign t anns : Int) ∣ (off.toNat : Int) := by
        rw [hoffn, ← hoff]; exact h2
      exact Int.natCast_dvd_natCast.mp this
    · exact hrange hr
  · simp [LLVM2Lean.IR.BlockMeta.readOnly, hheap, hfam] at h
  · refine Or.inl (Or.inr ⟨t, _, du, e, _, addr, aid, le, hh, hv, hp, hlog, ?_⟩)
    simp only [Equiv.Whole.RunHypF3.inAlloc, hoff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  · rw [hheap] at h; cases h
  · omega

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (Bad headAccess EvalTo ptrOf LogE) in
/-- `RelF3Excused.access_case_of` at a heap block (`HeapAt`). -/
theorem access_case_of_heap {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem}
    {t : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {w : Bool}
    (hh : headAccess y = some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e))
    (hmt : Equiv.Corr.memTyD t = true) (hok : Equiv.Corr.accessAnnOkD anns = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ y.st.1 m)
    (hP0 : ∀ i v, Maps.lookup i (Equiv.Sim.VInstr.locals y.st) = some v →
      ∀ p ∈ Equiv.Whole.RelF3.dvPtrs v, (∃ aid, p.2 = some [aid]) ∨ p.2 = some [])
    (hLM : Equiv.Whole.RelF3.LogMatch μ y m) (hS : HeapAt μ y m e)
    (hlpos : LogAlignPos y.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned y.log)
    (hE : ∃ a, Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals y.st) (some Equiv.Ops.ptrT) e = some a ∧
        ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = 0 ∨
          Equiv.Sim.InstrF3.AccessExcused μ m a
            (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat
            (Equiv.Sim.InstrF3.accAlign t anns) w ∨
          Equiv.Sim.InstrF3.VAlignFails a anns)) :
    Bad F y := by
  have hn := memTyD_storeSize_pos hmt
  obtain ⟨a, ha, hE⟩ := hE
  have hblk : ∀ addr aid, a = Equiv.Ops.vptr (addr, some [aid]) →
      ∃ le b k fam, y.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ m.meta? b = some k ∧
        k.kind = .heap fam ∧ k.hidden = false ∧ 0 < k.align ∧ μ.size aid ≤ k.size ∧ fam = .malloc := by
    intro addr aid hav
    subst hav
    obtain ⟨x, hx, hlx⟩ := atom_ptr_local ha rfl
    exact hS x addr aid hx hlx
  rcases hE with h0 | ⟨addr, aid, b, base, k, rfl, hb, hk, hBE⟩ | ⟨al, p, hal, hap, hfail, hpe⟩
  · omega
  · obtain ⟨le, b', k', fam, hl, hb', hk', hheap, hhid, hkpos, -, hfam⟩ := hblk addr aid rfl
    rw [hb] at hb'; simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hk] at hk'; cases hk'
    obtain ⟨b2, k2, hb2, hk2, hsz, hla⟩ := hLM aid le hl
    rw [hb] at hb2; simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, -⟩ := hb2
    rw [hk] at hk2; cases hk2
    exact access_bad_heap hh (evalTo_atom3 ha) hl hb hk (hM.inv.heapNotDead b k fam hk hheap) hhid
      hheap hfam hsz hla (hM.vab.base aid b le.base k hb hk).1 (accAlign_mem hok) hn hkpos hBE
  · subst hap
    rcases atom_ptr_cases ha with ⟨x, hx, hlx⟩ | hnil
    · rcases hP0 x _ hlx p (by simp [Equiv.Whole.RelF3.dvPtrs]) with hp1 | hp2
      · obtain ⟨aid, hpa⟩ := hp1
        obtain ⟨le, -, -, -, hl, -⟩ := hblk p.1 aid (by cases p; simp_all [Equiv.Ops.vptr])
        refine Or.inr (Or.inr (Or.inl ?_))
        refine ⟨t, _, _, e, _, p.1, aid, le, hh, evalTo_atom3 ha, ?_, hl, ?_⟩
        · obtain ⟨pa, pp⟩ := p
          simp only at hpa; subst hpa
          simp [ptrOf, Equiv.Bridge.VPtr.aid?]
        · intro hc
          have hk : Equiv.Whole.RunHypF3.accAlign t anns =
              Z.to_N (Vellvm.Semantics.Attributes.denote_int_syntax al) := by
            simp [Equiv.Whole.RunHypF3.accAlign, Vellvm.Semantics.Attributes.explicit_alignment, hal,
              Vellvm.Numeric.Rocqlib.option_map]
          have := Equiv.Whole.RunHypF3.ptrAligned_of_log p _ le (hLA aid le hl) (hlpos aid le hl) hc
          rw [hk, hfail] at this; cases this
      · exact absurd hp2 hpe
    · exact absurd hnil hpe

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (BadInbounds ptrOf) in
/-- `RelF3Excused.gep_case_of` at a heap block: `HeapLogged`'s `μ.size aid ≤ k.size` in place of
`size_le_block`. -/
theorem gep_case_of_heap {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem}
    {id : raw_id} {fl : gep_flags} {t : dtyp} {e : exp dtyp} {idxs : List (dtyp × exp dtyp)}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : y.top.code = ((IId id, INSTR_Op (OP_GetElementPtr fl t (Equiv.Ops.ptrT, e) idxs)), md) :: c)
    (hM : Equiv.Sim.InstrF3.MemF3 μ y.st.1 m)
    (hLM : Equiv.Whole.RelF3.LogMatch μ y m) (hS : HeapAt μ y m e)
    (hE : ∃ a vs, Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals y.st) (some Equiv.Ops.ptrT) e = some a ∧
        idxs.mapM (fun (t, x) => Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals y.st) (some t) x) = some vs ∧
        Equiv.Sim.InstrF3.GepExcused μ m fl t a vs) :
    BadInbounds F y := by
  obtain ⟨a, vs, ha, hvs, hGE⟩ := hE
  rcases hGE with ⟨hfl, addr, aid, b, base, k, steps, rfl, hb, hk, hst, hG⟩ |
    ⟨hin, hz, addr, steps, rfl, hne, hst⟩
  rotate_left
  · obtain ⟨hlen, hzip⟩ := mapM_atoms hvs
    exact Or.inr ⟨id, fl, t, Equiv.Ops.ptrT, e, idxs, md, c, addr, vs, steps, hc, hin,
      evalTo_atom3 ha, hne, hlen, fun ie w hm => evalTo_atom3 (hzip ie w hm), hst, hz⟩
  obtain ⟨x, hx, hlx⟩ := atom_ptr_local ha rfl
  obtain ⟨le, b', k', fam, hl, hb', hk', -, -, -, hle, -⟩ := hS x addr aid hx hlx
  rw [hb] at hb'; simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [hk] at hk'; cases hk'
  obtain ⟨b2, k2, hb2, hk2, hsz, -⟩ := hLM aid le hl
  obtain ⟨hlen, hzip⟩ := mapM_atoms hvs
  refine Or.inl ⟨id, fl, t, Equiv.Ops.ptrT, e, idxs, md, c, _, vs, addr, aid, le, steps, hc, hfl,
    evalTo_atom3 ha, by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hl, hlen,
    fun ie w hm => evalTo_atom3 (hzip ie w hm), hst, ?_⟩
  rcases hG with hG | hG
  · exact absurd (hM.vab.base aid b le.base k hb hk) hG
  · cases hio : Equiv.Whole.RunHypF3.gepInObject fl.gep_nuw
        (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
        (addr.toInt - le.base.toInt) le.size.toNat steps
    · rfl
    · rw [gepInObject_mono (by omega) hio] at hG; cases hG

open Equiv.Whole.RunHypF3 (Bad headAccess EvalTo ptrOf LogE) in
/-- A `logG` entry with its LLVM2Lean block facts. -/
def GEntry (μ : MemMap) (mem : Mem) (y : VPos) (aid : N) : Prop :=
  ∃ (le : LogE) (b : BlockId) (k : BlockMeta), y.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
    le.size.toNat = μ.size aid ∧ (∀ al ∈ [1, 2, 4, 8], al ∣ le.align.toNat → al ∣ k.align) ∧
    0 < le.align.toNat ∧ (le.align.toNat : Int) ∣ le.base.toInt

open Equiv.Whole.RunHypF3 (Bad headAccess EvalTo ptrOf LogE) in
theorem gEntry_logG {μ : MemMap} {q : mcfg dtyp} {genv : rmap dvalue} {x : VPos} {mem0 mem : Mem}
    {aid : N} (hLM : RelF3.LogMatch μ x mem) (hlp : Equiv.Whole.GlueF3.LogAlignPos x.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned x.log) (hGLog : GlueF4.GlobalsLogInv μ q genv mem0)
    (hFK : Equiv.Whole.GlueF3.FixedKept mem0 mem) (hg : globals x.st = genv)
    (h : (GlueF4.logG q x aid).isSome = true) : GEntry μ mem (GlueF4.withLogG q x) aid := by
  cases hx : x.log aid with
  | some le =>
    have hl : (GlueF4.withLogG q x).log aid = some le := by
      simp [GlueF4.withLogG, GlueF4.logG, hx]
    obtain ⟨b, k, hb, hk, hs, hal⟩ := hLM aid le hx
    exact ⟨le, b, k, hl, hb, hk, hs, hal, hlp aid le hx, hLA aid le hx (hlp aid le hx)⟩
  | none =>
    have hl : (GlueF4.withLogG q x).log aid = GlueF4.globalLogE q x aid := by
      simp [GlueF4.withLogG, GlueF4.logG, hx]
    obtain ⟨le, hle⟩ := Option.isSome_iff_exists.mp h
    have hge : GlueF4.globalLogE q x aid = some le := by
      simpa [GlueF4.logG, hx] using hle
    rw [← hl] at hge
    have hge' := hge
    rw [hl] at hge'
    obtain ⟨g, hgm, hgf⟩ := List.exists_of_findSome?_eq_some hge'
    split at hgf
    · rename_i gv hgv
      split at hgf
      · rename_i addr aid' hp
        split at hgf
        · rename_i heq
          subst heq
          cases hgf
          rw [hg] at hgv
          obtain ⟨hGL, hGA, -⟩ := hGLog
          cases gv with
          | DVALUE_Base bv =>
            cases bv with
            | DVALUE_Pointer pv =>
              simp only [ptrOf, Option.map_eq_some_iff, Prod.mk.injEq] at hp
              obtain ⟨a0, ha0, rfl, rfl⟩ := hp
              obtain ⟨aid1, b, k0, ha1, hb, hk0, hs, hal, -⟩ := hGL g hgm pv hgv
              rw [ha0] at ha1; cases ha1
              obtain ⟨k, hk, hfx⟩ := hFK b k0 hk0
              obtain ⟨hpos, hdvd⟩ := hGA g hgm pv hgv
              refine ⟨_, b, k, hge, hb, hk, hs, fun al _ hd => ?_, hpos, hdvd⟩
              have : k.align = k0.align := congrArg Fixed.align hfx
              rw [this]; exact hal al hd
            | _ => simp [ptrOf] at hp
          | _ => simp [ptrOf] at hp
        · cases hgf
      · cases hgf
    · cases hgf

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (Bad headAccess EvalTo ptrOf LogE) in
/-- `access_bad_heap` at a live visible global/const block: the read-only disjunct is left to the
caller (`BadConstWrite`). -/
theorem access_bad_glob {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {t du : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)}
    {addr : Z} {aid : N} {le : LogE} {k : LLVM2Lean.IR.BlockMeta} {w : Bool}
    (hh : headAccess y = some (t, Equiv.Whole.RunHypF3.accAlign t anns, du, e))
    (hv : EvalTo F (some du) e y.st (Equiv.Ops.vptr (addr, some [aid])))
    (hlog : y.log aid = some le) (hal : k.live = .alive) (hhid : k.hidden = false)
    (hkind : k.kind = .global ∨ k.kind = .const)
    (hsz : le.size.toNat = μ.size aid)
    (hla : ∀ al ∈ [1, 2, 4, 8], al ∣ le.align.toNat → al ∣ k.align)
    (hacc : Equiv.Sim.InstrF3.accAlign t anns ∈ [1, 2, 4, 8])
    (hn : 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat)
    (hkpos : 0 < k.align) (hbase : 0 < le.base.toInt)
    (hE : Equiv.Sim.InstrF3.BlockExcused μ aid k (addr.toInt - le.base.toInt)
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat
      (Equiv.Sim.InstrF3.accAlign t anns) w) :
    Bad F y ∨ (w = true ∧ k.readOnly = true) := by
  have hp : ptrOf (Equiv.Ops.vptr (addr, some [aid])) = some (addr, aid) := by
    simp [ptrOf, Equiv.Bridge.VPtr.aid?]
  generalize hoff : addr.toInt - le.base.toInt = off at hE
  have hrange : ¬ (0 ≤ off ∧ off < 2 ^ 64) → Bad F y := by
    intro hr
    by_cases h0 : 0 ≤ off
    · refine Or.inl (Or.inl ⟨t, _, du, e, _, addr, aid, hh, hv, hp, ?_⟩)
      intro ⟨_, h2⟩; apply hr; omega
    · refine Or.inl (Or.inr ⟨t, _, du, e, _, addr, aid, le, hh, hv, hp, hlog, ?_⟩)
      simp only [Equiv.Whole.RunHypF3.inAlloc, hoff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact Or.inl h0
  rcases hE with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hw, _, h⟩ | ⟨_, h⟩ | h | h
  · exact .inl (hrange h)
  · rw [hal] at h; cases h
  · rw [hhid] at h; cases h
  · by_cases hr : 0 ≤ off ∧ off < 2 ^ 64
    · refine .inl (Or.inr (Or.inr (Or.inl ⟨t, _, du, e, _, addr, aid, le, hh, hv, hp, hlog, ?_⟩)))
      intro ⟨h1, h2⟩
      apply h
      have hk1 : Equiv.Sim.InstrF3.accAlign t anns ∣ k.align := hla _ hacc h1
      refine ⟨hkpos, Nat.mod_eq_zero_of_dvd hk1, ?_⟩
      rw [BitVec.toNat_ofInt]
      have hoffn : ((off.toNat : Nat) : Int) = off := Int.toNat_of_nonneg hr.1
      have e1 : (off % ((2 ^ 64 : Nat) : Int)).toNat = off.toNat := by
        rw [Int.emod_eq_of_lt hr.1 (by simpa using hr.2)]
      rw [e1]
      apply Nat.mod_eq_zero_of_dvd
      have : (Equiv.Sim.InstrF3.accAlign t anns : Int) ∣ (off.toNat : Int) := by
        rw [hoffn, ← hoff]; exact h2
      exact Int.natCast_dvd_natCast.mp this
    · exact .inl (hrange hr)
  · exact .inr ⟨hw, h⟩
  · refine .inl (Or.inl (Or.inr ⟨t, _, du, e, _, addr, aid, le, hh, hv, hp, hlog, ?_⟩))
    simp only [Equiv.Whole.RunHypF3.inAlloc, hoff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  · rcases hkind with hk | hk <;> rw [hk] at h <;> cases h
  · omega

/-- An F4 address atom evaluates to its `atomVal4` value (`InstrF4Mem.VRun_atom4`). -/
theorem evalTo_atom4 {F : Equiv.Whole.RunHypF3.FTab} {t : Option dtyp} {e : exp dtyp}
    {s : FusedS} {v : dvalue}
    (h : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) t e = some v) :
    Equiv.Whole.RunHypF3.EvalTo F t e s v :=
  fun r _ k => Equiv.Sim.InstrF4Mem.VRun_atom4 r t e k s v h

theorem atomVal4_of_atomVal3 {l : local_env} {genv : rmap dvalue} {t : Option dtyp}
    {e : exp dtyp} {v : dvalue} (h : Equiv.Sim.InstrF3.atomVal3 l t e = some v) :
    Equiv.Sim.LocalsLive4.atomVal4 l genv t e = some v := by
  cases e <;> try exact h
  rename_i i
  cases i
  · simp [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] at h
  · exact h

/-- **The address operand `e` is a global/const pointer with a `logG` entry**: its `atomVal4` value is
a one-allocation pointer whose allocation has a `logG q x` entry and is mapped to an alive, visible
block of kind `global`/`const` with a positive alignment. -/
def GlobAddr (q : mcfg dtyp) (μ : MemMap) (mem : Mem) (x : VPos) (e : exp dtyp) : Prop :=
  ∃ addr aid b base k,
    Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some Equiv.Ops.ptrT) e =
      some (Equiv.Ops.vptr (addr, some [aid])) ∧
    (GlueF4.logG q x aid).isSome = true ∧ μ.ι.blockOf aid = some (b, base) ∧ mem.meta? b = some k ∧
    k.live = .alive ∧ k.hidden = false ∧ (k.kind = .global ∨ k.kind = .const) ∧ 0 < k.align

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (Bad headAccess EvalTo ptrOf LogE) in
/-- **An excused access through a global/const address is `Bad4`**: `BlockExcused` at the block
gives `Bad` over `logG` (`access_bad_glob`) or a write to a `.const` block, which `ConstGlobals`
turns into `BadConstWrite`; `VAlignFails` gives `BadAlign` over `logG` (`ptrAligned_of_log`). -/
theorem access_case_glob {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {mem0 mem : Mem}
    {t : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {w : Bool}
    (hh : headAccess x = some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e))
    (hst : w = true → GlueF4.headStore x = some (t, Equiv.Ops.ptrT, e))
    (hmt : Equiv.Corr.memTyD t = true) (hok : Equiv.Corr.accessAnnOkD anns = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 mem)
    (hLM : RelF3.LogMatch μ x mem) (hlp : Equiv.Whole.GlueF3.LogAlignPos x.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned x.log) (hGLog : GlueF4.GlobalsLogInv μ q genv mem0)
    (hFK : Equiv.Whole.GlueF3.FixedKept mem0 mem) (hg : globals x.st = genv)
    (hCG : GlueF4.ConstGlobals μ q genv mem) (hS : GlobAddr q μ mem x e)
    (hE : ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) genv (some Equiv.Ops.ptrT) e = some a ∧
        ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = 0 ∨
          Equiv.Sim.InstrF3.AccessExcused μ mem a
            (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat
            (Equiv.Sim.InstrF3.accAlign t anns) w ∨
          Equiv.Sim.InstrF3.VAlignFails a anns)) :
    GlueF4.Bad4 q F x := by
  have hn := memTyD_storeSize_pos hmt
  obtain ⟨addr, aid, b, base, k, hav, hlg, hb, hk, hal, hhid, hkind, hkpos⟩ := hS
  obtain ⟨a, ha, hE⟩ := hE
  rw [← hg, hav] at ha; cases ha
  obtain ⟨le, b2, k2, hl, hb2, hk2, hsz, hla, hlpos, hldvd⟩ :=
    gEntry_logG (q := q) hLM hlp hLA hGLog hFK hg hlg
  rw [hb] at hb2; simp only [Option.some.injEq, Prod.mk.injEq] at hb2
  obtain ⟨rfl, rfl⟩ := hb2
  rw [hk] at hk2; cases hk2
  have hv : EvalTo F (some Equiv.Ops.ptrT) e (GlueF4.withLogG q x).st
      (Equiv.Ops.vptr (addr, some [aid])) := evalTo_atom4 hav
  have hh' : headAccess (GlueF4.withLogG q x) =
      some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e) := hh
  rcases hE with h0 | ⟨addr', aid', b', base', k', he, hb', hk', hBE⟩ | ⟨al, p, hal', hap, hfail, hpe⟩
  · omega
  · simp only [Equiv.Ops.vptr, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [hb] at hb'; simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hk] at hk'; cases hk'
    rcases access_bad_glob hh' hv hl hal hhid hkind hsz hla (accAlign_mem hok) hn hkpos
        (hM.vab.base aid b le.base k hb hk).1 hBE with hbad | ⟨hw, hro⟩
    · exact .inl hbad
    · -- a write to a read-only global/const block: a `.const` block, a constant global
      have hc : k.kind = .const := by
        rcases hkind with h | h <;> simp [LLVM2Lean.IR.BlockMeta.readOnly, h] at hro ⊢
      obtain ⟨g, hgm, pv, hpv, hpa, hgc⟩ := hCG aid b le.base k hb hk hc
      refine .inr (.inl ⟨t, Equiv.Ops.ptrT, e, _, _, addr, pv.1, aid, g, hst hw, evalTo_atom4 hav,
        by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hgm, hgc, by rw [hg]; exact hpv, ?_⟩)
      simp [ptrOf, hpa]
  · simp only [Equiv.Ops.vptr, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at hap
    subst hap
    refine .inl (Or.inr (Or.inr (Or.inl ⟨t, _, _, e, _, addr, aid, le, hh', hv,
      by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hl, ?_⟩)))
    intro hc
    have hk : Equiv.Whole.RunHypF3.accAlign t anns =
        Z.to_N (Vellvm.Semantics.Attributes.denote_int_syntax al) := by
      simp [Equiv.Whole.RunHypF3.accAlign, Vellvm.Semantics.Attributes.explicit_alignment, hal',
        Vellvm.Numeric.Rocqlib.option_map]
    have := Equiv.Whole.RunHypF3.ptrAligned_of_log (addr, some [aid]) _ le (fun _ => hldvd) hlpos hc
    rw [hk, hfail] at this; cases this

/-- `RelF3Excused.size_le_block` at any live block that is not a function block (Vellvm's last byte
is in the block: a byte past `k.size` is only allowed in a function block). -/
theorem size_le_block_nf {μ : MemMap} {σ : Equiv.Bridge.VState} {m : LLVM2Lean.IR.Mem} {aid : N}
    {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta}
    (hR : Equiv.Bridge.MemRel μ σ m) (hb : μ.ι.blockOf aid = some (b, base))
    (hk : m.meta? b = some k) (ha : k.live = .alive) (hs : k.kind ≠ .func) :
    μ.size aid ≤ k.size := by
  rcases Nat.eq_zero_or_pos (μ.size aid) with h0 | hpos
  · omega
  obtain ⟨mb, hrd⟩ := hR.bytesL aid b base k (μ.size aid - 1) hb hk ha (by omega)
  rcases hR.bytesV _ mb _ hrd with ⟨aid0, h1, h2⟩ | ⟨aid0, b0, base0, k0, h1, hb0, hk0, -, -, hc, -⟩
  · cases h1; exact absurd h2 (Equiv.Bridge.VOnly.not_mapped hb)
  · cases h1
    rw [hb] at hb0; simp only [Option.some.injEq, Prod.mk.injEq] at hb0
    obtain ⟨rfl, rfl⟩ := hb0
    rw [hk] at hk0; cases hk0
    have he : (Z.ofInt (base.toInt + ((μ.size aid - 1 : Nat) : Int))).toInt - base.toInt =
        ((μ.size aid - 1 : Nat) : Int) := by rw [Z.toInt_ofInt]; omega
    have hc := hc ha
    rw [he, Int.toNat_natCast] at hc
    split at hc
    · omega
    · exact absurd hc hs

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (ptrOf) in
/-- **An excused `getelementptr` off a global/const address is `BadInbounds` over `logG`**
(`gep_case_of_heap` with `gEntry_logG`'s entry and `size_le_block_nf`). -/
theorem gep_case_glob {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {mem0 m : LLVM2Lean.IR.Mem}
    {id : raw_id} {fl : gep_flags} {t : dtyp} {e : exp dtyp} {idxs : List (dtyp × exp dtyp)}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr fl t (Equiv.Ops.ptrT, e) idxs)), md) :: c)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 m)
    (hLM : RelF3.LogMatch μ x m) (hlp : Equiv.Whole.GlueF3.LogAlignPos x.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned x.log) (hGLog : GlueF4.GlobalsLogInv μ q genv mem0)
    (hFK : Equiv.Whole.GlueF3.FixedKept mem0 m) (hg : globals x.st = genv)
    (hS : GlobAddr q μ m x e)
    (hE : ∃ a vs, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) genv (some Equiv.Ops.ptrT) e = some a ∧
        idxs.mapM (fun (t', z) => Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals x.st) (some t') z) = some vs ∧
        Equiv.Sim.InstrF3.GepExcused μ m fl t a vs) :
    Equiv.Whole.RunHypF3.BadInbounds F (GlueF4.withLogG q x) := by
  obtain ⟨addr0, aid0, b0, base0, k0, hav, hlg, hb0, hk0, hal0, -, hkind, -⟩ := hS
  obtain ⟨a, vs, ha, hvs, hGE⟩ := hE
  rw [← hg, hav] at ha; cases ha
  obtain ⟨hlen, hzip⟩ := mapM_atoms hvs
  rcases hGE with ⟨hfl, addr, aid, b, base, k, steps, he, hb, hk, hst, hG⟩ |
    ⟨hin, hz, addr, steps, he, hne, hst⟩
  rotate_left
  · simp only [Equiv.Ops.vptr, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq,
    ] at he
    cases he
  simp only [Equiv.Ops.vptr, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at he
  cases he
  rw [hb0] at hb; simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [hk0] at hk; cases hk
  obtain ⟨le, b2, k2, hl, hb2, hk2, hsz, -, -, -⟩ :=
    gEntry_logG (q := q) hLM hlp hLA hGLog hFK hg hlg
  rw [hb0] at hb2; simp only [Option.some.injEq, Prod.mk.injEq] at hb2
  obtain ⟨rfl, rfl⟩ := hb2
  rw [hk0] at hk2; cases hk2
  have hle := size_le_block_nf hM.inv.rel hb0 hk0 hal0 (by rcases hkind with h | h <;> simp [h])
  refine Or.inl ⟨id, fl, t, Equiv.Ops.ptrT, e, idxs, md, c, _, vs, addr0, aid0, le, steps, hc, hfl,
    evalTo_atom4 hav, by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hl, hlen,
    fun ie w hm => evalTo_atom3 (hzip ie w hm), hst, ?_⟩
  rcases hG with hG | hG
  · exact absurd (hM.vab.base aid0 b0 le.base k0 hb0 hk0) hG
  · cases hio : Equiv.Whole.RunHypF3.gepInObject fl.gep_nuw
        (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
        (addr0.toInt - le.base.toInt) le.size.toNat steps
    · rfl
    · rw [gepInObject_mono (by omega) hio] at hG; cases hG

/-- **An excused head through a global/const address is `Bad4`**: `excused4_heap`'s case split
with `access_case_glob`/`gep_case_glob` in place of the heap cases. -/
theorem bad4_of_globAddr {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {mem0 mem : Mem}
    {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {post : code dtyp}
    (hc : x.top.code = vi :: post)
    (hF : Equiv.Corr.instrOkD4 false names libs gl ha vi.1 = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 mem)
    (hLM : RelF3.LogMatch μ x mem) (hlp : Equiv.Whole.GlueF3.LogAlignPos x.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned x.log) (hGLog : GlueF4.GlobalsLogInv μ q genv mem0)
    (hFK : Equiv.Whole.GlueF3.FixedKept mem0 mem) (hg : globals x.st = genv)
    (hCG : GlueF4.ConstGlobals μ q genv mem)
    (hE : Equiv.Sim.CodeSim4.ExcusedI4 genv μ x.st.1 mem (locals x.st) vi)
    (hh : (headAddr4 vi.1.2).isSome = true)
    (hGA : ∀ e, headAddr4 vi.1.2 = some e → GlobAddr q μ mem x e) :
    GlueF4.Bad4 q F x := by
  obtain ⟨⟨iid, i⟩, md⟩ := vi
  cases i with
  | INSTR_Load t pe anns =>
    obtain ⟨pt, e⟩ := pe
    have hA := hGA e rfl
    cases iid with
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
    | IId id =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨hmt, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hhd : Equiv.Whole.RunHypF3.headAccess x =
            some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e) := by
          simp [Equiv.Whole.RunHypF3.headAccess, hc, Equiv.Ops.ptrT]
        refine access_case_glob (F := F) (w := false) hhd (by simp) hmt hok hM hLM hlp hLA hGLog
          hFK hg hCG hA ?_
        rcases hE with h | h | h | h
        · rcases h with h | h
          · simp [Equiv.Sim.InstrF3.MemBoundFails] at h
          · simp only [Equiv.Sim.InstrF3.ExcusedRest] at h
            obtain ⟨a, ha, hr⟩ := h
            exact ⟨a, atomVal4_of_atomVal3 ha, hr⟩
        · simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
        · simpa [Equiv.Sim.LocalsLive4.ExcusedRest4] using h
        · simp [Equiv.Sim.CodeSim4.MemIntrExcusedI] at h
      | _ => simp [Equiv.Corr.ptrD] at hpt
  | INSTR_Store tv pe anns =>
    obtain ⟨t, v⟩ := tv
    obtain ⟨pt, e⟩ := pe
    have hA := hGA e rfl
    cases iid with
    | IId _ => simp [Equiv.Corr.instrOkD4] at hF
    | IVoid id =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨⟨hmt, -⟩, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hhd : Equiv.Whole.RunHypF3.headAccess x =
            some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e) := by
          simp [Equiv.Whole.RunHypF3.headAccess, hc, Equiv.Ops.ptrT]
        have hhs : GlueF4.headStore x = some (t, Equiv.Ops.ptrT, e) := by
          simp [GlueF4.headStore, hc, Equiv.Ops.ptrT]
        refine access_case_glob (F := F) (w := true) hhd (fun _ => hhs) hmt hok hM hLM hlp hLA
          hGLog hFK hg hCG hA ?_
        rcases hE with h | h | h | h
        · rcases h with h | h
          · simp [Equiv.Sim.InstrF3.MemBoundFails] at h
          · simp only [Equiv.Sim.InstrF3.ExcusedRest] at h
            obtain ⟨a, ha, hr⟩ := h
            exact ⟨a, atomVal4_of_atomVal3 ha, hr⟩
        · simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
        · simpa [Equiv.Sim.LocalsLive4.ExcusedRest4] using h
        · simp [Equiv.Sim.CodeSim4.MemIntrExcusedI] at h
      | _ => simp [Equiv.Corr.ptrD] at hpt
  | INSTR_Op op =>
    cases op with
    | OP_GetElementPtr fl t pe idxs =>
      obtain ⟨pt, e⟩ := pe
      have hA := hGA e rfl
      cases iid with
      | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
      | IId id =>
        simp only [Equiv.Corr.instrOkD4, Equiv.Corr.opOkD4, Bool.or_eq_true,
          Bool.and_eq_true] at hF
        have hpt : Equiv.Corr.ptrD pt = true := by
          rcases hF with hF | hF
          · simp [Equiv.Corr.opOkD] at hF
          · exact hF.1.1.1.1.2
        cases pt with
        | DTYPE_Base b =>
          cases b <;> simp [Equiv.Corr.ptrD] at hpt
          refine .inl (Or.inr (Or.inl (gep_case_glob (F := F) hc hM hLM hlp hLA hGLog hFK hg hA ?_)))
          rcases hE with h | h | h | h
          · rcases h with h | h
            · simp [Equiv.Sim.InstrF3.MemBoundFails] at h
            · simp only [Equiv.Sim.InstrF3.ExcusedRest] at h
              obtain ⟨a, vs, ha, hvs, hr⟩ := h
              exact ⟨a, vs, atomVal4_of_atomVal3 ha, hvs, hr⟩
          · simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
          · simpa [Equiv.Sim.LocalsLive4.ExcusedRest4] using h
          · simp [Equiv.Sim.CodeSim4.MemIntrExcusedI] at h
        | _ => simp [Equiv.Corr.ptrD] at hpt
    | _ => simp [headAddr4] at hh
  | _ => simp [headAddr4] at hh

/-- **`@g` is a `GlobAddr`** when `g` is a global of `q` whose `genv` pointer is a `GlobalPtr`
(alive, visible global/const block) and the block's alignment is positive. -/
theorem globAddr_global {q : mcfg dtyp} {μ : MemMap} {mem : Mem} {x : VPos} {g : raw_id}
    {g0 : global dtyp} (hg0 : g0 ∈ q.m_globals) (hid : g0.g_ident = g) {pv : Equiv.Bridge.VPtr}
    (hpv : Maps.lookup g (globals x.st) = some (DVALUE_Base (DVALUE_Pointer pv)))
    (hGP : Equiv.Sim.LocalsLive4.GlobalPtr μ mem pv)
    (hKA : ∀ aid b r k, μ.ι.blockOf aid = some (b, r) → mem.meta? b = some k →
      (k.kind = .global ∨ k.kind = .const) → 0 < k.align) :
    GlobAddr q μ mem x (EXP_Ident (ID_Global g)) := by
  obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hkind, hal, hhid, -⟩ := hGP
  refine ⟨addr, aid, b, base, k, hpv, ?_, hb, hk, hal, hhid, hkind, hKA aid b base k hb hk hkind⟩
  unfold GlueF4.logG
  cases hx : x.log aid with
  | some _ => rfl
  | none =>
    simp only [Option.none_or]
    unfold GlueF4.globalLogE
    rw [List.findSome?_isSome_iff]
    refine ⟨g0, hg0, ?_⟩
    subst hid
    simp [hpv, Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?]

/-- **A local other than `argv` holding a global/const pointer is a `GlobAddr`**: `LocalsInLogG`
gives the `logG` entry, `ArgvOnly4` the block's liveness and visibility. -/
theorem globAddr_local {q : mcfg dtyp} {μ : MemMap} {mem : Mem} {x : VPos} {ex : Option local_id}
    {y : local_id} {addr : Z} {aid : N}
    (hly : Maps.lookup y (locals x.st) = some (Equiv.Ops.vptr (addr, some [aid])))
    (hne : ex ≠ some y) (hLG : LocalsInLogG q x ex) (hAO : ArgvOnly4 μ ex x mem)
    (hGC : GlobalConstAid μ mem aid)
    (hKA : ∀ aid b r k, μ.ι.blockOf aid = some (b, r) → mem.meta? b = some k →
      (k.kind = .global ∨ k.kind = .const) → 0 < k.align) :
    GlobAddr q μ mem x (EXP_Ident (ID_Local y)) := by
  have hmem : aid ∈ RelF3.dvAids (Equiv.Ops.vptr (addr, some [aid])) := by
    simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?]
  obtain ⟨b, r, k, hb, hk, hal, hhid, -⟩ := hAO y _ hly hne aid hmem hGC
  obtain ⟨b', r', k', hb', hk', hkind⟩ := hGC
  rw [hb] at hb'; simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [hk] at hk'; cases hk'
  exact ⟨addr, aid, b, r, k, hly, hLG y _ hly hne aid hmem, hb, hk, hal, hhid, hkind,
    hKA aid b r k hb hk hkind⟩

/-- The head's address operand of an F4 instruction (`instrOkD4 … gl`) is `atomD4 gl`. -/
theorem atomD4_headAddr4 {fr : Bool} {names libs : List function_id} {gl : List global_id}
    {ha : Bool} {id : instr_id} {ins : instr dtyp} {e : exp dtyp}
    (hF : Equiv.Corr.instrOkD4 fr names libs gl ha (id, ins) = true)
    (he : headAddr4 ins = some e) : Equiv.Corr.atomD4 gl e = true := by
  cases ins with
  | INSTR_Load t pe anns =>
    obtain ⟨pt, p⟩ := pe
    simp only [headAddr4, Option.some.injEq] at he; subst he
    cases id <;> simp_all [Equiv.Corr.instrOkD4]
  | INSTR_Store tv pe anns =>
    obtain ⟨t, v⟩ := tv
    obtain ⟨pt, p⟩ := pe
    simp only [headAddr4, Option.some.injEq] at he; subst he
    cases id <;> simp_all [Equiv.Corr.instrOkD4]
  | INSTR_Op op =>
    cases op with
    | OP_GetElementPtr fl t pe idxs =>
      obtain ⟨pt, p⟩ := pe
      simp only [headAddr4, Option.some.injEq] at he; subst he
      cases id with
      | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
      | IId _ =>
        simp only [Equiv.Corr.instrOkD4, Equiv.Corr.opOkD4, Bool.or_eq_true, Bool.and_eq_true] at hF
        rcases hF with hF | hF
        · simp [Equiv.Corr.opOkD] at hF
        · exact hF.1.1.1.2
    | _ => simp [headAddr4] at he
  | _ => simp [headAddr4] at he

/-- **D1's premise from the walk**: an `@g` head address of an F4 instruction names a global of
`q` (`atomD4 (globNamesD q)`), whose `genv` pointer is a `GlobalPtr` (`GlobalsLive4` at the
corresponding LLVM2Lean global, `CorrWith`'s `GlobalRel`). -/
theorem globPtr_walk4 {ws : List FnWit} {q : mcfg dtyp} {m : Module} {μ : MemMap}
    {genv : rmap dvalue} {s : St} (hC : CorrWith ws q m) (hGL : GlobalsLive4 μ m genv s)
    {fr : Bool} {names libs : List function_id} {ha : Bool} {id : instr_id} {ins : instr dtyp}
    (hF : Equiv.Corr.instrOkD4 fr names libs (Equiv.Corr.globNamesD q) ha (id, ins) = true) :
    ∀ g, headAddr4 ins = some (EXP_Ident (ID_Global g)) → ∃ g0 ∈ q.m_globals,
      g0.g_ident = g ∧ ∃ pv, Maps.lookup g genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
        Equiv.Sim.LocalsLive4.GlobalPtr μ s.mem pv := by
  intro g he
  have hs := atomD4_headAddr4 hF he
  simp only [Equiv.Corr.atomD4, List.contains_iff_mem, Equiv.Corr.globNamesD, List.mem_map] at hs
  obtain ⟨g0, hg0, hid⟩ := hs
  refine ⟨g0, hg0, hid, ?_⟩
  obtain ⟨gl, hgl, hr⟩ := forall2_left' hC.globals hg0
  obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hgl
  have hgi' : m.globals[i]? = some gl := by
    rw [Array.getElem?_eq_getElem (by simpa using hi)]; simp [← hgi]
  obtain ⟨pv, pl, hpv, -, -, hGP⟩ := hGL i gl hgi'
  have hn := hr.1; rw [hid] at hn; subst hn
  exact ⟨pv, hpv, hGP⟩

/-- **Proved**: an F4 excuse whose address is `@g`, or a local holding a global/const pointer, is an
excused Vellvm segment. `RunF3On4` reads `Bad` at the log overlaid with the globals; the
classification is D-0009's global variant (a semantic disagreement). The hypotheses are `hGg` (an
`@g` head address names a global of `q` whose block is alive and visible: else `@f` or a dead block
is excused with no `Bad`), `hxa` (the head does not use `argv`, which `LocalsInLogG`/`ArgvOnly4`
exclude), `hCG` (a write to a `.const` block is `BadConstWrite`) and `hKA` (`0 < k.align` at
global/const blocks: else `¬alignsAt` holds at `k.align = 0` and `BadAlign` does not). Proof: the
head address is a `GlobAddr` (`globAddr_global`, `globAddr_local`), and `bad4_of_globAddr` reads
`Bad4` over `withLogG`. -/
theorem excused4_global {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {m : Module} {s : St} {ρ : Env} {ex : Option local_id}
    {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {post : code dtyp}
    (hS : SegAt F cv x) (hc : x.top.code = vi :: post)
    (hF : Equiv.Corr.instrOkD4 false names libs gl ha vi.1 = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 s.mem) (hI : InvF4 μ ex x cl ρ s.mem)
    (_hL : LocalsLive4 μ s.mem ex (locals x.st) ρ)
    (_hG : GlobalsLive4 μ m genv s) (hg : globals x.st = genv)
    (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem) (hLG : LocalsInLogG q x ex)
    (hE : Equiv.Sim.CodeSim4.ExcusedI4 genv μ x.st.1 s.mem (locals x.st) vi)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y vi.1.2 = false)
    (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hGg : ∀ g, headAddr4 vi.1.2 = some (EXP_Ident (ID_Global g)) → ∃ g0 ∈ q.m_globals,
      g0.g_ident = g ∧ ∃ pv, Maps.lookup g genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
        Equiv.Sim.LocalsLive4.GlobalPtr μ s.mem pv)
    (hKA : ∀ aid b r k, μ.ι.blockOf aid = some (b, r) → s.mem.meta? b = some k →
      (k.kind = .global ∨ k.kind = .const) → 0 < k.align)
    (hA : ∃ e, headAddr4 vi.1.2 = some e ∧ (Equiv.Sim.LocalsLive4.isGlobalD e = true ∨
      ∃ y addr aid, e = EXP_Ident (ID_Local y) ∧
        Maps.lookup y (locals x.st) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
        GlobalConstAid μ s.mem aid)) :
    GlueF4.ExcusedV4 q F x cv := by
  obtain ⟨e, he, hA⟩ := hA
  obtain ⟨⟨hLF, -, -, hAO, -, -, hlp, hLA⟩, -, hFK, -⟩ := hI
  refine ⟨x, .refl x, hS, bad4_of_globAddr (F := F) hc hF hM hLF.2.2.2 hlp hLA hGLog hFK hg hCG hE
    (by rw [he]; rfl) fun e' he' => ?_⟩
  rw [he] at he'; cases he'
  rcases hA with hgl | ⟨y, addr, aid, rfl, hly, hGC⟩
  · cases e with
    | EXP_Ident i =>
      cases i with
      | ID_Global g =>
        obtain ⟨g0, hg0, hid, pv, hpv, hGP⟩ := hGg g he
        exact globAddr_global hg0 hid (by rw [hg]; exact hpv) hGP hKA
      | ID_Local _ => simp [Equiv.Sim.LocalsLive4.isGlobalD] at hgl
    | _ => simp [Equiv.Sim.LocalsLive4.isGlobalD] at hgl
  · have hne : ex ≠ some y := by
      intro hex
      have := hxa y hex
      obtain ⟨⟨iid, i⟩, md⟩ := vi
      cases i with
      | INSTR_Load _ pe _ =>
        obtain ⟨_, e⟩ := pe
        simp only [headAddr4, Option.some.injEq] at he; subst he
        simp [Equiv.Corr.instrMentionsD, Equiv.Corr.mentionsD] at this
      | INSTR_Store tv pe _ =>
        obtain ⟨_, e⟩ := pe
        simp only [headAddr4, Option.some.injEq] at he; subst he
        simp [Equiv.Corr.instrMentionsD, Equiv.Corr.mentionsD] at this
      | INSTR_Op op =>
        cases op with
        | OP_GetElementPtr _ _ pe _ =>
          obtain ⟨_, e⟩ := pe
          simp only [headAddr4, Option.some.injEq] at he; subst he
          simp [Equiv.Corr.instrMentionsD, Equiv.Corr.mentionsD] at this
        | _ => simp [headAddr4] at he
      | _ => simp [headAddr4] at he
    exact globAddr_local hly hne hLG hAO hGC hKA

/-- **Named gap**: an
F4 excuse whose address is a local holding a heap pointer is an excused Vellvm segment. With
`HeapAid` carrying `(x.log aid).isSome`, it is `RelF3Excused`'s
argument at the logged `malloc` block. -/
theorem excused4_heap {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {m : Module} {s : St} {ρ : Env} {ex : Option local_id}
    {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {post : code dtyp}
    (hS : SegAt F cv x) (hc : x.top.code = vi :: post)
    (hF : Equiv.Corr.instrOkD4 false names libs gl ha vi.1 = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 s.mem) (hI : InvF4 μ ex x cl ρ s.mem)
    (hL : LocalsLive4 μ s.mem ex (locals x.st) ρ)
    (hG : GlobalsLive4 μ m genv s) (hg : globals x.st = genv)
    (hE : Equiv.Sim.CodeSim4.ExcusedI4 genv μ x.st.1 s.mem (locals x.st) vi)
    (hA : ∃ e y addr aid, headAddr4 vi.1.2 = some e ∧ e = EXP_Ident (ID_Local y) ∧
        Maps.lookup y (locals x.st) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
        HeapAid μ x s.mem aid) :
    GlueF4.ExcusedV4 q F x cv := by
  obtain ⟨e, y, addr, aid, he, rfl, hly, hh⟩ := hA
  obtain ⟨⟨hLF, -, hHL, -, -, -, hlpos, hLA⟩, -, -, -, -, hBS⟩ := hI
  -- the heap block of `y`'s pointer: logged (`HeapAid`), and `HeapLogged`'s block facts
  have hHA : HeapAt μ x s.mem (EXP_Ident (ID_Local y)) := by
    intro y' addr' aid' heq hly'
    cases heq
    rw [hly] at hly'
    simp only [Option.some.injEq, Equiv.Ops.vptr] at hly'
    cases hly'
    obtain ⟨b, r, k, fam, hb, hk, hkind, -, hlog⟩ := hh
    obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp hlog
    obtain ⟨b2, k2, hb2, hk2, -, -⟩ := hLF.2.2.2 aid le hl
    rw [hb] at hb2; simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    obtain ⟨-, hhid, hpos, hsz⟩ := hHL aid b le.base k fam hb hk hkind
    exact ⟨le, b, k, fam, hl, hb, hk, hkind, hhid, hpos, hsz, hBS.heap_malloc hb hk hkind⟩
  have hng : Equiv.Sim.LocalsLive4.isGlobalD (EXP_Ident (ID_Local y) : exp dtyp) = false := by
    simp [Equiv.Sim.LocalsLive4.isGlobalD]
  refine ⟨x, .refl x, hS, .inl (GlueF4.bad_withLogG ?_)⟩
  obtain ⟨⟨iid, i⟩, md⟩ := vi
  cases i with
  | INSTR_Load t pe anns =>
    obtain ⟨pt, e⟩ := pe
    simp only [headAddr4, Option.some.injEq] at he
    subst he
    cases iid with
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
    | IId id =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨hmt, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hhd : Equiv.Whole.RunHypF3.headAccess x =
            some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, EXP_Ident (ID_Local y)) := by
          simp [Equiv.Whole.RunHypF3.headAccess, hc, Equiv.Ops.ptrT]
        refine access_case_of_heap (F := F) (w := false) hhd hmt hok hM hLF.1 hLF.2.2.2 hHA
          hlpos hLA ?_
        rcases hE with h | h | h | h
        · rcases h with h | h
          · simp [Equiv.Sim.InstrF3.MemBoundFails] at h
          · simpa [Equiv.Sim.InstrF3.ExcusedRest] using h
        · simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
        · simp only [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
          obtain ⟨a, ha, hr⟩ := h
          exact ⟨a, by rwa [atomVal4_of_not_global hng] at ha, hr⟩
        · simp [Equiv.Sim.CodeSim4.MemIntrExcusedI] at h
      | _ => simp [Equiv.Corr.ptrD] at hpt
  | INSTR_Store tv pe anns =>
    obtain ⟨t, v⟩ := tv
    obtain ⟨pt, e⟩ := pe
    simp only [headAddr4, Option.some.injEq] at he
    subst he
    cases iid with
    | IId _ => simp [Equiv.Corr.instrOkD4] at hF
    | IVoid id =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨⟨hmt, -⟩, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hhd : Equiv.Whole.RunHypF3.headAccess x =
            some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, EXP_Ident (ID_Local y)) := by
          simp [Equiv.Whole.RunHypF3.headAccess, hc, Equiv.Ops.ptrT]
        refine access_case_of_heap (F := F) (w := true) hhd hmt hok hM hLF.1 hLF.2.2.2 hHA
          hlpos hLA ?_
        rcases hE with h | h | h | h
        · rcases h with h | h
          · simp [Equiv.Sim.InstrF3.MemBoundFails] at h
          · simpa [Equiv.Sim.InstrF3.ExcusedRest] using h
        · simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
        · simp only [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
          obtain ⟨a, ha, hr⟩ := h
          exact ⟨a, by rwa [atomVal4_of_not_global hng] at ha, hr⟩
        · simp [Equiv.Sim.CodeSim4.MemIntrExcusedI] at h
      | _ => simp [Equiv.Corr.ptrD] at hpt
  | INSTR_Op op =>
    cases op with
    | OP_GetElementPtr fl t pe idxs =>
      obtain ⟨pt, e⟩ := pe
      simp only [headAddr4, Option.some.injEq] at he
      subst he
      cases iid with
      | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
      | IId id =>
        simp only [Equiv.Corr.instrOkD4, Equiv.Corr.opOkD4, Bool.or_eq_true,
          Bool.and_eq_true] at hF
        have hpt : Equiv.Corr.ptrD pt = true := by
          rcases hF with hF | hF
          · simp [Equiv.Corr.opOkD] at hF
          · exact hF.1.1.1.1.2
        cases pt with
        | DTYPE_Base b =>
          cases b <;> simp [Equiv.Corr.ptrD] at hpt
          refine Or.inr (Or.inl (gep_case_of_heap (F := F) hc hM hLF.2.2.2 hHA ?_))
          rcases hE with h | h | h | h
          · rcases h with h | h
            · simp [Equiv.Sim.InstrF3.MemBoundFails] at h
            · simpa [Equiv.Sim.InstrF3.ExcusedRest] using h
          · simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
          · simp only [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
            obtain ⟨a, vs, ha, hvs, hr⟩ := h
            exact ⟨a, vs, by rwa [atomVal4_of_not_global hng] at ha, hvs, hr⟩
          · simp [Equiv.Sim.CodeSim4.MemIntrExcusedI] at h
        | _ => simp [Equiv.Corr.ptrD] at hpt
    | _ => simp [headAddr4] at he
  | _ => simp [headAddr4] at he

/-- **An F4 excuse at the head instruction is an excused Vellvm segment.**
`MallocBoundI`: a `malloc` call, refuted by `hnc` (the head is not a call). An address that is
`@g` or a local holding a global/const or heap pointer: `excused4_global`/`excused4_heap`.
Otherwise every local address holds a stack pointer (`LocalsLiveF4`'s allocation clause), so
`ExcusedRest4` is F3's `ExcusedRest` (`atomVal4_of_not_global`) and `excusedI3_bad4` gives `Bad`
at `x` itself. -/
theorem excusedI4_excusedV4 {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {m : Module} {s : St} {ρ : Env} {ex : Option local_id}
    {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {post : code dtyp}
    (hS : SegAt F cv x) (hc : x.top.code = vi :: post)
    (hF : Equiv.Corr.instrOkD4 false names libs gl ha vi.1 = true)
    (hnc : ∀ dt fv args anns obs, vi.1.2 ≠ INSTR_Call (dt, fv) args anns obs)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 s.mem) (hI : InvF4 μ ex x cl ρ s.mem)
    (hL : LocalsLive4 μ s.mem ex (locals x.st) ρ)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y vi.1.2 = false)
    (hG : GlobalsLive4 μ m genv s) (hg : globals x.st = genv)
    (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem) (hLG : LocalsInLogG q x ex)
    (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hGg : ∀ g, headAddr4 vi.1.2 = some (EXP_Ident (ID_Global g)) → ∃ g0 ∈ q.m_globals,
      g0.g_ident = g ∧ ∃ pv, Maps.lookup g genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
        Equiv.Sim.LocalsLive4.GlobalPtr μ s.mem pv)
    (hKA : ∀ aid b r k, μ.ι.blockOf aid = some (b, r) → s.mem.meta? b = some k →
      (k.kind = .global ∨ k.kind = .const) → 0 < k.align)
    (hE : Equiv.Sim.CodeSim4.ExcusedI4 genv μ x.st.1 s.mem (locals x.st) vi) :
    GlueF4.ExcusedV4 q F x cv := by
  by_cases hns : ∃ e, headAddr4 vi.1.2 = some e ∧ (Equiv.Sim.LocalsLive4.isGlobalD e = true ∨
      ∃ y addr aid, e = EXP_Ident (ID_Local y) ∧
        Maps.lookup y (locals x.st) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
        (GlobalConstAid μ s.mem aid ∨ HeapAid μ x s.mem aid))
  · obtain ⟨e, he, hk⟩ := hns
    rcases hk with hgl | ⟨y, addr, aid, hy, hly, hgc | hh⟩
    · exact excused4_global hS hc hF hM hI hL hG hg hGLog hLG hE hxa hCG hGg hKA ⟨e, he, .inl hgl⟩
    · exact excused4_global hS hc hF hM hI hL hG hg hGLog hLG hE hxa hCG hGg hKA
        ⟨e, he, .inr ⟨y, addr, aid, hy, hly, hgc⟩⟩
    · exact excused4_heap hS hc hF hM hI hL hG hg hE ⟨e, y, addr, aid, he, hy, hly, hh⟩
  obtain ⟨⟨hLF, -, -, -, -, hkpos, hlpos, hLA⟩, -, -⟩ := hI
  have hng : ∀ e, headAddr4 vi.1.2 = some e → Equiv.Sim.LocalsLive4.isGlobalD e = false := by
    intro e he
    cases h : Equiv.Sim.LocalsLive4.isGlobalD e
    · rfl
    · exact absurd ⟨e, he, .inl h⟩ hns
  have hSt : ∀ e, headAddr4 vi.1.2 = some e → Equiv.Whole.RelF3Excused.StackAt μ x s.mem e := by
    intro e he y addr aid hy hly
    have hmem : aid ∈ RelF3.dvAids (Equiv.Ops.vptr (addr, some [aid])) := by
      simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?]
    rcases hLF.2.2.1 y _ hly aid hmem with hgc | hh | ⟨le, b, k, hl, hb, hk, ha, hh, hr, hs, -⟩
    · exact absurd ⟨e, he, .inr ⟨y, addr, aid, hy, hly, .inl hgc⟩⟩ hns
    · exact absurd ⟨e, he, .inr ⟨y, addr, aid, hy, hly, .inr hh⟩⟩ hns
    · exact ⟨le, b, k, hl, hb, hk, ha, hh, hr, hs⟩
  have hE3 : Equiv.Sim.InstrF3.ExcusedI3 μ x.st.1 s.mem (locals x.st) vi := by
    rcases hE with h | h | h | h
    · exact h
    · exfalso
      obtain ⟨⟨iid, i⟩, md⟩ := vi
      cases i with
      | INSTR_Call fv args anns obs => exact hnc fv.1 fv.2 args anns obs rfl
      | _ => simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
    · right
      obtain ⟨⟨iid, i⟩, md⟩ := vi
      cases i with
      | INSTR_Load dt pe anns =>
        obtain ⟨pt, e⟩ := pe
        simp only [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
        simp only [Equiv.Sim.InstrF3.ExcusedRest]
        obtain ⟨a, ha, hr⟩ := h
        exact ⟨a, by rwa [atomVal4_of_not_global (hng e rfl)] at ha, hr⟩
      | INSTR_Store tv pe anns =>
        obtain ⟨dt, v⟩ := tv
        obtain ⟨pt, e⟩ := pe
        simp only [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
        simp only [Equiv.Sim.InstrF3.ExcusedRest]
        obtain ⟨a, ha, hr⟩ := h
        exact ⟨a, by rwa [atomVal4_of_not_global (hng e rfl)] at ha, hr⟩
      | INSTR_Op op =>
        cases op with
        | OP_GetElementPtr fl dt pe idxs =>
          obtain ⟨pt, e⟩ := pe
          simp only [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
          simp only [Equiv.Sim.InstrF3.ExcusedRest]
          obtain ⟨a, vs, ha, hvs, hr⟩ := h
          exact ⟨a, vs, by rwa [atomVal4_of_not_global (hng e rfl)] at ha, hvs, hr⟩
        | _ => simp [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
      | _ => simp [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
    · exfalso
      obtain ⟨⟨iid, i⟩, md⟩ := vi
      cases i with
      | INSTR_Call fv args anns obs => exact hnc fv.1 fv.2 args anns obs rfl
      | _ => simp [Equiv.Sim.CodeSim4.MemIntrExcusedI] at h
  exact ⟨x, .refl x, hS, .inl (GlueF4.bad_withLogG (excusedI3_bad4 hc hF hM hLF.1 hLF.2.2.2 hSt hkpos hlpos hLA hE3))⟩

/-- **Heap aids are logged**: every aid of a live `.heap` block of
`mem` has an entry in `x.log`. This is `HeapAid`'s `(x.log aid).isSome` conjunct (`InvF4`'s
`LocalsLiveF4`); here it is an explicit premise of `memIntrExcusedI_bad`, for the consumer to
discharge from `InvF4`. -/
def HeapLoggedX (μ : MemMap) (mem : Mem) (x : VPos) : Prop :=
  ∀ (aid : N) (b : BlockId) (r : Z) (k : BlockMeta) (fam : Fam),
    μ.ι.blockOf aid = some (b, r) → mem.meta? b = some k → k.kind = .heap fam →
    (x.log aid).isSome = true

/-- **A global or constant block's `logG` entry has LLVM2Lean's base and Vellvm's size**:
`IntrAccessX` excuses a global/const block whose bytes leave `[base, base + μ.size aid)`, and
`BadIntrAccess` reads that over `GlueF4.logG`. Conditional on the entry existing: `argv`'s blocks
have kind `.global` and no `logG` entry, so the unconditional form (every global/const aid has an
entry) is false on `argc` runs. The existence of the entry for the accessed operand is
`OpdsInLogG`. It holds along the run (`globalLoggedX_of`): an entry of `x.log` by `LogMatch`, one
of `globalLogE` by `GlobalsLog` at the segment's entry state and `FixedKept` (`gEntry_logG`). -/
def GlobalLoggedX (q : mcfg dtyp) (μ : MemMap) (mem : Mem) (x : VPos) : Prop :=
  ∀ (aid : N) (b : BlockId) (r : Z) (k : BlockMeta),
    μ.ι.blockOf aid = some (b, r) → mem.meta? b = some k → (k.kind = .global ∨ k.kind = .const) →
    (GlueF4.logG q x aid).isSome = true →
    ∃ le, GlueF4.logG q x aid = some le ∧ le.base = r ∧ le.size.toNat = μ.size aid

/-- **`GlobalLoggedX` along the run**: `gEntry_logG`
at `InvF4`'s `LogMatch`/`AlignInv` and `FixedKept`, with `GlobalsLogInv` at the segment's entry. -/
theorem globalLoggedX_of {μ : MemMap} {q : mcfg dtyp} {genv : rmap dvalue} {x : VPos}
    {mem0 mem : Mem} (hLM : RelF3.LogMatch μ x mem) (hlp : Equiv.Whole.GlueF3.LogAlignPos x.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned x.log) (hGLog : GlueF4.GlobalsLogInv μ q genv mem0)
    (hFK : Equiv.Whole.GlueF3.FixedKept mem0 mem) (hg : globals x.st = genv) :
    GlobalLoggedX q μ mem x := by
  intro aid b r k hb _ _ hs
  obtain ⟨le, b', k', hl, hb', -, hsz, -⟩ := gEntry_logG (q := q) hLM hlp hLA hGLog hFK hg hs
  rw [hb] at hb'
  exact ⟨le, hl, (Prod.mk.inj (Option.some.inj hb')).2.symm, hsz⟩

/-- **The operands' allocations are in `logG`** at the instruction `vi`: every allocation of the value
(`atomVal4`) of an operand of `vi` has a `logG q x` entry. At a walk position it is `LocalsInLogG`
for a local operand (not `argv`, `argvUnused`) and `globalLogE` for `@g` (`WalkLibF4.opdsInLogG_call`). -/
def OpdsInLogG (q : mcfg dtyp) (x : VPos) (genv : rmap dvalue)
    (vi : (instr_id × instr dtyp) × Equiv.Corr.VMd) : Prop :=
  ∀ a ∈ Equiv.Corr.instrOpdsD vi.1.2, ∀ av,
    Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) genv (some a.1) a.2 = some av →
    ∀ aid ∈ RelF3.dvAids av, (GlueF4.logG q x aid).isSome = true

theorem mem_of_intrAccesses {i : LLVM2Lean.IR.Intrinsic} {as : List (dtyp × exp dtyp)}
    {a : dtyp × exp dtyp} {w : Bool} (h : (a, w) ∈ GlueF4.intrAccesses i as) : a ∈ as := by
  unfold GlueF4.intrAccesses at h
  split at h <;> simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h <;>
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | h <;> simp_all

/-- **Every `.const` block is a constant global's**: the aid of a
`.const` block of `mem` is the aid of the `genv` pointer of some `g ∈ q.m_globals` with
`g_constant = true`. True on real runs: `GChain` allocates global `j` at block `j + 1` with kind
`.const` iff `isConst` (`MemInvInitF4A`), argv's blocks are `.global`, no step creates a
`.const` block and `FixedKept` keeps kinds. A lemma premise here (not an `R_F4`/`InvF4` conjunct);
it is established at entry from `GlobalsBlk`/`ModF4` and kept along the run beside `GlobalsLogInv`
by the consumer. -/
def ConstBlocksGlobal (q : mcfg dtyp) (μ : MemMap) (mem : Mem)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) : Prop :=
  ∀ (aid : N) (b : BlockId) (r : Z) (k : BlockMeta),
    μ.ι.blockOf aid = some (b, r) → mem.meta? b = some k → k.kind = .const →
    ∃ (g : global dtyp) (gv : dvalue) (gaddr : Z),
      g ∈ q.m_globals ∧ g.g_constant = true ∧ Maps.lookup g.g_ident genv = some gv ∧
      Equiv.Whole.RunHypF3.ptrOf gv = some (gaddr, aid)

/-- A memory-intrinsic excuse at the walk position is a `BadIntrAccess` there, so
`MemIntrExcusedI` (`CodeSim4X`'s excused alternative at a `llvm.memset/memcpy/memmove` site) is
contained in `Bad4`.
`IntrAccessX`'s three disjuncts map to `BadIntrAccess`'s:
* the address range: verbatim (the operand's value is `atomVal4`'s, which is `EvalTo`'s);
* a stack/heap block with the bytes outside `[base, base + μ.size aid)`: the aid is logged with
  that base and size (`LiveF4`'s `LogMatch` for stack aids; `HeapAid`'s `(x.log aid).isSome`
  conjunct for heap aids, here the premise `hH : HeapLoggedX`);
* a write into a `.const` block: `hK : ConstBlocksGlobal` gives the constant global whose `genv`
  pointer has that aid, and `globals x.st = genv` reads it at `x`.
The length operand is an F2 atom (`atomVal2`, hence `atomVal3`, `RelF3Excused.evalTo_atom3`), the
pointer operand an F4 one (`InstrF4Mem.VRun_atom4` at `globals x.st = genv`). Consumer:
`WalkLibF4.excused_memIntr4`, via `GlueF4.intrAccessV_excused` at `VSteps4.refl`. -/
theorem memIntrExcusedI_bad {ws : List FnWit} {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    {F : Equiv.Whole.RunHypF3.FTab} {cl : Equiv.Whole.GlueF1.SegL} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {s : St} {ρ : Env} {ex : Option local_id}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {post : code dtyp}
    (hC : CorrWith ws q m) (hc : x.top.code = vi :: post)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 s.mem) (hI : InvF4 μ ex x cl ρ s.mem)
    (hG : GlobalsLive4 μ m genv s) (hg : globals x.st = genv)
    (hH : HeapLoggedX μ s.mem x) (hGL : GlobalLoggedX q μ s.mem x) (hOL : OpdsInLogG q x genv vi)
    (hK : ConstBlocksGlobal q μ s.mem genv)
    (hE : Equiv.Sim.CodeSim4.MemIntrExcusedI genv μ s.mem (locals x.st) vi) :
    GlueF4.BadIntrAccess q F x := by
  unfold Equiv.Sim.CodeSim4.MemIntrExcusedI at hE
  split at hE
  · rename_i _ _ _ sn args _ _ _
    obtain ⟨i, a, w, tl, el, lv, lb, av, hi, hmem, h2, hlv, hlb, hpos, hav, hX⟩ := hE
    obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hX⟩ := hX
    refine ⟨i, args.map Prod.fst, a, w, tl, el, lv, lb, Equiv.Ops.vptr (addr, some [aid]), addr, aid,
      ?_, hmem, h2, ?_, hlb, hpos,
      ?_, by simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?], ?_⟩
    · simp [GlueF4.headMemIntr, hc, hi]
    · refine Equiv.Whole.RelF3Excused.evalTo_atom3 ?_
      cases el <;> first
        | exact hlv
        | (simp [Equiv.Sim.InstrF2.atomVal2, atomVal] at hlv; done)
    · intro T O r _ kk
      exact Equiv.Sim.InstrF4Mem.VRun_atom4 r _ _ kk _ _ (by rw [hg]; exact hav)
    · have hn : (((dvalue_base_int_unsigned lb).toInt.toNat : Nat) : Int) =
          (dvalue_base_int_unsigned lb).toInt := Int.toNat_of_nonneg (Int.le_of_lt hpos)
      rcases hX with hX | ⟨hkd, hX⟩ | ⟨hw, hkc⟩
      · exact .inl (by rwa [hn] at hX)
      · obtain ⟨le, hle, hbase, hsz⟩ : ∃ le, GlueF4.logG q x aid = some le ∧ le.base = base ∧
            le.size.toNat = μ.size aid := by
          have hlog : (GlueF4.logG q x aid).isSome = true :=
            hOL a (by simpa [Equiv.Corr.instrOpdsD] using mem_of_intrAccesses hmem) _ hav aid
              (by simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?])
          have hlogged : ∀ le, x.log aid = some le →
              ∃ le, GlueF4.logG q x aid = some le ∧ le.base = base ∧ le.size.toNat = μ.size aid := by
            intro le hle
            obtain ⟨b', k', hb', -, hsz, -⟩ := hI.1.1.2.2.2 aid le hle
            have hbb := (Prod.mk.inj (Option.some.inj (hb.symm.trans hb'))).2
            exact ⟨le, GlueF4.logExt_logG q x aid le hle, hbb.symm, hsz⟩
          rcases hkd with hkd | ⟨fam, hkd⟩ | hkd | hkd
          · obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 (hI.1.2.1 aid b base k hb hk hkd)
            exact hlogged le hle
          · obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 (hH aid b base k fam hb hk hkd)
            exact hlogged le hle
          · exact hGL aid b base k hb hk (.inl hkd) hlog
          · exact hGL aid b base k hb hk (.inr hkd) hlog
        refine .inr (.inl ⟨le, hle, ?_⟩)
        rw [hbase, hsz]
        exact hX
      · obtain ⟨g, gv, gaddr, hgm, hgc, hgl, hgp⟩ := hK aid b base k hb hk hkc
        exact .inr (.inr ⟨hw, g, gv, gaddr, hgm, hgc, by rw [hg]; exact hgl, hgp⟩)
  · exact hE.elim

/-- `GlobalConstAid` survives an extension of `μ` that keeps the metadata of `mem`'s blocks. -/
theorem GlobalConstAid.mono {μ μ' : MemMap} {mem mem' : Mem} {aid : N} (hle : μ.Le μ')
    (hm : ∀ b k, mem.meta? b = some k → mem'.meta? b = some k) (h : GlobalConstAid μ mem aid) :
    GlobalConstAid μ' mem' aid := by
  obtain ⟨b, r, k, hb, hk, hkind⟩ := h
  exact ⟨b, r, k, hle.ι _ _ hb, hm _ _ hk, hkind⟩

/-- `HeapAid` survives an extension of `μ` that keeps the metadata of `mem`'s blocks, to a position
whose log extends `x`'s. -/
theorem HeapAid.mono {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem} {aid : N} (hle : μ.Le μ')
    (hm : ∀ b k, mem.meta? b = some k → mem'.meta? b = some k)
    (hl : Equiv.Whole.RunHypF3.LogExt x.log x'.log) (h : HeapAid μ x mem aid) :
    HeapAid μ' x' mem' aid := by
  obtain ⟨b, r, k, fam, hb, hk, hkind, hpad, hlog⟩ := h
  obtain ⟨le, hle'⟩ := Option.isSome_iff_exists.mp hlog
  exact ⟨b, r, k, fam, hle.ι _ _ hb, hm _ _ hk, hkind, by rw [hle.pad]; exact hpad,
    by rw [hl aid le hle']; rfl⟩

/-- **`ConstBlocksGlobal` along a step**: it survives
a change of `μ` to `μ'` (no `μ.Le μ'` needed: `hnew` says what it is used for) and a memory change
that keeps every old block's fixed fields (`GlueF3.FixedKept`, `InvF4`'s conjunct, so kinds are
kept), provided
* `hno`: the step creates no `.const` block (malloc and alloca create `.heap`/`.stack` blocks
  only), and
* `hnew`: an aid that `μ'` maps and `μ` did not is not at a `.const` block (new aids are the new
  blocks' allocations).
`q` and `genv` are fixed (genv is constant along the run, FramesV's `globals x.st = genv`). -/
theorem ConstBlocksGlobal.mono {q : mcfg dtyp} {μ μ' : MemMap} {mem mem' : Mem}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hFK : Equiv.Whole.GlueF3.FixedKept mem mem')
    (hno : ∀ b k', mem'.meta? b = some k' → k'.kind = .const → (mem.meta? b).isSome = true)
    (hnew : ∀ aid e, μ'.ι.blockOf aid = some e →
      μ.ι.blockOf aid = some e ∨ ∀ k', mem'.meta? e.1 = some k' → k'.kind ≠ .const)
    (h : ConstBlocksGlobal q μ mem genv) : ConstBlocksGlobal q μ' mem' genv := by
  intro aid b r k' hb hk' hc
  rcases hnew aid (b, r) hb with hold | hnc
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hno b k' hk' hc)
    obtain ⟨k'', hk'', hf⟩ := hFK b k hk
    rw [hk'] at hk''
    obtain rfl := Option.some.inj hk''
    have hkind : k.fixed.kind = k'.fixed.kind := by rw [hf]
    exact h aid b r k hold hk (hkind.trans hc)
  · exact absurd hc (hnc k' hk')

open Equiv.Whole.RunHypF3 (RunsTo logAfter isCall) in
open Equiv.Whole.RelF3 in
/-- **The log lemma, F4** (`RelF3Walk.logMatch_step3` with `LocalsLiveF4`/`LocalsLive4`): the heap
and global/const leaves of `LocalsLive4` give `LocalsLiveF4`'s `HeapAid`/`GlobalConstAid`. -/
theorem logMatch_step4 (F : Equiv.Whole.RunHypF3.FTab) (μ μ' : MemMap) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (mem mem' : Mem) (ρ ρ' : Env)
    (ex : Option local_id)
    (hle : μ.Le μ') (hi : isCall i = false)
    (hrun : RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : logAfter F i x.st st' x.log log')
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem)
    (hSL : ∀ aid b base k, μ.ι.blockOf aid = some (b, base) → mem.meta? b = some k →
      k.kind = .stack → (x.log aid).isSome = true)
    (hHL : HeapLogged μ x mem)
    (hcnt : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (hex : ∀ y, ex = some y → Maps.lookup y (locals st') = Maps.lookup y (locals x.st))
    (hLL : LocalsLiveF4 μ x ρ mem)
    (hLL3 : LocalsLive4 μ' mem' ex (locals st') ρ')
    (hnew : Equiv.Sim.InstrF3.AllocaNew μ μ' mem' [i] (locals st'))
    (hmeta : MetaKept mem mem') :
    LogMatch μ' (nextPos x c st' log') mem' ∧ LocalsLiveF4 μ' (nextPos x c st' log') ρ' mem' ∧
    (∀ aid b base k, μ'.ι.blockOf aid = some (b, base) → mem'.meta? b = some k →
      k.kind = .stack → (log' aid).isSome = true) ∧
    HeapLogged μ' (nextPos x c st' log') mem' := by
  have hp : Equiv.Ops.ProvBound μ x.st.1 := hMF.inv.prov
  obtain ⟨hL0, hL4, hL1, hLM⟩ := hLL
  have hext : Equiv.Whole.RunHypF3.LogExt x.log log' :=
    logAfter_ext_of_new F i x.top.va x.st st' log' hLM hp hrun hlog
  -- the old entries, at `μ'` and `mem'`
  have hold : ∀ a le, x.log a = some le → ∃ b k, μ'.ι.blockOf a = some (b, le.base) ∧
      mem'.meta? b = some k ∧ le.size.toNat = μ'.size a ∧
      ∀ al ∈ [1, 2, 4, 8], al ∣ le.align.toNat → al ∣ k.align := by
    intro a le h
    obtain ⟨b, k, hb, hk, hsz, hal⟩ := hLM a le h
    exact ⟨b, k, hle.ι _ _ hb, hmeta.1 _ _ hk, hsz.trans (hle.size _ _ hb).symm, hal⟩
  -- an allocation that `μ'` maps and `μ` does not is the `alloca`'s
  have hnewI : ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      ∃ (y : local_id) (dt : dtyp) (anns : List (annotation dtyp)) (k : BlockMeta),
        i.1 = (IId y, INSTR_Alloca dt anns) ∧
        Maps.lookup y (locals st') = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) ∧
        mem'.meta? b = some k ∧
        μ'.size aid = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat ∧
        (Equiv.Whole.RunHypF3.declAlign dt anns).toNat ∣ k.align := by
    intro aid b base h0 h1
    obtain ⟨y, dt, anns, md, k, hm, hlk, hk, -, -, -, -, -, hsz, hal, -⟩ := hnew aid b base h0 h1
    simp only [List.mem_singleton] at hm
    exact ⟨y, dt, anns, k, by rw [← hm], hlk, hk, hsz, hal⟩
  rcases Equiv.Whole.RunHypF3.logAfter_cases F i x.top.va x.st st' x.log log' hrun hlog with
    ⟨hna, rfl⟩ | ⟨y, t, anns, n, base0, aidN, haid, hiy, hc, hlky, rfl⟩
  · -- not an `alloca`: the log is unchanged, and `μ'` maps nothing new
    have hnone : ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) → False :=
      fun aid b base h0 h1 => by
        obtain ⟨y, dt, anns, -, hiy, -⟩ := hnewI aid b base h0 h1
        exact hna y dt anns hiy
    have hLM' : LogMatch μ' (nextPos x c st' x.log) mem' := fun a le h => hold a le h
    have hSL' : ∀ aid b base k, μ'.ι.blockOf aid = some (b, base) → mem'.meta? b = some k →
        k.kind = .stack → (x.log aid).isSome = true := by
      intro aid b base k hb hk hkind
      cases h0 : μ.ι.blockOf aid with
      | none => exact (hnone aid b base h0 hb).elim
      | some e =>
        have he := hle.ι _ _ h0; rw [hb] at he; cases he
        obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b base h0
        have := hmeta.1 _ _ hk0; rw [hk] at this; cases this
        exact hSL aid b base k h0 hk0 hkind
    have hHL' : HeapLogged μ' (nextPos x c st' x.log) mem' := by
      intro aid b base k fam hb hk hkind
      cases h0 : μ.ι.blockOf aid with
      | none => exact (hnone aid b base h0 hb).elim
      | some e =>
        have he := hle.ι _ _ h0; rw [hb] at he; cases he
        obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b base h0
        have := hmeta.1 _ _ hk0; rw [hk] at this; cases this
        rw [hle.size _ _ h0]
        exact hHL aid b base k fam h0 hk0 hkind
    refine ⟨hLM', ⟨?_, hLL3.2, ?_, hLM'⟩, hSL', hHL'⟩
    · intro z v hz p hpv
      by_cases hz' : ex = some z
      · exact hL0 z v (by rw [← hex z hz']; exact hz) p hpv
      · rcases hLL3.1 z v hz hz' p (ptrIn_of_mem_dvPtrs hpv) with
          ⟨addr, aid, -, -, -, he, -⟩ | ⟨addr, aid, -, -, -, -, he, -⟩ | ⟨addr, aid, -, -, -, he, -⟩ | h
        · exact .inl ⟨aid, by rw [he]⟩
        · exact .inl ⟨aid, by rw [he]⟩
        · exact .inl ⟨aid, by rw [he]⟩
        · exact .inr h
    · intro z v hz aid ha
      by_cases hz' : ex = some z
      · rcases hL1 z v (by rw [← hex z hz']; exact hz) aid ha with hg | hh |
          ⟨le, b, k, hl, hb, hk, h1, h2, h3, h4, ⟨fr, hfr, hbf⟩, h5⟩
        · exact .inl (hg.mono hle hmeta.1)
        · exact .inr (.inl (hh.mono hle hmeta.1 (Equiv.Whole.RunHypF3.LogExt.refl _)))
        · obtain ⟨fr', hfr', hbf'⟩ := hmeta.2 fr hfr b hbf
          exact .inr (.inr ⟨le, b, k, hl, hle.ι _ _ hb, hmeta.1 _ _ hk, h1, h2, h3, h4, ⟨fr', hfr', hbf'⟩,
            by rw [hle.pad]; exact h5⟩)
      · obtain ⟨a0, hpa⟩ := ptrIn_of_mem_dvAids ha
        rcases hLL3.1 z v hz hz' _ hpa with
          ⟨addr, aid', b, base, k, he, hb, hk, hkind, hlive, hhid, hfr, hpad⟩ |
          ⟨addr, aid', b, base, k, fam, he, hb, hk, hkind, hpad⟩ |
          ⟨addr, aid', b, base, k, he, hb, hk, hkind, -, -, -⟩ | h
        · obtain ⟨-, he2⟩ := Prod.mk.inj he
          have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
          subst he3
          obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp (hSL' _ b base k hb hk hkind)
          obtain ⟨b2, k2, hb2, -⟩ := hLM' _ le hl
          rw [hb] at hb2; cases hb2
          exact .inr (.inr ⟨le, b, k, hl, hb, hk, hlive, hhid, by simp [BlockMeta.readOnly, hkind], hkind,
            hfr, hpad⟩)
        · obtain ⟨-, he2⟩ := Prod.mk.inj he
          have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
          subst he3
          exact .inr (.inl ⟨b, base, k, fam, hb, hk, hkind, hpad, (hHL' _ b base k fam hb hk hkind).1⟩)
        · obtain ⟨-, he2⟩ := Prod.mk.inj he
          have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
          subst he3
          exact .inl ⟨b, base, k, hb, hk, hkind⟩
        · simp at h
  · -- an `alloca` of `y`: the fresh id `aidN` is logged
    have hn1 : n = 1 := by
      have := hcnt y t anns hiy
      simpa [Equiv.Whole.RunHypF3.AllocaCount, this] using hc
    subst hn1
    have hfresh : μ.ι.blockOf aidN = none := by rw [haid]; exact hp.fresh
    have hlogN : x.log aidN = none := by rw [haid]; exact hLM.fresh hp
    have hyex : ex ≠ some y := by
      intro he
      have hv := hex y he
      rw [hlky] at hv
      rcases hL1 y _ hv.symm aidN (by simp [dvAids, Equiv.Bridge.VPtr.aid?]) with
        ⟨b, r, k, hb, -⟩ | ⟨b, r, k, fam, hb, -⟩ | ⟨le, -, -, hl, -⟩
      · rw [hfresh] at hb; cases hb
      · rw [hfresh] at hb; cases hb
      · rw [hlogN] at hl; cases hl
    obtain ⟨bN, kN, hbN, hkN, hszN, halN⟩ :
        ∃ b k, μ'.ι.blockOf aidN = some (b, base0) ∧ mem'.meta? b = some k ∧
          μ'.size aidN = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat ∧
          (Equiv.Whole.RunHypF3.declAlign t anns).toNat ∣ k.align := by
      have hleaf : ∃ (aid' : N) (b : BlockId) (base : Z),
          ((base0, some [aidN]) : Equiv.Bridge.VPtr).2 = some [aid'] ∧
          μ'.ι.blockOf aid' = some (b, base) := by
        rcases hLL3.1 y _ hlky hyex _ .base with
          ⟨addr, aid', b, base, k, he, hb, -⟩ | ⟨addr, aid', b, base, k, fam, he, hb, -⟩ |
          ⟨addr, aid', b, base, k, he, hb, -⟩ | h
        · exact ⟨aid', b, base, by rw [he], hb⟩
        · exact ⟨aid', b, base, by rw [he], hb⟩
        · exact ⟨aid', b, base, by rw [he], hb⟩
        · simp at h
      obtain ⟨aid', b, base, he2, hb⟩ := hleaf
      have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
      subst he3
      obtain ⟨y', dt, anns', k', hiy', hlk', hk', hsz, hal⟩ := hnewI aidN b base hfresh hb
      rw [hiy] at hiy'
      simp only [Prod.mk.injEq, instr_id.IId.injEq, instr.INSTR_Alloca.injEq] at hiy'
      obtain ⟨rfl, rfl, rfl⟩ := hiy'
      rw [hlky] at hlk'
      simp only [Option.some.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq,
        Prod.mk.injEq] at hlk'
      obtain ⟨rfl, -⟩ := hlk'
      exact ⟨b, k', hb, hk', hsz, hal⟩

    have hLM' : LogMatch μ' (nextPos x c st' (fun a => if a = aidN then
        some ⟨base0, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t,
          Equiv.Whole.RunHypF3.declAlign t anns⟩ else x.log a)) mem' := by
      intro a le h
      change (if a = aidN then _ else x.log a) = some le at h
      by_cases ha : a = aidN
      · subst ha
        simp only [ite_true, Option.some.injEq] at h
        subst h
        refine ⟨bN, kN, hbN, hkN, ?_, fun al _ hd => Nat.dvd_trans hd halN⟩
        rw [hszN]
        show (N.mul 1 _).toNat = _
        rw [Equiv.Bridge.Num.N_mul_toNat]
        exact Nat.one_mul _
      · simp only [ha, ite_false] at h
        exact hold a le h
    have hSL' : ∀ aid b base k, μ'.ι.blockOf aid = some (b, base) → mem'.meta? b = some k →
        k.kind = .stack → ((fun a => if a = aidN then
          some (⟨base0, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t,
            Equiv.Whole.RunHypF3.declAlign t anns⟩ : Equiv.Whole.RunHypF3.LogE) else x.log a)
          aid).isSome = true := by
      intro aid b base k hb hk hkind
      cases h0 : μ.ι.blockOf aid with
      | none =>
        obtain ⟨y', dt, anns', -, hiy', hlk', -⟩ := hnewI aid b base h0 hb
        rw [hiy] at hiy'
        simp only [Prod.mk.injEq, instr_id.IId.injEq, instr.INSTR_Alloca.injEq] at hiy'
        obtain ⟨rfl, rfl, rfl⟩ := hiy'
        rw [hlky] at hlk'
        simp only [Option.some.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq,
          Prod.mk.injEq, List.cons.injEq, and_true] at hlk'
        obtain ⟨-, rfl⟩ := hlk'
        simp
      | some e =>
        have he := hle.ι _ _ h0; rw [hb] at he; cases he
        obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b base h0
        have := hmeta.1 _ _ hk0; rw [hk] at this; cases this
        obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp (hSL aid b base k h0 hk0 hkind)
        rw [hext aid le hl]; rfl
    have hHL' : HeapLogged μ' (nextPos x c st' (fun a => if a = aidN then
        some (⟨base0, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t,
          Equiv.Whole.RunHypF3.declAlign t anns⟩ : Equiv.Whole.RunHypF3.LogE) else x.log a)) mem' := by
      intro aid b base k fam hb hk hkind
      cases h0 : μ.ι.blockOf aid with
      | none =>
        obtain ⟨-, -, -, -, k', -, -, hk', hks, -⟩ := hnew aid b base h0 hb
        rw [hk] at hk'; cases hk'; rw [hkind] at hks; cases hks
      | some e =>
        have he := hle.ι _ _ h0; rw [hb] at he; cases he
        obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b base h0
        have := hmeta.1 _ _ hk0; rw [hk] at this; cases this
        obtain ⟨hlog0, hrest⟩ := hHL aid b base k fam h0 hk0 hkind
        obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp hlog0
        rw [hle.size _ _ h0]
        refine ⟨?_, hrest⟩
        show ((fun a => if a = aidN then
          some (⟨base0, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t,
            Equiv.Whole.RunHypF3.declAlign t anns⟩ : Equiv.Whole.RunHypF3.LogE) else x.log a)
          aid).isSome = true
        rw [hext aid le hl]; rfl
    refine ⟨hLM', ⟨?_, hLL3.2, ?_, hLM'⟩, hSL', hHL'⟩
    · intro z v hz p hpv
      by_cases hz' : ex = some z
      · exact hL0 z v (by rw [← hex z hz']; exact hz) p hpv
      · rcases hLL3.1 z v hz hz' p (ptrIn_of_mem_dvPtrs hpv) with
          ⟨addr, aid, -, -, -, he, -⟩ | ⟨addr, aid, -, -, -, -, he, -⟩ | ⟨addr, aid, -, -, -, he, -⟩ | h
        · exact .inl ⟨aid, by rw [he]⟩
        · exact .inl ⟨aid, by rw [he]⟩
        · exact .inl ⟨aid, by rw [he]⟩
        · exact .inr h
    · intro z v hz aid ha
      by_cases hz' : ex = some z
      · rcases hL1 z v (by rw [← hex z hz']; exact hz) aid ha with hg | hh |
          ⟨le, b, k, hl, hb, hk, h1, h2, h3, h4, ⟨fr, hfr, hbf⟩, h5⟩
        · exact .inl (hg.mono hle hmeta.1)
        · exact .inr (.inl (hh.mono hle hmeta.1 hext))
        · obtain ⟨fr', hfr', hbf'⟩ := hmeta.2 fr hfr b hbf
          exact .inr (.inr ⟨le, b, k, hext aid le hl, hle.ι _ _ hb, hmeta.1 _ _ hk, h1, h2, h3, h4,
            ⟨fr', hfr', hbf'⟩, by rw [hle.pad]; exact h5⟩)
      · obtain ⟨a0, hpa⟩ := ptrIn_of_mem_dvAids ha
        rcases hLL3.1 z v hz hz' _ hpa with
          ⟨addr, aid', b, base, k, he, hb, hk, hkind, hlive, hhid, hfr, hpad⟩ |
          ⟨addr, aid', b, base, k, fam, he, hb, hk, hkind, hpad⟩ |
          ⟨addr, aid', b, base, k, he, hb, hk, hkind, -, -, -⟩ | h
        · obtain ⟨-, he2⟩ := Prod.mk.inj he
          have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
          subst he3
          obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp (hSL' _ b base k hb hk hkind)
          obtain ⟨b2, k2, hb2, -⟩ := hLM' _ le hl
          rw [hb] at hb2; cases hb2
          exact .inr (.inr ⟨le, b, k, hl, hb, hk, hlive, hhid, by simp [BlockMeta.readOnly, hkind], hkind,
            hfr, hpad⟩)
        · obtain ⟨-, he2⟩ := Prod.mk.inj he
          have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
          subst he3
          exact .inr (.inl ⟨b, base, k, fam, hb, hk, hkind, hpad, (hHL' _ b base k fam hb hk hkind).1⟩)
        · obtain ⟨-, he2⟩ := Prod.mk.inj he
          have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
          subst he3
          exact .inl ⟨b, base, k, hb, hk, hkind⟩
        · simp at h

/-- Masking twice is masking once. -/
theorem maskSc_maskSc (dead : List local_id) (sc : Equiv.Corr.Scope) :
    maskSc dead (maskSc dead sc) = maskSc dead sc := by
  simp only [maskSc, List.map_map]
  congr 1
  funext o
  cases o with
  | none => rfl
  | some y =>
    simp only [Function.comp, Option.bind_some]
    by_cases h : y ∈ dead <;> simp [h]


open Equiv.Whole.RelF3 in
/-- **A non-call step keeps `LocalsInLogG` and `MemInLogG`**: Every aid held by a local other
than `argv` is in `logG` (Vellvm's log, or a global's genv entry) after the step, and so is every aid in
a pointer byte of a `logG` block. The step's effect is given by five premises:
* `hgl`: the global environment is unchanged, so `globalLogE` reads the same entries;
* `hext`: the log only grows (`RelF3.logAfter_ext_of_new`);
* `hfresh`: an aid that gains a log entry (`alloca`'s) had no byte in the old memory;
* `hleaf`: an aid of a new local (other than `ex`) is an aid of an old local other than `ex`, a
  global's genv aid (`globalLogE`), or logged by the step;
* `hbyte`: each byte of the new memory is the old byte at that address, or each of its aids is one
  `hleaf` allows (a `store` writes an operand's value; `alloca`'s bytes are poison, with no aid).
`walk_ok4` gives `hgl`, `hext` and `hfresh` itself, and `hleaf`/`hbyte` per instruction
(`localsInLogG_leaf4`). -/
theorem localsInLogG_step4 {q : mcfg dtyp} {ex : Option local_id}
    (x : VPos) (c : code dtyp) (st' : FusedS) (log' : N → Option Equiv.Whole.RunHypF3.LogE)
    (hgl : globals st' = globals x.st) (hext : Equiv.Whole.RunHypF3.LogExt x.log log')
    (hfresh : ∀ aid, (log' aid).isSome = true → (x.log aid).isSome = true ∨
      ∀ a mb, read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a ≠ some (mb, some aid))
    (hleaf : ∀ i v, Maps.lookup i (locals st') = some v → ex ≠ some i → ∀ aid ∈ RelF3.dvAids v,
      (∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧ aid ∈ RelF3.dvAids u) ∨
      (GlueF4.globalLogE q x aid).isSome = true ∨ (log' aid).isSome = true)
    (hbyte : ∀ a mb aid0, read_byte_raw_mem st'.1.state_memory_stack.Memory_stack_memory a =
        some (mb, some aid0) →
      read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a = some (mb, some aid0) ∨
        ∀ aid ∈ GlueF4.mbAids mb,
          (∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧ aid ∈ RelF3.dvAids u) ∨
          (GlueF4.globalLogE q x aid).isSome = true ∨ (log' aid).isSome = true)
    (hLG : LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x) :
    LocalsInLogG q (nextPos x c st' log') ex ∧ GlueF4.MemInLogG q (nextPos x c st' log') := by
  have hgE : ∀ aid, GlueF4.globalLogE q (nextPos x c st' log') aid = GlueF4.globalLogE q x aid := by
    intro aid; simp only [GlueF4.globalLogE, nextPos, hgl]
  have hor : ∀ (u v : Option Equiv.Whole.RunHypF3.LogE), (u.or v).isSome = (u.isSome || v.isSome) := by
    intro u v; cases u <;> cases v <;> rfl
  have hG' : ∀ aid, (GlueF4.logG q (nextPos x c st' log') aid).isSome =
      ((log' aid).isSome || (GlueF4.globalLogE q x aid).isSome) := by
    intro aid; simp only [GlueF4.logG, hor, hgE]; rfl
  have hG : ∀ aid, (GlueF4.logG q x aid).isSome =
      ((x.log aid).isSome || (GlueF4.globalLogE q x aid).isSome) := by
    intro aid; simp only [GlueF4.logG, hor]
  have hextS : ∀ aid, (x.log aid).isSome = true → (log' aid).isSome = true := by
    intro aid h
    cases hx : x.log aid with
    | none => rw [hx] at h; cases h
    | some le => rw [hext aid le hx]; rfl
  -- `logG` at the new position contains `logG` at the old one
  have hmono : ∀ aid, (GlueF4.logG q x aid).isSome = true →
      (GlueF4.logG q (nextPos x c st' log') aid).isSome = true := by
    intro aid h
    rw [hG, Bool.or_eq_true] at h
    rw [hG', Bool.or_eq_true]
    exact h.imp_left (hextS aid)
  have hsrc : ∀ aid, ((∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧
      aid ∈ RelF3.dvAids u) ∨ (GlueF4.globalLogE q x aid).isSome = true ∨
      (log' aid).isSome = true) → (GlueF4.logG q (nextPos x c st' log') aid).isSome = true := by
    intro aid h
    rcases h with ⟨y, u, hy, hey, hu⟩ | h | h
    · exact hmono aid (hLG y u hy hey aid hu)
    · rw [hG', Bool.or_eq_true]; exact .inr h
    · rw [hG', Bool.or_eq_true]; exact .inl h
  refine ⟨fun i v hv hi aid ha => hsrc aid (hleaf i v hv hi aid ha),
    fun a mb aid0 hr h0 aid ha => ?_⟩
  · rcases hbyte a mb aid0 hr with hr0 | hnil
    · -- the old byte: its block was in the old `logG`
      have h0' : (GlueF4.logG q x aid0).isSome = true := by
        rw [hG', Bool.or_eq_true] at h0
        rw [hG, Bool.or_eq_true]
        rcases h0 with h | h
        · rcases hfresh aid0 h with h' | h'
          · exact .inl h'
          · exact absurd hr0 (h' a mb)
        · exact .inr h
      exact hmono aid (hMLG a mb aid0 hr0 h0' aid ha)
    · exact hsrc aid (hnil aid ha)

open Equiv.Whole.RelF3 in
/-- **A newly logged id had no byte** (`localsInLogG_step4`'s `hfresh`). The only id a step logs is
an `alloca`'s, `next_provenance` of Vellvm's counter (`RunHypF3.logAfter_cases`). By `ProvBound`
it is neither mapped nor Vellvm-only, while every byte's id is one or the other
(`MemRel.bytesV`). -/
theorem localsInLogG_fresh {μ : MemMap} {mem : Mem} (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (st' : FusedS) (log' : N → Option Equiv.Whole.RunHypF3.LogE)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log log')
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem) :
    ∀ aid, (log' aid).isSome = true → (x.log aid).isSome = true ∨
      ∀ a mb, read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a ≠
        some (mb, some aid) := by
  intro aid haid
  rcases Equiv.Whole.RunHypF3.logAfter_cases F i x.top.va x.st st' x.log log' hrun hlog with
    ⟨-, rfl⟩ | ⟨y, t, anns, n, base, aidN, hN, -, -, -, rfl⟩
  · exact .inl haid
  · by_cases he : aid = aidN
    · subst he
      refine .inr fun a mb hr => ?_
      rcases hMF.inv.rel.bytesV a mb _ hr with ⟨aid', h1, hvo⟩ | ⟨aid', b, base', k, h1, hb, -⟩
      · cases h1; rw [hN] at hvo; exact hMF.inv.prov.fresh_not_vonly hvo
      · cases h1; rw [hN, hMF.inv.prov.fresh] at hb; cases hb
    · exact .inl (by simpa [he] using haid)

/-- A `comment` step keeps the state (`IVoid`), or never returns (`IId`, Vellvm's mismatch error). -/
theorem comment_run (F : Equiv.Whole.RunHypF3.FTab) (iid : instr_id) (str : string)
    (md : List (metadata dtyp)) (va : Option _) (s0 st' : FusedS)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr ((iid, INSTR_Comment str), md) va) s0 () st') :
    st' = s0 := by
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  cases iid with
  | IVoid n =>
    simp only [denote_instr, ITree.pure_eq, bind_ret_l, VRun_ret] at h0
    exact (congrArg Prod.fst (Equiv.Whole.RunHypF3.TauTo.ret_ret h0)).symm
  | IId n =>
    simp only [denote_instr, VRun, raise, Vellvm.Utils.ITreeUtil.trigger_cast', bind_vis, interp_mcfg,
    Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_vis,
    interp_state_vis, subevent, ReSum.resum, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h,
    case_, Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq,
    ITree.pure_eq, bind_ret_l, fused_trigger, ITree.trigger] at h0
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h0).elim

section LoadLeaf
open Vellvm.Semantics.MemoryBytes Vellvm.Semantics.EOU Equiv.Whole.RelF3

/-! ### `load` at a `memTyD` type: the state is kept, the value has no pointer -/

theorem eou_bind_ret {A B : Type} {c : EOU A} {k : A → EOU B} {v : B}
    (h : bind c k = raise_ret v) : ∃ a, c = raise_ret a ∧ k a = raise_ret v := by
  cases c <;> first | exact ⟨_, rfl, h⟩ | cases h

theorem dvPtrs_packed (t : dtyp_base) (m : positive) (bits : List memory_bit) :
    dvPtrs (packed_bits_to_dvalue t m bits) = [] := by
  unfold packed_bits_to_dvalue; split <;> (try split) <;> (try split) <;> rfl

theorem dvPtrs_packedL (t : dtyp_base) (m : positive) : ∀ (n : Nat) (bits : List memory_bit),
    dvPtrs.dvPtrsL (packed_bits_to_elts t m n bits) = []
  | 0, _ => rfl
  | n + 1, bits => by
    rw [packed_bits_to_elts]; simp only [dvPtrs.dvPtrsL, List.append_eq_nil_iff]
    exact ⟨dvPtrs_packed t m _, dvPtrs_packedL t m n _⟩

theorem dvPtrs_canon_nil {dt : dtyp} {vs : List dvalue} (h : dvPtrs.dvPtrsL vs = []) :
    dvPtrs (canonicalize_agg dt vs) = [] := by
  rcases hc : dvPtrs (canonicalize_agg dt vs) with _ | ⟨p, _⟩
  · rfl
  · have := dvPtrs_canon (p := p) (by rw [hc]; exact List.mem_cons_self ..)
    rw [h] at this; cases this

theorem ite_ret {X : Type} {c : Prop} [Decidable c] {p v : X} {a : EOU X}
    (h : (if c then pure p else a) = raise_ret v) : v = p ∨ a = raise_ret v := by
  split at h
  · cases h; exact .inl rfl
  · exact .inr h

theorem memTyD_arr {v : Bool} {n : N} {t : dtyp} (h : Equiv.Corr.memTyD (.DTYPE_Array v n t) = true) :
    Equiv.Corr.memTyD t = true := by
  cases v with
  | false => simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at h; exact h.2
  | true =>
    rcases t with (b | _ | _) <;> try simp [Equiv.Corr.memTyD] at h
    cases b <;> simp_all [Equiv.Corr.memTyD]


theorem dvPtrs_mbtd : ∀ (dbs : List memory_byte) (dt : dtyp), Equiv.Corr.memTyD dt = true →
    ∀ v, memory_bytes_to_dvalue dbs dt = raise_ret v → dvPtrs v = [] := by
  intro dbs dt
  induction dbs, dt using memory_bytes_to_dvalue.induct
    (motive1 := fun np pad off dts dbs => Equiv.Corr.memTyDL dts = true → ∀ vs,
      memory_bytes_to_dvalue.list_memory_bytes_to_dvalue np pad off dts dbs = raise_ret vs → dvPtrs.dvPtrsL vs = [])
    (motive3 := fun np s t n off dbs => Equiv.Corr.memTyD t = true → ∀ vs,
      memory_bytes_to_dvalue.array_elts_to_dvalue np s t n off dbs = raise_ret vs → dvPtrs.dvPtrsL vs = [])
    (motive4 := fun np s t ssz n off dbs => Equiv.Corr.memTyD t = true → ∀ vs,
      memory_bytes_to_dvalue.array_elts_to_dvalue_go np s t ssz n off dbs = raise_ret vs → dvPtrs.dvPtrsL vs = [])
  with
  | case1 => rename_i h; rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def] at h; cases h; rfl
  | case2 np pad off dbs dt dts _ _ _ _ _ _ ihf ihr =>
    rename_i hm vs h
    simp only [Corr.memTyDL, Bool.and_eq_true] at hm
    rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def] at h
    simp only at h
    obtain ⟨f, hf, h⟩ := eou_bind_ret h
    obtain ⟨r, hr, h⟩ := eou_bind_ret h
    cases h
    simp only [dvPtrs.dvPtrsL, List.append_eq_nil_iff]
    refine ⟨?_, ihr hm.2 r hr⟩
    rcases ite_ret hf with rfl | hf
    · exact dvPtrs_poison _
    · exact ihf hm.1 f hf
  | case3 dbs b =>
    intro hm v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only at h
    cases hb : memory_bytes_to_dvalue_base (Vellvm.Utils.ListUtil.take (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Base b)) dbs) b with
    | raise_ret x =>
      rw [hb] at h; cases h
      cases b <;> simp [Corr.memTyD] at hm
      rename_i sz
      simp only [memory_bytes_to_dvalue_base, absorb_pois, catch_pois] at hb
      obtain ⟨y, -, hy⟩ := eou_bind_ret hb
      cases y <;> cases hy <;> rfl
    | _ => rw [hb] at h; cases h
  | case4 dbs vec sz t off hps =>
    intro hm v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases h; exact dvPtrs_poison _
  | case5 dbs vec sz t off b rest tb m hpk hps =>
    intro hm v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps, hpk] at h
    cases h; exact dvPtrs_canon_nil (dvPtrs_packedL _ _ _ _)
  | case6 dbs vec sz t off b rest hpk _ hps ih =>
    intro hm v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps, hpk] at h
    obtain ⟨es, hes, h⟩ := eou_bind_ret h
    cases h
    exact dvPtrs_canon_nil (ih (memTyD_arr hm) es hes)
  | case7 dbs pk fs off hps =>
    intro hm v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases h; exact dvPtrs_poison _
  | case8 dbs pk fs off b rest _ hps ih =>
    intro hm v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    have hfs : Corr.memTyDL fs = true := by
      cases pk with
      | true => simp [Corr.memTyD] at hm
      | false => simp only [Corr.memTyD, Bool.and_eq_true] at hm; exact hm.2
    cases hl : memory_bytes_to_dvalue.list_memory_bytes_to_dvalue off
        (if pk = true then none else some (Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment fs)) 0 fs dbs with
    | raise_ret es =>
      rw [hl] at h
      cases h
      exact dvPtrs_canon_nil (ih hfs es hl)
    | _ => rw [hl] at h; cases h
  | case9 np st t n off dbs _ ih =>
    rename_i hm vs h
    exact ih hm vs (by unfold memory_bytes_to_dvalue.array_elts_to_dvalue at h; exact h)
  | case10 =>
    rename_i h; rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def] at h; cases h; rfl
  | case11 np st t ssz off dbs n ihe ihr =>
    rename_i hm vs h
    rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def] at h
    simp only at h
    obtain ⟨f, hf, h⟩ := eou_bind_ret h
    obtain ⟨r, hr, h⟩ := eou_bind_ret h
    cases h
    simp only [dvPtrs.dvPtrsL, List.append_eq_nil_iff]
    refine ⟨?_, ihr hm r hr⟩
    rcases ite_ret hf with rfl | hf
    · exact dvPtrs_poison _
    · exact ihe hm f hf

/-- A memory computation that, when it returns, keeps the state. -/
def KeepsSame {X : Type} (c : memM X) : Prop :=
  ∀ s s' x, Equiv.Ops.runMemE c s = .raise_ret (s', x) → s' = s

theorem KeepsSame.bind {X Y : Type} {c : memM X} {k : X → memM Y} (hc : KeepsSame c)
    (hk : ∀ x, KeepsSame (k x)) : KeepsSame (memS_bind c k) := by
  intro s s' y h
  rw [Equiv.Ops.runMemE_bind] at h
  revert h
  cases e : Equiv.Ops.runMemE c s with
  | raise_ret p => intro h; exact (hk p.2 p.1 s' y h).trans (hc s p.1 p.2 e)
  | _ => intro h; cases h

theorem KeepsSame.lift {X : Type} (c : EOU X) : KeepsSame (Vellvm.Semantics.Interfaces.Memory.lift c : memM X) := by
  intro s s' y h
  rw [Equiv.Ops.runMemE_lift] at h
  revert h; cases c <;> intro h <;> cases h; rfl

theorem KeepsSame.mapAcc {A B : Type} {f : A → memM B} (hf : ∀ a, KeepsSame (f a)) :
    ∀ (acc : List B) (l : List A), KeepsSame (Vellvm.Utils.ListUtil.map_monad_acc.loop f acc l)
  | _, [] => fun s s' y h => by cases h; rfl
  | acc, a :: l => KeepsSame.bind (hf a) fun b => KeepsSame.mapAcc hf (b :: acc) l

theorem keepsSame_read_byte (p : Equiv.Bridge.VPtr) : KeepsSame (Read_byte p) := by
  intro s s' x h
  simp only [Read_byte, read_byte_raw, Vellvm.Semantics.Interfaces.Memory.get,
    Equiv.Sim.memS_bind_eq, Equiv.Sim.memS_pure_eq] at h
  simp only [Equiv.Ops.runMemE, Vellvm.Semantics.Interfaces.Memory.memS_bind] at h
  revert h
  cases read_byte_raw_mem (Memory_stack_memory (Vellvm.Semantics.Interfaces.Memory.state_get_memory s))
    (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int p) with
  | none => intro h; cases h
  | some y =>
    intro h
    simp only [memS_bind] at h
    split at h
    · cases h; rfl
    · cases h

/-- **A returning `load` keeps Vellvm's state**, and at a `memTyD` type its value has no pointer. -/
theorem load_keeps (dt : dtyp) (a : dvalue) (σ σ' : Equiv.Bridge.VState) (v : dvalue)
    (h : Equiv.Ops.runMemE (handle_memoryM (Load dt a)) σ = .raise_ret (σ', v)) :
    σ' = σ ∧ (Equiv.Corr.memTyD dt = true → dvPtrs v = []) := by
  simp only [handle_memoryM] at h
  split at h
  · rename_i p
    simp only [read_dvalue, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift] at h
    obtain ⟨⟨σ1, bs⟩, hb, h⟩ := eou_bind_ret h
    have h1 : σ1 = σ := (KeepsSame.bind (KeepsSame.lift _)
      (fun _ => KeepsSame.mapAcc (fun q => keepsSame_read_byte q) _ _)) σ σ1 bs hb
    cases hm : memory_bytes_to_dvalue bs dt with
    | raise_ret w =>
      rw [hm] at h; cases h
      exact ⟨h1, fun hd => dvPtrs_mbtd bs dt hd v hm⟩
    | _ => rw [hm] at h; cases h
  · cases h

open Equiv.Whole.RunHypF3 in
/-- **A returning `load` (F4 address atom `a`)**: Vellvm's handler returned `v` at `σ'`, and the
step wrote `v` to the local. -/
theorem load_run_inv (F : FTab) (id : raw_id) (t pt : dtyp) (p : exp dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option _) (s s' : FusedS) (a : dvalue)
    (hmd : Equiv.Corr.loadMdNone md = true)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some pt) p = some a)
    (hrun : RunsTo F (denote_instr ((IId id, INSTR_Load t (pt, p) anns), md) va) s () s') :
    ∃ σ' v, Equiv.Ops.runMemE (handle_memoryM (Load t a)) s.1 = .raise_ret (σ', v) ∧
      s' = withLocals (σ', s.2) (Maps.add id v (locals s)) := by
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  rw [Equiv.Sim.InstrF3.denote_instr_load id t pt p anns md va hmd, bind_bind] at h0
  have h2 := TauTo.ret_of (Equiv.Sim.InstrF4Mem.VRun_atom4 (VRunner (mcfg_ctx F) Unit) _ p _ s a ha)
    (by simpa only [VRunner, VRun_ret] using h0)
  rcases Equiv.Sim.InstrF3.assert_alignment_cases a anns (Equiv.Sim.InstrF3.loadAlignMsg md) with hal | hal <;>
    rw [hal, bind_bind] at h2
  · rw [VRun_EOU_ret] at h2
    simp only [VRunner] at h2
    rw [bind_bind, Equiv.Sim.InstrF3.load_eq, bind_vis, VRun_mem_bind, Equiv.Ops.memM_interp_eq_runMemE] at h2
    generalize hR : Equiv.Ops.runMemE (handle_memoryM (Load t a)) s.1 = R at h2
    cases R with
    | raise_ret r =>
      obtain ⟨σ', v⟩ := r
      simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, lwrite_eq, bind_vis] at h2
      have h3 := TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h2))
      rw [VRun_write] at h3
      simp only [VRun_ret] at h3
      have := TauTo.ret_ret (TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h3)))
      cases this
      exact ⟨σ', v, rfl, rfl⟩
    | _ =>
      simp only [EOU_to_itree, raise, raiseUB, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis, bind_bind] at h2
      exact (TauTo.not_vis_ret h2).elim
  · rw [VRun_EOU_ub] at h2
    simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h2
    exact (TauTo.not_vis_ret h2).elim

open Equiv.Whole.RunHypF3 in
/-- **An `alloca` that returns**: Vellvm's `Alloca` returned `v` from
`s`'s memory, and the step binds `id` to it. -/
theorem alloca_run_inv (F : Equiv.Whole.RunHypF3.FTab) (id : raw_id) (t : dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option _) (s s' : FusedS)
    (hne : Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (_hv : dtyp_eqb t (DTYPE_Base DTYPE_Void) = false)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr ((IId id, INSTR_Alloca t anns), md) va) s () s') :
    ∃ σ' v, Equiv.Ops.runMemE (handle_memoryM (Alloca t 1 (Vellvm.Semantics.Attributes.explicit_alignment anns))) s.1 = .raise_ret (σ', v) ∧
      s' = withLocals (σ', s.2) (Maps.add id v (locals s)) := by
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  rw [Equiv.Sim.InstrF3.denote_instr_alloca1 id t anns md va hne, bind_bind, alloca_eq] at h0
  rw [bind_vis, VRun_mem_bind, Equiv.Ops.memM_interp_eq_runMemE] at h0
  generalize hR : Equiv.Ops.runMemE (handle_memoryM (Alloca t 1 (Vellvm.Semantics.Attributes.explicit_alignment anns))) s.1 = R at h0
  cases R with
  | raise_ret r =>
    obtain ⟨σ', v⟩ := r
    simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, lwrite_eq, bind_vis] at h0
    have h3 := TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h0))
    rw [VRun_write] at h3
    simp only [VRun_ret] at h3
    have := TauTo.ret_ret (TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h3)))
    cases this
    exact ⟨σ', v, rfl, rfl⟩
  | _ =>
    simp only [EOU_to_itree, raise, raiseUB, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis, bind_bind] at h0
    exact (TauTo.not_vis_ret h0).elim

/-- A `memTyD` type is not `void`. -/
theorem dtyp_eqb_void_of_memTyD {t : dtyp} (h : Equiv.Corr.memTyD t = true) :
    dtyp_eqb t (DTYPE_Base DTYPE_Void) = false := by
  cases t with
  | DTYPE_Base b => cases b <;> first | rfl | simp [Equiv.Corr.memTyD] at h
  | _ => rfl

/-- An `alloca`'s initial bytes are poison bytes, which carry no allocation id. -/
theorem mbAids_of_mem_poison {t : dtyp} {mb : memory_byte}
    (h : mb ∈ Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes t))) :
    GlueF4.mbAids mb = [] := by
  rw [Equiv.Ops.AllocaAux.concat_acc_eq', Equiv.Ops.repeatN_eq] at h
  simp only [List.mem_flatten, List.mem_replicate] at h
  obtain ⟨l, ⟨-, rfl⟩, hl⟩ := h
  rw [generate_poison_bytes, Equiv.Ops.generate_num_poison_bytes_eq] at hl
  obtain ⟨-, rfl⟩ := List.mem_replicate.1 hl
  rfl

open Equiv.Whole.RunHypF3 in
/-- **A returning `store`** (F4 value atom `w`, address atom `a`, pointer type `pt`): Vellvm's handler
returned at `σ'`, and the step kept the locals (`s' = (σ', s.2)`). Alignment UB, a poison address and
non-returning handler results are `Vis` nodes, which contradict `RunsTo … ()`. -/
theorem store_run_inv (F : FTab) (n : int_ast) (t pt : dtyp) (v p : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (s s' : FusedS)
    (w a : dvalue) (hpt : Equiv.Corr.ptrD pt = true)
    (hv : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some t) v = some w)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some pt) p = some a)
    (hrun : RunsTo F (denote_instr ((IVoid n, INSTR_Store (t, v) (pt, p) anns), md) va) s () s') :
    ∃ σ', Equiv.Ops.runMemE (handle_memoryM (Store t a w)) s.1 = .raise_ret (σ', ()) ∧
      s' = (σ', s.2) := by
  have hpt' : pt = .DTYPE_Base .DTYPE_Pointer := by
    cases pt <;> simp [Equiv.Corr.ptrD] at hpt
    rename_i b; cases b <;> simp at hpt ⊢
  subst hpt'
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  rw [Equiv.Sim.InstrF3.denote_instr_store n t v p anns md va, bind_bind] at h0
  have h1 := TauTo.ret_of (Equiv.Sim.InstrF4Mem.VRun_atom4 (VRunner (mcfg_ctx F) Unit) _ v _ s w hv)
    (by simpa only [VRunner, VRun_ret] using h0)
  rw [bind_bind] at h1
  have h2 := TauTo.ret_of (Equiv.Sim.InstrF4Mem.VRun_atom4 (VRunner (mcfg_ctx F) Unit) _ p _ s a ha) h1
  rcases Equiv.Sim.InstrF3.assert_alignment_cases a anns (Equiv.Sim.InstrF3.storeAlignMsg md) with hal | hal <;>
    rw [hal, bind_bind] at h2
  · rw [VRun_EOU_ret] at h2
    simp only [VRunner] at h2
    by_cases hnp : a = DVALUE_Base DVALUE_Poison
    · subst hnp
      simp only [Equiv.Sim.InstrF3.storeV] at h2
      have e : ∀ {Y Z : Type} (k : Y → CFGtop Z),
          ITree.bind (raiseUB (Equiv.Sim.InstrF3.storePoisonMsg md) : CFGtop Y) k =
            raiseUB (Equiv.Sim.InstrF3.storePoisonMsg md) := fun k => bind_void _ k
      rw [e, e, VRun_raiseUB] at h2
      simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h2
      exact (TauTo.not_vis_ret h2).elim
    rw [bind_bind, Equiv.Sim.InstrF3.storeV_ne md t a w hnp, Equiv.Sim.InstrF3.store_eq, bind_vis,
      VRun_mem_bind, Equiv.Ops.memM_interp_eq_runMemE] at h2
    generalize hR : Equiv.Ops.runMemE (handle_memoryM (Store t a w)) s.1 = R at h2
    cases R with
    | raise_ret r =>
      obtain ⟨σ', u⟩ := r
      cases u
      simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, VRun_ret] at h2
      have := TauTo.ret_ret (TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h2)))
      cases this
      exact ⟨σ', rfl, rfl⟩
    | _ =>
      simp only [EOU_to_itree, raise, raiseUB, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis, bind_bind] at h2
      exact (TauTo.not_vis_ret h2).elim
  · rw [VRun_EOU_ub] at h2
    simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h2
    exact (TauTo.not_vis_ret h2).elim

end LoadLeaf

section StoreBytes
open Equiv.Bridge (VPtr ByteRel IM_find_add')
open Equiv.Ops (runMemE runMemE_bind runMemE_lift memV BytesRel)
open Vellvm.Semantics.MemoryBytes (memory_byte)

/-! ### `store` at a `memTyD` type: the bytes half

A returning Vellvm store keeps every byte it does not write (`store_kept`: each byte read after it
is the old byte or one of the serialised bytes), and bytes related (`BytesRel`) to LLVM2Lean bits
bytes carry no allocation id (`mbAids_of_bytesRel`). -/

theorem write_byte_kept (s : Equiv.Bridge.VState) (p : VPtr) (b : memory_byte) {s' : Equiv.Bridge.VState} {u : Unit}
    (h : runMemE (Write_byte p b) s = .raise_ret (s', u)) :
    ∀ z x, read_byte_raw_mem (memV s') z = some x → read_byte_raw_mem (memV s) z = some x ∨ x.1 = b := by
  obtain ⟨a, pr⟩ := p
  cases hr : read_byte_raw_mem (memV s) a with
  | none =>
    simp only [read_byte_raw_mem] at hr
    simp [Write_byte, read_byte_raw, read_byte_raw_mem, runMemE, hr,
      Vellvm.Semantics.Interfaces.Memory.get, Bind.bind, pure,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z] at h
  | some q =>
    obtain ⟨mb, aid⟩ := q
    simp only [read_byte_raw_mem] at hr
    simp [Write_byte, read_byte_raw, set_byte_raw, read_byte_raw_mem, get_mem, upd_mem, app_mem, runMemE, hr,
          Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put, Bind.bind, pure,
          Vellvm.Semantics.Interfaces.Memory.state_get_memory, Vellvm.Semantics.Interfaces.Pointer.ptr_provenance,
          Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z] at h
    split at h
    · simp only [runMemE] at h
      cases h
      intro z x hx
      simp only [memV, read_byte_raw_mem, set_byte_raw_mem, IM_find_add'] at hx ⊢
      split at hx
      · cases hx; exact .inr rfl
      · exact .inl hx
    · simp [Vellvm.Semantics.Interfaces.Memory.mub, runMemE] at h

theorem loop_write_kept (f : VPtr × memory_byte → Vellvm.Semantics.Interfaces.Memory.memM Unit)
    (hf : ∀ x, f x = Write_byte x.1 x.2) :
    ∀ (l : List (VPtr × memory_byte)) (s : Equiv.Bridge.VState) {s' : Equiv.Bridge.VState} {u : Unit},
    runMemE (Vellvm.Utils.ListUtil.loop_monad f l) s = .raise_ret (s', u) →
    ∀ z x, read_byte_raw_mem (memV s') z = some x →
      read_byte_raw_mem (memV s) z = some x ∨ x.1 ∈ l.map Prod.snd
  | [], s, s', u, h => by
    simp [Vellvm.Utils.ListUtil.loop_monad, runMemE] at h
    cases h; intro z x hx; exact .inl hx
  | y :: l, s, s', u, h => by
    simp only [Vellvm.Utils.ListUtil.loop_monad] at h
    change runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (f y) _) s = _ at h
    rw [runMemE_bind, hf] at h
    cases hw : runMemE (Write_byte y.1 y.2) s with
    | raise_ret p =>
      rw [hw] at h
      obtain ⟨s1, u1⟩ := p
      intro z x hx
      rcases loop_write_kept f hf l s1 h z x hx with h1 | h1
      · rcases write_byte_kept s y.1 y.2 hw z x h1 with h2 | h2
        · exact .inl h2
        · exact .inr (by simp [h2])
      · exact .inr (by simp at h1 ⊢; obtain ⟨a, b, hb⟩ := h1; exact .inr ⟨a, b, hb⟩)
    | _ => rw [hw] at h; cases h

theorem write_bytes_kept (s : Equiv.Bridge.VState) (p : VPtr) (bs : List memory_byte) {s' : Equiv.Bridge.VState} {u : Unit}
    (h : runMemE (write_bytes p bs) s = .raise_ret (s', u)) :
    ∀ z x, read_byte_raw_mem (memV s') z = some x →
      read_byte_raw_mem (memV s) z = some x ∨ x.1 ∈ bs := by
  obtain ⟨a, pr⟩ := p
  simp only [write_bytes, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift] at h
  rw [Equiv.Ops.AllocaAux.get_consecutive_ptrs_eq] at h
  change runMemE _ s = _ at h
  rw [Equiv.Ops.zip_acc_eq] at h
  intro z x hx
  rcases loop_write_kept _ (fun x => by cases x; rfl) _ s h z x hx with h1 | h1
  · exact .inl h1
  · right
    simp only [List.mem_map] at h1
    obtain ⟨⟨q, b⟩, hq, rfl⟩ := h1
    exact (List.of_mem_zip hq).2

theorem store_kept (s : Equiv.Bridge.VState) (dt) (a v) {s' : Equiv.Bridge.VState} {u : Unit}
    (h : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Store dt a v)) s = .raise_ret (s', u)) :
    ∃ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none = .raise_ret bs ∧
      ∀ z x, read_byte_raw_mem (memV s') z = some x →
        read_byte_raw_mem (memV s) z = some x ∨ x.1 ∈ bs := by
  simp only [handle_memoryM] at h
  split at h
  · simp only [write_dvalue, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift] at h
    revert h
    cases Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none with
    | raise_ret bs => intro h; exact ⟨bs, rfl, write_bytes_kept s _ bs h⟩
    | _ => intro h; cases h
  · simp [Vellvm.Semantics.Interfaces.Memory.mub, runMemE] at h

theorem mbitAids_nil : ∀ (bits : List Vellvm.Semantics.DynamicValues.memory_bit),
    (∀ c ∈ bits, ∀ p i, c ≠ .Bit_ptr p i) → Equiv.Whole.GlueF4.mbitAids bits = []
  | [], _ => rfl
  | c :: cs, h => by
    have ih := mbitAids_nil cs (fun c' hc => h c' (List.mem_cons_of_mem _ hc))
    cases c with
    | Bit_ptr p i => exact absurd rfl (h _ List.mem_cons_self p i)
    | Bit_psn => simpa [Equiv.Whole.GlueF4.mbitAids] using ih
    | Bit_bit _ => simpa [Equiv.Whole.GlueF4.mbitAids] using ih

theorem mbAids_of_byteRel {ι : PtrMap} {mb : memory_byte} {a b : BitVec 8}
    (h : ByteRel ι mb (.bits a b)) : Equiv.Whole.GlueF4.mbAids mb = [] := by
  cases h with
  | int x => rfl
  | noprov p a' res sole i hi hp =>
    cases hp <;> rfl
  | mixed bits v pm hlen hb =>
    show Equiv.Whole.GlueF4.mbitAids bits = []
    refine mbitAids_nil bits fun c hc p i he => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
    have := hb j hj
    rw [he] at this
    exact this

theorem mbAids_of_bytesRel {ι : PtrMap} : ∀ {vbs : List memory_byte} {bs : List LLVM2Lean.IR.Byte},
    BytesRel ι vbs bs → (∀ x ∈ bs, ∃ a b, x = .bits a b) → ∀ mb ∈ vbs, Equiv.Whole.GlueF4.mbAids mb = []
  | _, _, .nil, _, _, h => by cases h
  | _, _, .cons hb hr, hx, mb, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · obtain ⟨a, b, rfl⟩ := hx _ List.mem_cons_self
      exact mbAids_of_byteRel hb
    · exact mbAids_of_bytesRel hr (fun x h => hx x (List.mem_cons_of_mem _ h)) mb hm

end StoreBytes

open Equiv.Whole.RelF3 in
/-- `localsInLogG_leaf4`'s conclusion (`hleaf` ∧ `hbyte` of `localsInLogG_step4`). -/
def LeafConcl4 (q : mcfg dtyp) (x : VPos) (ex : Option local_id) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) : Prop :=
  (∀ j v, Maps.lookup j (locals st') = some v → ex ≠ some j → ∀ aid ∈ RelF3.dvAids v,
    (∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧ aid ∈ RelF3.dvAids u) ∨
    (GlueF4.globalLogE q x aid).isSome = true ∨ (log' aid).isSome = true) ∧
  (∀ a mb aid0, read_byte_raw_mem st'.1.state_memory_stack.Memory_stack_memory a =
      some (mb, some aid0) →
    read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a = some (mb, some aid0) ∨
      ∀ aid ∈ GlueF4.mbAids mb,
        (∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧ aid ∈ RelF3.dvAids u) ∨
        (GlueF4.globalLogE q x aid).isSome = true ∨ (log' aid).isSome = true)

/-- A step that keeps the state and the log meets `LeafConcl4` (every new local is an old one). -/
theorem leafConcl4_same (q : mcfg dtyp) (x : VPos) (ex : Option local_id) :
    LeafConcl4 q x ex x.st x.log :=
  ⟨fun j v hv hj aid ha => .inl ⟨j, v, hv, hj, ha⟩, fun _ _ _ hr => .inl hr⟩

/-- A step that keeps the locals meets `LeafConcl4`'s `hleaf` half, so only the bytes half (`hbyte`)
is left (used by `localsInLogG_leaf4_store`: `store_run_inv` gives `st' = (σ', x.st.2)`). -/
theorem leafConcl4_of_locals (q : mcfg dtyp) (x : VPos) (ex : Option local_id) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (hL : locals st' = locals x.st)
    (hbyte : ∀ a mb aid0, read_byte_raw_mem st'.1.state_memory_stack.Memory_stack_memory a =
      some (mb, some aid0) →
      read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a = some (mb, some aid0) ∨
        ∀ aid ∈ GlueF4.mbAids mb,
          (∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧ aid ∈ RelF3.dvAids u) ∨
          (GlueF4.globalLogE q x aid).isSome = true ∨ (log' aid).isSome = true) :
    LeafConcl4 q x ex st' log' :=
  ⟨fun j v hv hj aid ha => .inl ⟨j, v, hL ▸ hv, hj, ha⟩, hbyte⟩

/-- `RunHypF3Reach.TauTo_bind_ret_inv` (not imported here): a bind that returns splits at its
first tree's result. -/
theorem tauTo_bind_ret_inv4 {E : Type → Type} {A B : Type} {t : itree E A} {k : A → itree E B} {r : B}
    (h : TauTo (ITree.bind t k) (Ret r)) : ∃ a, TauTo t (Ret a) ∧ TauTo (k a) (Ret r) := by
  generalize hb : ITree.bind t k = u at h
  generalize hr : (Ret r : itree E B) = w at h
  induction h generalizing t with
  | refl =>
    subst hr
    rw [← go_observe t] at hb ⊢
    cases ho : observe t with
    | RetF a =>
      rw [ho] at hb
      have : ITree.bind (Ret a) k = _ := hb; rw [bind_ret_l] at this
      exact ⟨a, .refl _, this ▸ .refl _⟩
    | TauF t' =>
      rw [ho] at hb
      have : ITree.bind (Tau t') k = _ := hb; rw [bind_tau] at this
      exact absurd this ((fun h => by have := congrArg observe h; simp at this))
    | VisF e k' =>
      rw [ho] at hb
      have : ITree.bind (Vis e k') k = _ := hb; rw [bind_vis] at this
      exact absurd this.symm ((fun h => by have := congrArg observe h; simp at this))
  | @tau u v h' ih =>
    subst hr
    rw [← go_observe t] at hb ⊢
    cases ho : observe t with
    | RetF a =>
      rw [ho] at hb
      have : ITree.bind (Ret a) k = _ := hb; rw [bind_ret_l] at this
      exact ⟨a, .refl _, this ▸ .tau h'⟩
    | TauF t' =>
      rw [ho] at hb
      have : ITree.bind (Tau t') k = _ := hb; rw [bind_tau] at this
      obtain ⟨a, h1, h2⟩ := ih ((by have := congrArg observe this; simpa using this)) rfl
      exact ⟨a, .tau (by simpa using h1), h2⟩
    | VisF e k' =>
      rw [ho] at hb
      have : ITree.bind (Vis e k') k = _ := hb; rw [bind_vis] at this
      exact absurd this.symm ((fun h => by have := congrArg observe h; simp at this))

section OpState4
open Vellvm.Semantics.EOU Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Intrinsics
set_option linter.unusedSimpArgs false

/-- `t` keeps Vellvm's state: every run of `t` that returns, returns in the state it started from.
`opState4` below shows it for an F4 pure operation (`opLeaves4`'s state half). -/
def KeepS (ctx : CallE ~> CFGtop) {X : Type} (t : CFGtop X) : Prop :=
  ∀ s s1 v, Equiv.Sim.VInstr.TauTo (VRun ctx t s) (Ret (s1, v)) → s1 = s

theorem KeepS.ret (ctx : CallE ~> CFGtop) {X : Type} (x : X) : KeepS ctx (Ret x : CFGtop X) := by
  intro s s1 v h; rw [VRun_ret] at h; cases Equiv.Whole.RunHypF3.TauTo.ret_ret h; rfl

theorem KeepS.bind {ctx : CallE ~> CFGtop} {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y}
    (ht : KeepS ctx t) (hk : ∀ a, KeepS ctx (k a)) : KeepS ctx (ITree.bind t k) := by
  intro s s1 v h
  rw [VRun_bind] at h
  obtain ⟨p, h1, h2⟩ := tauTo_bind_ret_inv4 h
  obtain ⟨s', a⟩ := p
  cases ht s s' a h1
  exact hk a s s1 v h2

theorem KeepS.eou (ctx : CallE ~> CFGtop) {X : Type} (r : EOU X) : KeepS ctx (EOU_to_itree r : CFGtop X) := by
  intro s s1 v h
  cases r with
  | raise_ret x => exact KeepS.ret ctx x s s1 v h
  | raise_ub m =>
    have e : (EOU_to_itree (raise_ub m) : CFGtop X) = raiseUB m := rfl
    rw [e, VRun_raiseUB] at h
    simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim
  | _ =>
    simp only [EOU_to_itree, raise, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', VRun, interp_mcfg,
      Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_mrec_bind, interp_vis,
      interp_state_vis, interp_bind, interp_state_bind, subevent, ReSum.resum,
      Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq, ITree.pure_eq,
      bind_ret_l, bind_vis, bind_bind, fused_trigger, ITree.trigger] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim

theorem KeepS.lread (ctx : CallE ~> CFGtop) (x : raw_id) : KeepS ctx (Vis (lrE x) Ret) := by
  intro s s1 v h
  cases hl : Maps.lookup x (locals s) with
  | some w =>
    rw [VRun_read ctx x Ret s w hl, VRun_ret] at h
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv
      (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv h))); rfl
  | none =>
    obtain ⟨m, ⟨f, stk⟩, g⟩ := s
    simp only [locals] at hl
    simp only [VRun, lrE, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
      interp_state_vis, interp_state_tau, subevent, ReSum.resum, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_local, on_ls, handle_local_stack,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h
    simp only [handle_local_debug, update_locals_ref, handle_local, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, ITree.pure_eq, ITree.bind_eq, bind_ret_l, bind_vis, bind_bind,
      ITree.stateT_bind_app, ITree.stateT_pure_app] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim

theorem KeepS.gread (ctx : CallE ~> CFGtop) (x : raw_id) : KeepS ctx (Vis (glE (GlobalRead x)) Ret) := by
  intro s s1 v h
  cases hl : Maps.lookup x (globals s) with
  | some w =>
    rw [VRun_gread ctx x Ret s w hl, VRun_ret] at h
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv
      (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv h))); rfl
  | none =>
    obtain ⟨m, ls, g⟩ := s
    simp only [globals] at hl
    simp only [VRun, glE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
      interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h
    simp only [Vellvm.Semantics.Handlers.handle_global_debug, Vellvm.Semantics.Handlers.handle_global,
      Vellvm.Semantics.Handlers.update_globals_ref, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, ITree.pure_eq, ITree.bind_eq,
      bind_ret_l, bind_vis, bind_bind, ITree.stateT_bind_app, ITree.stateT_pure_app] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim

theorem KeepS.mapM {ctx : CallE ~> CFGtop} (es : List (dtyp × exp dtyp))
    (h : ∀ te ∈ es, KeepS ctx (denote_exp' (some te.1) te.2)) :
    KeepS ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) := by
  induction es with
  | nil => simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact KeepS.ret ctx _
  | cons a es ih =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact KeepS.bind (h a (by simp)) fun _ =>
      KeepS.bind (ih fun te hte => h te (by simp [hte])) fun _ => KeepS.ret ctx _
open Equiv.Sim.InstrF2 in
mutual
theorem KeepS.atom4 (ctx : CallE ~> CFGtop) (gl : List global_id) (dt : dtyp) (e : exp dtyp)
    (h : Equiv.Corr.atomD4 gl e = true) : KeepS ctx (denote_exp' (some dt) e) := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g => rw [Equiv.Sim.Call.denote_exp'_global]; exact KeepS.gread ctx g
    | ID_Local x => rw [denote_exp'_local]; exact KeepS.lread ctx x
  | EXP_Integer n => rw [denote_exp'_int]; exact KeepS.eou ctx _
  | EXP_Bool b => cases b
                  · rw [denote_exp'_false]; exact KeepS.ret ctx _
                  · rw [denote_exp'_true]; exact KeepS.ret ctx _
  | EXP_Null => rw [Equiv.Sim.InstrF3.denote_exp'_null]; exact KeepS.ret ctx _
  | EXP_Zero_initializer => rw [denote_exp'_zero]; exact KeepS.eou ctx _
  | EXP_Undef => rw [denote_exp'_undef]; exact KeepS.ret ctx _
  | EXP_Poison => rw [denote_exp'_poison]; exact KeepS.ret ctx _
  | EXP_Struct es =>
    rw [denote_exp'_struct]
    exact KeepS.bind (KeepS.atom4L ctx gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => KeepS.ret ctx _
  | EXP_Array es =>
    rw [denote_exp'_array]
    exact KeepS.bind (KeepS.atom4L ctx gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => KeepS.ret ctx _
  | EXP_Vector es =>
    rw [denote_exp'_vector]
    exact KeepS.bind (KeepS.atom4L ctx gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => KeepS.ret ctx _
  | EXP_Cstring es =>
    rw [denote_exp'_cstring]
    exact KeepS.bind (KeepS.atom4L ctx gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => KeepS.ret ctx _
  | _ => simp [Equiv.Corr.atomD4, Equiv.Corr.atomD] at h
theorem KeepS.atom4L (ctx : CallE ~> CFGtop) (gl : List global_id) (es : List (dtyp × exp dtyp))
    (h : Equiv.Corr.atomD4L gl es = true) :
    KeepS ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) := by
  match es, h with
  | [], _ => simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact KeepS.ret ctx _
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD4L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact KeepS.bind (KeepS.atom4 ctx gl t e h.1.2) fun _ =>
      KeepS.bind (KeepS.atom4L ctx gl es h.2) fun _ => KeepS.ret ctx _
end

theorem atomD4_of_atomD {gl : List global_id} {e : exp dtyp} (h : Equiv.Corr.atomD e = true) :
    Equiv.Corr.atomD4 gl e = true :=
  Equiv.Corr.atomD4_of_atomD3 gl e (Equiv.Corr.atomD3_of_atomD2 e (Equiv.Corr.atomD2_of_atomD h))

open Equiv.Sim.InstrF2 in
/-- **The state half of `opLeaves4`**: an F4 pure operation (`opOkD4`, without `freeze`) returns in
the state it started from: `denote_exp'` of it only reads locals (`lrE`) and globals (`glE`) and
raises (`KeepS`). -/
theorem opState4 (ctx : CallE ~> CFGtop) (gl : List global_id) (op : exp dtyp) (s s1 : FusedS)
    (v : dvalue) (hF : Equiv.Corr.opOkD4 false gl op = true)
    (hev : Equiv.Sim.VInstr.TauTo (VRun ctx (denote_exp' none op) s) (Ret (s1, v))) : s1 = s := by
  have A := fun dt e (h : Equiv.Corr.atomD4 gl e = true) => KeepS.atom4 ctx gl dt e h
  have D := fun e (h : Equiv.Corr.atomD e = true) => atomD4_of_atomD (gl := gl) h
  refine (?_ : KeepS ctx (denote_exp' none op)) s s1 v hev
  cases op with
  | OP_IBinop iop t a b =>
    have ⟨ha, hb⟩ : Equiv.Corr.atomD4 gl a = true ∧ Equiv.Corr.atomD4 gl b = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨_, ha⟩, hb⟩ | ⟨⟨_, ha⟩, hb⟩
      · exact ⟨D _ ha, D _ hb⟩
      · exact ⟨ha, hb⟩
    rw [denote_exp'_ibinop]
    exact KeepS.bind (A _ _ ha) fun _ => KeepS.bind (A _ _ hb) fun _ => KeepS.eou ctx _
  | OP_ICmp ss c t a b =>
    have ⟨ha, hb⟩ : Equiv.Corr.atomD4 gl a = true ∧ Equiv.Corr.atomD4 gl b = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨_, ha⟩, hb⟩ | ⟨⟨_, ha⟩, hb⟩
      · exact ⟨D _ ha, D _ hb⟩
      · exact ⟨ha, hb⟩
    rw [denote_exp'_icmp]
    exact KeepS.bind (A _ _ ha) fun _ => KeepS.bind (A _ _ hb) fun _ => KeepS.eou ctx _
  | OP_Conversion cv t a t' =>
    cases cv with
    | CONV_Pure c =>
      have ha : Equiv.Corr.atomD4 gl a = true := by
        cases c <;> simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true,
          Bool.false_eq_true, false_or, or_false] at hF
        all_goals first
          | (rcases hF with ⟨⟨_, ha⟩, _⟩ | ⟨⟨_, _⟩, ha⟩ <;> first | exact D _ ha | exact ha)
          | trivial
      rw [denote_exp'_conv]
      exact KeepS.bind (A _ _ ha) fun _ => KeepS.eou ctx _
    | _ => simp [Equiv.Corr.opOkD4, Equiv.Corr.opOkD] at hF
  | OP_Select fm c x y =>
    obtain ⟨tc, c⟩ := c; obtain ⟨tx, x⟩ := x; obtain ⟨ty, y⟩ := y
    have ⟨hc, hx, hy⟩ : Equiv.Corr.atomD4 gl c = true ∧ Equiv.Corr.atomD4 gl x = true ∧
        Equiv.Corr.atomD4 gl y = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.intAtomD, Equiv.Corr.tatomD4,
        Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨⟨⟨_, _⟩, hc⟩, _, hx⟩, _, hy⟩ | ⟨⟨⟨⟨_, _⟩, hc⟩, _, hx⟩, _, hy⟩
      · exact ⟨D _ hc, D _ hx, D _ hy⟩
      · exact ⟨hc, hx, hy⟩
    rw [denote_exp'_select]
    exact KeepS.bind (A _ _ hc) fun _ => KeepS.bind (A _ _ hx) fun _ =>
      KeepS.bind (A _ _ hy) fun _ => KeepS.eou ctx _
  | OP_ExtractValue x idxs =>
    obtain ⟨tx, x⟩ := x
    have hx : Equiv.Corr.atomD4 gl x = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.tatomD4, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact hF.2
    rw [denote_exp'_extractvalue]
    exact KeepS.bind (A _ _ hx) fun _ => KeepS.eou ctx _
  | OP_InsertValue x e idxs =>
    obtain ⟨tx, x⟩ := x; obtain ⟨te, e⟩ := e
    have ⟨hx, he⟩ : Equiv.Corr.atomD4 gl x = true ∧ Equiv.Corr.atomD4 gl e = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.tatomD4, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.2, hF.2.2⟩
    rw [denote_exp'_insertvalue]
    exact KeepS.bind (A _ _ hx) fun _ => KeepS.bind (A _ _ he) fun _ => KeepS.eou ctx _
  | OP_ExtractElement x i =>
    obtain ⟨tx, x⟩ := x; obtain ⟨ti, i⟩ := i
    have ⟨hx, hi⟩ : Equiv.Corr.atomD4 gl x = true ∧ Equiv.Corr.atomD4 gl i = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.tatomD4, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.2.2, hF.2⟩
    rw [denote_exp'_extractelement]
    exact KeepS.bind (A _ _ hx) fun _ => KeepS.bind (A _ _ hi) fun _ => KeepS.eou ctx _
  | OP_InsertElement x e i =>
    obtain ⟨tx, x⟩ := x; obtain ⟨te, e⟩ := e; obtain ⟨ti, i⟩ := i
    have ⟨hx, he, hi⟩ : Equiv.Corr.atomD4 gl x = true ∧ Equiv.Corr.atomD4 gl e = true ∧
        Equiv.Corr.atomD4 gl i = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.tatomD4, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2.2, hF.1.1.2.2, hF.2⟩
    rw [denote_exp'_insertelement]
    exact KeepS.bind (A _ _ hx) fun _ => KeepS.bind (A _ _ he) fun _ =>
      KeepS.bind (KeepS.eou ctx _) fun _ => KeepS.bind (A _ _ hi) fun _ => KeepS.eou ctx _
  | OP_ShuffleVector x y mk =>
    obtain ⟨tx, x⟩ := x; obtain ⟨ty, y⟩ := y; obtain ⟨tm, mk⟩ := mk
    have ⟨hx, hy, hm⟩ : Equiv.Corr.atomD4 gl x = true ∧ Equiv.Corr.atomD4 gl y = true ∧
        Equiv.Corr.atomD4 gl mk = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.tatomD4, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2.2, hF.1.1.2.2, hF.2⟩
    rw [denote_exp'_shuffle]
    exact KeepS.bind (A _ _ hx) fun _ => KeepS.bind (A _ _ hy) fun _ =>
      KeepS.bind (A _ _ hm) fun _ => KeepS.eou ctx _
  | OP_GetElementPtr fl t p idxs =>
    obtain ⟨tp, p⟩ := p
    have ⟨hp, hi⟩ : Equiv.Corr.atomD4 gl p = true ∧ ∀ te ∈ idxs, Equiv.Corr.atomD4 gl te.2 = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Bool.or_eq_true, List.all_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2, fun te h => (hF.1.2 te h).2⟩
    rw [Equiv.Sim.InstrF3.denote_exp'_gep]
    exact KeepS.bind (A _ _ hp) fun _ =>
      KeepS.bind (KeepS.mapM idxs fun te h => A _ _ (hi te h)) fun _ => KeepS.eou ctx _
  | _ => simp [Equiv.Corr.opOkD4, Equiv.Corr.opOkD] at hF

end OpState4

section OpLeaves4
/-! The aids half of `opLeaves4`: every aid of an F4 pure operation's
result is an aid of an operand local it mentions or of a `@g`'s genv pointer (`opAids4`). -/
open Vellvm.Semantics.EOU Equiv.Whole.RelF3 Vellvm.Semantics.VellvmIntegers

theorem mem_dvAidsL_iff {aid : N} : ∀ {vs : List dvalue}, aid ∈ dvAids.dvAidsL vs ↔ ∃ v ∈ vs, aid ∈ dvAids v
  | [] => by simp [dvAids.dvAidsL]
  | v :: vs => by simp [dvAids.dvAidsL, mem_dvAidsL_iff]

theorem aid_canon {dt : dtyp} {vs : List dvalue} {aid : N} (h : aid ∈ dvAids (canonicalize_agg dt vs)) :
    ∃ v ∈ vs, aid ∈ dvAids v := by
  obtain ⟨p, hp, hp2⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids h
  obtain ⟨v, hv, hpv⟩ := mem_dvPtrsL (dvPtrs_canon hp)
  exact ⟨v, hv, Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hp2 hpv⟩

theorem aid_ptrIn {r v : dvalue} {aid : N}
    (hpi : ∀ p, Equiv.Sim.InstrF3.PtrIn p r → Equiv.Sim.InstrF3.PtrIn p v) (h : aid ∈ dvAids r) :
    aid ∈ dvAids v := by
  obtain ⟨p, hp, hp2⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids h
  exact Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hp2
    (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn (hpi p (Equiv.Whole.LiveBridgeF3.ptrIn_of_mem_dvPtrs hp)))

theorem dvAids_poison (dt : dtyp) : dvAids (poison_of_dtyp dt) = [] :=
  dvAids_nil_of_dvPtrs (by rw [dvPtrs_poison]; simp)

theorem dvAids_base {b : dvalue_base} (h : ∀ p, b ≠ DVALUE_Pointer p) : dvAids (DVALUE_Base b) = [] := by
  cases b <;> first | rfl | exact absurd rfl (h _)

theorem fold_mem {A B C : Type} {f : A → B → EOU C} : ∀ (l : List (A × B)) (b rs : List C),
    Vellvm.Utils.ListUtil.monad_fold_right (fun acc (p : A × B) => match p with
      | (e1, e2) => bind (f e1 e2) (fun val => pure (val :: acc))) l b = raise_ret rs →
    ∀ r ∈ rs, r ∈ b ∨ ∃ e ∈ l, f e.1 e.2 = raise_ret r
  | [], b, rs, h, r, hr => by
    simp only [Vellvm.Utils.ListUtil.monad_fold_right] at h; cases h; exact .inl hr
  | (e1, e2) :: l, b, rs, h, r, hr => by
    simp only [Vellvm.Utils.ListUtil.monad_fold_right] at h
    obtain ⟨acc, h1, h2⟩ := eou_bind_ret h
    obtain ⟨val, h3, h4⟩ := eou_bind_ret h2
    cases h4
    rcases List.mem_cons.1 hr with rfl | hr
    · exact .inr ⟨(e1, e2), List.mem_cons_self .., h3⟩
    · rcases fold_mem l b acc h1 r hr with h | ⟨e, he, hf⟩
      · exact .inl h
      · exact .inr ⟨e, List.mem_cons_of_mem _ he, hf⟩

theorem vec_loop_mem {A B C : Type} {f : A → B → EOU C} {l : List (A × B)} {rs : List C}
    (h : Vellvm.Utils.ListUtil.vec_loop f l = raise_ret rs) : ∀ r ∈ rs, ∃ e ∈ l, f e.1 e.2 = raise_ret r := by
  intro r hr
  rcases fold_mem l [] rs h r hr with h | h
  · cases h
  · exact h

theorem eou_map_ret {A B : Type} {f : A → B} {c : EOU A} {r : B} (h : f <$> c = raise_ret r) :
    ∃ a, c = raise_ret a ∧ f a = r := by
  cases c <;> cases h; exact ⟨_, rfl, rfl⟩

theorem eou_pure_ret {A : Type} {a r : A} (h : (pure a : EOU A) = raise_ret r) : a = r := by
  cases h; rfl

set_option hygiene false in
macro "eou_peel" : tactic => `(tactic| repeat' (first
  | (obtain ⟨_, -, h⟩ := eou_bind_ret h)
  | (obtain ⟨_, -, h⟩ := eou_map_ret h)
  | (have h := eou_pure_ret h)
  | (split at h)
  | (cases h; done)
  | (dsimp only at h)))

theorem eval_int_op_np {Int : Type} [VMemInt Int] [ToDvalueBase Int]
    (htdb : ∀ (z : Int) a, (tdb z : dvalue_base) ≠ DVALUE_Pointer a) (iop : ibinop) (x y : Int)
    (r : dvalue_base) (h : eval_int_op iop x y = raise_ret r) : ∀ a, r ≠ DVALUE_Pointer a := by
  cases iop <;> simp only [eval_int_op] at h <;> eou_peel <;> subst h <;>
    first | exact htdb _ | (intro a hh; cases hh)

theorem eval_iop_base_np (iop : ibinop) (a b r : dvalue_base)
    (h : eval_iop_integer_base iop a b = raise_ret r) : ∀ p, r ≠ DVALUE_Pointer p := by
  unfold eval_iop_integer_base at h
  split at h
  · split at h
    · exact eval_int_op_np (fun _ _ h => by cases h) iop _ _ r h
    · cases h
  · exact eval_int_op_np (fun _ _ h => by cases h) iop _ _ r h
  all_goals (eou_peel <;> subst h <;> intro p hh <;> cases hh)


theorem dvAids_map_base {bs : List dvalue_base} (h : ∀ b ∈ bs, ∀ p, b ≠ DVALUE_Pointer p) :
    ∀ aid, aid ∉ dvAids.dvAidsL (bs.map DVALUE_Base) := by
  intro aid ha
  obtain ⟨v, hv, ha⟩ := mem_dvAidsL_iff.1 ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
  rw [dvAids_base (h b hb)] at ha; cases ha

theorem dvAids_canon_base {dt : dtyp} {bs : List dvalue_base} (h : ∀ b ∈ bs, ∀ p, b ≠ DVALUE_Pointer p) :
    dvAids (canonicalize_agg dt (bs.map DVALUE_Base)) = [] := by
  rcases hc : dvAids (canonicalize_agg dt (bs.map DVALUE_Base)) with _ | ⟨aid, _⟩
  · rfl
  · obtain ⟨v, hv, ha⟩ := aid_canon (dt := dt) (by rw [hc]; exact List.mem_cons_self ..)
    exact absurd (mem_dvAidsL_iff.2 ⟨v, hv, ha⟩) (dvAids_map_base h aid)

theorem eval_iop_np (iop : ibinop) (dt : dtyp) (v1 v2 r : dvalue)
    (h : eval_iop iop dt v1 v2 = raise_ret r) : dvAids r = [] := by
  unfold eval_iop at h
  split at h
  · split at h
    · dsimp only at h; split at h
      · obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨ans, hl, h⟩ := eou_bind_ret h
        cases h
        refine dvAids_canon_base fun b hb => ?_
        obtain ⟨e, -, he⟩ := vec_loop_mem hl b hb
        exact eval_iop_base_np iop _ _ b he
      · cases h
    · cases h
  · split at h
    · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
      exact dvAids_base (eval_iop_base_np iop _ _ b hb)
    · cases h

theorem eval_int_icmp_np {Int : Type} [VMemInt Int] (ss : Bool) (c : icmp) (x y : Int)
    (r : dvalue_base) (h : eval_int_icmp ss c x y = raise_ret r) : ∀ a, r ≠ DVALUE_Pointer a := by
  cases c <;> simp only [eval_int_icmp] at h <;> eou_peel <;> subst h <;> intro a hh <;> cases hh

theorem eval_icmp_int_base_np (ss : Bool) (c : icmp) (a b r : dvalue_base)
    (h : Vellvm.Semantics.Operations.Compare.eval_icmp_int_base ss c a b = raise_ret r) :
    ∀ p, r ≠ DVALUE_Pointer p := by
  unfold Vellvm.Semantics.Operations.Compare.eval_icmp_int_base at h
  split at h
  · split at h
    · exact eval_int_icmp_np ss c _ _ r h
    · cases h
  · exact eval_int_icmp_np ss c _ _ r h
  all_goals (eou_peel <;> subst h <;> intro p hh <;> cases hh)

theorem eval_icmp_base_np (ss : Bool) (c : icmp) (a b r : dvalue_base)
    (h : Vellvm.Semantics.Operations.Compare.eval_icmp_base ss c a b = raise_ret r) :
    ∀ p, r ≠ DVALUE_Pointer p := by
  unfold Vellvm.Semantics.Operations.Compare.eval_icmp_base at h
  split at h
  · obtain ⟨_, -, h⟩ := eou_bind_ret h
    obtain ⟨_, -, h⟩ := eou_bind_ret h
    exact eval_icmp_int_base_np ss c _ _ r h
  · exact eval_icmp_int_base_np ss c _ _ r h

theorem eval_icmp_np (ss : Bool) (c : icmp) (dt : dtyp) (v1 v2 r : dvalue)
    (h : Vellvm.Semantics.Operations.Compare.eval_icmp ss c dt v1 v2 = raise_ret r) : dvAids r = [] := by
  unfold Vellvm.Semantics.Operations.Compare.eval_icmp at h
  split at h
  · split at h
    · dsimp only at h; split at h
      · obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨ans, hl, h⟩ := eou_bind_ret h
        cases h
        refine dvAids_canon_base fun b hb => ?_
        obtain ⟨e, -, he⟩ := vec_loop_mem hl b hb
        exact eval_icmp_base_np ss c _ _ b he
      · cases h
    · cases h
  · split at h
    · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
      exact dvAids_base (eval_icmp_base_np ss c _ _ b hb)
    · cases h

theorem convert_pure_base_np (c : pure_conversion) (t1 : dtyp_base) (x : dvalue_base) (t2 : dtyp_base)
    (r : dvalue_base)
    (h : Vellvm.Semantics.Operations.Conversion.convert_pure_base c t1 x t2 = raise_ret r) :
    ∀ p, r ≠ DVALUE_Pointer p := by
  cases c <;> simp only [Vellvm.Semantics.Operations.Conversion.convert_pure_base] at h <;>
    eou_peel <;> subst h <;> intro p hh <;> cases hh

theorem convert_pure_np (c : pure_conversion) (dt dt' : dtyp) (v r : dvalue)
    (h : Vellvm.Semantics.Operations.Conversion.convert_pure c dt v dt' = raise_ret r) : dvAids r = [] := by
  unfold Vellvm.Semantics.Operations.Conversion.convert_pure at h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := eou_bind_ret h
      obtain ⟨vals, hl, h⟩ := eou_bind_ret h
      cases h
      refine dvAids_canon_base fun b hb => ?_
      obtain ⟨e, -, he⟩ := map_monad_EOU_mem _ _ _ hl b hb
      exact convert_pure_base_np c _ _ _ b he
    all_goals cases h
  · split at h
    · split at h
      · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
        exact dvAids_base (convert_pure_base_np c _ _ _ b hb)
      · cases h
    · cases h

section RunRet
open Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Intrinsics
set_option linter.unusedSimpArgs false

theorem vrun_bind_ret {ctx : CallE ~> CFGtop} {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y}
    {s s1 : FusedS} {v : Y} (h : TauTo (VRun ctx (ITree.bind t k) s) (Ret (s1, v))) :
    ∃ s' a, TauTo (VRun ctx t s) (Ret (s', a)) ∧ TauTo (VRun ctx (k a) s') (Ret (s1, v)) := by
  rw [VRun_bind] at h
  obtain ⟨⟨s', a⟩, h1, h2⟩ := tauTo_bind_ret_inv4 h
  exact ⟨s', a, h1, h2⟩

theorem vrun_ret_ret {ctx : CallE ~> CFGtop} {X : Type} {x : X} {s s1 : FusedS} {v : X}
    (h : TauTo (VRun ctx (Ret x) s) (Ret (s1, v))) : x = v ∧ s1 = s := by
  rw [VRun_ret] at h
  cases Equiv.Whole.RunHypF3.TauTo.ret_ret h; exact ⟨rfl, rfl⟩

theorem vrun_eou_ret {ctx : CallE ~> CFGtop} {X : Type} {r : EOU X} {s s1 : FusedS} {v : X}
    (h : TauTo (VRun ctx (EOU_to_itree r : CFGtop X) s) (Ret (s1, v))) : r = raise_ret v ∧ s1 = s := by
  cases r with
  | raise_ret x =>
    obtain ⟨rfl, rfl⟩ := vrun_ret_ret (ctx := ctx) (x := x) h; exact ⟨rfl, rfl⟩
  | raise_ub m =>
    have e : (EOU_to_itree (raise_ub m) : CFGtop X) = raiseUB m := rfl
    rw [e, VRun_raiseUB] at h
    simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim
  | _ =>
    simp only [EOU_to_itree, raise, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', VRun, interp_mcfg,
      Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_mrec_bind, interp_vis,
      interp_state_vis, interp_state_bind, interp_bind, subevent, ReSum.resum,
      Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq, ITree.pure_eq,
      bind_ret_l, bind_vis, bind_bind, fused_trigger, ITree.trigger] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim

theorem vrun_lread_ret {ctx : CallE ~> CFGtop} {x : raw_id} {s s1 : FusedS} {v : dvalue}
    (h : TauTo (VRun ctx (Vis (lrE x) Ret) s) (Ret (s1, v))) : Maps.lookup x (locals s) = some v := by
  have hk := KeepS.lread ctx x s s1 v h; subst hk
  cases hl : Maps.lookup x (locals s1) with
  | some w =>
    rw [VRun_read ctx x Ret s1 w hl, VRun_ret] at h
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv
      (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv h))); rfl
  | none =>
    obtain ⟨m, ⟨f, stk⟩, g⟩ := s1
    simp only [locals] at hl
    simp only [VRun, lrE, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
      interp_state_vis, interp_state_tau, subevent, ReSum.resum, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_local, on_ls, handle_local_stack,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h
    simp only [handle_local_debug, update_locals_ref, handle_local, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, ITree.pure_eq, ITree.bind_eq, bind_ret_l, bind_vis, bind_bind,
      ITree.stateT_bind_app, ITree.stateT_pure_app] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim

theorem vrun_gread_ret {ctx : CallE ~> CFGtop} {x : raw_id} {s s1 : FusedS} {v : dvalue}
    (h : TauTo (VRun ctx (Vis (glE (GlobalRead x)) Ret) s) (Ret (s1, v))) :
    Maps.lookup x (globals s) = some v := by
  have hk := KeepS.gread ctx x s s1 v h; subst hk
  cases hl : Maps.lookup x (globals s1) with
  | some w =>
    rw [VRun_gread ctx x Ret s1 w hl, VRun_ret] at h
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv
      (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv h))); rfl
  | none =>
    obtain ⟨m, ls, g⟩ := s1
    simp only [globals] at hl
    simp only [VRun, glE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
      interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h
    simp only [Vellvm.Semantics.Handlers.handle_global_debug, Vellvm.Semantics.Handlers.handle_global,
      Vellvm.Semantics.Handlers.update_globals_ref, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, ITree.pure_eq, ITree.bind_eq,
      bind_ret_l, bind_vis, bind_bind, ITree.stateT_bind_app, ITree.stateT_pure_app] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim
end RunRet

/-- Where an aid of a value comes from: a local `y` that `m` accepts (a mentioned operand), or a
global of `q` whose genv pointer has that aid (`globalLogE`). -/
def AidOrig (q : mcfg dtyp) (x : RunHypF3.VPos) (m : local_id → Bool) (aid : N) : Prop :=
  (∃ y u, Maps.lookup y (locals x.st) = some u ∧ m y = true ∧ aid ∈ dvAids u) ∨
    (GlueF4.globalLogE q x aid).isSome = true

theorem AidOrig.mono {q : mcfg dtyp} {x : RunHypF3.VPos} {m m' : local_id → Bool} {aid : N}
    (h : AidOrig q x m aid) (hm : ∀ y, m y = true → m' y = true) : AidOrig q x m' aid := by
  rcases h with ⟨y, u, hl, hy, ha⟩ | h
  · exact .inl ⟨y, u, hl, hm y hy, ha⟩
  · exact .inr h

/-- The genv value of every global of `q` is a pointer (from `GlobalsInv`, `globPtrs_of_inv`). Rule 6
in `OpLeaves4Examples`: instance `globPtrs_global1` (global1.ll's setup genv, from
`RelF4Examples.globalsInv_global1`), mutation `not_globPtrs_int` (`@gbl` bound to a non-pointer), and
necessity `struct_aid_unlogged` (a struct-valued `@gbl` carries an aid `globalLogE` misses). -/
def GlobPtrs (q : mcfg dtyp) (x : RunHypF3.VPos) : Prop :=
  ∀ g ∈ Equiv.Corr.globNamesD q, ∃ p, Maps.lookup g (globals x.st) = some (DVALUE_Base (DVALUE_Pointer p))

theorem aidOrig_global {q : mcfg dtyp} {x : RunHypF3.VPos} (hgp : GlobPtrs q x) {g : global_id} {v : dvalue}
    (hg : g ∈ Equiv.Corr.globNamesD q) (hl : Maps.lookup g (globals x.st) = some v) (m : local_id → Bool)
    {aid : N} (ha : aid ∈ dvAids v) : AidOrig q x m aid := by
  obtain ⟨p, hp⟩ := hgp g hg
  rw [hp] at hl; cases hl
  have hpa : Equiv.Bridge.VPtr.aid? p = some aid := by
    simp only [dvAids] at ha; revert ha; cases Equiv.Bridge.VPtr.aid? p <;> simp [eq_comm]
  refine .inr ?_
  obtain ⟨gl, hgl, rfl⟩ := List.mem_map.1 hg
  simp only [GlueF4.globalLogE, List.findSome?_isSome_iff]
  exact ⟨gl, hgl, by simp [hp, Equiv.Whole.RunHypF3.ptrOf, hpa]⟩

open Equiv.Sim.InstrF2 in
mutual
theorem atomAids4 (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : RunHypF3.VPos) (hgp : GlobPtrs q x) (dt : dtyp)
    (e : exp dtyp) (h : Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) e = true) (s1 : FusedS) (v : dvalue)
    (hev : TauTo (VRun ctx (denote_exp' (some dt) e) x.st) (Ret (s1, v))) :
    ∀ aid ∈ dvAids v, AidOrig q x (fun y => Equiv.Corr.mentionsD y e) aid := by
  intro aid ha
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      rw [Equiv.Sim.Call.denote_exp'_global] at hev
      have hg : g ∈ Equiv.Corr.globNamesD q := by
        simpa [Equiv.Corr.atomD4] using h
      exact aidOrig_global hgp hg (vrun_gread_ret hev) _ ha
    | ID_Local y =>
      rw [denote_exp'_local] at hev
      exact .inl ⟨y, v, vrun_lread_ret hev, by simp [Equiv.Corr.mentionsD], ha⟩
  | EXP_Integer n =>
    rw [denote_exp'_int] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    rw [dvAids_nil_of_dvPtrs (by rw [dvPtrs_int _ _ _ hr]; simp)] at ha; cases ha
  | EXP_Bool b =>
    cases b
    · rw [denote_exp'_false] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; simp [dvAids] at ha
    · rw [denote_exp'_true] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; simp [dvAids] at ha
  | EXP_Null =>
    rw [Equiv.Sim.InstrF3.denote_exp'_null] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    rw [dvAids_nil_of_dvPtrs (by intro p hp; simp [dvPtrs] at hp; subst hp; rfl)] at ha; cases ha
  | EXP_Zero_initializer =>
    rw [denote_exp'_zero] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    rw [dvAids_nil_of_dvPtrs (dvPtrs_default _ _ hr)] at ha; cases ha
  | EXP_Undef => rw [denote_exp'_undef] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; rw [dvAids_poison] at ha; cases ha
  | EXP_Poison => rw [denote_exp'_poison] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; rw [dvAids_poison] at ha; cases ha
  | EXP_Struct es =>
    rw [denote_exp'_struct] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    obtain ⟨w, hw, ha⟩ := aid_canon ha
    exact (atomAids4L ctx q x hgp es (by simpa [Equiv.Corr.atomD4] using h) s' vs h1 w hw aid ha).mono
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hy)
  | EXP_Array es =>
    rw [denote_exp'_array] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    obtain ⟨w, hw, ha⟩ := aid_canon ha
    exact (atomAids4L ctx q x hgp es (by simpa [Equiv.Corr.atomD4] using h) s' vs h1 w hw aid ha).mono
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hy)
  | EXP_Vector es =>
    rw [denote_exp'_vector] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    obtain ⟨w, hw, ha⟩ := aid_canon ha
    exact (atomAids4L ctx q x hgp es (by simpa [Equiv.Corr.atomD4] using h) s' vs h1 w hw aid ha).mono
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hy)
  | EXP_Cstring es =>
    rw [denote_exp'_cstring] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    simp only [dvAids] at ha
    obtain ⟨w, hw, ha⟩ := mem_dvAidsL_iff.1 ha
    exact (atomAids4L ctx q x hgp es (by simpa [Equiv.Corr.atomD4] using h) s' vs h1 w hw aid ha).mono
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hy)
  | _ => simp [Equiv.Corr.atomD4, Equiv.Corr.atomD] at h
theorem atomAids4L (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : RunHypF3.VPos) (hgp : GlobPtrs q x)
    (es : List (dtyp × exp dtyp)) (h : Equiv.Corr.atomD4L (Equiv.Corr.globNamesD q) es = true)
    (s1 : FusedS) (vs : List dvalue)
    (hev : TauTo (VRun ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) x.st)
      (Ret (s1, vs))) :
    ∀ w ∈ vs, ∀ aid ∈ dvAids w, AidOrig q x (fun y => Equiv.Corr.mentionsDL y es) aid := by
  match es, h with
  | [], _ =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq] at hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    intro w hw; cases hw
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD4L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq] at hev
    obtain ⟨s', a, h1, h2⟩ := vrun_bind_ret hev
    have hs' := KeepS.atom4 ctx _ t e h.1.2 _ _ _ h1; subst hs'
    obtain ⟨s'', as, h3, h4⟩ := vrun_bind_ret h2
    obtain ⟨rfl, -⟩ := vrun_ret_ret h4
    intro w hw aid ha
    rcases List.mem_cons.1 hw with rfl | hw
    · exact (atomAids4 ctx q x hgp t e h.1.2 _ _ h1 aid ha).mono
        (fun y hy => by simp [Equiv.Corr.mentionsDL, hy])
    · exact (atomAids4L ctx q x hgp es h.2 _ _ h3 w hw aid ha).mono
        (fun y hy => by simp [Equiv.Corr.mentionsDL, hy])
end

section ValAids
/-! Every aid of an operation's result is an aid of one of its operands. -/

theorem aids_poisonB : dvAids (DVALUE_Base DVALUE_Poison) = [] := rfl

theorem aids_replicate_poison {aid : N} {n : Nat} {w : dvalue}
    (hw : w ∈ List.replicate n (DVALUE_Base DVALUE_Poison)) : aid ∉ dvAids w := by
  rw [List.eq_of_mem_replicate hw]; simp [dvAids]

theorem aids_arr {aid : N} {b : Bool} {es : List dvalue} {w : dvalue} (hw : w ∈ es) (ha : aid ∈ dvAids w) :
    aid ∈ dvAids (DVALUE_Array b es) := by
  simp only [dvAids]; exact mem_dvAidsL_iff.2 ⟨w, hw, ha⟩

theorem sel_base_aids {c : dvalue_base} {w1 w2 w : dvalue} {aid : N}
    (hw : Vellvm.Semantics.Operations.Select.eval_select_base_dvalue c w1 w2 = raise_ret w)
    (ha : aid ∈ dvAids w) : aid ∈ dvAids w1 ∨ aid ∈ dvAids w2 := by
  unfold Vellvm.Semantics.Operations.Select.eval_select_base_dvalue at hw
  split at hw
  · cases hw; simp [dvAids] at ha
  · split at hw <;> cases hw
    · exact .inl ha
    · exact .inr ha
  · cases hw

theorem sel_vec_aids {conds : List dvalue_base} {xs ys rs : List dvalue} {aid : N}
    (h : Vellvm.Utils.ListUtil.vec_loop
      (fun c (p : dvalue × dvalue) => match p with
        | (v1, v2) => Vellvm.Semantics.Operations.Select.eval_select_base_dvalue c v1 v2)
      (List.zip conds (List.zip xs ys)) = raise_ret rs)
    {w : dvalue} (hw : w ∈ rs) (ha : aid ∈ dvAids w) :
    (∃ x ∈ xs, aid ∈ dvAids x) ∨ (∃ y ∈ ys, aid ∈ dvAids y) := by
  obtain ⟨⟨c, w1, w2⟩, he, hf⟩ := vec_loop_mem h w hw
  have hm := (List.of_mem_zip he).2
  rcases sel_base_aids hf ha with h1 | h2
  · exact .inl ⟨w1, (List.of_mem_zip hm).1, h1⟩
  · exact .inr ⟨w2, (List.of_mem_zip hm).2, h2⟩

theorem select_aids {vc : dvalue} {dt : dtyp} {v1 v2 r : dvalue}
    (h : Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2 = raise_ret r) :
    ∀ aid ∈ dvAids r, aid ∈ dvAids v1 ∨ aid ∈ dvAids v2 := by
  intro aid ha
  unfold Vellvm.Semantics.Operations.Select.eval_select at h
  split at h
  · cases h; rw [dvAids_poison] at ha; cases ha
  · exact sel_base_aids h ha
  · split at h
    · obtain ⟨conds', -, h⟩ := eou_bind_ret h
      split at h
      · obtain ⟨rs, hrs, rfl⟩ := eou_map_ret h
        obtain ⟨w, hw, ha⟩ := aid_canon ha
        rcases sel_vec_aids hrs hw ha with ⟨x, hx, hxa⟩ | ⟨y, hy, hya⟩
        · exact .inl (aids_arr hx hxa)
        · exact .inr (aids_arr hy hya)
      · obtain ⟨rs, hrs, rfl⟩ := eou_map_ret h
        obtain ⟨w, hw, ha⟩ := aid_canon ha
        rcases sel_vec_aids hrs hw ha with ⟨x, hx, hxa⟩ | ⟨y, hy, hya⟩
        · exact absurd hxa (aids_replicate_poison hx)
        · exact .inr (aids_arr hy hya)
      · obtain ⟨rs, hrs, rfl⟩ := eou_map_ret h
        obtain ⟨w, hw, ha⟩ := aid_canon ha
        rcases sel_vec_aids hrs hw ha with ⟨x, hx, hxa⟩ | ⟨y, hy, hya⟩
        · exact .inl (aids_arr hx hxa)
        · exact absurd hya (aids_replicate_poison hy)
      · cases h; cases ha
      · cases h
    · cases h
  · cases h

theorem aid_ptrIn2 {r v e : dvalue} {aid : N}
    (hpi : ∀ p, Equiv.Sim.InstrF3.PtrIn p r → Equiv.Sim.InstrF3.PtrIn p v ∨ Equiv.Sim.InstrF3.PtrIn p e)
    (h : aid ∈ dvAids r) : aid ∈ dvAids v ∨ aid ∈ dvAids e := by
  obtain ⟨p, hp, hp2⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids h
  rcases hpi p (Equiv.Whole.LiveBridgeF3.ptrIn_of_mem_dvPtrs hp) with h | h
  · exact .inl (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hp2 (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn h))
  · exact .inr (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hp2 (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn h))

theorem extractvalue_aids {dt : dtyp} {v r : dvalue} {zs : List Z} (h : extract_value dt v zs = raise_ret r) :
    ∀ aid ∈ dvAids r, aid ∈ dvAids v := fun _ ha =>
  letI : LLVM2Lean.IR.Who := .main
  aid_ptrIn (fun _ hp => Equiv.Sim.InstrF3.extract_ptrIn zs dt v r h hp) ha

theorem insertvalue_aids {dt : dtyp} {v e r : dvalue} {zs : List Z} (h : insert_value dt v e zs = raise_ret r) :
    ∀ aid ∈ dvAids r, aid ∈ dvAids v ∨ aid ∈ dvAids e := fun _ ha =>
  letI : LLVM2Lean.IR.Who := .main
  aid_ptrIn2 (fun _ hp => Equiv.Sim.InstrF3.insert_ptrIn zs dt v e r h hp) ha

theorem split_acc_go_mem {A : Type} : ∀ (l rev_pre : List A) (z : Z) {pre post : List A} {e : A},
    split_acc_go rev_pre z l = some ((pre, e), post) →
    e ∈ l ∧ (∀ x ∈ pre, x ∈ rev_pre ∨ x ∈ l) ∧ ∀ x ∈ post, x ∈ l
  | [], _, _, _, _, _, h => by simp [split_acc_go] at h
  | a :: tl, rev_pre, z, pre, post, e, h => by
    unfold split_acc_go at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      refine ⟨by simp, fun x hx => .inl (by simpa [List.reverseAux_eq] using hx), fun x hx => by simp [hx]⟩
    · obtain ⟨h1, h2, h3⟩ := split_acc_go_mem tl (a :: rev_pre) (z - 1) h
      refine ⟨by simp [h1], fun x hx => ?_, fun x hx => by simp [h3 x hx]⟩
      rcases h2 x hx with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (by simp)
        · exact .inl h
      · exact .inr (by simp [h])

theorem split_acc_mem {A : Type} {l : List A} {z : Z} {pre post : List A} {e : A}
    (h : split_acc z l = some ((pre, e), post)) : e ∈ l ∧ (∀ x ∈ pre, x ∈ l) ∧ ∀ x ∈ post, x ∈ l := by
  unfold split_acc at h
  split at h
  · cases h
  · obtain ⟨h1, h2, h3⟩ := split_acc_go_mem l [] z h
    exact ⟨h1, fun x hx => (h2 x hx).resolve_left (by simp), h3⟩

theorem extractelement_aids {v i r : dvalue} (h : extract_element v i = raise_ret r) :
    ∀ aid ∈ dvAids r, aid ∈ dvAids v := by
  intro aid ha
  unfold extract_element at h
  split at h
  · cases h; cases ha
  · split at h
    · split at h
      · cases h; cases ha
      · cases h; exact aids_arr (split_acc_mem (by assumption)).1 ha
    · split at h
      · cases h; cases ha
      · cases h
  · cases h; cases ha
  · cases h

theorem ins_list_aids {l pre post : List dvalue} {z : Z} {d e w : dvalue} {aid : N}
    (hs : split_acc z l = some ((pre, d), post)) (hw : w ∈ pre ++ ([e] ++ post)) (ha : aid ∈ dvAids w) :
    (∃ x ∈ l, aid ∈ dvAids x) ∨ aid ∈ dvAids e := by
  obtain ⟨-, h2, h3⟩ := split_acc_mem hs
  simp only [List.mem_append, List.mem_singleton] at hw
  rcases hw with hw | rfl | hw
  · exact .inl ⟨w, h2 w hw, ha⟩
  · exact .inr ha
  · exact .inl ⟨w, h3 w hw, ha⟩

theorem insertelement_aids {dt : dtyp} {v e i r : dvalue} (h : insert_element dt v e i = raise_ret r) :
    ∀ aid ∈ dvAids r, aid ∈ dvAids v ∨ aid ∈ dvAids e := by
  intro aid ha
  unfold insert_element at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; cases ha
        · cases h
          obtain ⟨w, hw, ha⟩ := aid_canon ha
          rcases ins_list_aids (by assumption) hw ha with ⟨x, hx, hxa⟩ | h
          · exact .inl (aids_arr hx hxa)
          · exact .inr h
      · split at h
        · cases h; cases ha
        · cases h
    · split at h
      · dsimp only at h
        split at h
        · cases h; cases ha
        · cases h
          obtain ⟨w, hw, ha⟩ := aid_canon ha
          rcases ins_list_aids (by assumption) hw ha with ⟨x, hx, hxa⟩ | h
          · exact absurd hxa (aids_replicate_poison hx)
          · exact .inr h
      · split at h
        · cases h; cases ha
        · cases h
    · cases h
  · cases h

theorem vector_elts_aids {sz : N} {v : dvalue} {es : List dvalue} (h : vector_elts sz v = some es)
    {x : dvalue} (hx : x ∈ es) {aid : N} (ha : aid ∈ dvAids x) : aid ∈ dvAids v := by
  unfold vector_elts at h
  split at h
  · cases h; exact aids_arr hx ha
  · cases h; exact absurd ha (aids_replicate_poison hx)
  · cases h

theorem shuffle_aids {dt : dtyp} {v1 v2 m r : dvalue} (h : shuffle_vector dt v1 v2 m = raise_ret r) :
    ∀ aid ∈ dvAids r, aid ∈ dvAids v1 ∨ aid ∈ dvAids v2 := by
  intro aid ha
  unfold shuffle_vector at h
  split at h
  · split at h
    · rename_i e1 e2 idxs h1 h2
      cases h
      obtain ⟨w, hw, ha⟩ := aid_canon ha
      obtain ⟨iv, -, rfl⟩ := List.mem_map.1 hw
      split at ha
      · split at ha
        · rename_i hget
          rcases List.mem_append.1 (List.mem_of_getElem? hget) with hx | hx
          · exact .inl (vector_elts_aids h1 hx ha)
          · exact .inr (vector_elts_aids h2 hx ha)
        · cases ha
      · cases ha
    · cases h; cases ha
    · cases h
  · cases h

theorem gep_aids {fl : gep_flags} {dt : dtyp} {vp r : dvalue} {vs : List dvalue}
    (h : Vellvm.Semantics.Operations.Gep.eval_gep fl dt vp vs = raise_ret r) :
    ∀ aid ∈ dvAids r, aid ∈ dvAids vp := by
  intro aid ha
  cases vp with
  | DVALUE_Base b =>
    cases b with
    | DVALUE_Pointer a =>
      obtain ⟨a1, a2⟩ := a
      rcases Equiv.Sim.InstrF3.eval_gep_prov (a := (a1, a2)) h with rfl | ⟨a', rfl⟩
      · cases ha
      · simp only [dvAids, Equiv.Bridge.VPtr.aid?] at ha ⊢; revert ha; rcases a2 with _ | _ | ⟨_, _ | _⟩ <;> simp
    | DVALUE_Poison =>
      simp only [Vellvm.Semantics.Operations.Gep.eval_gep] at h; cases h; cases ha
    | _ => simp [Vellvm.Semantics.Operations.Gep.eval_gep] at h <;> cases h
  | _ => simp [Vellvm.Semantics.Operations.Gep.eval_gep] at h <;> cases h

end ValAids

open Equiv.Sim.InstrF2 in
/-- **The aids half of `opLeaves4`**: every aid of an F4 pure operation's result is an aid of an
operand local that the operation mentions, or of a `@g`'s genv pointer. -/
theorem opAids4 (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : RunHypF3.VPos) (hgp : GlobPtrs q x)
    (op : exp dtyp) (s1 : FusedS) (v : dvalue)
    (hF : Equiv.Corr.opOkD4 false (Equiv.Corr.globNamesD q) op = true)
    (hev : TauTo (VRun ctx (denote_exp' none op) x.st) (Ret (s1, v))) :
    ∀ aid ∈ dvAids v, AidOrig q x (fun y => Equiv.Corr.mentionsD y op) aid := by
  have D := fun e (h : Equiv.Corr.atomD e = true) => atomD4_of_atomD (gl := Equiv.Corr.globNamesD q) h
  have A := fun dt e h s1 v hev => atomAids4 ctx q x hgp dt e h s1 v hev
  have K := fun dt e h => KeepS.atom4 ctx (Equiv.Corr.globNamesD q) dt e h
  intro aid ha
  cases op with
  | OP_IBinop iop t a b =>
    have ⟨ha', hb⟩ : Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) a = true ∧
        Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) b = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨_, ha⟩, hb⟩ | ⟨⟨_, ha⟩, hb⟩
      · exact ⟨D _ ha, D _ hb⟩
      · exact ⟨ha, hb⟩
    rw [denote_exp'_ibinop] at hev
    obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ ha' _ _ _ h1; subst e1
    obtain ⟨s3, b1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hb _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    rw [eval_iop_np _ _ _ _ _ hr] at ha; cases ha
  | OP_ICmp ss c t a b =>
    have ⟨ha', hb⟩ : Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) a = true ∧
        Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) b = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨_, ha⟩, hb⟩ | ⟨⟨_, ha⟩, hb⟩
      · exact ⟨D _ ha, D _ hb⟩
      · exact ⟨ha, hb⟩
    rw [denote_exp'_icmp] at hev
    obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ ha' _ _ _ h1; subst e1
    obtain ⟨s3, b1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hb _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    rw [eval_icmp_np _ _ _ _ _ _ hr] at ha; cases ha
  | OP_Conversion cv t a t' =>
    cases cv with
    | CONV_Pure c =>
      have ha' : Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) a = true := by
        cases c <;> simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true,
          Bool.false_eq_true, false_or, or_false] at hF
        all_goals first
          | (rcases hF with ⟨⟨_, ha⟩, _⟩ | ⟨⟨_, _⟩, ha⟩ <;> first | exact D _ ha | exact ha)
          | trivial
      rw [denote_exp'_conv] at hev
      obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
      have e1 := K _ _ ha' _ _ _ h1; subst e1
      obtain ⟨hr, -⟩ := vrun_eou_ret h2
      rw [convert_pure_np _ _ _ _ _ hr] at ha; cases ha
    | _ => simp [Equiv.Corr.opOkD4, Equiv.Corr.opOkD] at hF
  | OP_Select fm c y z =>
    obtain ⟨tc, c⟩ := c; obtain ⟨ty, y⟩ := y; obtain ⟨tz, z⟩ := z
    have ⟨hc, hy, hz⟩ : Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) c = true ∧
        Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) y = true ∧
        Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) z = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.intAtomD, Equiv.Corr.tatomD4,
        Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨⟨⟨_, _⟩, hc⟩, _, hx⟩, _, hy⟩ | ⟨⟨⟨⟨_, _⟩, hc⟩, _, hx⟩, _, hy⟩
      · exact ⟨D _ hc, D _ hx, D _ hy⟩
      · exact ⟨hc, hx, hy⟩
    rw [denote_exp'_select] at hev
    obtain ⟨s2, c1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hc _ _ _ h1; subst e1
    obtain ⟨s3, y1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hy _ _ _ h3; subst e2
    obtain ⟨s4, z1, h5, h6⟩ := vrun_bind_ret h4
    have e3 := K _ _ hz _ _ _ h5; subst e3
    obtain ⟨hr, -⟩ := vrun_eou_ret h6
    rcases select_aids hr aid ha with h | h
    · exact (A _ _ hy _ _ h3 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
    · exact (A _ _ hz _ _ h5 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
  | OP_ExtractValue y idxs =>
    obtain ⟨ty, y⟩ := y
    have hy : Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) y = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.tatomD4, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact hF.2
    rw [denote_exp'_extractvalue] at hev
    obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hy _ _ _ h1; subst e1
    obtain ⟨hr, -⟩ := vrun_eou_ret h2
    exact (A _ _ hy _ _ h1 aid (extractvalue_aids hr aid ha)).mono fun w hw => by
      simp [Equiv.Corr.mentionsD, hw]
  | OP_InsertValue y e idxs =>
    obtain ⟨ty, y⟩ := y; obtain ⟨te, e⟩ := e
    have ⟨hy, he⟩ : Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) y = true ∧
        Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) e = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.tatomD4, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.2, hF.2.2⟩
    rw [denote_exp'_insertvalue] at hev
    obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hy _ _ _ h1; subst e1
    obtain ⟨s3, e1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ he _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    rcases insertvalue_aids hr aid ha with h | h
    · exact (A _ _ hy _ _ h1 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
    · exact (A _ _ he _ _ h3 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
  | OP_ExtractElement y i =>
    obtain ⟨ty, y⟩ := y; obtain ⟨ti, i⟩ := i
    have ⟨hy, hi⟩ : Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) y = true ∧
        Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) i = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.tatomD4, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.2.2, hF.2⟩
    rw [denote_exp'_extractelement] at hev
    obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hy _ _ _ h1; subst e1
    obtain ⟨s3, i1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hi _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    exact (A _ _ hy _ _ h1 aid (extractelement_aids hr aid ha)).mono fun w hw => by
      simp [Equiv.Corr.mentionsD, hw]
  | OP_InsertElement y e i =>
    obtain ⟨ty, y⟩ := y; obtain ⟨te, e⟩ := e; obtain ⟨ti, i⟩ := i
    have ⟨hy, he, hi⟩ : Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) y = true ∧
        Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) e = true ∧
        Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) i = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.tatomD4, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2.2, hF.1.1.2.2, hF.2⟩
    rw [denote_exp'_insertelement] at hev
    obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hy _ _ _ h1; subst e1
    obtain ⟨s3, e1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ he _ _ _ h3; subst e2
    obtain ⟨s4, eb, h5, h6⟩ := vrun_bind_ret h4
    obtain ⟨hb, rfl⟩ := vrun_eou_ret h5
    obtain ⟨s5, i1, h7, h8⟩ := vrun_bind_ret h6
    have e4 := K _ _ hi _ _ _ h7; subst e4
    obtain ⟨hr, -⟩ := vrun_eou_ret h8
    have hbe : DVALUE_Base eb = e1 := by
      unfold dvalue_to_dvalue_base at hb; split at hb <;> cases hb; rfl
    rcases insertelement_aids hr aid ha with h | h
    · exact (A _ _ hy _ _ h1 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
    · rw [hbe] at h
      exact (A _ _ he _ _ h3 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
  | OP_ShuffleVector y z mk =>
    obtain ⟨ty, y⟩ := y; obtain ⟨tz, z⟩ := z; obtain ⟨tm, mk⟩ := mk
    have ⟨hy, hz, hm⟩ : Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) y = true ∧
        Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) z = true ∧
        Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) mk = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.tatomD4, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2.2, hF.1.1.2.2, hF.2⟩
    rw [denote_exp'_shuffle] at hev
    obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hy _ _ _ h1; subst e1
    obtain ⟨s3, z1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hz _ _ _ h3; subst e2
    obtain ⟨s4, m1, h5, h6⟩ := vrun_bind_ret h4
    have e3 := K _ _ hm _ _ _ h5; subst e3
    obtain ⟨hr, -⟩ := vrun_eou_ret h6
    rcases shuffle_aids hr aid ha with h | h
    · exact (A _ _ hy _ _ h1 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
    · exact (A _ _ hz _ _ h3 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
  | OP_GetElementPtr fl t p idxs =>
    obtain ⟨tp, p⟩ := p
    have ⟨hp, hi⟩ : Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) p = true ∧
        ∀ te ∈ idxs, Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) te.2 = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Bool.or_eq_true, List.all_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2, fun te h => (hF.1.2 te h).2⟩
    rw [Equiv.Sim.InstrF3.denote_exp'_gep] at hev
    obtain ⟨s2, p1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hp _ _ _ h1; subst e1
    obtain ⟨s3, vs, h3, h4⟩ := vrun_bind_ret h2
    have e2 := KeepS.mapM (ctx := ctx) idxs (fun te h => K _ _ (hi te h)) _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    exact (A _ _ hp _ _ h1 aid (gep_aids hr aid ha)).mono fun w hw => by
      simp [Equiv.Corr.mentionsD, hw]
  | _ => simp [Equiv.Corr.opOkD4, Equiv.Corr.opOkD] at hF

theorem globPtrs_of_inv {μ : Equiv.Bridge.MemMap} {q : mcfg dtyp} {genv : rmap dvalue} {s : LLVM2Lean.IR.St}
    (hG : Equiv.Whole.GlueF4.GlobalsInv μ q genv s) (x : RunHypF3.VPos) (hgl : globals x.st = genv) :
    GlobPtrs q x := by
  intro g hg
  obtain ⟨gl, hgl', rfl⟩ := List.mem_map.1 hg
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hgl'
  obtain ⟨pv, -, hf, -, -⟩ := hG i gl hi
  exact ⟨pv, by rw [hgl]; exact hf⟩

end OpLeaves4

/-- **`opLeaves4`** (proved): an F4 pure operation (`opOkD4`) keeps
Vellvm's state (`opState4`), and every aid of its result is an aid of an operand local (not `ex`, by
`hxa`) or of a `@g`'s genv pointer (`globalLogE`) (`opAids4`). The `@g` case needs genv's `@g` to be a
pointer: `hgp` (`GlobPtrs`), which `walk_ok4` derives from its `GlobalsInv` (`globPtrs_of_inv`), so
`walk_ok4`'s own statement is unchanged. Without `hgp` the conclusion fails: a `@g` bound to a struct
holding a pointer gives an `extractvalue` result whose aid is neither an operand local's nor
`globalLogE`'s. `s1 = x.st` because `denote_exp'` only reads (no `lwrite`/`gwrite`); a UB or failure
path never reaches `Ret (s1, v)`, so `hev` excludes it. -/
theorem opLeaves4 {q : mcfg dtyp} (F : Equiv.Whole.RunHypF3.FTab) (x : VPos) (ex : Option local_id)
    (op : exp dtyp) (s1 : FusedS) (v : dvalue) (hgp : GlobPtrs q x)
    (hF : Equiv.Corr.opOkD4 false (Equiv.Corr.globNamesD q) op = true)
    (hev : Equiv.Sim.VInstr.TauTo (VRun (mcfg_ctx F) (denote_exp' none op) x.st) (Ret (s1, v)))
    (hxa : ∀ y, ex = some y → Equiv.Corr.mentionsD y op = false) :
    s1 = x.st ∧ ∀ aid ∈ RelF3.dvAids v,
      (∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧ aid ∈ RelF3.dvAids u) ∨
      (GlueF4.globalLogE q x aid).isSome = true := by
  refine ⟨opState4 (mcfg_ctx F) _ op x.st s1 v hF hev, fun aid ha => ?_⟩
  rcases opAids4 (mcfg_ctx F) q x hgp op s1 v hF hev aid ha with ⟨y, u, hl, hm, hu⟩ | h
  · refine .inl ⟨y, u, hl, fun he => ?_, hu⟩
    simp only [hxa y he] at hm; cases hm
  · exact .inr h

/-- **`localsInLogG_leaf4` for an F4 pure operation**, proved up to
`opLeaves4`: the step is `denote_exp'` then `lwrite id v` (`denote_instr_op`), so the log is kept
(`logAfter_cases`), the memory is kept and the only new local is `id ↦ v`. -/
theorem localsInLogG_leaf4_op {q : mcfg dtyp} {μ : MemMap} {mem : Mem}
    (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (ex : Option local_id) {hasA : Bool}
    (id : raw_id) (op : exp dtyp) (hi : i.1 = (IId id, INSTR_Op op))
    (hF : Equiv.Corr.instrOkD4 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) hasA i.1 = true)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log log')
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem)
    (hLG : LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y i.1.2 = false)
    (hgp : GlobPtrs q x) :
    LeafConcl4 q x ex st' log' := by
  rcases Equiv.Whole.RunHypF3.logAfter_cases F i x.top.va x.st st' x.log log' hrun hlog with
    ⟨-, rfl⟩ | ⟨y, t, anns, n, base, aidN, -, hy, -⟩
  case inr => rw [hi] at hy; simp at hy
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  simp only [Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  rw [denote_instr_op, bind_bind, VRun_bind] at h0
  obtain ⟨⟨s1, v⟩, hev, hk⟩ := tauTo_bind_ret_inv4 h0
  simp only [lwrite_eq, bind_vis, bind_ret_l, VRun_write, VRun_ret] at hk
  have hst := Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv hk)))
  simp only [Prod.mk.injEq, and_true] at hst
  subst hst
  obtain ⟨rfl, hv⟩ := opLeaves4 (q := q) F x ex op s1 v hgp hF hev hxa
  refine ⟨fun j w hw hj aid ha => ?_, fun _ _ _ hr => .inl hr⟩
  simp only [locals_withLocals] at hw
  by_cases hji : id = j
  · subst hji
    rw [Equiv.Sim.RMLaw.lookup_add_eq] at hw; cases hw
    rcases hv aid ha with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hji] at hw
    exact .inl ⟨j, w, hw, hj, ha⟩

/-- **`localsInLogG_leaf4` for an `alloca`** (proved): the new local's
only aid is the fresh id, which `log'` logs (`logAfter_cases`); the new bytes are Vellvm's poison
bytes, with no aid (`mbAids_of_mem_poison`); every other byte is the old one (`read_allocStack_out`).
`memTyD t` excludes `void`, and F4's `align`-only annotations give one element (`numElems_none`). -/
theorem localsInLogG_leaf4_alloca {q : mcfg dtyp} {μ : MemMap} {mem : Mem}
    (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (ex : Option local_id) {hasA : Bool}
    (id : raw_id) (t : dtyp) (anns : List (annotation dtyp)) (hi : i.1 = (IId id, INSTR_Alloca t anns))
    (hF : Equiv.Corr.instrOkD4 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) hasA i.1 = true)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log log')
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem)
    (hLG : LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y i.1.2 = false) :
    LeafConcl4 q x ex st' log' := by
  have hcases := Equiv.Whole.RunHypF3.logAfter_cases F i x.top.va x.st st' x.log log' hrun hlog
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  simp only [Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  have hok : Equiv.Corr.memTyD t = true ∧ anns.all Equiv.Corr.allocaAnnD = true := by
    simpa only [Equiv.Corr.instrOkD4, Bool.and_eq_true] using hF
  have hne := Equiv.Corr.numElems_none hok.2
  have hv := dtyp_eqb_void_of_memTyD hok.1
  obtain ⟨σ', v, hR, rfl⟩ := alloca_run_inv F id t anns md x.top.va x.st st' hne hv hrun
  rw [Equiv.Ops.AllocaAux.alloca_run t 1 _ x.st.1 hv] at hR
  cases hR
  rcases hcases with ⟨hn, -⟩ | ⟨y, t', anns', n, base, aidN, hN, hi', -, -, hl'⟩
  · exact absurd rfl (hn id t anns)
  refine ⟨fun j w hw hj aid haid => ?_, fun a mb aid0 hr => ?_⟩
  · by_cases hji : id = j
    · subst hji
      rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_eq] at hw; cases hw
      simp only [RelF3.dvAids, Equiv.Bridge.VPtr.aid?, Option.toList, List.mem_singleton] at haid
      subst haid
      right; right; rw [hl', hN]; simp
    · rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hji] at hw
      exact .inl ⟨j, w, hw, hj, haid⟩
  · by_cases hin : ∃ j : Nat, j < (Vellvm.Utils.ListUtil.concat_acc
        (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes t))).length ∧
        a = Z.ofInt ((Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
          x.st.1.state_memory_stack.Memory_stack_memory
          (match Vellvm.Semantics.Attributes.explicit_alignment anns with
            | none => (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment t).preferred_alignment
            | some a => a)).toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      simp only [withLocals] at hr
      erw [Equiv.Bridge.read_allocStack_in _ _ _ _ j hj] at hr; cases hr
      refine .inr fun aid haid => ?_
      rw [mbAids_of_mem_poison (List.getElem_mem hj)] at haid; cases haid
    · refine .inl ?_
      simp only [withLocals] at hr
      erw [Equiv.Bridge.read_allocStack_out _ _ _ _ a
        (fun j hj he => hin ⟨j, hj, he⟩)] at hr
      exact hr

/-- **`localsInLogG_leaf4` for a `load`** (proved) at a `memTyD` type: the
state is kept (`load_keeps`: Vellvm's read only reads) and the loaded value has no pointer leaf
(`dvPtrs_mbtd`: deserialising at a type without `ptr` yields no pointer). `hld` (from `InstRel.load`
and `addr_opd4`) gives `loadMdNone` and the address atom, so that `load_run_inv` reads the run. -/
theorem localsInLogG_leaf4_load {q : mcfg dtyp}
    (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (ex : Option local_id) {hasA : Bool}
    (id : raw_id) (t : dtyp) (pt : dtyp) (p : exp dtyp) (anns : List (annotation dtyp)) (hi : i.1 = (IId id, INSTR_Load t (pt, p) anns))
    (hF : Equiv.Corr.instrOkD4 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) hasA i.1 = true)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log log')
    (hld : Equiv.Corr.loadMdNone i.2 = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a) :
    LeafConcl4 q x ex st' log' := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  simp only [Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨hmd, a, ha⟩ := hld
  obtain ⟨σ', v, hR, rfl⟩ := load_run_inv F id t pt p anns md x.top.va x.st st' a hmd ha hrun
  obtain ⟨rfl, hv⟩ := load_keeps t a _ _ v hR
  have hl : log' = x.log := hlog
  subst hl
  have hd : Equiv.Corr.memTyD t = true := by
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF; exact hF.1.1.1
  refine ⟨fun j w hw hj aid haid => ?_, fun _ _ _ hr => .inl hr⟩
  by_cases hji : id = j
  · subst hji
    rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_eq] at hw; cases hw
    rw [RelF3.dvAids_nil_of_dvPtrs (by simp [hv hd])] at haid; cases haid
  · rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hji] at hw
    exact .inl ⟨j, w, hw, hj, haid⟩

/-- **`localsInLogG_leaf4` for a `store`** (proved) at a `memTyD` type: the
locals are unchanged (`store_run_inv`, `leafConcl4_of_locals`); a byte after the store is the old
byte or one of the bytes the store wrote (`store_kept`), and those carry no aid. `hsv` (from
`InstRel.store`, `opd_sim2`, `addr_opd4` and `ser_ok`, as `store_sim4A`) gives the value and address
atoms, and that the value's serialisation has no aid (it is `BytesRel` to LLVM2Lean bits bytes,
`mbAids_of_bytesRel`). -/
theorem localsInLogG_leaf4_store {q : mcfg dtyp}
    (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (ex : Option local_id) {hasA : Bool}
    (n : int_ast) (t : dtyp) (v : exp dtyp) (pt : dtyp) (p : exp dtyp) (anns : List (annotation dtyp)) (hi : i.1 = (IVoid n, INSTR_Store (t, v) (pt, p) anns))
    (hF : Equiv.Corr.instrOkD4 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) hasA i.1 = true)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log log')
    (hsv : ∃ w a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some t) v = some w ∧
      Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
      ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
        ∀ mb ∈ bs, GlueF4.mbAids mb = []) :
    LeafConcl4 q x ex st' log' := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  simp only [Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨w, a, hv, ha, hser⟩ := hsv
  have hpt : Equiv.Corr.ptrD pt = true := by
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF; exact hF.1.1.2
  obtain ⟨σ', hR, rfl⟩ := store_run_inv F n t pt v p anns md x.top.va x.st st' w a hpt hv ha hrun
  have hl : log' = x.log := hlog
  subst hl
  obtain ⟨bs, hbs, hkept⟩ := store_kept x.st.1 t a w hR
  refine leafConcl4_of_locals q x ex _ _ rfl fun z mb aid0 hr => ?_
  rcases hkept z _ hr with h | h
  · exact .inl h
  · exact .inr fun aid haid => by rw [hser bs hbs mb h] at haid; cases haid

open Equiv.Whole.RelF3 in
/-- **Per-instruction premises**, proved by cases from the four named gaps
`localsInLogG_leaf4_op/_alloca/_load/_store` above (comment proved, call excluded): the premises of
`localsInLogG_step4` for an F4 non-call instruction.
* `hleaf`: an aid of a local (other than `argv`) after the step is an aid of an old local other than
  `argv`, a global's genv aid, or the step's `alloca` id. Only the defined local can be new; its
  value's pointer leaves come from the operands (`addr_leaf4`, `gep_ptrIn4`), from a load of a
  `memTyD` type (`loadLeaves_of_memTyD`: pointer bytes of a logged block), or are the fresh id.
* `hbyte`: a byte of the new memory is the old byte, or each of its aids is one `hleaf` allows
  (`alloca` writes poison bytes, with no aid; a `store` writes an operand's value, whose pointer
  leaves are operand leaves). `argv` is never an operand in F4 (`argvFree_walk4`), so its aid
  reaches neither: `hxa` (from `argvFree_walk4`). A loaded pointer's aid is logged by `hMLG`
  (its block is a local's, logged by `hLG`).
-/
theorem localsInLogG_leaf4 {q : mcfg dtyp} {μ : MemMap} {mem : Mem}
    (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (ex : Option local_id) {hasA : Bool}
    (hF : Equiv.Corr.instrOkD4 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) hasA i.1 = true)
    (hnc : ∀ dt fv args anns obs, i.1.2 ≠ INSTR_Call (dt, fv) args anns obs)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log log')
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem)
    (hLG : LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y i.1.2 = false)
    (hld : ∀ id t pt p anns, i.1 = (IId id, INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone i.2 = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a)
    (hsv : ∀ n t v pt p anns, i.1 = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, GlueF4.mbAids mb = [])
    (hgp : GlobPtrs q x) :
    (∀ j v, Maps.lookup j (locals st') = some v → ex ≠ some j → ∀ aid ∈ RelF3.dvAids v,
      (∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧ aid ∈ RelF3.dvAids u) ∨
      (GlueF4.globalLogE q x aid).isSome = true ∨ (log' aid).isSome = true) ∧
    (∀ a mb aid0, read_byte_raw_mem st'.1.state_memory_stack.Memory_stack_memory a =
        some (mb, some aid0) →
      read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a = some (mb, some aid0) ∨
        ∀ aid ∈ GlueF4.mbAids mb,
          (∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧ aid ∈ RelF3.dvAids u) ∨
          (GlueF4.globalLogE q x aid).isSome = true ∨ (log' aid).isSome = true) := by
  show LeafConcl4 q x ex st' log'
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Comment str =>
    cases comment_run F iid str md _ _ _ hrun
    have : log' = x.log := by cases iid <;> exact hlog
    subst this; exact leafConcl4_same q x ex
  | INSTR_Op op =>
    cases iid with
    | IId id => exact localsInLogG_leaf4_op F x _ st' log' ex id op rfl hF hrun hlog hMF hLG hMLG hxa hgp
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
  | INSTR_Alloca t anns =>
    cases iid with
    | IId id => exact localsInLogG_leaf4_alloca F x _ st' log' ex id t anns rfl hF hrun hlog hMF hLG hMLG hxa
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
  | INSTR_Load t pp anns =>
    obtain ⟨pt, p⟩ := pp
    cases iid with
    | IId id => exact localsInLogG_leaf4_load F x _ st' log' ex id t pt p anns rfl hF hrun hlog (hld id t pt p anns rfl)
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
  | INSTR_Store tv pp anns =>
    obtain ⟨t, v⟩ := tv; obtain ⟨pt, p⟩ := pp
    cases iid with
    | IVoid n => exact localsInLogG_leaf4_store F x _ st' log' ex n t v pt p anns rfl hF hrun hlog (hsv n t v pt p anns rfl)
    | IId _ => simp [Equiv.Corr.instrOkD4] at hF
  | INSTR_Call d a anns obs => exact absurd rfl (hnc d.1 d.2 a anns obs)
  | _ => cases iid <;> simp [Equiv.Corr.instrOkD4] at hF

/-- `x` returns only in states and results satisfying `Q` (a partial-correctness reading of one run). -/
def OkTo {α : Type} (o : Orc) (Q : α → St → Prop) (x : M α) : Prop :=
  ∀ s l r s', x.run o s = .ret l (.ok r, s') → Q r s'

theorem OkTo.bind {α β : Type} {o : Orc} {Q : β → St → Prop} {x : M α} {g : α → M β}
    (hg : ∀ a, OkTo o Q (g a)) : OkTo o Q (x >>= g) := by
  intro s l r s' h
  rw [SemM.run_bind] at h
  cases hr : x.run o s with
  | div d => rw [hr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hr] at h
    cases r₁ with
    | error e =>
      simp only [T.ret_bind, T.pure_eq, T.prepend_ret, T.ret.injEq, Prod.mk.injEq] at h
      exact absurd h.2.1 (by simp)
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact hg a s₁ l₂ r s' h₂

/-- A non-call instruction step returns only through its continuation. -/
theorem okTo_stepI [Who] (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId)
    (fn : Func) (l : Label) (ρ : Env) (k : Val → BMl Ret) (i : Inst)
    (hc : ∀ c, i ≠ .call c) (o : Orc) :
    OkTo o (fun r s' => ∃ v s1 l1, (blockStep (k v)).run o s1 = .ret l1 (.ok r, s'))
      (blockStep (stepI cfg m call f fn l ρ k i)) := by
  have base : ∀ v, OkTo o (fun r s' => ∃ v s1 l1, (blockStep (k v)).run o s1 = .ret l1 (.ok r, s'))
      (blockStep (k v)) := fun v s l r s' h => ⟨v, s, l, h⟩
  cases i with
  | call c => exact absurd rfl (hc c)
  | alloca => simp only [stepI, blockStep_lift_bind]; exact OkTo.bind fun _ => base _
  | _ =>
    simp only [stepI, LLVM2Lean.IR.execK, LLVM2Lean.IR.execMemK, LLVM2Lean.IR.execCasK,
      blockStep_lift_bind]
    repeat' (first | exact base _ | refine OkTo.bind fun _ => ?_ | split)

/-- **A non-call step only pushes**: read off a block-step equation at a jump terminator
(`br lb [%k]`), every level `k` of the new environment `ρ'` is level `k` of `ρ.push v` for some `v`. -/
theorem env_old_of_instsB_eq [Who] {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {b : Block} {ρ ρ' : Env} {iL : Inst} {o : Orc} {s s' : St}
    (hc : ∀ c, iL ≠ .call c) (hb : fn.blocks[lb]? = some b)
    (h : ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ ([iL] ++ rest))).run o s =
        (blockStep (instsB cfg m call f fn lb t ρ' rest)).run o s')
    {k : Nat} {w : Val} (hk : ρ'[k]? = some w) : ∃ v, (ρ.push v)[k]? = some w := by
  have e := h (fun _ => ub "") (.br ⟨lb, [.loc k]⟩) []
  have hr : (blockStep (instsB cfg m (fun _ => ub "") f fn lb (.br ⟨lb, [.loc k]⟩) ρ' [])).run o s' =
      .ret [] (.ok (.inl (lb, Env.jump ρ' b.inherit [w])), s') := by
    simp [instsB, termB, jumpB, blockStep_lift_bind, blockStep_jump, Func.block?, hb,
      Opd.evalList, Opd.eval, hk]
  rw [← e] at hr
  simp only [List.cons_append, List.nil_append, instsB] at hr
  obtain ⟨v, s1, l1, h1⟩ := okTo_stepI _ _ _ _ _ _ _ _ _ hc o s _ _ _ hr
  refine ⟨v, ?_⟩
  cases hv : (ρ.push v)[k]? with
  | none =>
    simp [instsB, termB, jumpB, blockStep_lift_bind, blockStep_jump, Func.block?, hb,
      Opd.evalList, Opd.eval, hv, throwIllFormed] at h1
    rw [SemM.run_map] at h1
    have ht : ∀ (e : Outcome) (o : Orc) (s : St), (throwThe Outcome e : M Val).run o s = .ret [] (.error e, s) := fun _ _ _ => rfl
    rw [ht] at h1
    first
      | (simp [Functor.map, T.map] at h1; done)
      | (cases h1; done)
      | (simp [T.map_ret] at h1; done)
      | (exact absurd h1 (by decide))
  | some w' =>
    simp [instsB, termB, jumpB, blockStep_lift_bind, blockStep_jump, Func.block?, hb,
      Opd.evalList, Opd.eval, hv] at h1
    obtain ⟨-, hj, -⟩ := h1
    simp only [Env.jump] at hj
    have := congrArg (fun a : Array Val => a.back?) hj
    simpa using this


/-- Elements of a list with distinct defined images are equal when their images agree. -/
theorem eq_of_filterMap_nodup {α β : Type} (g : α → Option β) : ∀ (L : List α),
    ((L.map g).filterMap _root_.id).Nodup → ∀ a b, a ∈ L → b ∈ L → ∀ x, g a = some x → g b = some x → a = b
  | [], _, _, _, ha, _, _, _, _ => by cases ha
  | c :: L, hn, a, b, ha, hb, x, hxa, hxb => by
    rw [List.map_cons, List.filterMap_cons] at hn
    have hn' : ((L.map g).filterMap _root_.id).Nodup := by
      cases hc : g c with
      | none => simpa [hc] using hn
      | some y => simp only [hc, _root_.id] at hn; exact (List.nodup_cons.1 hn).2
    have hmem : ∀ e ∈ L, g e = some x → x ∈ (L.map g).filterMap _root_.id := fun e he hge =>
      List.mem_filterMap.2 ⟨some x, List.mem_map.2 ⟨e, he, hge⟩, rfl⟩
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · exact h1.trans h2.symm
    · subst h1; simp only [hxa, _root_.id] at hn
      exact absurd (hmem b h2 hxb) (List.nodup_cons.1 hn).1
    · subst h2; simp only [hxb, _root_.id] at hn
      exact absurd (hmem a h1 hxa) (List.nodup_cons.1 hn).1
    · exact eq_of_filterMap_nodup g L hn' a b h1 h2 x hxa hxb

/-- **A root code slot is a call or a `select` of two roots** (`mallocStepD`'s code clause and SSA):
the instruction of `vb` that defines a root local `x`. -/
theorem rootCode_cases {m : Module} {w : FnWit} {d : VDef} {fn : Func} (hR : FuncRel m w d fn)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) {e : (instr_id × instr dtyp) × Equiv.Corr.VMd}
    (hm : e ∈ vb.blk_code) {x : local_id}
    (hxe : slotOf e.1.1 = some x) (hx : x ∈ Equiv.Corr.mallocRootsD d) :
    (∃ dt fv args anns obs, e.1.2 = INSTR_Call (dt, fv) args anns obs) ∨
    (∃ fm cnd t1 a t2 b0, e.1.2 = INSTR_Op (OP_Select fm cnd (t1, EXP_Ident (ID_Local a))
        (t2, EXP_Ident (ID_Local b0))) ∧
      a ∈ Equiv.Corr.mallocRootsD d ∧ b0 ∈ Equiv.Corr.mallocRootsD d) := by
  obtain ⟨S, hS, heq⟩ := mallocRootsD_step d
  rw [heq] at hx
  obtain ⟨-, hnd, -, hdis⟩ := Equiv.Whole.Scope.ssa hR
  have hxv : x ∈ (codeSlots vb.blk_code).filterMap _root_.id :=
    List.mem_filterMap.2 ⟨some x, List.mem_map.2 ⟨e, hm, hxe⟩, rfl⟩
  have hxvd : x ∈ Equiv.Corr.blockDefs vb := by
    simp only [Equiv.Corr.blockDefs, List.mem_append]; exact .inr hxv
  simp only [Equiv.Corr.mallocStepD, List.mem_flatMap, List.mem_append, List.mem_filterMap] at hx
  obtain ⟨b, hb, hx⟩ := hx
  rcases hx with ⟨⟨⟨y, ph⟩, md'⟩, hmem, hy⟩ | ⟨⟨⟨iid, ins⟩, md'⟩, hmem, hy⟩
  · obtain ⟨fm', dt', args'⟩ := ph
    simp only at hy
    split at hy
    · cases hy
      have hxb : x ∈ Equiv.Corr.blockDefs b := by
        simp only [Equiv.Corr.blockDefs, List.mem_append]
        exact .inl (List.mem_map.2 ⟨_, hmem, rfl⟩)
      by_cases hbv : b = vb
      · subst hbv
        exact absurd rfl ((List.nodup_append.1 (hnd b hb)).2.2 x (List.mem_map.2 ⟨_, hmem, rfl⟩) x hxv)
      · exact absurd hxvd (hdis b hb vb hvb hbv x hxb)
    · cases hy
  · have key : slotOf iid = some x ∧
        ((∃ dt fv args anns obs, ins = INSTR_Call (dt, fv) args anns obs) ∨
        (∃ fm cnd t1 a t2 b0, ins = INSTR_Op (OP_Select fm cnd (t1, EXP_Ident (ID_Local a))
          (t2, EXP_Ident (ID_Local b0))) ∧
          a ∈ Equiv.Corr.mallocRootsD d ∧ b0 ∈ Equiv.Corr.mallocRootsD d)) := by
      split at hy
      · rename_i he
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, -⟩ := he
        split at hy
        · cases hy; exact ⟨rfl, .inl ⟨_, _, _, _, _, rfl⟩⟩
        · cases hy
      · rename_i he
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, -⟩ := he
        split at hy
        · rename_i hc
          cases hy
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
          exact ⟨rfl, .inr ⟨_, _, _, _, _, _, rfl, hS _ hc.1, hS _ hc.2⟩⟩
        · cases hy
      · cases hy
    obtain ⟨hsl, hcase⟩ := key
    have hxc : x ∈ (codeSlots b.blk_code).filterMap _root_.id :=
      List.mem_filterMap.2 ⟨some x, List.mem_map.2 ⟨_, hmem, hsl⟩, rfl⟩
    by_cases hbv : b = vb
    · subst hbv
      have hn := (List.nodup_append.1 (hnd b hb)).2.1
      have := eq_of_filterMap_nodup (fun e : (instr_id × instr dtyp) × Equiv.Corr.VMd => slotOf e.1.1)
        b.blk_code hn _ _ hm hmem x hxe hsl
      subst this
      exact hcase
    · exact absurd hxvd (hdis b hb vb hvb hbv x (by
        simp only [Equiv.Corr.blockDefs, List.mem_append]; exact .inr hxc))

/-- A step whose `instsB` runs agree for every terminator reads the same slots: what `ρ2` holds at
`k`, `ρ1` holds too (a `br` to `lb` passing `.loc k` reads it). -/
theorem env_read_of_instsB_nil [Who] {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {b : Block} {ρ1 ρ2 : Env} {o : Orc} {s1 s2 : St} (call : CallTarget → M Ret) (hb : fn.blocks[lb]? = some b)
    (h : ∀ (t : Term),
      (blockStep (instsB cfg m call f fn lb t ρ1 [])).run o s1 =
        (blockStep (instsB cfg m call f fn lb t ρ2 [])).run o s2)
    {k : Nat} {w : Val} (hk : ρ2[k]? = some w) : ρ1[k]? = some w := by
  have e := h (.br ⟨lb, [.loc k]⟩)
  have hr : (blockStep (instsB cfg m call f fn lb (.br ⟨lb, [.loc k]⟩) ρ2 [])).run o s2 =
      .ret [] (.ok (.inl (lb, Env.jump ρ2 b.inherit [w])), s2) := by
    simp [instsB, termB, jumpB, blockStep_jump, Func.block?, hb,
      Opd.evalList, Opd.eval, hk]
  rw [hr] at e
  cases hv : ρ1[k]? with
  | none =>
    simp [instsB, termB, jumpB, blockStep_jump, Func.block?, hb,
      Opd.evalList, Opd.eval, hv, throwIllFormed] at e
    rw [SemM.run_map] at e
    have ht : ∀ (e : Outcome) (o : Orc) (s : St), (throwThe Outcome e : M Val).run o s = .ret [] (.error e, s) := fun _ _ _ => rfl
    rw [ht] at e
    cases e
  | some w' =>
    simp [instsB, termB, jumpB, blockStep_jump, Func.block?, hb,
      Opd.evalList, Opd.eval, hv] at e
    obtain ⟨hj, -⟩ := e
    simp only [Env.jump] at hj
    have := congrArg (fun a : Array Val => a.back?) hj
    simpa using this

/-- A pointer with provenance is related only at `ptr`. -/
theorem valRel_ptr_val_ty {ι : PtrMap} {dt : dtyp} {dv : dvalue} {q : LLVM2Lean.IR.Ptr}
    (h : ValRel ι dt dv (.ptr (.val q))) : dt = .DTYPE_Base .DTYPE_Pointer := by
  generalize hw : (Val.ptr (.val q) : Val) = w at h
  cases h with
  | ptr => rfl
  | poison dt t _ =>
    exfalso
    cases t <;> simp [LLVM2Lean.IR.Val.poisonOf, LLVM2Lean.IR.Val.fill] at hw
  | _ => cases hw

/-- `InstrF2.eqb_one'` (private there): Vellvm's `i1` test is LLVM2Lean's. -/
private theorem eqb_one4 (c : Vellvm.Numeric.Integers.bit_int 1) :
    Z.eqb (Vellvm.Numeric.Integers.unsigned 1 c) 1 = decide (Equiv.Bridge.Int.toBV 1 c = 1) := by
  rw [Equiv.Bridge.Num.Z_eqb_toInt, Equiv.Bridge.Int.unsigned_toInt]
  rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]; omega


/-- **A `select` of two roots binds a root value**: the `select` case of `rootsF4_step4`. A
`select` whose arms are two root locals
`a`, `b0` binds its result to a root value. The condition is related at `i1` (`ValRel`): an integer
picks the same arm on both sides (`eqb_one4`), so LLVM2Lean's new slot is that arm's slot value
(`env_read_of_instsB_nil`), Vellvm's new local is that arm's local
(the step's run is deterministic, `MemInvInitF4.TauTo_ret_det`), and `RootsF4`'s values of
`a`/`b0` (`hRt`) transfer; a poison condition gives LLVM2Lean poison, no pointer with provenance. -/
theorem rootsF4_select4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    {μ : MemMap} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : vblockOf w d lb = some vb)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
    (hnc : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s)
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s')
    {x a b0 : local_id} {fm : List fast_math} {cnd : dtyp × exp dtyp} {t1 t2 : dtyp}
    (hid : id = IId x)
    (hsel : ins = INSTR_Op (OP_Select fm cnd (t1, EXP_Ident (ID_Local a)) (t2, EXP_Ident (ID_Local b0))))
    (ha : a ∈ Equiv.Corr.mallocRootsD d) (hb0 : b0 ∈ Equiv.Corr.mallocRootsD d) :
    ∀ v q, lvF4 l' x = some v → ρ'[(sc0 ++ Equiv.Corr.codeSlots pre).length]? = some (.ptr (.val q)) →
      Equiv.Ops.HeapSite.RootVal μ' s' v q := by
  letI : Who := Who.main
  subst hid hsel
  intro v pq hv hq
  have hH0 := hH
  obtain ⟨hf0, hd0, hw0, hR0, -⟩ := hH0
  obtain ⟨d', w', hd', hw', hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf0
  rw [hd0] at hd'; cases hd'; rw [hw0] at hw'; cases hw'
  have hok0 := hok
  obtain ⟨hle, hE', -, -, -, -, hK, -, hLF, hrunV, hrunL', -⟩ := hok0
  have hNd := Equiv.Whole.Scope.scope_nodup hR hW hsc
  have hNd' : (((sc0 ++ codeSlots pre) ++ [some x]).filterMap _root_.id).Nodup := by
    rw [hcodeV] at hNd
    have e : sc0 ++ codeSlots (pre ++ ((IId x, INSTR_Op (OP_Select fm cnd (t1, EXP_Ident (ID_Local a))
        (t2, EXP_Ident (ID_Local b0)))), md) :: c) =
        ((sc0 ++ codeSlots pre) ++ [some x]) ++ codeSlots c := by simp [codeSlots, slotOf]
    rw [e, List.filterMap_append] at hNd
    exact (List.nodup_append.1 hNd).1
  have hNd0 : ((sc0 ++ codeSlots pre).filterMap _root_.id).Nodup := by
    rw [List.filterMap_append] at hNd'; exact (List.nodup_append.1 hNd').1
  have hxn : ∀ (y : local_id) (lvl : Nat), (sc0 ++ codeSlots pre)[lvl]? = some (some y) → y ≠ x := by
    intro y lvl h hyx; subst hyx
    rw [List.filterMap_append] at hNd'
    exact (List.nodup_append.1 hNd').2.2 y
      (List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? h, rfl⟩) y (by simp) rfl
  have hkeep : ∀ (y : local_id) (lvl : Nat), (sc0 ++ codeSlots pre)[lvl]? = some (some y) →
      Maps.lookup y l' = Maps.lookup y (locals st) := by
    intro y lvl h
    refine hK.1 y ?_
    simp only [codeSlots, slotOf, List.map_cons, List.map_nil, List.mem_singleton, Option.some.injEq]
    exact hxn y lvl h
  have hcI : ∀ c, iL ≠ .call c := by
    intro c hc'; subst hc'
    cases hI with
    | op hx => cases hx
  have hprobe : ∀ k w0, ρ'[k]? = some w0 → ∃ v0, (ρ.push v0)[k]? = some w0 :=
    fun k w0 hk => env_old_of_instsB_eq hcI hb hrunL' hk
  have hsz : ρ'.size = (sc0 ++ codeSlots pre).length + 1 := by
    rw [← hE'.1]; simp [codeSlots, maskSc]; omega
  have hle_sz : (sc0 ++ codeSlots pre).length ≤ ρ.size := by
    obtain ⟨v0, hv0⟩ := hprobe _ _ (Array.getElem?_eq_getElem (xs := ρ')
      (i := (sc0 ++ codeSlots pre).length) (by omega))
    rw [Array.getElem?_push] at hv0
    split at hv0
    · omega
    · refine Classical.byContradiction fun hc => ?_
      rw [Array.getElem?_eq_none (by omega)] at hv0; cases hv0
  have hold : ∀ (k : Nat) (w0 : Val), k < (sc0 ++ codeSlots pre).length → ρ'[k]? = some w0 → ρ[k]? = some w0 := by
    intro k w0 hk h
    obtain ⟨v0, hv0⟩ := hprobe _ _ h
    rw [Array.getElem?_push] at hv0
    split at hv0
    · omega
    · exact hv0
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.instrMentionsD y
      (INSTR_Op (OP_Select fm cnd (t1, EXP_Ident (ID_Local a)) (t2, EXP_Ident (ID_Local b0)))) = false := by
    intro y hy
    have h0 := Equiv.Corr.noDead_of_f4frD hD hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hE := hE'.2.2
  cases hI with
  | op hx =>
    have hx0 := hx
    cases hx with
    | @select dc dt cx e1 e2 ct t c' a' b' htc ht hc h1 h2 =>
      cases h1 with
      | const hca => cases hca
      | @loc _ la hsa =>
      cases h2 with
      | const hcb => cases hcb
      | @loc _ lb' hsb =>
      have hw := WalkSideF3.wf_walk3 hC hH.1 hb hins
      obtain ⟨hops, hshape⟩ := Inst.wf_ok hw
      -- the result is a pointer: `t = ptr 0`, so the condition is `i1`
      have hslot : (maskSc (Corr.deadF4 q d) (sc0 ++ codeSlots pre) ++
          codeSlots [((IId x, INSTR_Op (OP_Select [] (dc, cx) (t1, EXP_Ident (ID_Local a))
            (t1, EXP_Ident (ID_Local b0)))), md)])[(sc0 ++ codeSlots pre).length]? = some (some x) := by
        rw [List.getElem?_append_right (by simp)]; simp [codeSlots, slotOf]
      obtain ⟨dvx, wx, tx, hlx, hρx, hΓx, dtx, htx, hvx⟩ := hE _ _ hslot
      rw [hq] at hρx; cases hρx
      obtain rfl := valRel_ptr_val_ty hvx
      have hΓsz : (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray).size =
          (sc0 ++ codeSlots pre).length := by
        have h1 := hE'.2.1; have h2 := hE'.1
        simp [codeSlots, maskSc] at h1 h2 ⊢; omega
      rw [Array.getElem?_append_right (by omega), hΓsz, Nat.sub_self] at hΓx
      simp [Inst.resultTy] at hΓx
      subst hΓx
      cases htx
      have hct : ct = .int 1 := by
        simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req, Bool.and_eq_true, Bool.or_eq_true,
          beq_iff_eq, LLVM2Lean.IR.Ty.boolLike] at hshape
        split at hshape
        · rename_i h; exact h.2.elim id id
        · cases hshape
      subst hct
      obtain rfl : dc = .DTYPE_Base (.DTYPE_I 1) := TyRel.inj htc (TyRel.int 1)
      have hnd : ∀ y, Equiv.Corr.mentionsD y (OP_Select [] (DTYPE_Base (DTYPE_I 1), cx)
          (t1, EXP_Ident (ID_Local a)) (t1, EXP_Ident (ID_Local b0))) = true →
          y ∉ Equiv.Corr.deadF4 q d := by
        intro y hm hy
        have := hnm y hy
        simp only [Equiv.Corr.instrMentionsD] at this
        rw [this] at hm; cases hm
      -- an old slot of a live local: its values on both sides before the step
      have hEo : ∀ (lvl : Nat) (y : local_id), (sc0 ++ codeSlots pre)[lvl]? = some (some y) →
          y ∉ Equiv.Corr.deadF4 q d → ∃ (dv : dvalue) (w0 : Val) (t0 : Ty),
            Maps.lookup y (locals st) = some dv ∧ ρ[lvl]? = some w0 ∧
            (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)[lvl]? = some t0 ∧
            ∃ dt0, TyRel dt0 t0 ∧ ValRel μ'.ι dt0 dv w0 := by
        intro lvl y hy hnd'
        have hlt : lvl < (sc0 ++ codeSlots pre).length := by
          rcases Nat.lt_or_ge lvl (sc0 ++ codeSlots pre).length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hy; cases hy
        have hm : (maskSc (Corr.deadF4 q d) (sc0 ++ codeSlots pre) ++
            codeSlots [((IId x, INSTR_Op (OP_Select [] (DTYPE_Base (DTYPE_I 1), cx)
              (t1, EXP_Ident (ID_Local a)) (t1, EXP_Ident (ID_Local b0)))), md)])[lvl]? = some (some y) := by
          rw [List.getElem?_append_left (by simpa using hlt)]
          exact maskSc_getElem?_of_not_mem hy hnd'
        obtain ⟨dv, w0, t0, hl0, hρ0, hΓ0, dt0, ht0, hv0⟩ := hE _ _ hm
        rw [Array.getElem?_append_left (by omega)] at hΓ0
        exact ⟨dv, w0, t0, by rw [← hkeep y lvl hy]; exact hl0, hold _ _ hlt hρ0, hΓ0, dt0, ht0, hv0⟩
      -- the condition
      have hcond : ∃ (vc : dvalue) (xc : Val),
          Equiv.Sim.LocalsLive4.atomVal4 (locals st) genv (some (DTYPE_Base (DTYPE_I 1))) cx = some vc ∧
          (Opd.eval ρ c' : M Val) = pure xc ∧ ValRel μ'.ι (DTYPE_Base (DTYPE_I 1)) vc xc := by
        cases hc with
        | @loc y lc hyc =>
          obtain ⟨dv, w0, t0, hl0, hρ0, hΓ0, dt0, ht0, hv0⟩ :=
            hEo lc y hyc (hnd y (by simp [Equiv.Corr.mentionsD]))
          have hcc := hops (Opd.loc lc, .int 1) (by simp [LLVM2Lean.IR.Inst.opdTys])
          simp only [LLVM2Lean.IR.Opd.check, hΓ0] at hcc
          have htt : t0 = .int 1 := by
            have hc' : t0 = .int 1 ∧ (Ty.int 1).sized = true := by simpa [LLVM2Lean.IR.req] using hcc
            exact hc'.1
          subst htt
          obtain rfl := TyRel.inj ht0 (TyRel.int 1)
          exact ⟨dv, w0, by simp [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3,
            Equiv.Sim.InstrF2.atomVal2, atomVal, hl0], Opd.eval_loc hρ0, hv0⟩
        | const hK0 =>
          have ha2 : Equiv.Corr.atomD2 cx = true := by cases hK0 <;> rfl
          obtain ⟨dv, w0, h1, h2, h3⟩ :=
            Equiv.Sim.InstrF2.const_sim2 (H := LLVM2Lean.IR.Mem) (ι := μ'.ι) (l := locals st) hK0 ha2 rfl
          refine ⟨dv, w0, ?_, by simpa [LLVM2Lean.IR.Opd.eval] using h2, h3⟩
          cases hK0 <;> exact h1
      obtain ⟨vc, xc, hvc, hec, hrc⟩ := hcond
      -- the arms
      obtain ⟨va, xa, ta, hla, hρa, -, -⟩ := hEo la a hsa (hnd a (by simp [Equiv.Corr.mentionsD]))
      obtain ⟨vb, xb, tb, hlb, hρb, -, -⟩ := hEo lb' b0 hsb (hnd b0 (by simp [Equiv.Corr.mentionsD]))
      -- LLVM2Lean: the step pushes the select's value
      have hL : ∀ w0 : Val, Val.select (m := Except Outcome) .ptr xc xa xb = .ok w0 →
          w0 = .ptr (.val pq) := by
        intro w0 hsel
        obtain ⟨sl, hst⟩ := Equiv.Sim.CodeCall.stepI_op' hx0 {} cl.f cl.fn lb ρ
        have hstep : ∀ (call : CallTarget → M LLVM2Lean.IR.Ret) (t : Term),
            (blockStep (instsB {} m call cl.f cl.fn lb t (ρ.push w0) [])).run o s =
              (blockStep (instsB {} m call cl.f cl.fn lb t ρ' [])).run o s' := by
          intro call t
          rw [← hrunL' call t []]
          simp only [List.singleton_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
          simp only [LLVM2Lean.IR.Inst.exec, hec, Opd.eval_loc hρa, Opd.eval_loc hρb, pure_bind]
          rw [Equiv.Ops.select_MG_all, hsel]; simp
        have h1 : ∀ {k : Nat} {w : Val}, ρ'[k]? = some w → (ρ.push w0)[k]? = some w :=
          fun hk => env_read_of_instsB_nil (fun _ => ub "") hb (fun t => (hstep _ t)) hk
        have hρsz : ρ.size = (sc0 ++ codeSlots pre).length := by
          have h2 := env_read_of_instsB_nil (fun _ => ub "") hb (fun t => (hstep _ t).symm)
            (k := ρ.size) (w := w0) (by simp)
          have : ρ.size < ρ'.size := by
            rcases Nat.lt_or_ge ρ.size ρ'.size with h | h
            · exact h
            · rw [Array.getElem?_eq_none h] at h2; cases h2
          omega
        have := h1 hq
        rw [Array.getElem?_push] at this; simp only [hρsz, ↓reduceIte] at this
        exact (Option.some.inj this)
      -- Vellvm: the step writes the select's value
      have hV : ∀ vr, Vellvm.Semantics.Operations.Select.eval_select vc t1 va vb = .raise_ret vr →
          Map.lookup x l' = some vr := by
        intro vr hvr
        let st1 : FusedS := (st.1, (st.2.1, genv))
        have h1 := hrunV (VRunner (mcfg_ctx F) Unit) none Ret st1 rfl rfl rfl
        have h2 : TauTo ((VRunner (mcfg_ctx F) Unit).run
            (ITree.bind (denote_code [((IId x, INSTR_Op (OP_Select [] (DTYPE_Base (DTYPE_I 1), cx)
              (t1, EXP_Ident (ID_Local a)) (t1, EXP_Ident (ID_Local b0)))), md)] none) Ret) st1)
            ((VRunner (mcfg_ctx F) Unit).run (Ret ()) (withLocals st1 (Maps.add x vr (locals st1)))) := by
          rw [denote_code_cons, bind_bind, denote_instr_op, bind_bind, Equiv.Sim.VInstr.denote_exp'_select, bind_bind]
          refine (Equiv.Sim.InstrF4Mem.VRun_atom4 _ _ cx _ st1 vc hvc).trans ?_
          rw [bind_bind]
          refine (Equiv.Sim.InstrF4Mem.VRun_atom4 _ _ _ _ st1 va (by
            simp only [Equiv.Sim.LocalsLive4.atomVal4, Sim.InstrF3.atomVal3, Sim.InstrF2.atomVal2, Sim.VInstr.atomVal, st1]; exact hla)).trans ?_
          rw [bind_bind]
          refine (Equiv.Sim.InstrF4Mem.VRun_atom4 _ _ _ _ st1 vb (by
            simp only [Equiv.Sim.LocalsLive4.atomVal4, Sim.InstrF3.atomVal3, Sim.InstrF2.atomVal2, Sim.VInstr.atomVal, st1]; exact hlb)).trans ?_
          rw [hvr, VRun_EOU_ret, bind_bind, lwrite_eq, bind_vis]
          refine ((VRunner (mcfg_ctx F) Unit).write _ _ _ st1).trans (.of_eq ?_)
          simp only [bind_ret_l, denote_code_nil]
        simp only [VRunner, VRun_ret] at h1 h2
        have e := Equiv.Ops.MemInvInitF4.TauTo_ret_det h1 h2
        have e2 := congrArg (fun p => locals p.1) e
        simp only [locals_withLocals] at e2
        rw [e2]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
      -- the chosen arm is a root, with the same values on both sides
      have hroot : ∀ (y : local_id) (ly : Nat), y ∈ Equiv.Corr.mallocRootsD d →
          (sc0 ++ codeSlots pre)[ly]? = some (some y) → ∀ vy xy,
          Map.lookup y (locals st) = some vy → ρ[ly]? = some xy →
          Map.lookup x l' = some vy → xy = .ptr (.val pq) → Equiv.Ops.HeapSite.RootVal μ' s' v pq := by
        intro y ly hy hsy vy xy hly hρy hlx' hxy
        have hv0 : lvF4 (locals st) y = some v := by
          have : lvF4 l' x = lvF4 (locals st) y := by simp only [lvF4, hlx', hly]
          rw [← this]; exact hv
        have hq0 : llF4 (sc0 ++ codeSlots pre) ρ y = some pq := by
          simp only [llF4, idxOf?_of_slot hNd0 hsy, hρy, hxy]
        obtain ⟨aid, h1, h2, h3, h4, ⟨⟨k, hk, hkind⟩, hy'⟩⟩ := hRt y hy v pq hv0 hq0
        exact ⟨aid, h1, hle.ι _ _ h2, h3, h4, ⟨⟨k, hK.2.1 _ _ hk, hkind⟩, by rw [hLF.2.2.1]; exact hy'⟩⟩
      cases hrc with
      | int _ bc =>
        have hsV : Vellvm.Semantics.Operations.Select.eval_select (.DVALUE_Base (.DVALUE_I 1 bc)) t1 va vb =
            (if Z.eqb (Vellvm.Numeric.Integers.unsigned 1 bc) 1 = true then pure va else pure vb :
              Vellvm.Semantics.EOU.EOU dvalue) := rfl
        have hsL : Val.select (m := Except Outcome) .ptr (.int 1 (.val (Equiv.Bridge.Int.toBV 1 bc))) xa xb =
            pure (if Equiv.Bridge.Int.toBV 1 bc = 1 then xa else xb) := rfl
        rw [eqb_one4] at hsV
        by_cases hc1 : Equiv.Bridge.Int.toBV 1 bc = 1
        · simp only [hc1, decide_true, ite_true] at hsV
          rw [show (if Equiv.Bridge.Int.toBV 1 bc = 1 then xa else xb) = xa by simp [hc1]] at hsL
          exact hroot a la ha hsa va xa hla hρa (hV va hsV) (hL xa hsL)
        · simp only [hc1, decide_false, ite_false, Bool.false_eq_true] at hsV
          rw [show (if Equiv.Bridge.Int.toBV 1 bc = 1 then xa else xb) = xb by rw [ite_eq_right_iff]; intro h; exact absurd h hc1] at hsL
          exact hroot b0 lb' hb0 hsb vb xb hlb hρb (hV vb hsV) (hL xb hsL)
      | poison _ t' htp =>
        simp only [Equiv.Bridge.toTy?, Option.some.injEq] at htp; subst htp
        have := hL (Val.poisonOf .ptr) rfl
        simp [Val.poisonOf, Val.fill] at this

/-- **`RootsF4` across a non-call step** (its `select` case is
`rootsF4_select4`): a non-call F4 step keeps
`RootsF4` at the unmasked scope extended by the step's slot (the
per-instruction preservation belongs to the walk). A `malloc` root's new slot binds by
`HeapRoots.rootsInv_bind_root`, a copy of a root by `rootsInv_copy`, any other result by
`rootsInv_bind_other`/`rootsInv_bind_none`, and the step's memory change by `RootsInv.mono`.
`hC`/`hD`/`hH`/`hb`/`hvb`/`hsc`/`hcodeV`/`hins`/`hI`/`hnc` tie
the instruction and the scope to `d`, so an arbitrary instruction cannot overwrite a root local; it
is local to `walk_ok4`. -/
theorem rootsF4_step4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    {μ : MemMap} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : vblockOf w d lb = some vb)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
    (hnc : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s)
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s') :
    RootsF4 μ' d (sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, ins), md)])) l' ρ' s' := by
  letI : Who := Who.main
  have hH0 := hH
  obtain ⟨hf0, hd0, hw0, hR0, -⟩ := hH0
  obtain ⟨d', w', hd', hw', hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf0
  rw [hd0] at hd'; cases hd'; rw [hw0] at hw'; cases hw'
  have hok0 := hok
  obtain ⟨hle, hE', -, -, -, -, hK, -, hLF, -, hrunL', -⟩ := hok0
  have hcI : ∀ c, iL ≠ .call c := by
    intro c hc'; subst hc'
    cases hI with
    | call => exact absurd rfl (hnc _ _ _ _ _)
    | op hx => cases hx
  have hNd := Equiv.Whole.Scope.scope_nodup hR hW hsc
  have hsc' : sc0 ++ codeSlots (pre ++ [((id, ins), md)]) =
      (sc0 ++ codeSlots pre) ++ [slotOf id] := by
    simp [codeSlots]
  have hNd' : (((sc0 ++ codeSlots pre) ++ [slotOf id]).filterMap _root_.id).Nodup := by
    rw [hcodeV] at hNd
    have e : sc0 ++ codeSlots (pre ++ ((id, ins), md) :: c) =
        ((sc0 ++ codeSlots pre) ++ [slotOf id]) ++ codeSlots c := by simp [codeSlots]
    rw [e, List.filterMap_append] at hNd
    exact (List.nodup_append.1 hNd).1
  have hNd0 : ((sc0 ++ codeSlots pre).filterMap _root_.id).Nodup := by
    rw [List.filterMap_append] at hNd'; exact (List.nodup_append.1 hNd').1
  have hsz : ρ'.size = (sc0 ++ codeSlots pre).length + 1 := by
    rw [← hE'.1]; simp [codeSlots]; omega
  have hprobe : ∀ k w0, ρ'[k]? = some w0 → ∃ v0, (ρ.push v0)[k]? = some w0 :=
    fun k w0 hk => env_old_of_instsB_eq hcI hb hrunL' hk
  have hle_sz : (sc0 ++ codeSlots pre).length ≤ ρ.size := by
    obtain ⟨v0, hv0⟩ := hprobe _ _ (Array.getElem?_eq_getElem (xs := ρ')
      (i := (sc0 ++ codeSlots pre).length) (by omega))
    rw [Array.getElem?_push] at hv0
    split at hv0
    · omega
    · refine Classical.byContradiction fun hc => ?_
      rw [Array.getElem?_eq_none (by omega)] at hv0; cases hv0
  rw [hsc']
  intro x hx v pq hv hq
  simp only [llF4] at hq
  cases hi : ((sc0 ++ codeSlots pre) ++ [slotOf id]).idxOf? (some x) with
  | none => rw [hi] at hq; cases hq
  | some n =>
    rw [hi] at hq
    have hsl := slot_of_idxOf? hi
    dsimp only at hq
    cases hρn : ρ'[n]? with
    | none => rw [hρn] at hq; cases hq
    | some wv =>
      rw [hρn] at hq
      by_cases hlt : n < (sc0 ++ codeSlots pre).length
      · rw [List.getElem?_append_left hlt] at hsl
        have hold : ρ[n]? = some wv := by
          obtain ⟨v0, hv0⟩ := hprobe _ _ hρn
          rwa [Array.getElem?_push, if_neg (by omega)] at hv0
        have hxs : some x ∉ codeSlots [((id, ins), md)] := by
          intro hm
          simp only [codeSlots, List.map_cons, List.map_nil, List.mem_singleton] at hm
          rw [List.filterMap_append] at hNd'
          exact (List.nodup_append.1 hNd').2.2 x
            (List.mem_filterMap.2 ⟨some x, List.mem_of_getElem? hsl, rfl⟩) x
            (List.mem_filterMap.2 ⟨some x, by simp [hm], rfl⟩) rfl
        have hlk := hK.1 x hxs
        have hv0 : lvF4 (locals st) x = some v := by simpa only [lvF4, hlk] using hv
        have hq0 : llF4 (sc0 ++ codeSlots pre) ρ x = some pq := by
          simp only [llF4, idxOf?_of_slot hNd0 hsl, hold]; exact hq
        obtain ⟨aid, h1, h2, h3, h4, ⟨⟨k, hk, hkind⟩, hy⟩⟩ := hRt x hx v pq hv0 hq0
        exact ⟨aid, h1, hle.ι _ _ h2, h3, h4, ⟨⟨k, hK.2.1 _ _ hk, hkind⟩, by rw [hLF.2.2.1]; exact hy⟩⟩
      · have hn : n = (sc0 ++ codeSlots pre).length := by
          rcases Nat.lt_or_ge n ((sc0 ++ codeSlots pre).length + 1) with h | h
          · omega
          · rw [List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton] at h ⊢; omega)] at hsl; cases hsl
        subst hn
        rw [List.getElem?_append_right (Nat.le_refl _)] at hsl
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hsl
        have hid : id = IId x := by
          cases id with
          | IId y => simp only [slotOf, Option.some.injEq] at hsl; rw [hsl]
          | IVoid _ => simp [slotOf] at hsl
        have hvbm := (Equiv.Whole.Scope.vblockOf_mem hvb).1
        have hem : ((id, ins), md) ∈ vb.blk_code := by rw [hcodeV]; simp
        have hwv : wv = .ptr (.val pq) := by
          split at hq
          · rename_i q' heq
            cases hq; cases heq; rfl
          · cases hq
        rcases rootCode_cases hR hvbm hem hsl hx with ⟨dt, fv, args, anns, obs, he⟩ |
          ⟨fm, cnd, t1, a, t2, b0, he, ha, hb0⟩
        · exact absurd he (hnc dt fv args anns obs)
        · exact rootsF4_select4 q ws m F genv o hC hD hH hb hvb hsc hcodeV hins hI hnc hRt hok
            hid he ha hb0 v _ hv (hwv ▸ hρn)

/-- **`walk_ok4_a` at the pinned post-state**: the proof of
`walk_ok4_a` with the successor `MidBlockF4` witnesses kept, i.e.
`MidBlockF4At … lb b (isp ++ [iL]) isr ρ' s'`
at the `ρ' s'` of the given `CodeOk4A`. `walk_step4_instr_gen_a` reads the OS fact at that `s'`. -/
theorem walk_ok4_a_at (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : vblockOf w d lb = some vb) (hcur : vb.blk_id = cv.cur)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
    (hCR' : Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre ++ [Equiv.Corr.slotOf id]) c isr)
    (hrunV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code (((id, ins), md) :: c) cv.va)
          (fun _ => denote_terminator vb.blk_term)) k) st))
    (hFV : Equiv.Whole.RelF1.FramesV genv cv.s0 st) (hFL : RelF3.FramesF3 m cl.f cl.s0 s)
    (hMF : Equiv.Ops.MemF3 μ st.1 s.mem) (hGL : GlobalsLive4 μ m genv s)
    (hAd : s.addrs.globals = cl.s0.addrs.globals) (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hinv : InvF4 μ (Equiv.Corr.argvOf d) x cl ρ s.mem)
    (hrunL : ∀ X, cl.run X = (haveI : Who := Who.main;
      blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ (iL :: isr))).run o s)
    (hfuel : Equiv.Whole.RelF1.nCalls (((id, ins), md) :: c) ≤ cl.fuel)
    (hpos : RelF3.PosAt (some x) vb.blk_id (((id, ins), md) :: c) vb.blk_term st)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s) (hAc : ActsF4 s)
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hnc : isUCall ((id, ins), md) = false) (hli : GlueF4.libIntr? ((id, ins), md) = none)
    (hF : Equiv.Corr.instrOkD4 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) (Equiv.Corr.hasAllocaD d) (id, ins) = true)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x)
    (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hld : ∀ id' t pt p anns, (id, ins) = (IId id', INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone md = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a)
    (hsv : ∀ n t v pt p anns, (id, ins) = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, GlueF4.mbAids mb = [])
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s') :
    ∃ x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4At q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x') lb b (isp ++ [iL]) isr ρ' s' := by
  letI : Who := Who.main
  obtain ⟨hpc, -, hpt, hst⟩ := hpos x rfl
  have hgp : GlobPtrs q x := globPtrs_of_inv hG x (by rw [hst, hFV.2.1])
  have hnc' : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs := by
    intro dt fv args anns obs h; subst h
    simp only [isUCall] at hnc
    simp only [GlueF4.libIntr?] at hli
    rw [hli] at hnc; cases hnc
  let i : Equiv.Whole.RunHypF3.VInstrT := ((id, ins), md)
  have hi : Equiv.Whole.RunHypF3.isCall i = false := by
    cases ins with
    | INSTR_Call fv args anns obs => obtain ⟨dt, f⟩ := fv; exact absurd rfl (hnc' dt f args anns obs)
    | _ => rfl
  have hcI : ∀ c, iL ≠ .call c := by
    intro c hc'; subst hc'
    cases hI with
    | call => exact absurd rfl (hnc' _ _ _ _ _)
    | op hx => cases hx
  have hok0 := hok
  obtain ⟨hle, hE', hMF', hLL', hnew, -, hK, hVF, hLF, hrunI, hrunL', hCF⟩ := hok
  let st' : FusedS := withLocals (σ', st.2) l'
  have hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st' := by
    intro T O r _ k
    have h := hrunI r x.top.va k x.st (by rw [hst]) (by rw [hst]) (by rw [hst]; exact hFV.2.1)
    rw [hst] at h ⊢
    simpa [denote_code_cons, bind_bind, i, st'] using h
  have hcnt : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := by
    intro y t anns h
    simp only [i, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
    exact Equiv.Corr.count_none_of_allocaAnnD hF.2
  have hann : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
      anns.all Equiv.Corr.allocaAnnD = true := by
    intro y t anns h
    simp only [i, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
    exact hF.2
  obtain ⟨log', hlog⟩ := RelF3.logAfter_exists F i x.top.va x.st st' x.log hrun hcnt
  obtain ⟨-, hSeg, hPos⟩ := RelF3.prefix_pos3 q F x i c st' log' hcode hi hrun hlog
  have hMFx : Equiv.Ops.MemF3 μ x.st.1 s.mem := by rw [hst]; exact hMF
  have hmeta : RelF3.MetaKept s.mem s'.mem := RelF3.MetaKept.of_codeKeep hK hLF.1
  have hInv := hinv
  obtain ⟨hLive, hSK, hFK, hNF0, hCK0, hBK0⟩ := hinv
  -- (W7a) the step keeps `argv` (a parameter, so not `id`: SSA)
  have hex : ∀ y, Equiv.Corr.argvOf d = some y →
      Maps.lookup y (locals st') = Maps.lookup y (locals x.st) := by
    intro y hy
    obtain ⟨hf0, hd0, hw0, hR0, -⟩ := hH
    obtain ⟨d', w', hd', hw', -, hW0⟩ := Equiv.Whole.Scope.of_corrWith hC hf0
    rw [hd0] at hd'; cases hd'; rw [hw0] at hw'; cases hw'
    have hargs : ∃ a0, d.df_args = [a0, y] := by
      unfold Equiv.Corr.argvOf at hy
      split at hy
      · split at hy
        · rename_i a0 a heq; cases hy; exact ⟨a0, heq⟩
        · cases hy
      · cases hy
    obtain ⟨a0, hargs⟩ := hargs
    obtain ⟨vb', hvb', hB⟩ := Equiv.Whole.Scope.blockRel_at hR0 hb
    rw [hvb] at hvb'; cases hvb'
    obtain ⟨sc0', h1, -, hsc', -⟩ := Equiv.Corr.sc0_argv hR0 hW0 hargs
      (fun p _ => Equiv.Corr.scope_argv hR0 hW0 hargs p) hb hB
    rw [hsc] at hsc'
    have hsc0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
    subst hsc0
    have hNd := Equiv.Whole.Scope.scope_nodup hR0 hW0 hsc
    have hy' : some y ∉ Equiv.Corr.codeSlots [i] := by
      intro hm
      rw [hcodeV] at hNd
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at hNd hm
      have hm' : y ∈ (List.map (fun x => Equiv.Corr.slotOf x.1.1) (i :: c)).filterMap _root_.id := by
        simp only [List.map_cons, List.filterMap_cons]
        simp only [List.map_nil, List.mem_singleton] at hm
        rw [← hm]; simp
      have hy0 : y ∈ sc0'.filterMap _root_.id :=
        List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? h1, rfl⟩
      have := (List.nodup_append.1 hNd).2.2 y hy0 y (by simp only [List.mem_append]; exact Or.inr hm') rfl
      exact this
    rw [hst]; exact hK.1 y hy'
  obtain ⟨hLM', hLL'', hSL', hHL'⟩ := logMatch_step4 F μ μ' x i c st' log' s.mem s'.mem ρ ρ'
    (Equiv.Corr.argvOf d) hle hi hrun hlog hMFx hLive.2.1 hLive.2.2.1 hcnt hex hLive.1 hLL' hnew hmeta
  have hAI' := RelF3.alignInv_step3 F μ μ' x i c st' log' s.mem s'.mem hle hrun hlog hMFx hann hnew
    hmeta hLive.2.2.2.2.2
  have hLx : x.top.va = cv.va := hS.2.1.symm
  have hAs' : s'.addrs = s.addrs := Equiv.Ops.AddrsKeep.addrs_of_instsB_eq' hcI hb hrunL'
  have hGL' : GlobalsLive4 μ' m genv s' :=
    Equiv.Sim.LocalsLive4.GlobalsLive4.mono hGL hle (Equiv.Sim.LocalsLive4.MetaKeep4.of_eq hK.2.1)
      (congrArg (·.globals) hAs')
  -- `VStep4`'s restriction (vstep4-intr): the head `i` is not an intrinsic call (`hli`)
  have hNI : GlueF4.NoLibHead q x := by
    intro i' c' h; rw [hcode] at h; cases h
    refine ⟨hli, ?_⟩
    unfold GlueF4.libIO?; split
    · rename_i dt _ args anns obs heq; exact absurd heq (hnc' dt _ args anns obs)
    · rfl
  have hVS4 : GlueF4.VSteps4 q F x (RelF3.nextPos x c st' log') :=
    GlueF4.VSteps4.single ⟨.inl ⟨Equiv.Whole.RunHypF3.VStep.instr x.top i c x.callers x.st st'
      x.log log' hcode hi hrun hlog, hNI⟩, by simp only [RelF3.nextPos, st', hst]; rfl⟩
  refine ⟨RelF3.nextPos x c st' log', hle, hVS4, rfl,
    RelF3.logAfter_ext_of_new F i x.top.va x.st st' log' hLive.1.2.2.2 hMFx.inv.prov hrun hlog, rfl,
    hSeg cv hS, ?_⟩
  refine ⟨vb, sc0, pre ++ [i], c, st', hb, hvb, hcur, hsc,
    by rw [hcodeV]; simp [i], by rw [hins]; simp, ?_, ?_, ?_, ?_, ?_,
    ⟨hMF'.inv, hMF'.sb, hMF'.nc, hMF'.canon, ⟨hMF'.vab.base, hMF'.vab.zero⟩, hMF'.nofrag,
      hMF'.padG⟩, hGL', by rw [hAs']; exact hAd, hle.pad.trans hPd, ?_, ?_, ?_, ?_,
    by simpa [RelF3.nextPos, st', i] using
      rootsF4_step4 q ws m F genv o hC hD hH hb hvb hsc hcodeV hins hI hnc' hRt hok0,
    actsF4_step hAc hLF.2.2.1 hK.2.1, ?_, ?_⟩
  · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR'
  · have hE2 := EnvRel.mask (Equiv.Corr.deadF4 q d) hE'
    rw [maskSc_append, maskSc_maskSc] at hE2
    simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, List.map_append, i, st']
      using hE2
  · intro T O r hr k
    have h := (hSeg cv hS).2.2 r hr k
    simpa [RelF3.nextPos, hLx, hpt] using h
  · obtain ⟨⟨⟨f0, hf0⟩, h1⟩, h2, h3⟩ := hFV
    obtain ⟨f', hf'⟩ := hVF _ _ hf0
    exact ⟨⟨⟨f', by simpa [st', withLocals] using hf'⟩, by simpa [st', withLocals] using h1⟩,
      by simpa [st', withLocals, globals] using h2, h3⟩
  · obtain ⟨⟨fr, fr', frs, e, e'⟩, ha, hacts, hat, htg, her⟩ := hLF
    obtain ⟨⟨fr0, h0⟩, h1, ⟨a0, h2⟩, h3, h4, h5, h6⟩ := hFL
    rw [h0] at e; cases e
    refine ⟨⟨fr', e'⟩, by rw [ha, h1], ⟨a0, by rw [hacts, h2]⟩, by rw [hat, h3], ?_, ?_, ?_⟩
    · intro g hg; rw [ha] at hg; exact h4 g hg
    · simp only [StG.accessFree, HeapReg.quiet_mem, Bool.true_and] at h5 ⊢
      rw [hacts, htg, her]; exact h5
    · intro fn hfn hna
      obtain ⟨fr1, frs1, e1, hbl⟩ := h6 fn hfn hna
      have hfe : cl.fn = fn := by rw [hH.1] at hfn; exact Option.some.inj hfn
      subst hfe
      have hnaI : Equiv.Corr.isAllocaL iL = false := by
        cases hx : Equiv.Corr.isAllocaL iL
        · rfl
        · exfalso
          have : Equiv.Corr.hasAllocaL cl.fn = true :=
            List.any_eq_true.2 ⟨b, Array.mem_toList_iff.2 (Array.mem_of_getElem? hb),
              List.any_eq_true.2 ⟨iL, by rw [hins]; simp, hx⟩⟩
          rw [this] at hna; cases hna
      have hfr := RelF3.frames_of_instsB_eq hcI hnaI hb hrunL'
      exact ⟨fr1, frs1, hfr.trans e1, hbl⟩
  · refine ⟨⟨hLL'', hSL', hHL', ?_, hMF'.padG, hAI'⟩, (RelF3.keepF3_of_meta ⟨hSK, hFK⟩ hK.2.1).1,
      (RelF3.keepF3_of_meta ⟨hSK, hFK⟩ hK.2.1).2,
      -- `InvF4`'s `NoFrag4` conjunct after the step: `noFrag4_ok4`
      by simpa [RelF3.nextPos, st', hst] using (noFrag4_ok4 hI hF hnc'
        (WalkSideF4.argvFree_walk4 hD hH hvb hcodeV) (by simpa [hst] using hNF0)
        (addrs_glob_of_inv hC hG hGL) hok0),
      -- `InvF4`'s `CalleeKeep4` conjunct after the step: `calleeKeep4_ok4`
      calleeKeep4_ok4 hI hF hnc' hCK0 hok0,
      -- `InvF4`'s `BlockSane4` conjunct: `blockSane4_ok4`
      blockSane4_ok4 hMF.inv.rel.mapped hBK0 hok0.1 hok0.2.2.2.2.1 hok0.2.2.2.2.2.2.1.2.1⟩
    intro j v hv hej aid ha hgc
    have hv' : Maps.lookup j l' = some v := by simpa [RelF3.nextPos, st'] using hv
    obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
    obtain ⟨b', r, k', hb', hk', hg⟩ := hgc
    rcases hLL'.1 j v hv' hej p (Equiv.Whole.LiveBridgeF3.ptrIn_of_mem_dvPtrs hp) with
      ⟨addr, aid', b0, base, k, rfl, hb0, hk, hs, -⟩ |
      ⟨addr, aid', b0, base, k, fam, rfl, hb0, hk, hs, -⟩ |
      ⟨addr, aid', b0, base, k, rfl, hb0, hk, -, hlive, hhid, hpad⟩ | h0
    · simp at hpa; subst hpa
      rw [hb0] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; simp at hg
    · simp at hpa; subst hpa
      rw [hb0] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; simp at hg
    · simp at hpa; subst hpa
      exact ⟨b0, base, k, hb0, hk, hlive, hhid, hpad⟩
    · rw [hpa] at h0; cases h0
  · intro X; rw [hrunL X]; exact hrunL' (GlueF4.declFix m X) b.term isr
  · refine Nat.le_trans ?_ hfuel
    simp only [Equiv.Whole.RelF1.nCalls, List.filter_cons]
    split <;> simp
  · intro y hy; cases hy
    have := hPos _ rfl
    rwa [hpc, hpt] at this
  · intro y hy; cases hy
    have hext : Equiv.Whole.RunHypF3.LogExt x.log log' :=
      RelF3.logAfter_ext_of_new F i x.top.va x.st st' log' hLive.1.2.2.2 hMFx.inv.prov hrun hlog
    obtain ⟨hleaf, hbyte⟩ := localsInLogG_leaf4 (q := q) F x i c st' log' (Equiv.Corr.argvOf d)
      hF hnc' hrun hlog hMFx hLG.1 hLG.2 (WalkSideF4.argvFree_walk4 hD hH hvb hcodeV) hld hsv hgp
    exact localsInLogG_step4 x c st' log' (by rw [hst]; first | rfl | simp [st', withLocals, globals]) hext
      (localsInLogG_fresh F x i st' log' hrun hlog hMFx) hleaf hbyte hLG.1 hLG.2
  · -- `ConstGlobals`: kinds are kept, and a newly mapped block is an `alloca`'s (stack)
    refine GlueF4.constGlobals_step hCG hle hMF.inv.rel.mapped hK.2.1 ?_
    intro aid b' r hn hb'
    obtain ⟨-, -, -, -, k, -, -, hk, hks, -⟩ := hnew aid b' r hn hb'
    exact ⟨k, hk, by rw [hks]; decide⟩


/-- `walk_ok4` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `walk_ok4` is the case `sigL4a?_of_sigL4?`. It is `walk_ok4_a_at` with
the successor witnesses existential. -/
theorem walk_ok4_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : vblockOf w d lb = some vb) (hcur : vb.blk_id = cv.cur)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
    (hCR' : Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre ++ [Equiv.Corr.slotOf id]) c isr)
    (hrunV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code (((id, ins), md) :: c) cv.va)
          (fun _ => denote_terminator vb.blk_term)) k) st))
    (hFV : Equiv.Whole.RelF1.FramesV genv cv.s0 st) (hFL : RelF3.FramesF3 m cl.f cl.s0 s)
    (hMF : Equiv.Ops.MemF3 μ st.1 s.mem) (hGL : GlobalsLive4 μ m genv s)
    (hAd : s.addrs.globals = cl.s0.addrs.globals) (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hinv : InvF4 μ (Equiv.Corr.argvOf d) x cl ρ s.mem)
    (hrunL : ∀ X, cl.run X = (haveI : Who := Who.main;
      blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ (iL :: isr))).run o s)
    (hfuel : Equiv.Whole.RelF1.nCalls (((id, ins), md) :: c) ≤ cl.fuel)
    (hpos : RelF3.PosAt (some x) vb.blk_id (((id, ins), md) :: c) vb.blk_term st)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s) (hAc : ActsF4 s)
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hnc : isUCall ((id, ins), md) = false) (hli : GlueF4.libIntr? ((id, ins), md) = none)
    (hF : Equiv.Corr.instrOkD4 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) (Equiv.Corr.hasAllocaD d) (id, ins) = true)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x)
    (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hld : ∀ id' t pt p anns, (id, ins) = (IId id', INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone md = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a)
    (hsv : ∀ n t v pt p anns, (id, ins) = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, GlueF4.mbAids mb = [])
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s') :
    ∃ μ' x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x') :=
  let ⟨x', h1, h2, h3, h4, h5, h6, h7⟩ := walk_ok4_a_at q ws m F genv o hC hD hL hH hS hG hGLog hLib hb hvb
    hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos hRt hAc hcode hnc hli hF
    hLG hCG hld hsv hok
  ⟨μ', x', h1, h2, h3, h4, h5, h6,
    (midBlockF4_iff _ _ _ _ _ _ _ _ _ _ _ _ _).2 ⟨lb, b, isp ++ [iL], isr, ρ', s', h7⟩⟩

/-- **The ok branch of `walk_step4_instr'`** (proved). After one F4 code step
(`CodeOk4A`), `MidBlockF4`/`InvF4` hold at `pre ++ [i]`, one `VStep` later: `RelF3Lock.walk_step3`'s
ok branch (`prefix_pos3`, `logMatch_step3`, `alignInv_step3`, W7a/W7c), with `LocalsLiveF4`'s heap
and global clauses (`LocalsLive4` → `LiveF4`, the converse of `instrLive4_of_liveF4`),
`GlobalsLive4.mono` through `CodeKeep`, and the new slot unmasked (the head is not a call, so its
local is not dead). -/
theorem walk_ok4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : vblockOf w d lb = some vb) (hcur : vb.blk_id = cv.cur)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
    (hCR' : Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre ++ [Equiv.Corr.slotOf id]) c isr)
    (hrunV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code (((id, ins), md) :: c) cv.va)
          (fun _ => denote_terminator vb.blk_term)) k) st))
    (hFV : Equiv.Whole.RelF1.FramesV genv cv.s0 st) (hFL : RelF3.FramesF3 m cl.f cl.s0 s)
    (hMF : Equiv.Ops.MemF3 μ st.1 s.mem) (hGL : GlobalsLive4 μ m genv s)
    (hAd : s.addrs.globals = cl.s0.addrs.globals) (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hinv : InvF4 μ (Equiv.Corr.argvOf d) x cl ρ s.mem)
    (hrunL : ∀ X, cl.run X = (haveI : Who := Who.main;
      blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ (iL :: isr))).run o s)
    (hfuel : Equiv.Whole.RelF1.nCalls (((id, ins), md) :: c) ≤ cl.fuel)
    (hpos : RelF3.PosAt (some x) vb.blk_id (((id, ins), md) :: c) vb.blk_term st)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s) (hAc : ActsF4 s)
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hnc : isUCall ((id, ins), md) = false) (hli : GlueF4.libIntr? ((id, ins), md) = none)
    (hF : Equiv.Corr.instrOkD4 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) (Equiv.Corr.hasAllocaD d) (id, ins) = true)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x)
    (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hld : ∀ id' t pt p anns, (id, ins) = (IId id', INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone md = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a)
    (hsv : ∀ n t v pt p anns, (id, ins) = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, GlueF4.mbAids mb = [])
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s') :
    ∃ μ' x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x') :=
  walk_ok4_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (o := o) (hC := hC) (fr := fr)
    (hD := hD) (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩) (μ := μ) (x := x) (w := w) (d := d)
    (cv := cv) (cl := cl) (hH := hH) (hS := hS) (hG := hG) (hGLog := hGLog) (hLib := hLib)
    (lb := lb) (b := b) (vb := vb) (sc0 := sc0) (pre := pre) (c := c) (isp := isp) (isr := isr)
    (st := st) (ρ := ρ) (s := s) (id := id) (ins := ins) (md := md) (iL := iL) (hb := hb)
    (hvb := hvb) (hcur := hcur) (hsc := hsc) (hcodeV := hcodeV) (hins := hins) (hI := hI)
    (hCR' := hCR') (hrunV := hrunV) (hFV := hFV) (hFL := hFL) (hMF := hMF) (hGL := hGL) (hAd := hAd)
    (hPd := hPd) (hinv := hinv) (hrunL := hrunL) (hfuel := hfuel) (hpos := hpos) (hRt := hRt)
    (hAc := hAc) (hcode := hcode) (hnc := hnc) (hli := hli) (hF := hF) (hLG := hLG) (hCG := hCG)
    (hld := hld) (hsv := hsv) (μ' := μ') (l' := l') (ρ' := ρ') (σ' := σ') (s' := s') (hok := hok)

/-! ## `walk_step4_instr` -/

/-- `walk_step4_instr_gen` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `walk_step4_instr_gen` is the case `sigL4a?_of_sigL4?`. -/
theorem walk_step4_instr_gen_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (hli : GlueF4.libIntr? i = none)
    (hnf : ∀ x0, i.1.2 ≠ INSTR_Op (OP_Freeze x0)) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.ExcusedV4 q F x cv := by
  letI : Who := Who.main
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG⟩, hos⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  have hpos' := hpos
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hL4 : LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := WalkSideF4.instrLive4_of_liveF4 hinv.1; rwa [hst] at this
  have hF := WalkSideF4.instrOkD4_false_of_nofrz (WalkSideF4.instrOk_walk4 hD hH hvb hcodeV) hnf
  have hN0 : (((sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup :=
    WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  have hN : ((maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
      [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup := by
    refine hN0.sublist ?_
    rw [List.filterMap_append, List.filterMap_append]
    exact (filterMap_mask_sublist _ _).append (List.Sublist.refl _)
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      iL = .ok () := WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hxa := WalkSideF4.argvFree_walk4 hD hH hvb hcodeV
  have hA : s.accessFree = true := hFL.2.2.2.2.2.1
  have hVf : ∃ fs fr, st.1.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr :=
    ⟨_, hFV.1.1⟩
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hMF3 : Equiv.Sim.InstrF3.MemF3 μ st.1 s.mem :=
    ⟨hMF.inv, hMF.sb, hMF.nc, hMF.canon, ⟨hMF.vab.base, hMF.vab.zero⟩, hMF.nofrag, hMF.padG⟩
  have hgo := globalOpd_walk4 hC hD hH hvb hcodeV
  have hNF : NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
    have := noFrag4_walk4 hinv hAd; rwa [hst] at this
  -- the head instruction mentions no dead local (D-0019), and an `alloca` has no count
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.instrMentionsD y ins = false := by
    intro y hy
    have h0 := Equiv.Corr.noDead_of_f4frD hD hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hcnt : ∀ dt anns, ins = INSTR_Alloca dt anns →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := by
    intro dt anns h; subst h
    cases id with
    | IId _ =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
      exact Equiv.Corr.count_none_of_allocaAnnD hF.2
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
  have hIm := instRel_mask hnm hcnt hI
  have hnc' : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs := by
    intro dt fv args anns obs h; subst h
    simp only [isUCall] at hnc
    simp only [GlueF4.libIntr?] at hli
    rw [hli] at hnc; cases hnc
  have hsim := instr_sim4A (cfg := {}) cl.f cl.fn lb o genv rfl hE hIm hnc' hF hN hw hL4
    hxa hGL hgo (WalkSideF4.opdPtrOk_walk4 hD hH hvb hcodeV) hMF3 hNF hA hVf hfr
  have hld : ∀ id' t pt p anns, (id, ins) = (IId id', INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone md = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a := by
    intro id' t pt p anns he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hF' := hF
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF'
    cases hIm with
    | load ht hann hO hal hmd =>
      obtain ⟨hwo, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
      have hc : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) _ (.ptr 0) = .ok () :=
        hwo _ (by simp [LLVM2Lean.IR.Inst.opdTys]; rfl)
      obtain ⟨a, -, hav, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO
        (atomD4_of_opdRel_ptr hO hF'.1.2) hL4
        (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
          simpa [Equiv.Corr.instrMentionsD] using hxa y hy))
        hGL (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hc
      refine ⟨hmd, a, ?_⟩
      rw [hst, hFV.2.1]; exact hav
  have hsv : ∀ n t v pt p anns, (id, ins) = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, GlueF4.mbAids mb = [] := by
    intro n t v pt p anns he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hF' := hF
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF'
    obtain ⟨⟨⟨⟨hd, hav4⟩, -⟩, hat⟩, -⟩ := hF'
    cases hIm with
    | store ht hann hvo hO hal =>
      rename_i tL vo pL aL
      have hwf := Equiv.Sim.Instr.Inst.wf_ok hw
      have hsh := hwf.2
      simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
      have hcv : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) vo tL = .ok () :=
        hwf.1 (vo, tL) (by simp [LLVM2Lean.IR.Inst.opdTys])
      have hc : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) pL (.ptr 0) = .ok () :=
        hwf.1 (pL, .ptr 0) (by simp [LLVM2Lean.IR.Inst.opdTys])
      have hav3 := atomD3_of_atomD4_memTy hvo hd hav4
      have hav2 := Equiv.Sim.InstrF3.atomD2_of_opdRel3 hvo hd hav3
      obtain ⟨dv, wL, hdv, -, hvr⟩ := Equiv.Sim.InstrF2.opd_sim2 (H := LLVM2Lean.IR.Mem) hE hvo hav2
        (Equiv.Sim.InstrF3.memTyD_tyD2 _ hd) ht hcv
      have hdv3 : Equiv.Sim.InstrF3.atomVal3 (locals st) (some t) v = some dv := by
        cases v with
        | EXP_Null =>
          exfalso; cases hvo with
          | const hK => cases hK; simp [Equiv.Corr.memTyD] at hd
        | _ => rw [Equiv.Sim.InstrF3.atomVal3]; exact hdv; intro h; cases h
      have hng : Equiv.Sim.LocalsLive4.isGlobalD v = false := by
        cases v <;> try rfl
        rename_i i; cases i
        · simp [Equiv.Corr.atomD3, Equiv.Corr.atomD] at hav3
        · rfl
      obtain ⟨a, -, hav, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO
        (atomD4_of_opdRel_ptr hO hat) hL4
        (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
          have := hxa y hy
          simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
          exact this.2))
        hGL (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hc
      have hsz : tL.sized = true := hsh.1
      obtain ⟨-, hstor⟩ := Equiv.Sim.InstrF3.layEq_of ht hd hsz
      obtain ⟨hla, hbv⟩ := Equiv.Sim.InstrF3.layAgree_ofS ht hd hsz
      obtain ⟨vbs, c', hser, -, hbr⟩ := Equiv.Ops.ser_ok μ.ι hvr tL hla.1 hla.2 hbv hstor []
      have hdvb : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t dv none = .raise_ret vbs := by
        simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes]
        rw [hser]
        show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
        simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
      refine ⟨dv, a, ?_, ?_, ?_⟩
      · rw [atomVal4_of_not_global hng, hst]; exact hdv3
      · rw [hst, hFV.2.1]; exact hav
      · intro bs hbs
        rw [hdvb] at hbs; cases hbs
        exact mbAids_of_bytesRel hbr
          (Equiv.Sim.InstrF3.encode_bits tL (Equiv.Sim.InstrF3.bitsTy_of_memTyD ht hd) wL)
  rcases hsim with ⟨μ', l', ρ', σ', s', hok⟩ | ⟨msg, why, s', hV, hLub⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, hisp, hlen, hok1, hex⟩
  · obtain ⟨x', h1, h2, h3, h4, h5, h6, h7⟩ := walk_ok4_a_at q ws m F genv o hC hD hL hH hS hG hGLog
      hLib hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos' hRt
      hAc hcode hnc hli hF (hLG.1 x rfl) hLG.2 hld hsv hok
    -- the OS state stays unstarted across the instruction (condition C2): `CodeOk4A`'s run equation
    -- at the callee `ub ""`, the terminator `unreachable` and `rest = []`, whose right side returns at
    -- `s'`, and the left side keeps `StG.os` (`OsKeep4.FixB.instsB`, the module makes no system call)
    have hos' : s'.os.started = false := by
      have hm := noOsCalls_of_setting hC hD hL.1
      have h := hok.2.2.2.2.2.2.2.2.2.2.1 (fun _ => ub "") .unreachable []
      obtain ⟨l0, r0, hr0⟩ := OsKeep4.unreachable_run {} m cl.f cl.fn lb ρ' o s'
      rw [hr0] at h
      have hx := OsKeep4.keepsOs_blockStep (OsKeep4.FixB.instsB {} m (fun _ => ub "")
        (fun _ => keepsOs_ub _) cl.f cl.fn lb .unreachable (fun _ _ _ h => by cases h) ([iL] ++ []) ρ
        (fun c hc => OsKeep4.Module.noOsCalls_mem hm hH.1 hb (by
          rw [hins]; simp at hc ⊢; exact .inr (.inl hc))))
      rw [hx.run h]; exact hos
    exact .inl ⟨μ', x', h1, h2, h3, h4, h5, h6, lb, b, isp ++ [iL], isr', ρ', s', h7, hos'⟩
  · refine Or.inr (Or.inl ⟨msg, why, s', fun r hr hU hI k => ?_, fun X => ?_⟩)
    · have h1 := hrunV r hr k
      have h2 := hV r hU hI cv.va
        (fun _ => ITree.bind (ITree.bind (denote_code c cv.va) (fun _ => denote_terminator vb.blk_term)) k)
        st rfl rfl hFV.2.1
      refine h1.trans ?_
      simpa [denote_code_cons, bind_bind] using h2
    · rw [hrunL X]; exact hLub (GlueF4.declFix m X) b.term isr'
  · have hpre1 : pre1 = [] := by
      cases pre1 with
      | nil => rfl
      | cons a t => simp at hpre
    subst hpre1
    simp only [List.nil_append, List.cons.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hex.1 rfl
    refine Or.inr (Or.inr ?_)
    have hcx : x.top.code = ((id, ins), md) :: c := hcode
    rw [← hst] at hMF3 hL4 hex
    exact excusedI4_excusedV4 hS hcx hF hnc' hMF3 hinv hL4 hxa hGL (by rw [hst]; exact hFV.2.1) hGLog
      (hLG.1 x rfl).1 hLG.2 (globPtr_walk4 hC hGL hF) (globalAlign_walk4 hD hinv) hex.2

/-- **(b) One code step, F4, not a call of an intrinsic** (`RelF4.walk_step4_instr`'s statement).
The head is not a user call (`isUCall`) nor an intrinsic call (`libIntr?`), so not a call; its
`InstRel` case gives the code step (`instr_sim4A`), whose three outcomes are the conclusion's:
ok (`walk_ok4`), UB on both sides, or an excuse at the head (`excusedI4_excusedV4`). -/
theorem walk_step4_instr_gen (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (hli : GlueF4.libIntr? i = none)
    (hnf : ∀ x0, i.1.2 ≠ INSTR_Op (OP_Freeze x0)) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.ExcusedV4 q F x cv :=
  walk_step4_instr_gen_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (o := o) (hC := hC)
    (fr := fr) (hD := hD) (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩) (μ := μ) (x := x)
    (w := w) (d := d) (cv := cv) (cl := cl) (hH := hH) (hS := hS) (hG := hG) (hGLog := hGLog)
    (hLib := hLib) (hM := hM) (i := i) (c := c) (hcode := hcode) (hnc := hnc) (hli := hli)
    (hnf := hnf)


/-- **The head instruction of an F4 walk position is not a `freeze`** (`InF4D`'s `opOkD4 false`,
`FragmentF4.opOkD4_freeze_false`): the premise `hnf` of the F4fr walk lemmas, discharged at
`fr := false`. -/
theorem nofrz_walk4 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    (hD : InF4D q) {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL} (hH : HeadF1 q ws m F genv w d cv cl)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} (hcode : x.top.code = i :: c) :
    ∀ x0, i.1.2 ≠ INSTR_Op (OP_Freeze x0) := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, -⟩ := hM
  obtain ⟨-, hcx, -, -⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  exact WalkSideF4.nofrz_of_instrOkD4_false (WalkSideF4.instrOk_walk4 hD hH hvb hcodeV)

/-- **(b) One code step, F4, not a call of an intrinsic** (`RelF4.walk_step4_instr`'s statement):
`walk_step4_instr_gen` at `fr := false`, whose `hnf` is `nofrz_walk4`. -/
theorem walk_step4_instr' (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (hli : GlueF4.libIntr? i = none) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.ExcusedV4 q F x cv :=
  walk_step4_instr_gen q ws m F genv o hC hD hL hH hS hG hGLog hLib hM i c hcode hnc hli
    (nofrz_walk4 hD hH hM.toMid hcode)

end Equiv.Whole.RelF4
