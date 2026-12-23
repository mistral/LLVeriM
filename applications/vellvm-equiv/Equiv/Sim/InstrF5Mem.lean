import Equiv.Sim.OpdF5
import Equiv.Sim.MemF5Helpers
import Equiv.Whole.RelF4Walk

/-!
# F5's `load`, `store` and `alloca`

F4's memory steps (`InstrF4Mem.load_sim4A`, `InstrF4Mem.store_sim4A`, `RelF4.alloca_sim4`) take
the fragment premise `Corr.memTyD dt`: an integer type, or an array or struct of them. F5 admits
`float` and `double` leaves in memory (`Corr.memTyD5`, = `FragmentX.memTyOk 5`), and a stored value
that is an F5 atom (`Corr.atomD5`: a float literal, an aggregate literal with float fields). The
statements below are F4's with

* `memTyD dt` replaced by `memTyD5 dt` (load, store, alloca);
* the stored value's `atomD3 v` replaced by `atomD5 gl v` (store);
* the conclusion unchanged: `CodeSim4A` (its ok, UB and excused alternatives do not name the
  fragment, and `ExcusedI4`'s address is read by `atomVal4`, which `atomVal5` extends).

The address operand stays F4's (`LocalsLive4.atomD4`: a local, `null`, or `@g`), since F5 adds no
pointer atom; `atomD4_of_opdRel_ptr5` reads it off `instrOkD5`'s `atomD5 gl p` and the operand
relation at `ptr`.

Vellvm's side of `store`: the stored value is read by `OpdF5.atomVal5` (`VRun5_store_*`, which are
`InstrF4Mem.VRun4_store_*` with `VRun_atom5` for the value), because `atomVal3` has no float literal.

**Bridges to `instrOkD5`** (what the code step discharges `hF` from, `InF5D`'s `blockOkD5`):
`hF_load5`, `hF_store5` and `hF_alloca5` give the `hF` conjunctions from `instrOkD5` and the
address's `OpdRel`; `ptrFreeD_of_memTyD5` gives the stored value's `opd_sim5_pf` premise.

Proofs: F4's, with the `memTyD5` helper set of
`Sim/MemF5Helpers.lean` for the layout, leaf and
encoding facts at `.fp` leaves, and `OpdF5.opd_sim5_pf` for the stored value.

Duplication: the opens are `InstrF4Mem`'s; `VRun5_store_*` restate `VRun4_store_*` with
`atomVal5` for the stored value.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomD4 isGlobalD)
open Equiv.Sim.InstrF4Mem (CodeSim4A NoFrag4 GlobalOpd)
open Equiv.Sim.OpdF5 (atomVal5)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg)
open FVM (Orc)
set_option autoImplicit false

namespace Equiv.Sim.InstrF5Mem

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Fragment facts -/

mutual
/-- A memory type of F5 is pointer-free (`opd_sim5_pf`'s premise for a stored value). -/
theorem ptrFreeD_of_memTyD5 : (dt : dtyp) → Equiv.Corr.memTyD5 dt = true →
    Equiv.Corr.ptrFreeD dt = true
  | .DTYPE_Base b, h => by cases b <;> simp_all [Equiv.Corr.memTyD5, Equiv.Corr.ptrFreeD]
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I _)), _ => rfl
  | .DTYPE_Array false n t, h => by
      simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h
      rw [Equiv.Corr.ptrFreeD]; exact ptrFreeD_of_memTyD5 t h.2
  | .DTYPE_Struct false ts, h => by
      simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h
      rw [Equiv.Corr.ptrFreeD]; exact ptrFreeDL_of_memTyD5L ts h.2
  | .DTYPE_Array true n (.DTYPE_Base b), h => by
      cases b <;> simp [Equiv.Corr.memTyD5] at h <;> rfl
  | .DTYPE_Array true n (.DTYPE_Array _ _ _), h | .DTYPE_Array true n (.DTYPE_Struct _ _), h
  | .DTYPE_Struct true _, h => by
      simp [Equiv.Corr.memTyD5] at h
/-- `ptrFreeD_of_memTyD5` on field lists. -/
theorem ptrFreeDL_of_memTyD5L : (ts : List dtyp) → Equiv.Corr.memTyD5L ts = true →
    Equiv.Corr.ptrFreeDL ts = true
  | [], _ => rfl
  | t :: ts, h => by
      simp only [Equiv.Corr.memTyD5L, Bool.and_eq_true] at h
      simp only [Equiv.Corr.ptrFreeDL, ptrFreeD_of_memTyD5 t h.1, ptrFreeDL_of_memTyD5L ts h.2,
        Bool.and_self]
end

/-- F4's `atomD4_of_opdRel_ptr` at F5's atoms: an F5 atom at `ptr` related to an LLVM2Lean operand
is an F4 address atom (a local, `null`, or `@g`). -/
theorem atomD4_of_opdRel_ptr5 {m : Module} {sc : Equiv.Corr.Scope} {gl : List global_id}
    {e : exp dtyp} {o : LLVM2Lean.IR.Opd}
    (h : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e o)
    (_ha : Equiv.Corr.atomD5 gl e = true) : atomD4 e = true := by
  cases h with
  | loc => rfl
  | const hc => cases hc <;> rfl

private theorem ptrD_eq {pt : dtyp} (h : Equiv.Corr.ptrD pt = true) :
    pt = .DTYPE_Base .DTYPE_Pointer := by
  revert h; cases pt <;> simp [Equiv.Corr.ptrD]
  rename_i b; cases b <;> simp

/-- **`load`'s fragment premise from `instrOkD5`**. -/
theorem hF_load5 {fr : Bool} {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {m : Module} {sc : Equiv.Corr.Scope} {x : local_id} {dt pt : dtyp} {e : exp dtyp}
    {anns : List (annotation dtyp)} {o : LLVM2Lean.IR.Opd}
    (h : Equiv.Corr.instrOkD5 fr names libs gl ha (.IId x, .INSTR_Load dt (pt, e) anns) = true)
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e o) :
    pt = .DTYPE_Base .DTYPE_Pointer ∧
      (Equiv.Corr.memTyD5 dt = true ∧ atomD4 e = true ∧ Equiv.Corr.accessAnnOkD anns = true) := by
  simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨ptrD_eq h2, h1, atomD4_of_opdRel_ptr5 hO h3, h4⟩

/-- **`store`'s fragment premise from `instrOkD5`**. -/
theorem hF_store5 {fr : Bool} {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {m : Module} {sc : Equiv.Corr.Scope} {n : int_ast} {dt pt : dtyp} {v e : exp dtyp}
    {anns : List (annotation dtyp)} {o : LLVM2Lean.IR.Opd}
    (h : Equiv.Corr.instrOkD5 fr names libs gl ha
      (.IVoid n, .INSTR_Store (dt, v) (pt, e) anns) = true)
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e o) :
    pt = .DTYPE_Base .DTYPE_Pointer ∧
      (Equiv.Corr.memTyD5 dt = true ∧ Equiv.Corr.atomD5 gl v = true ∧ atomD4 e = true ∧
        Equiv.Corr.accessAnnOkD anns = true) := by
  simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨ptrD_eq h3, h1, h2, atomD4_of_opdRel_ptr5 hO h4, h5⟩

/-- **`alloca`'s fragment premise from `instrOkD5`**. -/
theorem hF_alloca5 {fr : Bool} {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {x : local_id} {dt : dtyp} {anns : List (annotation dtyp)}
    (h : Equiv.Corr.instrOkD5 fr names libs gl ha (.IId x, .INSTR_Alloca dt anns) = true) :
    Equiv.Corr.memTyD5 dt = true ∧ anns.all Equiv.Corr.allocaAnnD = true := by
  simpa only [Equiv.Corr.instrOkD5, Bool.and_eq_true] using h

/-! ## Vellvm's `store` with an F5 stored value -/

/-- `InstrF4Mem.VRun4_store_pre` with the stored value read by `atomVal5`. -/
theorem VRun5_store_pre {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (v e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (w a : dvalue)
    (hv : atomVal5 (locals s) (globals s) (some dt) v = some w)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a) :
    TauTo (r.run (ITree.bind (denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va) k) s)
      (r.run (ITree.bind (EOU_to_itree (Vellvm.Semantics.Attributes.assert_alignment a anns (storeAlignMsg md)))
        (fun _ => ITree.bind (storeV md dt a w) (fun _ => k ()))) s) := by
  rw [denote_instr_store n dt v e anns md va, bind_bind]
  refine (Equiv.Sim.OpdF5.VRun_atom5 r _ v _ s w hv).trans ?_
  rw [bind_bind]
  refine (Equiv.Sim.InstrF4Mem.VRun_atom4 r _ e _ s a ha).trans (.of_eq ?_)
  simp only [bind_bind, bind_ret_l]

/-- `InstrF4Mem.VRun4_store_ok` with the stored value read by `atomVal5`. -/
theorem VRun5_store_ok {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (v e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (w a : dvalue) (σ' : state)
    (hv : atomVal5 (locals s) (globals s) (some dt) v = some w)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a)
    (hnp : a ≠ DVALUE_Base DVALUE_Poison)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (storeAlignMsg md) = raise_ret ())
    (hm : Equiv.Ops.runMemE (handle_memoryM (Store dt a w)) s.1 = .raise_ret (σ', ())) :
    TauTo (r.run (ITree.bind (denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va) k) s)
      (r.run (k ()) (σ', s.2)) := by
  refine (VRun5_store_pre r n dt v e anns md va k s w a hv ha).trans ?_
  rw [hal, VRun_EOU_ret]
  rw [InstrF3.storeV_ne md dt a w hnp, InstrF3.store_eq]
  exact Run_vis_mem r _ _ s σ' () (by rw [Equiv.Ops.memM_interp_eq_runMemE, hm]; rfl)

/-- `InstrF4Mem.VRun4_store_ub` with the stored value read by `atomVal5`. -/
theorem VRun5_store_ub {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (v e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (w a : dvalue) (msg : string)
    (hv : atomVal5 (locals s) (globals s) (some dt) v = some w)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a)
    (hnp : a ≠ DVALUE_Base DVALUE_Poison)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (storeAlignMsg md) = raise_ret ())
    (hm : Equiv.Ops.runMemE (handle_memoryM (Store dt a w)) s.1 = .raise_ub msg) (hU : MemUbLaw r) :
    TauTo (r.run (ITree.bind (denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va) k) s)
      (raiseUB msg) := by
  refine (VRun5_store_pre r n dt v e anns md va k s w a hv ha).trans ?_
  rw [hal, VRun_EOU_ret]
  rw [InstrF3.storeV_ne md dt a w hnp, InstrF3.store_eq, bind_vis]
  exact hU _ _ s msg (by rw [Equiv.Ops.memM_interp_eq_runMemE, hm]; rfl)

/-- `InstrF4Mem.VRun4_store_poison` with the stored value read by `atomVal5`. -/
theorem VRun5_store_poison {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (v e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (w : dvalue)
    (hv : atomVal5 (locals s) (globals s) (some dt) v = some w)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some (DVALUE_Base DVALUE_Poison)) :
    TauTo (r.run (ITree.bind (denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va) k) s)
      (raiseUB (storePoisonMsg md)) := by
  refine (VRun5_store_pre r n dt v e anns md va k s w _ hv ha).trans ?_
  have : Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base DVALUE_Poison) anns
      (storeAlignMsg md) = raise_ret () := by
    simp only [Vellvm.Semantics.Attributes.assert_alignment,
      Vellvm.Semantics.Attributes.assert_aligned_to]
    rfl
  rw [this, VRun_EOU_ret,
    show storeV md dt (DVALUE_Base DVALUE_Poison) w = raiseUB (storePoisonMsg md) from rfl]
  have : (ITree.bind (raiseUB (storePoisonMsg md)) (fun _ => k ()) : CFGtop R) =
      raiseUB (storePoisonMsg md) :=
    bind_void (Y := Unit) _ _
  rw [this, r.ub]; exact .refl _

/-- `InstrF4Mem.VRun4_store_misaligned` with the stored value read by `atomVal5`. -/
theorem VRun5_store_misaligned {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (v e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (w a : dvalue) (msg : string)
    (hv : atomVal5 (locals s) (globals s) (some dt) v = some w)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (storeAlignMsg md) = raise_ub msg) :
    TauTo (r.run (ITree.bind (denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va) k) s)
      (raiseUB msg) := by
  refine (VRun5_store_pre r n dt v e anns md va k s w a hv ha).trans ?_
  rw [hal, VRun_EOU_ub]; exact .refl _

/-! ## The code steps -/

section Block
variable [Who]

open Equiv.Sim.InstrF4Mem
open Equiv.Sim.MemF5Helpers

omit [Who] in
/-- **The core of F5's `load`** (`InstrF4Mem.load_core4` at `memTyD5`): through an allocation's pointer
whose block has no padding and no pointer fragment, an access `BlockExcused` does not excuse is
`load_agree_leaves`' strict agreement. -/
theorem load_core5 {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta} {al : Nat}
    (hM : MemF3 μ σ m) (ht : TyRel dt t) (hd : Equiv.Corr.memTyD5 dt = true) (hs : t.sized = true)
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k)
    (hpad : ∀ o, μ.pad b o = false)
    (hnf : ∀ off q j as, m.byteAt b off ≠ .frag q j as)
    (hx : ¬ BlockExcused μ aid k (addr.toInt - base.toInt)
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat al false) :
    Equiv.Ops.MemResultRel.Strict (fun (s', v) (w, m') => s' = σ ∧ m' = m ∧ Equiv.Bridge.ValRel μ.ι dt v w)
      (Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ)
      ((LLVM2Lean.IR.Mem.loadU m t (.val (Equiv.Ops.blockPtr b addr base)) al).map (·, m)) := by
  obtain ⟨hle, hstor⟩ := layEq_of5 ht hd hs
  rw [hle.1] at hx
  obtain ⟨hoff, hpos, hacc⟩ := accessOk_of_not_blockExcused hk hx
  refine Equiv.Ops.load_agree_leaves μ σ m hM.inv.rel dt t (layAgree_of5 ht hd hs)
    (loadLeaves_of_memTyD5 hd) (psnTy_of_memTyD5 ht hd) hstor hpos addr aid b base hι hoff al hacc
    (fun _ _ => hpad _) ?_
  intro p i as hm
  simp only [LLVM2Lean.IR.Mem.readBytes, List.mem_map, List.mem_range] at hm
  obtain ⟨j, -, hj⟩ := hm
  exact hnf _ p i as hj


/-- **`load` at F5**: `InstrF4Mem.load_sim4A` at F5's memory types (`memTyD5`: `float`/`double`
leaves too). -/
theorem load_sim5A {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {dt : dtyp} {e : exp dtyp}
    {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : InstRel m sc (.IId x) (.INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns) md i)
    (hF : Equiv.Corr.memTyD5 dt = true ∧ atomD4 e = true ∧ Equiv.Corr.accessAnnOkD anns = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF3 μ σ s.mem) (hNF : NoFrag4 μ s ex l) (hA : s.accessFree = true)
    (_hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md)] [i] := by
  cases hI with
  | @load _ _ _ _ _ t p a ht hacc hO hal hmd => ?_
  have hok := hF
  obtain ⟨hwo, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok () :=
    hwo _ (by simp [LLVM2Lean.IR.Inst.opdTys]; rfl)
  have hsz : t.sized = true := by
    simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
    exact hsh.1.1
  obtain ⟨hlay, hst⟩ := layEq_of5 ht hok.1 hsz
  obtain ⟨hacc', ha0⟩ := accAlign_eqS (dt := dt) hok.2.2 hal
  have hao : LLVM2Lean.IR.alignOr t a = a := by simp [LLVM2Lean.IR.alignOr, ha0]
  obtain ⟨av, w, hav, hpw, hcase, hnfa⟩ := addr_opd4 o hE hO hok.2.1 hL hxa hG hgo hc
  by_cases hex : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat = 0 ∨
      AccessExcused μ s.mem av (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat
        (accAlign dt anns) false ∨ VAlignFails av anns
  · exact excused4A_here hE hM hL hfr ⟨av, hav, hex⟩
  simp only [not_or] at hex
  obtain ⟨hn0, hnae, hnva⟩ := hex
  have halok := fun hp => assert_alignment_okS av anns (loadAlignMsg md) hnva hp
  have hV : ∀ {T : Type} (va : Option _) (kv : Unit → CFGtop T),
      ITree.bind (denote_code [((.IId x, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md)] va) kv =
        ITree.bind (denote_instr ((.IId x, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va)
          (fun _ => kv ()) := by
    intro T va kv
    rw [denote_code_cons, bind_bind]
    simp only [denote_code_nil, bind_ret_l]
  have hav' : ∀ st : FusedS, locals st = l → globals st = genv →
      Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some (.DTYPE_Base .DTYPE_Pointer)) e =
        some av := by
    intro st h2 h3; rw [h2, h3]; exact hav
  rcases hcase with ⟨rfl, rfl⟩ | hw0 | ⟨addr, aid, b, base, rfl, hι, rfl, hlive⟩
  · -- poison address: UB on both sides
    obtain ⟨msg, hm⟩ := load_nonptr_ub dt (.DVALUE_Base .DVALUE_Poison) σ (by intro q h; cases h)
    obtain ⟨why, hv⟩ := loadU_bad s.mem t .poison (LLVM2Lean.IR.alignOr t a) (.inl rfl)
    refine .inr (.inl ⟨msg, why, s, ?_, ?_⟩)
    · intro T O r hU _hI va kv st h1 h2 h3
      rw [hV va kv]
      exact VRun4_load_ub r x dt _ e anns md va _ st _ msg hmd (hav' st h2 h3)
        (halok (by intro p hp; cases hp)) (memM_interp_ub_of _ _ _ (by rw [h1]; exact hm)) hU
    · intro call tm rest
      simp only [List.singleton_append]
      exact blockStep_load4_poison cfg m call f fn lb tm ρ rest t p a o s hA hpw _ hv
  · -- empty provenance: UB on both sides; LLVM2Lean's pointer is in block 0
    obtain ⟨addr, rfl, rfl⟩ := hw0
    obtain ⟨why, hv⟩ := loadU_blk0 s.mem t (BitVec.ofInt 64 addr.toInt) (LLVM2Lean.IR.alignOr t a) hst
    rcases assert_alignment_cases (Equiv.Ops.vptr (addr, some [])) anns (loadAlignMsg md) with halok' | halub
    rotate_left
    · refine .inr (.inl ⟨loadAlignMsg md, why, s, ?_, fun call tm rest =>
        blockStep_load4_err cfg m call f fn lb tm ρ rest t p a _ o s hA hpw _ hv⟩)
      intro T O r _hU _hI va kv st _h1 h2 h3
      rw [hV va kv]
      exact VRun4_load_misaligned r x dt _ e anns md va _ st _ _ hmd (hav' st h2 h3) halub
    obtain ⟨msg, hm⟩ := load_noprov_ub dt σ addr hM.inv.rel (Nat.pos_of_ne_zero hn0)
    refine .inr (.inl ⟨msg, why, s, ?_, fun call tm rest =>
      blockStep_load4_err cfg m call f fn lb tm ρ rest t p a _ o s hA hpw _ hv⟩)
    intro T O r hU _hI va kv st h1 h2 h3
    rw [hV va kv]
    exact VRun4_load_ub r x dt _ e anns md va _ st _ msg hmd (hav' st h2 h3) halok'
      (memM_interp_ub_of _ _ _ (by rw [h1]; exact hm)) hU
  · -- a live stack, heap or global pointer
    obtain ⟨k, hk, hpad⟩ := hlive.meta hι
    have hnbe : ¬ BlockExcused μ aid k (addr.toInt - base.toInt)
        (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat a false := by
      intro hbe; exact hnae ⟨addr, aid, b, base, k, rfl, hι, hk, hacc' ▸ hbe⟩
    have hcore := load_core5 hM ht hok.1 hsz hι hk hpad (hnfa addr aid b base rfl hι hNF) hnbe
    generalize hr : Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ = R at hcore
    generalize hLd : LLVM2Lean.IR.Mem.loadU s.mem t (.val (Equiv.Ops.blockPtr b addr base)) a = L at hcore
    have hnoom := loadU_val_ne_oom s.mem t (Equiv.Ops.blockPtr b addr base) a hst
    rw [hLd] at hnoom
    cases L with
    | error e' =>
      simp only [Except.map] at hcore
      generalize hE' : (Except.error e' : Except LLVM2Lean.IR.Outcome _) = E at hcore
      cases hcore with
      | ub msg why =>
        cases hE'
        refine .inr (.inl ⟨msg, why, s, ?_, ?_⟩)
        · intro T O r hU _hI va kv st h1 h2 h3
          rw [hV va kv]
          exact VRun4_load_ub r x dt _ e anns md va _ st _ msg hmd (hav' st h2 h3)
            (halok (by intro p hp h; cases hp; cases h))
            (memM_interp_ub_of _ _ _ (by rw [h1]; exact hr)) hU
        · intro call tm rest
          simp only [List.singleton_append]
          exact blockStep_load4_err cfg m call f fn lb tm ρ rest t p a _ o s hA hpw _ (by rw [hao]; exact hLd)
      | oom msg => cases hE'; exact absurd rfl hnoom
      | val => cases hE'
    | ok v =>
      simp only [Except.map] at hcore
      generalize hE' : (Except.ok (v, s.mem) : Except LLVM2Lean.IR.Outcome _) = E at hcore
      cases hcore with
      | ub => cases hE'
      | oom => cases hE'
      | val a' b' hab =>
        cases hE'
        obtain ⟨σ', v'⟩ := a'
        obtain ⟨hσ, -, hval⟩ := hab
        simp only at hσ hval; rw [hσ] at hr
        have hE2 := Equiv.Sim.Instr.EnvRel.push hE hx ht hval
        refine .inl ⟨μ, Maps.add x v' l, ρ.push v, σ, s, MemMap.Le.refl _, ?_, hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [codeSlots, slotOf, Inst.resultTy] using hE2
        · exact hL.add (fun _ p hp => (noPtrIn_of5 hp hval hok.1).elim) (valNoprov_of_memTyD5 hval hok.1)
        · exact AllocaNew.refl _ _ _ _
        · exact AllocaFresh.single (fun _ _ h => by cases h)
        · exact CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩)
            (fun _ fr h b hb => ⟨fr, h, hb⟩)
        · intro fs fr h; exact ⟨fr, h⟩
        · exact LFrameStep.refl hfr
        · intro T O r va kv st h1 h2 h3
          rw [hV va kv]
          have := VRun4_load_ok r x dt _ e anns md va (fun _ => kv ()) st _ v' σ hmd (hav' st h2 h3)
            (halok (by intro p hp h; cases hp; cases h))
            (by rw [Equiv.Ops.memM_interp_eq_runMemE, h1, hr]; rfl)
          rw [h2] at this
          exact this
        · intro call tm rest
          simp only [List.singleton_append]
          refine blockStep_load4 cfg m call f fn lb tm ρ rest t p a _ o s hA hpw v ?_ (by rw [hao]; exact hLd)
            (apply_empty v (noPtrTop_of5 hval hok.1))
          rw [hao]
          refine Equiv.Sim.InstrF3.intReadOK_of_noFrag fun p' i as hm => ?_
          simp only [LLVM2Lean.IR.Mem.readBytes, List.mem_map, List.mem_range] at hm
          obtain ⟨j, -, hj⟩ := hm
          exact hnfa addr aid b base rfl hι hNF _ p' i as hj
        · exact CodeFrag4.add (fun _ _ _ hp => (noPtrIn_of5 hp hval hok.1).elim)

/-- **`store` at F5**: `InstrF4Mem.store_sim4A` at F5's memory types, the stored value an F5 atom
(`atomD5 gl v`: a float literal, or an aggregate literal with float fields). The global list `gl`
is free and occurs only in `atomD5 gl v`: the stored value is pointer-free (`memTyD5` gives
`ptrFreeD`), so a `@g` field cannot occur in it, and the address's `@g` is governed by
`GlobalsLive4`/`GlobalOpd` instead. -/
theorem store_sim5A {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {n : int_ast} {dt : dtyp} {v e : exp dtyp}
    {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd} {i : Inst} {gl : List global_id}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : InstRel m sc (.IVoid n)
      (.INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns) md i)
    (hF : Equiv.Corr.memTyD5 dt = true ∧ Equiv.Corr.atomD5 gl v = true ∧ atomD4 e = true ∧
      Equiv.Corr.accessAnnOkD anns = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (_hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md)] [i] := by
  cases hI with
  | store ht hann hvo hp hal => ?_
  rename_i t vo p a
  obtain ⟨hd, hav, hae, hacc⟩ := hF
  have hwf := Equiv.Sim.Instr.Inst.wf_ok hw
  have hsh := hwf.2
  simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  have hops := hwf.1
  have hcv : LLVM2Lean.IR.Opd.check m Γ vo t = .ok () := hops (vo, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hcp : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok () := hops (p, .ptr 0) (by simp [LLVM2Lean.IR.Inst.opdTys])
  obtain ⟨dv, w, hdv3, hwv, hvr⟩ := Equiv.Sim.OpdF5.opd_sim5_pf (H := LLVM2Lean.IR.Mem)
    (genv := genv) (gl := gl) hE hvo (by simp [Equiv.Corr.tatomD5, memTyD5_tyD5 _ hd, hav])
    (ptrFreeD_of_memTyD5 _ hd) ht hcv
  obtain ⟨av, pp, hav3, hpe, hcase, -⟩ := addr_opd4 o hE hp hae hL hxa hG hgo hcp
  by_cases hex : Equiv.Sim.LocalsLive4.ExcusedRest4 genv μ s.mem l
      ((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md)
  · exact excused4A_here hE hM hL hfr hex
  simp only [Equiv.Sim.LocalsLive4.ExcusedRest4, not_exists, not_and, not_or] at hex
  have hex' := hex av (by simpa [Equiv.Ops.ptrT] using hav3)
  obtain ⟨hsz0, hAE, hVA⟩ := hex'
  have hsz : t.sized = true := hsh.1
  obtain ⟨hlay, hstor⟩ := layEq_of5 ht hd hsz
  obtain ⟨hla, hbv⟩ := layAgree_ofS5 ht hd hsz
  obtain ⟨hAa, ha0⟩ := accAlign_eqS (dt := dt) hacc hal
  have hao : LLVM2Lean.IR.alignOr t a = a := by simp [LLVM2Lean.IR.alignOr, ha0]
  have hal' := fun hp => assert_alignment_okS av anns (storeAlignMsg md) hVA hp
  have hadm : t.admits w = true := by
    obtain ⟨t', ht', hw'⟩ := hvr.hasTy
    obtain rfl := ht.unique ht'
    exact LLVM2Lean.IR.Sound.admits_of_hasTy t w hw'
  have hspos : 0 < t.storeSize := by rw [← hlay.1]; omega
  rw [hAa, hlay.1] at hAE
  obtain ⟨vbs, c, hser, -, hbr⟩ := Equiv.Ops.ser_ok μ.ι hvr t hla.1 hla.2 hbv hstor []
  have hdvb : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt dv none = .raise_ret vbs := by
    simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes]
    rw [hser]
    show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
    simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
  have hvbs : vbs ≠ [] := by
    intro h; have := hbr.length; rw [h, LLVM2Lean.IR.length_encode] at this; simp at this; omega
  have hloc : ∀ (st : FusedS), locals st = l → globals st = genv →
      atomVal5 (locals st) (globals st) (some dt) v = some dv ∧
      Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some (.DTYPE_Base .DTYPE_Pointer)) e =
        some av := fun st h h' => by
    rw [h, h']; exact ⟨hdv3, hav3⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hι, rfl, hlive⟩
  · -- a poison address: UB on both sides
    refine .inr (.inl ⟨storePoisonMsg md, "memory access through a poison pointer", s, ?_, ?_⟩)
    · intro T O r hU _hI va kv st h1 h2 h3
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      exact VRun5_store_poison r n dt v e anns md va (fun _ => kv ()) st dv (hloc st h2 h3).1 (hloc st h2 h3).2
    · intro call tm rest
      simp only [List.singleton_append]
      exact blockStep_store4_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe (.inl rfl) _
        (by simp [LLVM2Lean.IR.Mem.store, LLVM2Lean.IR.Mem.deref]; rfl)
  · -- empty provenance (Vellvm's `null`, or an integer address): UB on both sides; LLVM2Lean's
    -- pointer is in block 0
    -- (R2) Vellvm's alignment check may fail first: UB too
    rcases assert_alignment_cases (Equiv.Ops.vptr (addr, some [])) anns (storeAlignMsg md) with halok | halub
    rotate_left
    · refine .inr (.inl ⟨storeAlignMsg md, "null pointer dereference", s, ?_, ?_⟩)
      · intro T O r _hU _hI va kv st _h1 h2 h3
        rw [denote_code_cons, bind_bind]
        simp only [denote_code_nil, bind_ret_l]
        exact VRun5_store_misaligned r n dt v e anns md va (fun _ => kv ()) st dv _ _ (hloc st h2 h3).1 (hloc st h2 h3).2 halub
      · intro call tm rest
        simp only [List.singleton_append]
        exact blockStep_store4_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe (.inr (.inl ⟨_, rfl⟩)) _
          (by simp [LLVM2Lean.IR.Mem.store, LLVM2Lean.IR.Mem.deref, hstor, hadm, LLVM2Lean.IR.Mem.check]; rfl)
    obtain ⟨msg, hm⟩ := store_noprov_ub dt σ dv vbs addr hdvb hM.inv.rel hvbs
    refine .inr (.inl ⟨msg, "null pointer dereference", s, ?_, ?_⟩)
    · intro T O r hU _hI va kv st h1 h2 h3
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      exact VRun5_store_ub r n dt v e anns md va (fun _ => kv ()) st dv _ msg (hloc st h2 h3).1 (hloc st h2 h3).2
        (by intro h; cases h) halok (by rw [h1]; exact hm) hU
    · intro call tm rest
      simp only [List.singleton_append]
      exact blockStep_store4_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe (.inr (.inl ⟨_, rfl⟩)) _
        (by simp [LLVM2Lean.IR.Mem.store, LLVM2Lean.IR.Mem.deref, hstor, hadm, LLVM2Lean.IR.Mem.check]; rfl)
  · -- an allocation's pointer
    obtain ⟨k, hk, -⟩ := hlive.meta hι
    have hbe : ¬ BlockExcused μ aid k (addr.toInt - base.toInt) t.storeSize a true :=
      fun h => hAE ⟨addr, aid, b, base, k, rfl, hι, hk, h⟩
    obtain ⟨hoff, -, hok⟩ := accessOk_of_not_blockExcused hk hbe
    have hS := Equiv.Ops.MemInv.store μ σ s.mem hM.inv dt t hla hbv hstor hspos dv w hvr hadm addr aid b base hι hoff a hok
    generalize hr : Equiv.Ops.runMemE (handle_memoryM (Store dt (Equiv.Ops.vptr (addr, some [aid])) dv)) σ = R at hS
    generalize hLs : LLVM2Lean.IR.Mem.store s.mem t (.val (Equiv.Ops.blockPtr b addr base)) w a = L at hS
    have hnp : Equiv.Ops.vptr (addr, some [aid]) ≠ DVALUE_Base DVALUE_Poison := by intro h; cases h
    rcases L with eL | m'
    · simp only [Except.map] at hS
      cases hS with
      | ub msg why =>
        refine .inr (.inl ⟨msg, why, s, ?_, ?_⟩)
        · intro T O r hU _hI va kv st h1 h2 h3
          rw [denote_code_cons, bind_bind]
          simp only [denote_code_nil, bind_ret_l]
          exact VRun5_store_ub r n dt v e anns md va (fun _ => kv ()) st dv _ msg (hloc st h2 h3).1 (hloc st h2 h3).2
            hnp (hal' (by intro p hp h; cases hp; cases h)) (by rw [h1]; exact hr) hU
        · intro call tm rest
          simp only [List.singleton_append]
          exact blockStep_store4_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe
            (.inr (.inl ⟨_, rfl⟩)) _ (by rw [hao]; exact hLs)
      | oom msg => exact absurd hLs (store_val_ne_oomS _ _ _ _ _)
    · simp only [Except.map] at hS
      cases hS with
      | val a' b' hinv =>
      obtain ⟨σ', u⟩ := a'
      obtain ⟨bs, hw⟩ := Equiv.Ops.runMemE_store_write σ dt addr aid dv hr
      have hbase := hM.vab.base aid b base k hι hk
      have hz := write_bytes_zeroS hM.inv.rel addr aid bs hw (by omega) hM.vab.zero
      have hcanon := Equiv.Ops.PtrFragCanon.store μ σ s.mem hM.inv.rel hM.canon dt t hla hbv hstor dv w hvr
        addr aid b base hι hoff (fun _ _ => Equiv.Ops.WriteCanon.of_noFrag (encode_noFrag_of_memTyD5 ht hd w)) hr hLs
      have hsb := Equiv.Ops.LiveBound.SizeBound.store hM.sb hLs
      have hnc := Equiv.Ops.LiveBound.NoCopy.store hM.nc hLs
      obtain ⟨fr, frs, hfrs⟩ : ∃ fr frs, s.mem.frames = fr :: frs := by
        cases h : s.mem.frames with
        | nil => exact absurd h hfr
        | cons fr frs => exact ⟨fr, frs, rfl⟩
      obtain ⟨q, k', hq, -, -, -, rfl⟩ := LLVM2Lean.IR.Mem.store_eq_ok hLs
      refine .inl ⟨μ, l, ρ.push .unit, σ', s.setMem _, MemMap.Le.refl _, ?_,
        ⟨hinv, hsb, hnc, hcanon, ⟨fun aid0 b0 base0 k0 h1 h2 => hM.vab.base aid0 b0 base0 k0 h1 (by simpa using h2),
          hz.2⟩, fun b0 k0 hk0 hs0 o0 q0 j0 as0 h => hM.nofrag b0 k0 (by simpa using hk0) hs0 o0 q0 j0 as0
            (Equiv.Ops.writeBytes_noFrag s.mem _ _ _ (encode_noFrag_of_memTyD5 ht hd w) b0 o0 q0 j0 as0 h),
          fun b0 o0 hp0 => by simpa using hM.padG b0 o0 hp0⟩,
        (hL.push (by simp [Equiv.Whole.RelF3.valNoprov])).mono (MemMap.Le.refl _)
          (Equiv.Sim.LocalsLive4.MetaKeep4.of_eq fun b0 k0 hk0 => by simpa using hk0)
          (fun fr0 h0 b0 hb0 => ⟨fr0, by simpa using h0, hb0⟩),
        AllocaNew.refl _ _ _ _, AllocaFresh.single (fun _ _ h => by cases h),
        CodeKeep.same (fun b0 k0 hk0 => by simpa using hk0)
          (fun fr0 h0 b0 hb0 => ⟨fr0, by simpa using h0, hb0⟩)
          (fun fr0 h0 b0 hb0 => ⟨fr0, by simpa using h0, hb0⟩),
        fun fs f0 h => ⟨f0, by rw [hz.1, h]⟩, ⟨⟨fr, fr, frs, hfrs, by simpa using hfrs⟩, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_,
        CodeFrag4.write _ _ _ (encode_noFrag_of_memTyD5 ht hd w)⟩
      · simpa [codeSlots, slotOf, Inst.resultTy] using EnvRel.push_none (t := .void) (w := .unit) hE
      · intro T O r va kv st h1 h2 h3
        rw [denote_code_cons, bind_bind]
        simp only [denote_code_nil, bind_ret_l]
        have hwl : withLocals (σ', st.2) l = (σ', st.2) := by subst h2; exact withLocals_locals _
        rw [hwl]
        exact VRun5_store_ok r n dt v e anns md va (fun _ => kv ()) st dv _ σ' (hloc st h2 h3).1 (hloc st h2 h3).2
          hnp (hal' (by intro p hp h; cases hp; cases h)) (by rw [h1]; exact hr)
      · intro call tm rest
        simp only [List.singleton_append]
        exact blockStep_store4 cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe
          (.inr (.inl ⟨_, rfl⟩)) _ (by rw [hao]; exact hLs)

open Vellvm.Syntax.DynamicTypes in
omit [Who] in
/-- `InstrF3.declAlign_dvd_prefAlign` at `memTyD5`: Vellvm's default `alloca` alignment divides
LLVM2Lean's. -/
theorem declAlign_dvd_prefAlign5 {dt : dtyp} {t : LLVM2Lean.IR.Ty} (ht : Equiv.Bridge.TyRel dt t)
    (hd : Equiv.Corr.memTyD5 dt = true) (hs : t.sized = true) :
    (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
      (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment dt)).toNat ∣ t.prefAlign := by
  rw [(layEq_of5 ht hd hs).1.2]; exact abiAlign_dvd_prefAlign t

/-- **`alloca` at F5**: `RelF4.alloca_sim4` at F5's memory types. -/
theorem alloca_sim5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {dt : dtyp}
    {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hb : cfg.budget = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc (.IId x) (.INSTR_Alloca dt anns) md i)
    (hF : Equiv.Corr.memTyD5 dt = true ∧ anns.all Equiv.Corr.allocaAnnD = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    (hM : MemF3 μ σ s.mem) {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Alloca dt anns), md)] [i] := by
  -- the instruction
  cases hI with
  | alloca ht hann hcount hal => ?_
  have hok : Equiv.Corr.memTyD5 dt = true ∧ anns.all Equiv.Corr.allocaAnnD = true := hF
  have hne := Equiv.Corr.numElems_none hok.2
  rw [hne] at hcount
  cases hcount
  rename_i t a
  have hsh := (Equiv.Sim.Instr.Inst.wf_ok hw).2
  simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  obtain ⟨hsz, hpow⟩ := hsh
  obtain ⟨hlay, hst⟩ := layEq_of5 ht hok.1 hsz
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
      exact Equiv.Whole.RelF4.localsLive4_alloca (m := LLVM2Lean.IR.MemInst.charged s.mem _) hL hle hMc.padG hLc x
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
            exact declAlign_dvd_prefAlign5 ht hok.1 hsz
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

end Block

end Equiv.Sim.InstrF5Mem
