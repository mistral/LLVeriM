import Equiv.Sim.CodeSim4

/-!
# F4's `load`, `store` and `getelementptr`

The F3 lemmas `InstrF3LoadGep.load_sim3'`, `InstrF3.store_sim3` and `InstrF3LoadGep.gep_sim3'` take
`LocalsLive` (stack pointers only) and an F3 address atom (`atomD3`: a local or `null`). At F4 the
address operand may also be

* a local holding a **heap pointer** (`LocalsLive4.HeapPtr`): a `malloc` result or a `gep` off it,
  possibly into a `freed` block. Freed is no `BlockExcused` disjunct, so an access through it must
  be UB on both sides: Vellvm's heap root is gone (`handle_free`), and LLVM2Lean's block is `freed`;
* a local holding a **global pointer**, or the global's address `@g` itself
  (`LocalsLive4.isGlobalD`, read by Vellvm from `genv`, `Runner.gread`, and by LLVM2Lean from
  `s.addrs.globals`; `GlobalsLive4` relates the two). A write to a `constant` global is
  `BlockExcused`'s read-only disjunct (D-0008), now reachable; RunHypF4's NoConstWrite excludes it
  on the run.

The statements are F3's, with `LocalsLive4`, the global environment `genv` with `GlobalsLive4`, the
F4 address atom `atomD4`, and `CodeSim4`. The fragment premise `hF` is spelled out conjunct by
conjunct (`memTyD`, `ptrD`, `atomD4`, `accessAnnOkD`), because `instrOkD4` is not stated yet
(`FragmentF4`'s deciders are `sorry`). `argv` stays `NotArgv`.

Proofs: F3's, through `addr_opd4` (`addr_opd3` with `@g`, its evaluation `EvalsTo` reading
`s.addrs.globals`): the address is poison, empty-provenance, or a `LivePtrB` (live stack, heap or
global pointer). A load's core is `load_core4` (`load_core3` for any block kind; the no-fragment
premise from `NoFrag4`, `MemF3.nofrag` covering only stack blocks). A `freed` heap block is UB on
both sides through `load_agree_leaves`/`MemInv.store`'s `AccessOk` (no `BlockExcused` disjunct
names it). `gep_core4`/`gep_ptrIn4` are `gep_core3`/`gep_ptrIn` with `AddrCase4`; the step bound is
`GepSizeF3.gep_steps_bound` from `hF`'s `gepSizeD`.

Duplication: the opens are `CodeSim4`'s.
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
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg)
open FVM (Orc)
set_option autoImplicit false

namespace Equiv.Sim.InstrF4Mem

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **No pointer fragment where a load can reach** (F4, `load_sim4`'s premise): every fragment byte
of LLVM2Lean's memory lies in a block that is neither a
module global's block (`s.addrs.globals`, the target of `@g`) nor the block of a pointer leaf of a
local other than `ex` (`@main`'s `argv`). With `LocalsLive4` this covers every address operand of
`load_sim4`: stack, heap and global blocks, as `MemF3.nofrag` covers stack blocks at F3.

It is not "no fragment anywhere": in an argc run `argvSetup` writes `argv[0]`, a pointer, into
`argv`'s array, a `global`-kind block that `allocGlobal` makes outside `s.addrs.globals`
(`LocalsLive4Examples.not_noFragAll`). That block is reached only through `argv`, which F4 code does not
use (`NotArgv`, `FragX.argvUnused`). Below F6 no other pointer is stored (`memTyOk 4`: no `ptr` in
memory, in globals' types or initialisers), `malloc` writes no byte, and `llvm.memcpy`/`memmove`
copy bytes between reachable blocks, so it is a run invariant of F4 from the entry (discharged by
the step composition; `RelF4.InvF4` carries it as its 4th conjunct). A `load` needs it as F3's
needs `nofrag` (`load_agree_leaves`' `hnf`). -/
def NoFrag4 (μ : MemMap) (s : St) (ex : Option local_id) (l : local_env) : Prop :=
  ∀ b o q j as, s.mem.byteAt b o = .frag q j as →
    (∀ (g : Nat) (pl : LLVM2Lean.IR.Ptr), s.addrs.globals[g]? = some pl → pl.blk ≠ b) ∧
    ∀ x v, Maps.lookup x l = some v → ex ≠ some x → ∀ p, PtrIn p v →
      ∀ addr aid base, p = (addr, some [aid]) → μ.ι.blockOf aid ≠ some (b, base)

/-- **`@g` names a global variable** (F4, the address premise of `load_sim4`/`store_sim4`/`gep_sim4`):
a global name `e` is related only to a global variable's address (`ConstRel.global`), not to a
function's (`ConstRel.func`) or a declaration's (`ConstRel.decl`), which are spelled the same way.
From `FragmentX.atomX 4` (`@g` with `g` in the module's global variables) and the uniqueness of the
module's names. -/
def GlobalOpd (m : Module) (e : exp dtyp) : Prop :=
  isGlobalD e = true → ∀ c, Equiv.Corr.ConstRel m (.DTYPE_Base .DTYPE_Pointer) e c →
    ∃ g, c = .global g 0

section Block
variable [Who]

/-! ## Proof helpers -/

omit [Who] in
/-- **An F4 address atom runs to its value** (`atomVal4`): `@g` by `Runner.gread`, every other
atom by `VRun_atom3`. -/
theorem VRun_atom4 {R O : Type} (r : Runner R O) (t : Option dtyp) (e : exp dtyp)
    (k : dvalue → CFGtop R) (s : FusedS) (v : dvalue)
    (h : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) t e = some v) :
    TauTo (r.run (ITree.bind (denote_exp' t e) k) s) (r.run (k v) s) := by
  cases e
  case EXP_Ident i =>
    cases i
    case ID_Global g =>
      rw [Equiv.Sim.Call.denote_exp'_global, bind_vis]
      simp only [bind_ret_l]
      exact r.gread g k s v h
    case ID_Local x => exact VRun_atom3 r t _ k s v h
  all_goals exact VRun_atom3 r t _ k s v h


/-! ### Vellvm's side: `InstrF3`'s `VRun_load_*`/`VRun_store_*`/`VRun_gep_*` with the address an F4
atom (`VRun_atom4`); the proofs are F3's with `VRun_atom3` replaced. -/

omit [Who] in
theorem VRun4_load_ok {R O : Type} (r : Runner R O) (id : raw_id) (dt du : dtyp) (e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (a v : dvalue) (σ' : state)
    (hmd : Equiv.Corr.loadMdNone md = true) (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some du) e = some a)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (loadAlignMsg md) = raise_ret ())
    (hm : memM_interp (E := MCFGEbot) (handle_memoryM (Load dt a)) s.1 = Ret (σ', v)) :
    TauTo (r.run (ITree.bind (denote_instr ((IId id, INSTR_Load dt (du, e) anns), md) va) k) s)
      (r.run (k ()) (withLocals (σ', s.2) (Maps.add id v (locals s)))) := by
  rw [denote_instr_load id dt du e anns md va hmd, bind_bind]
  refine (VRun_atom4 r _ e _ s a ha).trans ?_
  rw [hal, bind_bind, VRun_EOU_ret, bind_bind, load_eq, bind_vis]
  refine (r.mem _ _ s σ' v hm).trans ?_
  rw [bind_ret_l, bind_bind, lwrite_eq, bind_vis]
  refine (r.write _ _ _ _).trans (.of_eq ?_)
  simp only [bind_ret_l]; rfl

omit [Who] in
theorem VRun4_load_misaligned {R O : Type} (r : Runner R O) (id : raw_id) (dt du : dtyp) (e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (a : dvalue) (msg : string)
    (hmd : Equiv.Corr.loadMdNone md = true) (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some du) e = some a)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (loadAlignMsg md) = raise_ub msg) :
    TauTo (r.run (ITree.bind (denote_instr ((IId id, INSTR_Load dt (du, e) anns), md) va) k) s)
      (raiseUB msg) := by
  rw [denote_instr_load id dt du e anns md va hmd, bind_bind]
  refine (VRun_atom4 r _ e _ s a ha).trans ?_
  rw [hal, bind_bind, VRun_EOU_ub]; exact .refl _

omit [Who] in
theorem VRun4_load_ub {R O : Type} (r : Runner R O) (id : raw_id) (dt du : dtyp) (e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (a : dvalue) (msg : string)
    (hmd : Equiv.Corr.loadMdNone md = true) (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some du) e = some a)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (loadAlignMsg md) = raise_ret ())
    (hm : memM_interp (E := MCFGEbot) (handle_memoryM (Load dt a)) s.1 = raiseUB msg) (hU : MemUbLaw r) :
    TauTo (r.run (ITree.bind (denote_instr ((IId id, INSTR_Load dt (du, e) anns), md) va) k) s)
      (raiseUB msg) := by
  rw [denote_instr_load id dt du e anns md va hmd, bind_bind]
  refine (VRun_atom4 r _ e _ s a ha).trans ?_
  rw [hal, bind_bind, VRun_EOU_ret, bind_bind, load_eq, bind_vis]
  exact hU _ _ s msg hm

omit [Who] in
theorem VRun4_store_pre {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (v e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (w a : dvalue)
    (hv : atomVal3 (locals s) (some dt) v = some w)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a) :
    TauTo (r.run (ITree.bind (denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va) k) s)
      (r.run (ITree.bind (EOU_to_itree (Vellvm.Semantics.Attributes.assert_alignment a anns (storeAlignMsg md)))
        (fun _ => ITree.bind (storeV md dt a w) (fun _ => k ()))) s) := by
  rw [denote_instr_store n dt v e anns md va, bind_bind]
  refine (VRun_atom3 r _ v _ s w hv).trans ?_
  rw [bind_bind]
  refine (VRun_atom4 r _ e _ s a ha).trans (.of_eq ?_)
  simp only [bind_bind, bind_ret_l]

omit [Who] in
theorem VRun4_store_ok {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (v e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (w a : dvalue) (σ' : state)
    (hv : atomVal3 (locals s) (some dt) v = some w)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a)
    (hnp : a ≠ DVALUE_Base DVALUE_Poison)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (storeAlignMsg md) = raise_ret ())
    (hm : Equiv.Ops.runMemE (handle_memoryM (Store dt a w)) s.1 = .raise_ret (σ', ())) :
    TauTo (r.run (ITree.bind (denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va) k) s)
      (r.run (k ()) (σ', s.2)) := by
  refine (VRun4_store_pre r n dt v e anns md va k s w a hv ha).trans ?_
  rw [hal, VRun_EOU_ret]
  rw [storeV_ne md dt a w hnp, InstrF3.store_eq]
  exact Run_vis_mem r _ _ s σ' () (by rw [Equiv.Ops.memM_interp_eq_runMemE, hm]; rfl)

omit [Who] in
theorem VRun4_store_ub {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (v e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (w a : dvalue) (msg : string)
    (hv : atomVal3 (locals s) (some dt) v = some w)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a)
    (hnp : a ≠ DVALUE_Base DVALUE_Poison)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (storeAlignMsg md) = raise_ret ())
    (hm : Equiv.Ops.runMemE (handle_memoryM (Store dt a w)) s.1 = .raise_ub msg) (hU : MemUbLaw r) :
    TauTo (r.run (ITree.bind (denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va) k) s)
      (raiseUB msg) := by
  refine (VRun4_store_pre r n dt v e anns md va k s w a hv ha).trans ?_
  rw [hal, VRun_EOU_ret]
  rw [storeV_ne md dt a w hnp, InstrF3.store_eq, bind_vis]
  exact hU _ _ s msg (by rw [Equiv.Ops.memM_interp_eq_runMemE, hm]; rfl)

omit [Who] in
theorem VRun4_store_poison {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (v e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (w : dvalue)
    (hv : atomVal3 (locals s) (some dt) v = some w)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some (DVALUE_Base DVALUE_Poison)) :
    TauTo (r.run (ITree.bind (denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va) k) s)
      (raiseUB (storePoisonMsg md)) := by
  refine (VRun4_store_pre r n dt v e anns md va k s w _ hv ha).trans ?_
  have : Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base DVALUE_Poison) anns (storeAlignMsg md) =
      raise_ret () := by
    simp only [Vellvm.Semantics.Attributes.assert_alignment, Vellvm.Semantics.Attributes.assert_aligned_to]
    rfl
  rw [this, VRun_EOU_ret, show storeV md dt (DVALUE_Base DVALUE_Poison) w = raiseUB (storePoisonMsg md) from rfl]
  have : (ITree.bind (raiseUB (storePoisonMsg md)) (fun _ => k ()) : CFGtop R) = raiseUB (storePoisonMsg md) :=
    bind_void (Y := Unit) _ _
  rw [this, r.ub]; exact .refl _

omit [Who] in
theorem VRun4_store_misaligned {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (v e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (w a : dvalue) (msg : string)
    (hv : atomVal3 (locals s) (some dt) v = some w)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (storeAlignMsg md) = raise_ub msg) :
    TauTo (r.run (ITree.bind (denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va) k) s)
      (raiseUB msg) := by
  refine (VRun4_store_pre r n dt v e anns md va k s w a hv ha).trans ?_
  rw [hal, VRun_EOU_ub]; exact .refl _

omit [Who] in
theorem VRun4_gep_ok {R O : Type} (r : Runner R O) (x : raw_id) (fl : gep_flags) (dt : dtyp) (e : exp dtyp)
    (idxs : List (dtyp × exp dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (a v : dvalue) (vs : List dvalue)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a)
    (hvs : idxs.mapM (fun (t, x) => atomVal3 (locals s) (some t) x) = some vs)
    (hg : Vellvm.Semantics.Operations.Gep.eval_gep fl dt a vs = raise_ret v) :
    TauTo (r.run (ITree.bind (denote_instr ((IId x, INSTR_Op (OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md) va) k) s)
      (r.run (k ()) (withLocals s (Maps.add x v (locals s)))) := by
  rw [denote_instr_op, denote_exp'_gep, bind_bind, bind_bind]
  refine (VRun_atom4 r _ e _ s a ha).trans ?_
  rw [bind_bind]
  refine (VRun_atom3L r idxs _ s vs hvs).trans ?_
  rw [hg, VRun_EOU_ret, bind_bind, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

omit [Who] in
theorem VRun4_gep_ub {R O : Type} (r : Runner R O) (x : raw_id) (fl : gep_flags) (dt : dtyp) (e : exp dtyp)
    (idxs : List (dtyp × exp dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (a : dvalue) (vs : List dvalue) (msg : string)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a)
    (hvs : idxs.mapM (fun (t, x) => atomVal3 (locals s) (some t) x) = some vs)
    (hg : Vellvm.Semantics.Operations.Gep.eval_gep fl dt a vs = raise_ub msg) :
    TauTo (r.run (ITree.bind (denote_instr ((IId x, INSTR_Op (OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md) va) k) s)
      (raiseUB msg) := by
  rw [denote_instr_op, denote_exp'_gep, bind_bind, bind_bind]
  refine (VRun_atom4 r _ e _ s a ha).trans ?_
  rw [bind_bind]
  refine (VRun_atom3L r idxs _ s vs hvs).trans ?_
  rw [hg, VRun_EOU_ub]; exact .refl _

/-! ### LLVM2Lean's side: the address operand runs to a value (`EvalsTo`; `@g` reads the state's
address table, so it is not `pure`) -/

section LSide
open LLVM2Lean.IR

/-- `p` evaluates to `v` at `o`/`s` under every continuation: `pure` (a local, a constant) or
`Const.global` (`run_eval_global`). -/
def EvalsTo (ρ : Env) (p : Opd) (o : FVM.Orc) (s : St) (v : Val) : Prop :=
  ∀ {β : Type} (k : Val → M β), ((p.eval ρ : M Val) >>= k).run o s = (k v).run o s

theorem EvalsTo.of_pure {ρ : Env} {p : Opd} {o : FVM.Orc} {s : St} {v : Val}
    (h : (p.eval ρ : M Val) = pure v) : EvalsTo ρ p o s v := by
  intro β k; rw [h, pure_bind]

theorem run_eval_global (ρ : Env) (g : GlobalId) (pl : Ptr) (o : FVM.Orc) (s : St) (h : s.addrs.globals[g]? = some pl) :
    EvalsTo ρ (Opd.const (.global g 0)) o s (.ptr (.val pl)) := by
  intro β k
  simp only [Opd.eval_const, Const.eval, getAddrs, bind_assoc, pure_bind]
  rw [run_bind_ret (run_get o s)]
  simp only [h, addrOf, pure_bind]

/-- **`load`'s step at any operand** (v0.3.1 `Sem/Inst.lean:650-657`): the operand, its resolution,
then `loadStep` (`Spec/Inst.lean:1139`), then the value metadata. -/
theorem exec_load_eq' (ρ : Env) (t : Ty) (p : Opd) (a : Nat) (fp : FpCfg) :
    (Inst.exec ρ (.load t p a false {} none {}) [] fp : M Val) =
      (do let w ← p.eval ρ; let r ← (← w.asPtr).resolveR t.storeSize (alignOr t a)
          let v ← loadStep t r.1 r.2; ValMd.apply {} v) := by
  cases h : t.readsAddrBits <;> simp [Inst.exec, loadStep, h, LHeap.access]

theorem blockStep_load4 (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func) (lb : Label)
    (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (p : Opd) (a : Nat) (q : Ptr) (o : FVM.Orc) (s : St)
    (hA : s.accessFree = true) (hp : EvalsTo ρ p o s (.ptr (.val q))) (v : Val)
    (hR : IntReadOK s t (.val q) (alignOr t a))
    (hv : s.mem.loadU t (.val q) (alignOr t a) = .ok v) (hmd : (ValMd.apply {} v : M Val) = pure v) :
    (FVM.blockStep (instsB cfg m call f fn lb tm ρ (.load t p a false {} none {} :: rest))).run o s =
      (FVM.blockStep (instsB cfg m call f fn lb tm (ρ.push v) rest)).run o s := by
  simp only [instsB, stepI, execMemK, FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_checkLoad_free ρ t p a o s hA)]
  dsimp only
  rw [exec_tgt_load, exec_load_eq' ρ t p a cfg.fp, bind_assoc, hp]
  simp only [Val.asPtr, PPtr.resolveR, pure_bind, bind_assoc]
  rw [run_bind_ret (by rw [run_loadStep _ _ _ o s hR, hv]), run_bind_ret (by rw [hmd]; rfl)]
  simp [nosyncLate, Inst.syncAtomic?]

/-- **A load the address-capture check refuses** (`Mem.loadUB`'s `addrBarredRead`, v0.3.1
`IR/Memory/Mem.lean:1375`): at a type that reads address bits, the step stops with that refusal. -/
theorem blockStep_load4_barred (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func)
    (lb : Label) (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (p : Opd) (a : Nat) (q : Ptr) (o : FVM.Orc)
    (s : St) (hA : s.accessFree = true) (hp : EvalsTo ρ p o s (.ptr (.val q))) (e : Outcome)
    (ht : t.readsAddrBits = true) (hv : s.mem.loadUB s.addrBarSet t (.val q) (alignOr t a) = .error e) :
    (FVM.blockStep (instsB cfg m call f fn lb tm ρ (.load t p a false {} none {} :: rest))).run o s =
      .ret [] (.error e, s) := by
  simp only [instsB, stepI, execMemK, FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_checkLoad_free ρ t p a o s hA)]
  dsimp only
  rw [exec_tgt_load, exec_load_eq' ρ t p a cfg.fp, bind_assoc, hp]
  simp only [Val.asPtr, PPtr.resolveR, pure_bind, bind_assoc]
  refine FVM.SemM.run_bind_error ?_
  unfold loadStep
  rw [ite_eq_left ht, M.run_get_bind, run_memRead, hv]

omit [Who] in
/-- **A load either reads what `loadU` reads, or the address-capture check refuses it**
(`Mem.loadUB_cases`): `IntReadOK`, or a refusal `addrBarredRead` (`.unsupported`, not UB). -/
theorem intReadOK_or_barred (s : St) (t : Ty) (q : PPtr) (a : Nat) :
    IntReadOK s t q a ∨ s.mem.loadUB s.addrBarSet t q a = .error Mem.addrBarredRead :=
  (Mem.loadUB_cases s.mem s.addrBarSet t q a).imp id (·.1)

theorem blockStep_load4_err (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func) (lb : Label)
    (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (p : Opd) (a : Nat) (q : Ptr) (o : FVM.Orc) (s : St)
    (hA : s.accessFree = true) (hp : EvalsTo ρ p o s (.ptr (.val q))) (e : Outcome)
    (hv : s.mem.loadU t (.val q) (alignOr t a) = .error e) :
    (FVM.blockStep (instsB cfg m call f fn lb tm ρ (.load t p a false {} none {} :: rest))).run o s =
      .ret [] (.error e, s) := by
  simp only [instsB, stepI, execMemK, FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_checkLoad_free ρ t p a o s hA)]
  dsimp only
  rw [exec_tgt_load, exec_load_eq' ρ t p a cfg.fp, bind_assoc, hp]
  simp only [Val.asPtr, PPtr.resolveR, pure_bind, bind_assoc]
  exact FVM.SemM.run_bind_error (run_loadStep_error _ _ _ o s e hv)

theorem blockStep_load4_poison (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func)
    (lb : Label) (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (p : Opd) (a : Nat) (o : FVM.Orc) (s : St)
    (hA : s.accessFree = true) (hp : EvalsTo ρ p o s (.ptr .poison)) (e : Outcome)
    (hv : s.mem.loadU t .poison (alignOr t a) = .error e) :
    (FVM.blockStep (instsB cfg m call f fn lb tm ρ (.load t p a false {} none {} :: rest))).run o s =
      .ret [] (.error e, s) := by
  simp only [instsB, stepI, execMemK, FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_checkLoad_free ρ t p a o s hA)]
  dsimp only
  rw [exec_tgt_load, exec_load_eq' ρ t p a cfg.fp, bind_assoc, hp]
  simp only [Val.asPtr, PPtr.resolveR, pure_bind, bind_assoc]
  exact FVM.SemM.run_bind_error (run_loadStep_error _ _ _ o s e hv)

theorem exec_store4 (ρ : Env) (t : Ty) (v p : Opd) (a : Nat) (pp : PPtr) (w : Val) (fp : FpCfg) (o : FVM.Orc) (s : St)
    (hv : (v.eval ρ : M Val) = pure w) (hp : EvalsTo ρ p o s (.ptr pp))
    (hpp : pp = .poison ∨ (∃ q, pp = .val q) ∨ ∃ res sole, pp = .noprov 0 res sole) {β : Type} (k : Val → M β) :
    ((Inst.exec ρ (.store t v p a false none {}) [] fp : M Val) >>= k).run o s =
      (((fun _ => Val.unit) <$> memWrite fun mm => mm.store t pp w (alignOr t a)) >>= k).run o s := by
  simp only [Inst.exec, hv, pure_bind, bind_assoc]
  rw [hp]
  simp only [Val.asPtr, pure_bind]
  rw [resolveR_id pp _ _ hpp]
  simp [LHeap.access]

theorem blockStep_store4 (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func) (lb : Label)
    (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (v p : Opd) (a : Nat) (pp : PPtr) (w : Val) (o : FVM.Orc) (s : St)
    (hA : s.accessFree = true) (hv : (v.eval ρ : M Val) = pure w) (hp : EvalsTo ρ p o s (.ptr pp))
    (hpp : pp = .poison ∨ (∃ q, pp = .val q) ∨ ∃ res sole, pp = .noprov 0 res sole) (m' : Mem)
    (hst : s.mem.store t pp w (alignOr t a) = .ok m') :
    (FVM.blockStep (instsB cfg m call f fn lb tm ρ (.store t v p a false none {} :: rest))).run o s =
      (FVM.blockStep (instsB cfg m call f fn lb tm (ρ.push .unit) rest)).run o (s.setMem m') := by
  simp only [instsB, stepI, execMemK, FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_checkStore_free ρ t v p a o s hA)]
  dsimp only
  rw [exec_tgt_store, exec_store4 ρ t v p a pp w cfg.fp o s hv hp hpp, map_eq_pure_bind, bind_assoc,
    run_bind_ret (by rw [run_memWrite, hst])]
  simp [poisonInits, nosyncLate, Inst.syncAtomic?]

theorem blockStep_store4_err (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func) (lb : Label)
    (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (v p : Opd) (a : Nat) (pp : PPtr) (w : Val) (o : FVM.Orc) (s : St)
    (hA : s.accessFree = true) (hv : (v.eval ρ : M Val) = pure w) (hp : EvalsTo ρ p o s (.ptr pp))
    (hpp : pp = .poison ∨ (∃ q, pp = .val q) ∨ ∃ res sole, pp = .noprov 0 res sole) (e : Outcome)
    (hst : s.mem.store t pp w (alignOr t a) = .error e) :
    (FVM.blockStep (instsB cfg m call f fn lb tm ρ (.store t v p a false none {} :: rest))).run o s =
      .ret [] (.error e, s) := by
  simp only [instsB, stepI, execMemK, FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_checkStore_free ρ t v p a o s hA)]
  dsimp only
  rw [exec_tgt_store, exec_store4 ρ t v p a pp w cfg.fp o s hv hp hpp, map_eq_pure_bind, bind_assoc]
  exact FVM.SemM.run_bind_error (by rw [run_memWrite, hst])

theorem blockStep_gep4 (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func) (lb : Label)
    (tm : Term) (ρ : Env) (rest : List Inst) (fl : GepFlags) (t : Ty) (p : Opd) (is : List (Nat × Opd))
    (w : PPtr) (js : List ((w : Nat) × PVal w)) (o : FVM.Orc) (s : St)
    (hp : EvalsTo ρ p o s (.ptr w))
    (his : (is.mapM (fun (x : Nat × Opd) => do
        return (⟨x.1, ← (← x.2.eval ρ).asInt x.1⟩ : (w : Nat) × PVal w)) : M _) = pure js) :
    (FVM.blockStep (instsB cfg m call f fn lb tm ρ (.gep fl t p is 0 :: rest))).run o s =
      match Equiv.Ops.runMG o (gep fl t w js 0) s with
      | .ok q => (FVM.blockStep (instsB cfg m call f fn lb tm (ρ.push (.ptr q)) rest)).run o s
      | .error e => .ret [] (.error e, s) := by
  simp only [instsB, stepI, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
  simp only [Inst.exec, bind_assoc]
  rw [hp]
  simp only [his, pure_bind, Val.asPtr]
  rw [FVM.SemM.run_bind, run_inert (inert_gep fl t w js 0) o s]
  cases Equiv.Ops.runMG o (gep fl t w js 0) s with
  | ok q => simp [FVM.T.ret_bind]
  | error e => simp [FVM.T.ret_bind]

end LSide

/-! ### The address operand (`addr_opd4`) -/

/-- **An allocation's pointer of F4** (the address cases of `addr_opd4`): a live stack, heap or
global pointer (`LivePtr4` without its empty-provenance case). -/
def LivePtrB (μ : MemMap) (m : LLVM2Lean.IR.Mem) (p : Equiv.Bridge.VPtr) : Prop :=
  LiveStackPtr μ m p ∨ Equiv.Sim.LocalsLive4.HeapPtr μ m p ∨ Equiv.Sim.LocalsLive4.GlobalPtr μ m p

omit [Who] in
theorem LivePtrB.meta {μ : MemMap} {m : LLVM2Lean.IR.Mem} {addr : Z} {aid : N}
    {b : LLVM2Lean.IR.BlockId} {base : Z} (h : LivePtrB μ m (addr, some [aid]))
    (hι : μ.ι.blockOf aid = some (b, base)) :
    ∃ k, m.meta? b = some k ∧ ∀ o, μ.pad b o = false := by
  rcases h with ⟨a0, aid0, b0, base0, k, heq, hι0, hk, -, -, -, -, hp⟩ |
      ⟨a0, aid0, b0, base0, k, -, heq, hι0, hk, -, hp⟩ | ⟨a0, aid0, b0, base0, k, heq, hι0, hk, -, -, -, hp⟩ <;>
  · simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [hι] at hι0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hι0)
    exact ⟨k, hk, hp⟩

omit [Who] in
theorem LivePtrB.shape {μ : MemMap} {m : LLVM2Lean.IR.Mem} {p : Equiv.Bridge.VPtr}
    (h : LivePtrB μ m p) :
    ∃ addr aid b base, p = (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) := by
  rcases h with ⟨a0, aid0, b0, base0, k, heq, hι0, -⟩ |
      ⟨a0, aid0, b0, base0, k, -, heq, hι0, -⟩ | ⟨a0, aid0, b0, base0, k, heq, hι0, -⟩ <;>
  exact ⟨_, _, _, _, heq, hι0⟩

omit [Who] in
theorem LivePtrB.readdr {μ : MemMap} {m : LLVM2Lean.IR.Mem} {addr addr' : Z} {aid : N}
    (h : LivePtrB μ m (addr, some [aid])) : LivePtrB μ m (addr', some [aid]) := by
  rcases h with h | ⟨a0, aid0, b, base, k, fam, heq, rest⟩ | ⟨a0, aid0, b, base, k, heq, rest⟩
  · exact .inl h.readdr
  · simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact .inr (.inl ⟨addr', aid, b, base, k, fam, rfl, rest⟩)
  · simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact .inr (.inr ⟨addr', aid, b, base, k, rfl, rest⟩)

omit [Who] in
theorem LivePtrB.live4 {μ : MemMap} {m : LLVM2Lean.IR.Mem} {p : Equiv.Bridge.VPtr}
    (h : LivePtrB μ m p) : Equiv.Sim.LocalsLive4.LivePtr4 μ m p :=
  h.elim .inl fun h => .inr (h.elim .inl fun h => .inr (.inl h))

/-- The three address cases of `addr_opd4` (`InstrF3LoadGep.AddrCase` with `LivePtrB`). -/
def AddrCase4 (μ : MemMap) (m : LLVM2Lean.IR.Mem) (a : dvalue) (w : LLVM2Lean.IR.PPtr) : Prop :=
  (a = .DVALUE_Base .DVALUE_Poison ∧ w = .poison) ∨
  (∃ addr : Z, a = Equiv.Ops.vptr (addr, some []) ∧ w = .val ⟨0, BitVec.ofInt 64 addr.toInt, []⟩) ∨
  ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z),
    a = Equiv.Ops.vptr (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧
    w = .val (Equiv.Ops.blockPtr b addr base) ∧ LivePtrB μ m (addr, some [aid])

/-- **The address operand of an F4 access** (`addr_opd3` with `@g`): an F4 atom at `ptr` that is
not `argv` evaluates (`EvalsTo`; `@g` through `s.addrs.globals`) to poison, to `null`, or to a live
stack, heap or global pointer; for the last, `NoFrag4` puts no fragment in its block. -/
theorem addr_opd4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {e : exp dtyp} {p : LLVM2Lean.IR.Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    (ha : atomD4 e = true)
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok ()) :
    ∃ (a : dvalue) (w : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some a ∧
      EvalsTo ρ p o s (.ptr w) ∧ AddrCase4 μ s.mem a w ∧
      ∀ addr aid b base, a = Equiv.Ops.vptr (addr, some [aid]) → μ.ι.blockOf aid = some (b, base) →
        NoFrag4 μ s ex l → ∀ off q j as, s.mem.byteAt b off ≠ .frag q j as := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
    have htt : t' = .ptr 0 := by
      simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
      have hc' : t' = .ptr 0 ∧ (LLVM2Lean.IR.Ty.ptr 0).sized = true := by
        simpa [LLVM2Lean.IR.req] using hc
      exact hc'.1
    subst htt
    obtain rfl := TyRel.inj ht' .ptr
    have hex : ex ≠ some x := fun h => hxa x h rfl
    have hav : Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer))
        (.EXP_Ident (.ID_Local x)) = some dv := by
      simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hl]
    have hev : EvalsTo ρ (.loc lvl) o s w := EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ)
    cases hv with
    | ptr q w hq =>
      have hnf : ∀ addr aid b base, Equiv.Ops.vptr q = Equiv.Ops.vptr (addr, some [aid]) →
          μ.ι.blockOf aid = some (b, base) → NoFrag4 μ s ex l →
          ∀ off q' j as, s.mem.byteAt b off ≠ .frag q' j as := by
        intro addr aid b base hq' hb hN off q' j as hf
        cases hq'
        exact (hN b off q' j as hf).2 x _ hl hex _ .base addr aid base rfl hb
      have hfin : LivePtrB μ s.mem q → ∃ (a : dvalue) (w' : LLVM2Lean.IR.PPtr),
          Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer))
            (.EXP_Ident (.ID_Local x)) = some a ∧
          EvalsTo ρ (.loc lvl) o s (.ptr w') ∧ AddrCase4 μ s.mem a w' ∧
          ∀ addr aid b base, a = Equiv.Ops.vptr (addr, some [aid]) → μ.ι.blockOf aid = some (b, base) →
            NoFrag4 μ s ex l → ∀ off q j as, s.mem.byteAt b off ≠ .frag q j as := by
        intro hlv
        obtain ⟨addr, aid, b, base, rfl, hb⟩ := hlv.shape
        cases hq with
        | alloc _ _ b' base' hb' =>
          rw [hb] at hb'; cases hb'
          exact ⟨_, _, hav, hev, .inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩), hnf⟩
      rcases hL.1 x _ hl hex q .base with hlive | hlive | hlive | hq0
      · exact hfin (.inl hlive)
      · exact hfin (.inr (.inl hlive))
      · exact hfin (.inr (.inr hlive))
      · obtain ⟨addr, pr⟩ := q
        simp only at hq0; subst hq0
        cases hq with
        | nullBlock => exact ⟨_, _, hav, hev, .inr (.inl ⟨addr, rfl, rfl⟩), hnf⟩
        | noprovNil _ res sole _ =>
          exfalso
          have := hL.2 _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ))
          simp [Equiv.Whole.RelF3.valNoprov] at this
    | poison _ t hty =>
      cases hty
      exact ⟨_, _, hav, EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ), .inl ⟨rfl, rfl⟩,
        fun _ _ _ _ h => by cases h⟩
  | const hK =>
    cases hK with
    | undef ht =>
      cases ht
      exact ⟨_, _, by simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2,
          atomVal, poison_of_dtyp, dtyp_is_empty],
        EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl), .inl ⟨rfl, rfl⟩,
        fun _ _ _ _ h => by cases h⟩
    | poison ht =>
      cases ht
      exact ⟨_, _, by simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2,
          atomVal, poison_of_dtyp, dtyp_is_empty],
        EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl), .inl ⟨rfl, rfl⟩,
        fun _ _ _ _ h => by cases h⟩
    | zero ht hz =>
      cases ht
      cases hz with
      | zero =>
        exact ⟨_, _, by
          simp only [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2]
          rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
          simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl,
          EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
          .inr (.inl ⟨0, rfl, rfl⟩), fun _ _ _ _ h => by cases h⟩
      | null =>
        exact ⟨_, _, by
          simp only [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2]
          rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
          simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl,
          EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
          .inr (.inl ⟨0, rfl, rfl⟩), fun _ _ _ _ h => by cases h⟩
    | null =>
      exact ⟨_, _, rfl, EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
        .inr (.inl ⟨0, rfl, rfl⟩), fun _ _ _ _ h => by cases h⟩
    | func hf hn =>
      obtain ⟨g, hg⟩ := hgo rfl _ (.func hf hn)
      cases hg
    | decl hd hn hi =>
      obtain ⟨g, hg⟩ := hgo rfl _ (.decl hd hn hi)
      cases hg
    | global hg hn =>
      rename_i g gl
      subst hn
      obtain ⟨pv, pl, hlk, hgl, hr, hGP⟩ := hG g gl hg
      have hlv : LivePtrB μ s.mem pv := .inr (.inr hGP)
      obtain ⟨addr, aid, b, base, rfl, hb⟩ := hlv.shape
      cases hr with
      | alloc _ _ b' base' hb' =>
        rw [hb] at hb'; cases hb'
        refine ⟨_, _, hlk, run_eval_global ρ g _ o s hgl,
          .inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩), ?_⟩
        intro addr' aid' b' base' heq hb' hN off q j as hf
        cases heq
        rw [hb] at hb'; cases hb'
        exact (hN b off q j as hf).1 g _ hgl rfl

omit [Who] in
/-- **Where an F4 address operand's allocation comes from** (`CodeFrag4`'s leaf clause for `gep`): an
atom at `ptr` that is not `argv` and evaluates to an allocation's pointer is a local other than `ex`
holding it, or `@g` for a global variable `g` of `m`, whose LLVM2Lean address (`GlobalsLive4`) is
on the allocation's block. -/
theorem addr_leaf4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {l : local_env} {s : St}
    {e : exp dtyp} {p : LLVM2Lean.IR.Opd} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    {ex : Option local_id} (hxa : NotArgv ex e) (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    {addr : Z} {aid : N}
    (hav : Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e =
      some (Equiv.Ops.vptr (addr, some [aid]))) :
    (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
    (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
      m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
      μ.ι.blockOf aid = some (pl.blk, base)) := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    refine .inl ⟨x, _, addr, ?_, fun h => hxa x h rfl, .base⟩
    simpa [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal] using hav
  | const hK =>
    cases hK with
    | undef ht =>
      cases ht
      simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal,
        poison_of_dtyp, dtyp_is_empty] at hav
    | poison ht =>
      cases ht
      simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal,
        poison_of_dtyp, dtyp_is_empty] at hav
    | zero ht hz =>
      cases ht
      simp only [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2] at hav
      rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp] at hav
      simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base] at hav
      change some (DVALUE_Base (DVALUE_Pointer Vellvm.Semantics.Interfaces.Pointer.null)) = _ at hav
      simp [Vellvm.Semantics.Interfaces.Pointer.null, Vellvm.Semantics.Interfaces.Provenance.nil_prov,
        Equiv.Ops.vptr] at hav
      exact absurd (congrArg Prod.snd hav) (fun h => by cases h)
    | null =>
      simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Vellvm.Semantics.Interfaces.Pointer.null,
        Vellvm.Semantics.Interfaces.Provenance.nil_prov] at hav
      exact absurd (congrArg Prod.snd hav) (fun h => by cases h)
    | func hf hn =>
      obtain ⟨g, hg⟩ := hgo rfl _ (.func hf hn)
      cases hg
    | decl hd hn hi =>
      obtain ⟨g, hg⟩ := hgo rfl _ (.decl hd hn hi)
      cases hg
    | global hg hn =>
      rename_i g gl
      subst hn
      obtain ⟨pv, pl, hlk, hgl, hr, -⟩ := hG g gl hg
      simp only [Equiv.Sim.LocalsLive4.atomVal4] at hav
      rw [hlk] at hav
      simp only [Option.some.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at hav
      subst hav
      cases hr with
      | alloc _ _ b base hb => exact .inr ⟨g, gl, _, base, hg, hgl, hb⟩

/-! ### The all-callee forms (walk_step4)

`CodeSim4` states LLVM2Lean's block step only for the callees of `DeclCallOk`, which the library call
sites need. The instructions of this file do not call, so their block step holds for every callee,
as `CodeSim3`'s does. `R_F4`'s `MidBlockF4` and `walk_step4` quantify over every callee
(`∀ X, cl.run X = …`), so `RelF4Walk.walk_step4_instr'` uses these forms; `CodeSim4A.to4` gives
`CodeSim4`. -/

/-- **What an F4 code step does to fragments and pointer leaves** (`CodeOk4A`'s last conjunct):
the facts `NoFrag4Code.noFrag4_step` needs to carry `RelF4.InvF4`'s `NoFrag4` and `CalleeKeep4`
conjuncts across the step (`RelF4Walk.noFrag4_ok4`/`calleeKeep4_ok4`), which the rest of `CodeOk4A`
does not record.

* no new fragment byte (`NoFrag4Code.NoNewFrag s.mem s'.mem`, inline since `NoFrag4Code` imports
  this file): F4 stores only at `memTyD` types, and `alloca`'s bytes are poison;
* a newly mapped allocation's block has no fragment byte before the step (`alloca`'s fresh block);
* each pointer leaf of a local of `l'` other than `ex` is a leaf of an old local other than `ex`, the
  allocation of a global variable `g` of `m` (at its LLVM2Lean address `s.addrs.globals[g]`), or an
  allocation on a stack block of `s'`, or an allocation `μ` does not map (`malloc`'s fresh heap
  block; the second clause makes its block fragment-free) (`NoFrag4Code.LeafOk`, with the global
  named in `m`). -/
def CodeFrag4 (m : Module) (μ μ' : MemMap) (s s' : St) (ex : Option local_id)
    (l l' : local_env) : Prop :=
  (∀ b o q j as, s'.mem.byteAt b o = .frag q j as → s.mem.byteAt b o = .frag q j as) ∧
  (∀ aid e, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some e →
    ∀ o q j as, s.mem.byteAt e.1 o ≠ .frag q j as) ∧
  ∀ x v, Maps.lookup x l' = some v → ex ≠ some x → ∀ addr aid, PtrIn (addr, some [aid]) v →
    (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
    (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
      m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
      μ'.ι.blockOf aid = some (pl.blk, base)) ∨
    (∀ b base, μ'.ι.blockOf aid = some (b, base) →
      ∃ k, s'.mem.meta? b = some k ∧ k.kind = .stack) ∨
    μ.ι.blockOf aid = none

/-- `CodeFrag4` of a step that changes neither memory nor map and adds no pointer leaf. -/
theorem CodeFrag4.refl {m : Module} {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env} :
    CodeFrag4 m μ μ s s ex l l :=
  ⟨fun _ _ _ _ _ h => h, (fun _ _ h1 h2 => by rw [h1] at h2; cases h2),
    fun x v hx hex addr aid hp => .inl ⟨x, v, addr, hx, hex, hp⟩⟩

/-- `CodeFrag4` of a step that adds one local `x` (memory and map unchanged), whose leaves are
an old local's, a global's or none. -/
theorem CodeFrag4.add {m : Module} {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {x : local_id} {v : dvalue}
    (hv : ex ≠ some x → ∀ addr aid, PtrIn (addr, some [aid]) v →
      (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
      (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
        m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
        μ.ι.blockOf aid = some (pl.blk, base))) :
    CodeFrag4 m μ μ s s ex l (Maps.add x v l) := by
  refine ⟨fun _ _ _ _ _ h => h, (fun _ _ h1 h2 => by rw [h1] at h2; cases h2), ?_⟩
  intro y u hy hey addr aid hu
  rw [Equiv.Sim.RMLaw.lookup_add] at hy
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true] at hy
    cases hy
    exact (hv hey addr aid hu).elim .inl (fun h => .inr (.inl h))
  · simp only [hxy, ite_false] at hy
    exact .inl ⟨y, u, addr, hy, hey, hu⟩

/-- `CodeFrag4` of a write of fragment-free bytes (`store` at a `memTyD` type): locals and map
unchanged. -/
theorem CodeFrag4.write {m : Module} {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    (b0 : LLVM2Lean.IR.BlockId) (o0 : Nat) (bs : List LLVM2Lean.IR.Byte)
    (hbs : ∀ x ∈ bs, ∀ q j as, x ≠ .frag q j as) :
    CodeFrag4 m μ μ s (s.setMem (s.mem.writeBytes b0 o0 bs)) ex l l :=
  ⟨fun b o q j as h => Equiv.Ops.writeBytes_noFrag s.mem b0 o0 bs hbs b o q j as h,
    (fun _ _ h1 h2 => by rw [h1] at h2; cases h2),
    fun x v hx hex addr aid hp => .inl ⟨x, v, addr, hx, hex, hp⟩⟩

/-- `CodeOk4` with LLVM2Lean's block step for every callee (`CodeOk3`'s last conjunct), and the
step's fragment and leaf facts (`CodeFrag4`). It keeps F3's `AllocaNew`/`CodeKeep` (the non-call
steps add no heap block and free none); `to4` lifts them to `CodeOk4`'s `AllocaNew4`/`CodeKeep4`
with `.of3`. -/
abbrev CodeOk4A (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (μ : MemMap) (sc : Equiv.Corr.Scope) (Γ : Ctx) (ex : Option local_id) (l : local_env) (ρ : Env)
    (σ : VState) (s : St) (pre : code dtyp) (isp : List Inst)
    (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St) : Prop :=
  μ.Le μ' ∧
  EnvRel μ'.ι (sc ++ codeSlots pre) (Γ ++ (isp.map Inst.resultTy).toArray) l' ρ' ∧
  MemF3 μ' σ' s'.mem ∧ LocalsLive4 μ' s'.mem ex l' ρ' ∧ AllocaNew μ μ' s'.mem pre l' ∧
  AllocaFresh μ pre l' ∧
  CodeKeep s.mem s'.mem pre l l' ∧ VFrameStep σ σ' ∧ LFrameStep s s' ∧
  (∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
    st.1 = σ → locals st = l → globals st = genv →
    TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (r.run (kv ()) (withLocals (σ', st.2) l'))) ∧
  (∀ (call : LLVM2Lean.IR.CallTarget → M Ret) (t : LLVM2Lean.IR.Term) (rest : List Inst),
    (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
      (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ' rest)).run o s') ∧
  CodeFrag4 m μ μ' s s' ex l l'

/-- `CodeSim4` with the ok and UB alternatives' block steps for every callee. -/
def CodeSim4A (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (μ : MemMap) (sc : Equiv.Corr.Scope) (Γ : Ctx) (ex : Option local_id) (l : local_env) (ρ : Env)
    (σ : VState) (s : St) (pre : code dtyp) (isp : List Inst) : Prop :=
  (∃ (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St),
    CodeOk4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s') ∨
  (∃ (msg : string) (why : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), MemUbLaw r → IntrUbLaw r → ∀ (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
      st.1 = σ → locals st = l → globals st = genv →
      TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (raiseUB msg)) ∧
    ∀ (call : LLVM2Lean.IR.CallTarget → M Ret) (t : LLVM2Lean.IR.Term) (rest : List Inst),
      (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s = .ret [] (.error (.ub why), s')) ∨
  (∃ (pre1 post : code dtyp) (vi : (instr_id × instr dtyp) × Equiv.Corr.VMd) (isp1 isp2 : List Inst)
      (μ1 : MemMap) (l1 : local_env) (ρ1 : Env) (σ1 : VState) (s1 : St),
    pre = pre1 ++ vi :: post ∧ isp = isp1 ++ isp2 ∧ isp1.length = pre1.length ∧
    CodeOk4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre1 isp1 μ1 l1 ρ1 σ1 s1 ∧
    (pre1 = [] → μ1 = μ ∧ l1 = l ∧ ρ1 = ρ ∧ σ1 = σ ∧ s1 = s) ∧
    ExcusedI4 genv μ1 σ1 s1.mem l1 vi)

theorem CodeOk4A.to4 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {pre : code dtyp} {isp : List Inst}
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : VState} {s' : St}
    (h : CodeOk4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s') :
    CodeOk4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s' :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩ := h
  ⟨h1, h2, h3, h4, AllocaNew4.of3 h5, h6, CodeKeep4.of3 h7, h8, h9, h10,
    fun call _ t rest => h11 call t rest⟩

theorem CodeSim4A.to4 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {pre : code dtyp} {isp : List Inst}
    (h : CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp := by
  rcases h with ⟨μ', l', ρ', σ', s', h⟩ | ⟨msg, why, s', hV, hL⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, h1, h2, h3, h4, h5, h6⟩
  · exact .inl ⟨μ', l', ρ', σ', s', h.to4⟩
  · exact .inr (.inl ⟨msg, why, s', hV, fun call _ t rest => hL call t rest⟩)
  · exact .inr (.inr ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, h1, h2, h3, h4.to4, h5, h6⟩)

/-! ### The empty code and the excused instruction -/

/-- The empty code: the ok case at the input state (`CodeOk3.refl`). -/
theorem CodeOk4A.refl {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem)
    (hL : LocalsLive4 μ s.mem ex l ρ) (hfr : s.mem.frames ≠ []) :
    CodeOk4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s [] [] μ l ρ σ s := by
  refine ⟨MemMap.Le.refl _, by simpa [codeSlots] using hE, hM, hL,
    AllocaNew.refl _ _ _ _, AllocaFresh.of_none (fun _ _ _ _ h => by cases h), CodeKeep.refl _ _ _,
    fun fs f h => ⟨f, h⟩, LFrameStep.refl hfr, fun r va kv st h1 h2 _ => ?_, fun _ _ _ => rfl,
    CodeFrag4.refl⟩
  rw [denote_code_nil, bind_ret_l]
  have : withLocals (σ, st.2) l = st := by subst h1 h2; exact withLocals_locals st
  rw [this]; exact TauTo.refl _

/-- **An F4 access excused at the input state** (`excused_rest_here` with `ExcusedRest4`). -/
theorem excused4A_here {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {isp : List Inst}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem)
    (hL : LocalsLive4 μ s.mem ex l ρ) (hfr : s.mem.frames ≠ [])
    (h : Equiv.Sim.LocalsLive4.ExcusedRest4 genv μ s.mem l vi) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s [vi] isp :=
  .inr (.inr ⟨[], [], vi, [], isp, μ, l, ρ, σ, s, rfl, rfl, rfl, CodeOk4A.refl hE hM hL hfr,
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, .inr (.inr (.inl h))⟩)

theorem CodeOk4.refl {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem)
    (hL : LocalsLive4 μ s.mem ex l ρ) (hfr : s.mem.frames ≠ []) :
    CodeOk4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s [] [] μ l ρ σ s :=
  (CodeOk4A.refl hE hM hL hfr).to4

theorem excused4_here {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {isp : List Inst}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem)
    (hL : LocalsLive4 μ s.mem ex l ρ) (hfr : s.mem.frames ≠ [])
    (h : Equiv.Sim.LocalsLive4.ExcusedRest4 genv μ s.mem l vi) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s [vi] isp :=
  (excused4A_here hE hM hL hfr h).to4

omit [Who] in
/-- **The core of F4's `load`** (`load_core3` for any block kind): through an allocation's pointer
whose block has no padding and no pointer fragment, an access `BlockExcused` does not excuse is
`load_agree_leaves`' strict agreement. -/
theorem load_core4 {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta} {al : Nat}
    (hM : MemF3 μ σ m) (ht : TyRel dt t) (hd : Equiv.Corr.memTyD dt = true) (hs : t.sized = true)
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k)
    (hpad : ∀ o, μ.pad b o = false)
    (hnf : ∀ off q j as, m.byteAt b off ≠ .frag q j as)
    (hx : ¬ BlockExcused μ aid k (addr.toInt - base.toInt)
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat al false) :
    Equiv.Ops.MemResultRel.Strict (fun (s', v) (w, m') => s' = σ ∧ m' = m ∧ Equiv.Bridge.ValRel μ.ι dt v w)
      (Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ)
      ((LLVM2Lean.IR.Mem.loadU m t (.val (Equiv.Ops.blockPtr b addr base)) al).map (·, m)) := by
  obtain ⟨hle, hstor⟩ := layEq_of ht hd hs
  rw [hle.1] at hx
  obtain ⟨hoff, hpos, hacc⟩ := accessOk_of_not_blockExcused hk hx
  refine Equiv.Ops.load_agree_leaves μ σ m hM.inv.rel dt t (layAgree_of ht hd hs)
    (loadLeaves_of_memTyD hd) (psnTy_of_memTyD ht hd) hstor hpos addr aid b base hι hoff al hacc
    (fun _ _ => hpad _) ?_
  intro p i as hm
  simp only [LLVM2Lean.IR.Mem.readBytes, List.mem_map, List.mem_range] at hm
  obtain ⟨j, -, hj⟩ := hm
  exact hnf _ p i as hj

/-- **`load` at F4**: `load_sim3'` with heap and global addresses. The address
operand is poison, empty-provenance, a live stack, heap or global pointer (`LocalsLive4`, or `@g`
through `GlobalsLive4`). An access `AccessExcused`/`VAlignFails`/zero-size excuses is alternative 3
(`ExcusedRest` for a local or `null`, `ExcusedRest4` for `@g`); through a `freed` heap block it is
UB on both sides; otherwise `load_core3`'s agreement. -/
theorem load_sim4A {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {dt : dtyp} {e : exp dtyp}
    {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : InstRel m sc (.IId x) (.INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns) md i)
    (hF : Equiv.Corr.memTyD dt = true ∧ atomD4 e = true ∧ Equiv.Corr.accessAnnOkD anns = true)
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
  obtain ⟨hlay, hst⟩ := layEq_of ht hok.1 hsz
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
    have hcore := load_core4 hM ht hok.1 hsz hι hk hpad (hnfa addr aid b base rfl hι hNF) hnbe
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
        · exact hL.add (fun _ p hp => (noPtrIn_of hp hval hok.1).elim) (valNoprov_of_memTyD hval hok.1)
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
            (apply_empty v (noPtrTop_of hval hok.1))
          rw [hao]
          refine Equiv.Sim.InstrF3.intReadOK_of_noFrag fun p' i as hm => ?_
          simp only [LLVM2Lean.IR.Mem.readBytes, List.mem_map, List.mem_range] at hm
          obtain ⟨j, -, hj⟩ := hm
          exact hnfa addr aid b base rfl hι hNF _ p' i as hj
        · exact CodeFrag4.add (fun _ _ _ hp => (noPtrIn_of hp hval hok.1).elim)

/-- **`store` at F4**: `store_sim3` with heap and global addresses. The stored
value is an F3 atom of a memory type (no pointer at F4, `memTyOk 4`). A store to a `constant`
global is `BlockExcused`'s read-only disjunct (D-0008), excused. -/
theorem store_sim4A {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {n : int_ast} {dt : dtyp} {v e : exp dtyp}
    {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : InstRel m sc (.IVoid n)
      (.INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns) md i)
    (hF : Equiv.Corr.memTyD dt = true ∧ Equiv.Corr.atomD3 v = true ∧ atomD4 e = true ∧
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
  have hav2 := atomD2_of_opdRel3 hvo hd hav
  obtain ⟨dv, w, hdv, hwv, hvr⟩ := Equiv.Sim.InstrF2.opd_sim2 (H := LLVM2Lean.IR.Mem) hE hvo hav2 (memTyD_tyD2 _ hd) ht hcv
  have hdv3 : atomVal3 l (some dt) v = some dv := by
    cases v with
    | EXP_Null =>
      exfalso; cases hvo with
      | const hK => cases hK; simp [Equiv.Corr.memTyD] at hd
    | _ => rw [atomVal3]; exact hdv; intro h; cases h
  obtain ⟨av, pp, hav3, hpe, hcase, -⟩ := addr_opd4 o hE hp hae hL hxa hG hgo hcp
  by_cases hex : Equiv.Sim.LocalsLive4.ExcusedRest4 genv μ s.mem l
      ((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md)
  · exact excused4A_here hE hM hL hfr hex
  simp only [Equiv.Sim.LocalsLive4.ExcusedRest4, not_exists, not_and, not_or] at hex
  have hex' := hex av (by simpa [Equiv.Ops.ptrT] using hav3)
  obtain ⟨hsz0, hAE, hVA⟩ := hex'
  have hsz : t.sized = true := hsh.1
  obtain ⟨hlay, hstor⟩ := layEq_of ht hd hsz
  obtain ⟨hla, hbv⟩ := layAgree_ofS ht hd hsz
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
      atomVal3 (locals st) (some dt) v = some dv ∧
      Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some (.DTYPE_Base .DTYPE_Pointer)) e =
        some av := fun st h h' => by
    rw [h, h']; exact ⟨hdv3, hav3⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hι, rfl, hlive⟩
  · -- a poison address: UB on both sides
    refine .inr (.inl ⟨storePoisonMsg md, "memory access through a poison pointer", s, ?_, ?_⟩)
    · intro T O r hU _hI va kv st h1 h2 h3
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      exact VRun4_store_poison r n dt v e anns md va (fun _ => kv ()) st dv (hloc st h2 h3).1 (hloc st h2 h3).2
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
        exact VRun4_store_misaligned r n dt v e anns md va (fun _ => kv ()) st dv _ _ (hloc st h2 h3).1 (hloc st h2 h3).2 halub
      · intro call tm rest
        simp only [List.singleton_append]
        exact blockStep_store4_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe (.inr (.inl ⟨_, rfl⟩)) _
          (by simp [LLVM2Lean.IR.Mem.store, LLVM2Lean.IR.Mem.deref, hstor, hadm, LLVM2Lean.IR.Mem.check]; rfl)
    obtain ⟨msg, hm⟩ := store_noprov_ub dt σ dv vbs addr hdvb hM.inv.rel hvbs
    refine .inr (.inl ⟨msg, "null pointer dereference", s, ?_, ?_⟩)
    · intro T O r hU _hI va kv st h1 h2 h3
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      exact VRun4_store_ub r n dt v e anns md va (fun _ => kv ()) st dv _ msg (hloc st h2 h3).1 (hloc st h2 h3).2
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
          exact VRun4_store_ub r n dt v e anns md va (fun _ => kv ()) st dv _ msg (hloc st h2 h3).1 (hloc st h2 h3).2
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
        addr aid b base hι hoff (fun _ _ => Equiv.Ops.WriteCanon.of_noFrag (encode_noFrag_of_memTyD ht hd w)) hr hLs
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
            (Equiv.Ops.writeBytes_noFrag s.mem _ _ _ (encode_noFrag_of_memTyD ht hd w) b0 o0 q0 j0 as0 h),
          fun b0 o0 hp0 => by simpa using hM.padG b0 o0 hp0⟩,
        (hL.push (by simp [Equiv.Whole.RelF3.valNoprov])).mono (MemMap.Le.refl _)
          (Equiv.Sim.LocalsLive4.MetaKeep4.of_eq fun b0 k0 hk0 => by simpa using hk0)
          (fun fr0 h0 b0 hb0 => ⟨fr0, by simpa using h0, hb0⟩),
        AllocaNew.refl _ _ _ _, AllocaFresh.single (fun _ _ h => by cases h),
        CodeKeep.same (fun b0 k0 hk0 => by simpa using hk0)
          (fun fr0 h0 b0 hb0 => ⟨fr0, by simpa using h0, hb0⟩)
          (fun fr0 h0 b0 hb0 => ⟨fr0, by simpa using h0, hb0⟩),
        fun fs f0 h => ⟨f0, by rw [hz.1, h]⟩, ⟨⟨fr, fr, frs, hfrs, by simpa using hfrs⟩, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_,
        CodeFrag4.write _ _ _ (encode_noFrag_of_memTyD ht hd w)⟩
      · simpa [codeSlots, slotOf, Inst.resultTy] using EnvRel.push_none (t := .void) (w := .unit) hE
      · intro T O r va kv st h1 h2 h3
        rw [denote_code_cons, bind_bind]
        simp only [denote_code_nil, bind_ret_l]
        have hwl : withLocals (σ', st.2) l = (σ', st.2) := by subst h2; exact withLocals_locals _
        rw [hwl]
        exact VRun4_store_ok r n dt v e anns md va (fun _ => kv ()) st dv _ σ' (hloc st h2 h3).1 (hloc st h2 h3).2
          hnp (hal' (by intro p hp h; cases hp; cases h)) (by rw [h1]; exact hr)
      · intro call tm rest
        simp only [List.singleton_append]
        exact blockStep_store4 cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe
          (.inr (.inl ⟨_, rfl⟩)) _ (by rw [hao]; exact hLs)

section GB4
open Vellvm.Semantics.Operations.Gep (eval_gep gep_steps gep_offset)
open LLVM2Lean.IR (PPtr PVal Outcome)

omit [Who] in
/-- The pointer leaves of `gep`'s value are `LivePtr4`: of the base's kind (`LivePtrB.readdr`) or
with empty provenance (`gep_ptrIn` with `AddrCase4`). -/
theorem gep_ptrIn4 {μ : MemMap} {m : LLVM2Lean.IR.Mem} {fl : gep_flags} {dt : dtyp} {a : dvalue}
    {w : PPtr} {vs : List dvalue} {v : dvalue} (hc : AddrCase4 μ m a w)
    (h : Vellvm.Semantics.Operations.Gep.eval_gep fl dt a vs = .raise_ret v) :
    ∀ p, PtrIn p v → Equiv.Sim.LocalsLive4.LivePtr4 μ m p := by
  intro p hp
  rcases hc with ⟨rfl, -⟩ | ⟨addr, rfl, -⟩ | ⟨addr, aid, b, base, rfl, -, -, hlive⟩
  · simp only [eval_gep] at h; cases h; cases hp
  · rcases Equiv.Sim.InstrF3.eval_gep_prov h with rfl | ⟨a', rfl⟩
    · cases hp
    · cases hp; exact .inr (.inr (.inr rfl))
  · rcases Equiv.Sim.InstrF3.eval_gep_prov h with rfl | ⟨a', rfl⟩
    · cases hp
    · cases hp; exact hlive.readdr.live4


/-- **The core of F4's `getelementptr`** (`gep_core3` with `AddrCase4`): on an address of `addr_opd4` and indices both sides
walk (`GepOk`), a `gep` `GepExcused` does not excuse gives related results (`ResultRel.Strict`),
and LLVM2Lean's pointer is never provenance-free. -/
theorem gep_core4 {μ : MemMap} {σ : VState} {s : St} {fl : gep_flags} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {a : dvalue} {w : PPtr} {vs : List dvalue} {js : List ((w : Nat) × PVal w)} (o : Orc)
    (hM : MemF3 μ σ s.mem) (hlay : Equiv.Ops.LayoutAgree dt t)
    (hidx : LLVM2Lean.IR.ListRel Equiv.Ops.GepIdxRel vs js) (hok : Equiv.Ops.GepOk dt vs)
    (hd : Equiv.Corr.memTyD dt = true)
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
        · refine absurd (termsE_zero (Equiv.Corr.tyRel_memTyL (Equiv.Bridge.toTy?_sound hlay.1) hd) hts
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

end GB4

/-- **`getelementptr` at F4**: `gep_sim3'` with heap and global bases. The result's
pointer leaves are `LivePtr4` of the base's kind (a `gep` keeps the provenance), so the ok case
keeps `LocalsLive4`; `GepExcused` (with `ExcusedRest4` for `@g`) is alternative 3. -/
theorem gep_sim4A {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {fl : gep_flags} {dt : dtyp} {e : exp dtyp}
    {idxs : List (dtyp × exp dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs) i)
    (hF : Equiv.Corr.memTyD dt = true ∧ atomD4 e = true ∧ idxs.isEmpty = false ∧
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
  have hok : Equiv.Corr.memTyD dt = true ∧ atomD4 e = true ∧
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
  have hlay := layAgree_of ht hok.1 hsh'.1
  obtain ⟨av, w, hav, hpw, hcase, -⟩ := addr_opd4 o hE hO hok.2.1 hL hxa hG hgo hc
  obtain ⟨vs, js, hvs, hjs, hidx⟩ := gep_idxs3 hE hIs hok.2.2 hci
  have hgok := gepOk_of_wf hlay hok.1 hIs hvs hidx hsh'.2 hne
  by_cases hex : GepExcused μ s.mem fl dt av vs
  · exact excused4A_here hE hM hL hfr ⟨av, vs, hav, hvs, hex⟩
  obtain ⟨hrel, hnp⟩ := gep_core4 o hM hlay hidx hgok hok.1
    (fun _ h => Equiv.Corr.GepSizeF3.gep_steps_bound hF.1 hF.2.2.2.2 hgok h) hcase hex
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


/-! ### The plan statements (`CodeSim4`) -/

/-- `load_sim4A` in `CodeSim4`'s form (the plan statement). -/
theorem load_sim4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {dt : dtyp} {e : exp dtyp}
    {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : InstRel m sc (.IId x) (.INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns) md i)
    (hF : Equiv.Corr.memTyD dt = true ∧ atomD4 e = true ∧ Equiv.Corr.accessAnnOkD anns = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF3 μ σ s.mem) (hNF : NoFrag4 μ s ex l) (hA : s.accessFree = true)
    (_hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md)] [i] :=
  (load_sim4A cfg f fn lb o genv hE hI hF hx hw hL hxa hG hgo hM hNF hA _hVf hfr).to4

/-- `store_sim4A` in `CodeSim4`'s form (the plan statement). -/
theorem store_sim4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {n : int_ast} {dt : dtyp} {v e : exp dtyp}
    {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : InstRel m sc (.IVoid n)
      (.INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns) md i)
    (hF : Equiv.Corr.memTyD dt = true ∧ Equiv.Corr.atomD3 v = true ∧ atomD4 e = true ∧
      Equiv.Corr.accessAnnOkD anns = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (_hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md)] [i] :=
  (store_sim4A cfg f fn lb o genv hE hI hF hw hL hxa hG hgo hM hA _hVf hfr).to4

/-- `gep_sim4A` in `CodeSim4`'s form (the plan statement). -/
theorem gep_sim4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {fl : gep_flags} {dt : dtyp} {e : exp dtyp}
    {idxs : List (dtyp × exp dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs) i)
    (hF : Equiv.Corr.memTyD dt = true ∧ atomD4 e = true ∧ idxs.isEmpty = false ∧
      idxs.all (fun (ti, j) => Equiv.Corr.intTyD ti && Equiv.Corr.atomD3 j) = true ∧
      Equiv.Corr.gepSizeD dt = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ []) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Op (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md)]
      [i] :=
  (gep_sim4A cfg f fn lb o genv hE hI hF hx hw hL hxa hG hgo hM hfr).to4

end Block

end Equiv.Sim.InstrF4Mem
