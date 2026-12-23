import Equiv.Ops.PtrIntAgree
import Equiv.Sim.OpdF5
import Equiv.Sim.InstrF4Mem
import Equiv.Sim.MemEscapeF6
import Equiv.Whole.RelF6AdCarry


/-!
# F6a's pointer operations: `ptrtoint` and pointer `icmp`

The code step of F6a's two pointer-to-integer operations, on both sides:

* **Vellvm** (`VRun_instr_ptrtoint`, `VRun_instr_icmp6`): the instruction `%id = ptrtoint ptr e to iN`
  (`OP_Conversion (CONV_Impure Ptrtoint)`) or `%id = icmp c ptr a, b` reads its atoms
  (`atomVal5`), computes `convert_impure` / `eval_icmp` and writes the result to `%id`, silently
  (`TauTo`).
* **LLVM2Lean** (`ptrtoint_exec`, `icmpPtr_exec`): the instruction ends in a result that is related
  to Vellvm's, or in an outcome that carries no claim (`PtrIntAgree.OkOrNoClaim`), using F6's address
  invariant at the operand (`AddrAgreeAt`: Vellvm's address of a mapped allocation is LLVM2Lean's
  block address).
  `ptrtoint` may expose the operand's block (`St.expose`).
* **The combined steps** (`ptrtoint_step`, `icmpPtr_step`): from F5's operand relation
  (`OpdF5.opd_sim5`, which also yields `LivePtr4` for the operand and `valNoprov = false`), both
  runs, the result relation, and the invariants at the new state: `MemF6`
  (`MemEscapeF6.MemF6.escape`), `LocalsLive4` and `GlobalsLive4` (the `expose` case changes only the
  `escaped` flag of one block record).

## Interface hypotheses (`F6RelIface`)

The steps read `R_F6`'s memory invariant `RelF6.MemF6` only through `addr`
(`AddrAgreeNoArgv`: `AddrAgree` outside `argv`'s allocations, `RelF6.ArgvAid`) and
`inv.rel.mapped`. Three facts that `R_F6` does not carry by name are hypotheses of the steps:
* `hna` (`NotArgvVal`): the operand does not point into `argv`'s allocations, the only ones whose
  address `MemF6.addr` leaves free (LLVM2Lean places `argv` at the oracle's `argvLow`, Vellvm at
  `8`/`16`). F6 keeps `argvUnused` (`x3Ok`), which discharges this hypothesis: no F6 operand holds an
  `argv` pointer.
* `hN : NullBlk s.mem`: LLVM2Lean's null block (address 0, named, unlabelled) is present.
* `hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → s.mem.labelAt b = false`: no mapped block
  is a label block (`icmp` only; a `blockaddress` is outside F6).
The run invariant discharges `hN` and `hlab` (both hold from the entry state on and no F6a step
creates a label block or changes block 0).

A third premise is not an invariant of the run:
* `hr` (`ptrtoint_step` only): the width is at most 64, or the Vellvm operand's address lies in
  `[0, 2^64)` (`InRange64`). `opF6` admits `ptrtoint ptr … to iN` at every `N`, and at
  `ptrtoint ptr %g to i128` of `%g = getelementptr i8, ptr null, i64 -1` the two sides disagree
  (Vellvm `2^128 - 1`, LLVM2Lean `2^64 - 1`; `PtrIntAgreeExamples.ptrtoint_hw_mut`). `RunHypF6` gives
  it through `StoreInRange`'s `ptrtoint` arm (`F6.BadPtrIntRange`, D-0045 variant): at a `Reach6`
  position, `(h.2.2.1 F x hx).2`.

Rule-6 instances and mutations of the value-level lemmas are in `Ops/PtrIntAgreeExamples.lean`
(instances of `ptrtoint_agree`/`icmp_ptr_agree` in the `.ok` arm; mutations of `AddrAgreeAt` and
`hr`).
The steps' remaining premises are `OpdF5.opd_sim5`'s (as in F5's `instr_sim5A`, whose instances on
concrete instructions are `Sim/InstrF5Examples.lean`).

## Code-keep lemmas (`CodeKeep`)

In the `expose` case the state is `s.expose q`: its memory is `s.mem.escape q.blk` and its heap
records change in `noteHeld`. F4/F5's code-keep lemmas (`CodeKeep`) ask for the same memory; the
`expose` case requires a "same memory up to `escaped`" form of them. `MemEscapeF6.escape_back/escape_fwd`
are the record-level facts it uses.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Sim.InstrF6Ptr
set_option autoImplicit false

/-! ## 1. Vellvm's side -/

section VSide
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Handlers.Local
open Equiv.Sim.VInstr
open Equiv.Sim.OpdF5 (atomVal5 VRun_atom5)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

theorem denote_exp'_convImpure (ct : impure_conversion) (t1 t2 : dtyp) (e : exp dtyp) :
    denote_exp' none (OP_Conversion (CONV_Impure ct) t1 e t2) =
      ITree.bind (denote_exp' (some t1) e) (fun v => Vis (memE (Conv ct t1 v t2)) Ret) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind]
  congr 1; funext v
  simp only [Vellvm.Semantics.Operations.Conversion.convert, conv, withCall, ITree.trigger,
    translate_vis, translate_ret, subevent, ReSum.resum]
  rfl

/-- **Vellvm's `%id = ptrtoint`**: the atom's value, `convert_impure`, the write of `%id`. -/
theorem VRun_instr_ptrtoint {R O : Type} (r : Runner R O) (id : raw_id) (dt dt' : dtyp)
    (e : exp dtyp) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R) (s : FusedS)
    (v vres : dvalue)
    (ha : atomVal5 (locals s) (globals s) (some dt) e = some v)
    (hc : convert_impure Ptrtoint dt v dt' = pure vres) :
    TauTo (r.run (ITree.bind (denote_instr ((IId id, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) dt e dt')), md) va) k) s)
      (r.run (k ()) (withLocals s (Maps.add id vres (locals s)))) := by
  rw [denote_instr_op, bind_bind, denote_exp'_convImpure, bind_bind]
  refine (VRun_atom5 r _ _ _ s v ha).trans ?_
  have hi : memM_interp (E := MCFGEbot) (handle_memoryM (Conv Ptrtoint dt v dt')) s.1 =
      Ret (s.1, vres) := by
    show memM_interp (convert_impure Ptrtoint dt v dt') s.1 = _
    rw [hc]; rfl
  rw [bind_vis]
  refine (r.mem _ _ s _ _ hi).trans ?_
  simp only [bind_ret_l, lwrite_eq, bind_vis]
  refine (r.write _ _ _ (s.1, s.2)).trans (.of_eq ?_)
  rfl

/-- **Vellvm's `%id = icmp`** (any operand type; F6a uses it at `ptr`). -/
theorem VRun_instr_icmp6 {R O : Type} (r : Runner R O) (id : raw_id) (ss : Bool) (c : icmp)
    (dt : dtyp) (a b : exp dtyp)
    (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R) (s : FusedS) (v1 v2 vres : dvalue)
    (h1 : atomVal5 (locals s) (globals s) (some dt) a = some v1)
    (h2 : atomVal5 (locals s) (globals s) (some dt) b = some v2)
    (hc : Vellvm.Semantics.Operations.Compare.eval_icmp ss c dt v1 v2 = pure vres) :
    TauTo (r.run (ITree.bind (denote_instr ((IId id, INSTR_Op (OP_ICmp ss c dt a b)), md) va) k) s)
      (r.run (k ()) (withLocals s (Maps.add id vres (locals s)))) := by
  rw [denote_instr_op, bind_bind, denote_exp'_icmp, bind_bind]
  refine (VRun_atom5 r _ _ _ s v1 h1).trans ?_
  rw [bind_bind]
  refine (VRun_atom5 r _ _ _ s v2 h2).trans ?_
  rw [hc]
  show TauTo (r.run (ITree.bind (EOU_to_itree (raise_ret vres)) _) s) _
  rw [VRun_EOU_ret, bind_bind, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

end VSide

/-! ## 2. LLVM2Lean's side -/

open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.DynamicTypes
open Vellvm.Syntax.LLVMAst (icmp Ptrtoint)
open Vellvm.Numeric
open Equiv.Bridge Equiv.Ops Equiv.Ops.PtrIntAgree
open LLVM2Lean.IR FVM
open Equiv.Sim.InstrF4Mem (EvalsTo)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

theorem icmpTr_eq (c : icmp) : Equiv.Corr.icmpTr c = icmpPred c := by cases c <;> rfl

theorem ValRel.ptr_shape {ι : PtrMap} {v : dvalue} {w : Val}
    (h : ValRel ι (DTYPE_Base DTYPE_Pointer) v w) : ∃ pp, w = .ptr pp := by
  cases h with
  | ptr _ q _ => exact ⟨q, rfl⟩
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht
    subst ht; exact ⟨_, rfl⟩

section
variable [Who]

/-- **LLVM2Lean's `ptrtoint` instruction, on an operand related to a Vellvm pointer**: with the
address invariant, the instruction ends in `x` (a value related to Vellvm's result, or an outcome
that carries no claim) at the state `s` or `s.expose q`. -/
theorem ptrtoint_exec {ι : PtrMap} (sz : positive) (fl : CastFlags) {v : dvalue} {pp : PPtr}
    (ρ : Env) (a : Opd) (fp : FpCfg) (sl : I2PSlice) (o : Orc) (s : St)
    (hA : ∀ p, v = DVALUE_Base (DVALUE_Pointer p) → AddrAgreeAt ι s.mem p) (hN : NullBlk s.mem)
    (hmap : ∀ aid b base, ι.blockOf aid = some (b, base) → ∃ k, s.mem.meta? b = some k)
    (he : EvalsTo ρ a o s (.ptr pp))
    (hv : ValRel ι (DTYPE_Base DTYPE_Pointer) v (.ptr pp))
    (hw : sz.toNat ≤ 64 ∨ ∀ p, v = DVALUE_Base (DVALUE_Pointer p) → InRange64 p) :
    ∃ vres, convert_impure Ptrtoint (DTYPE_Base DTYPE_Pointer) v (DTYPE_Base (DTYPE_I sz)) =
        pure vres ∧
      ∃ x s', (Inst.exec ρ (.cast .ptrtoint fl .ptr (.int sz.toNat) a) [] fp sl : M Val).run o s =
          .ret [] (x, s') ∧ OkOrNoClaim ι (DTYPE_Base (DTYPE_I sz)) vres x ∧
        (s' = s ∨ ∃ q, pp = .val q ∧ s' = s.expose q) := by
  obtain ⟨vres, hc, x, s', hrun, hok, hs'⟩ := ptrtoint_agree sz fl o s hA hN hmap hv hw
  refine ⟨vres, hc, x, s', ?_, hok, hs'⟩
  simp only [LLVM2Lean.IR.Inst.exec]
  rw [he]
  cases x with
  | error e => exact FVM.SemM.run_bind_error hrun
  | ok w =>
    obtain ⟨p, rfl⟩ := Equiv.Sim.Instr.ValRel.int_shape (hok : ValRel ι _ vres w)
    rw [FVM.SemM.run_bind_ok hrun, provRes_int]
    rfl

/-- **LLVM2Lean's `icmp` instruction on two operands related to Vellvm pointers**: it ends in `x`
at the same state. -/
theorem icmpPtr_exec {ι : PtrMap} (c : icmp) (ss : Bool) {v₁ v₂ : dvalue} {pa pb : PPtr}
    (ρ : Env) (a b : Opd) (fp : FpCfg) (sl : I2PSlice) (o : Orc) (s : St)
    (hA₁ : ∀ p, v₁ = DVALUE_Base (DVALUE_Pointer p) → AddrAgreeAt ι s.mem p)
    (hA₂ : ∀ p, v₂ = DVALUE_Base (DVALUE_Pointer p) → AddrAgreeAt ι s.mem p) (hN : NullBlk s.mem)
    (hmap : ∀ aid b base, ι.blockOf aid = some (b, base) → ∃ k, s.mem.meta? b = some k)
    (hlab : ∀ aid b base, ι.blockOf aid = some (b, base) → s.mem.labelAt b = false)
    (he₁ : EvalsTo ρ a o s (.ptr pa)) (he₂ : EvalsTo ρ b o s (.ptr pb))
    (h₁ : ValRel ι (DTYPE_Base DTYPE_Pointer) v₁ (.ptr pa))
    (h₂ : ValRel ι (DTYPE_Base DTYPE_Pointer) v₂ (.ptr pb)) :
    ∃ vres, Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer) v₁ v₂ =
        pure vres ∧
      ∃ x, (Inst.exec ρ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) [] fp sl : M Val).run o s =
          .ret [] (x, s) ∧ OkOrNoClaim ι (DTYPE_Base (DTYPE_I 1)) vres x := by
  obtain ⟨vres, hc, x, hrun, hok⟩ := icmp_ptr_agree c ss o s hA₁ hA₂ hN hmap hlab h₁ h₂
  refine ⟨vres, hc, x, ?_, hok⟩
  simp only [LLVM2Lean.IR.Inst.exec, icmpTr_eq]
  rw [he₁, he₂]
  exact hrun

/-! ## 3. The combined steps -/

section Combined
open Vellvm.Semantics.Handlers.Local (local_env)
open Vellvm.Syntax.LLVMAst (global_id local_id exp)
open Equiv.Sim.OpdF5 (atomVal5)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 LivePtr4)
open Equiv.Sim.MemEscapeF6
open Equiv.Sim.InstrF4Mem (GlobalOpd)
open Equiv.Whole.RelF6 (MemF6)

omit [Who] in
/-- **The operand is outside `argv`** (`F6RelIface`): when the Vellvm value is a pointer of one
allocation, that allocation is not one of `argv`'s (`RelF6.ArgvAid`). -/
def NotArgvVal (v : dvalue) : Prop :=
  ∀ p aid, v = DVALUE_Base (DVALUE_Pointer p) → p.2 = some [aid] → ¬ Equiv.Whole.RelF6.ArgvAid aid

omit [Who] in
/-- `MemF6.addr` (`AddrAgreeNoArgv`) at an operand outside `argv` (at any `wild`). -/
theorem addrAt_of_noArgv {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} {wild : Bool}
    (hM : MemF6 μ σ m wild)
    {v : dvalue} (hna : NotArgvVal v) :
    ∀ p, v = DVALUE_Base (DVALUE_Pointer p) → AddrAgreeAt μ.ι m p :=
  fun p hv aid b base k hp hb hk => hM.addr aid b base k (hna p aid hv hp) hb hk

omit [Who] in
/-- **The operand is outside the exemption `E`** (`NotArgvVal` generic in `E`; at `E := ArgvAid` it
is `NotArgvVal`, definitionally: same body): when the Vellvm value is a pointer of one allocation,
that allocation is not in `E`. -/
def NotExemptVal (E : N → Prop) (v : dvalue) : Prop :=
  ∀ p aid, v = DVALUE_Base (DVALUE_Pointer p) → p.2 = some [aid] → ¬ E aid

omit [Who] in
/-- `AddrAgreeExcept E` at an operand outside `E` (`addrAt_of_noArgv` generic in `E`). -/
theorem addrAt_of_except {E : N → Prop} {μ : MemMap} {m : LLVM2Lean.IR.Mem}
    (hA : Equiv.Whole.RelF6.AddrAgreeExcept E μ.ι m)
    {v : dvalue} (hna : NotExemptVal E v) :
    ∀ p, v = DVALUE_Base (DVALUE_Pointer p) → AddrAgreeAt μ.ι m p :=
  fun p hv aid b base k hp hb hk => hA aid b base k (hna p aid hv hp) hb hk

omit [Who] in
/-- The state after a `ptrtoint`, `s` or `s.expose q`, keeps the invariants. -/
theorem keep_expose {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Module} {genv} {ex l ρ} {s s' : St} {pp : PPtr}
    (hM : MemF6 μ σ s.mem (Ad := Ad)) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hs : s' = s ∨ ∃ q, pp = .val q ∧ s' = s.expose q) :
    MemF6 μ σ s'.mem (Ad := Ad) ∧ LocalsLive4 μ s'.mem ex l ρ ∧ GlobalsLive4 μ m genv s' := by
  rcases hs with rfl | ⟨q, -, rfl⟩
  · exact ⟨hM, hL, hG⟩
  · rw [St.mem_expose]
    exact ⟨MemF6.escape hM q.blk, LocalsLive4.escape hL q.blk, GlobalsLive4.expose hG q⟩

/-- **F6a's `ptrtoint` step** (`F6RelIface`: `hN`, `hna`; module docstring). From F5's operand relation and
F6's memory invariant: Vellvm's atom value `v` and result `vres` (`VRun_instr_ptrtoint`'s premises),
LLVM2Lean's run to `x` related to `vres` or carrying no claim, at `s` or `s.expose q`, and the
memory, locals and globals invariants at that state. -/
theorem ptrtoint_step {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e : exp dtyp} {a : Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (sz : positive) (fl : CastFlags) (fp : FpCfg) (sl : I2PSlice)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ)
    (hO : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e a)
    (ha : Equiv.Corr.tatomD5 gl (DTYPE_Base DTYPE_Pointer, e) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.cast .ptrtoint fl .ptr (.int sz.toNat) a) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : Equiv.Sim.InstrF3.NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF6 μ σ s.mem (Ad := Ad)) (hN : NullBlk s.mem)
    (hna : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v → NotExemptVal E v)
    (hr : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v →
      sz.toNat ≤ 64 ∨ ∀ p, v = DVALUE_Base (DVALUE_Pointer p) → InRange64 p) :
    ∃ v vres, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v ∧
      convert_impure Ptrtoint (DTYPE_Base DTYPE_Pointer) v (DTYPE_Base (DTYPE_I sz)) = pure vres ∧
      ∃ x s', (Inst.exec ρ (.cast .ptrtoint fl .ptr (.int sz.toNat) a) [] fp sl : M Val).run o s =
          .ret [] (x, s') ∧ OkOrNoClaim μ.ι (DTYPE_Base (DTYPE_I sz)) vres x ∧
        MemF6 μ σ s'.mem (Ad := Ad) ∧ LocalsLive4 μ s'.mem ex l ρ ∧ GlobalsLive4 μ m genv s' := by
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc : Opd.check m Γ a (.ptr 0) = .ok () := hops (a, .ptr 0) (by simp [Inst.opdTys])
  obtain ⟨v, w, hv, hev, hrel, -, -⟩ := Equiv.Sim.OpdF5.opd_sim5 o hE hO ha (by rfl) .ptr hc hL hxa hG hgo
  obtain ⟨pp, rfl⟩ := ValRel.ptr_shape hrel
  obtain ⟨vres, hcv, x, s', hrun, hok, hs'⟩ := ptrtoint_exec sz fl ρ a fp sl o s
    (addrAt_of_except (Equiv.Whole.RelF6.AdCarry.read hM.addr) (hna v hv)) hN hM.inv.rel.mapped hev hrel (hr v hv)
  exact ⟨v, vres, hv, hcv, x, s', hrun, hok, keep_expose hM hL hG hs'⟩

/-- **F6a's pointer `icmp` step** (`F6RelIface`: `hN`, `hna₁`, `hna₂`, `hlab`; module docstring). The state is
unchanged, so the invariants stay. -/
theorem icmpPtr_step {μ : MemMap} {σ : VState} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e₁ e₂ : exp dtyp} {a b : Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (c : icmp) (ss : Bool) (fp : FpCfg) (sl : I2PSlice)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ)
    (hO₁ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e₁ a)
    (hO₂ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e₂ b)
    (ha₁ : Equiv.Corr.tatomD5 gl (DTYPE_Base DTYPE_Pointer, e₁) = true)
    (ha₂ : Equiv.Corr.tatomD5 gl (DTYPE_Base DTYPE_Pointer, e₂) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa₁ : Equiv.Sim.InstrF3.NotArgv ex e₁) (hxa₂ : Equiv.Sim.InstrF3.NotArgv ex e₂)
    (hG : GlobalsLive4 μ m genv s) (hgo₁ : GlobalOpd m e₁) (hgo₂ : GlobalOpd m e₂)
    (hM : MemF6 μ σ s.mem) (hN : NullBlk s.mem)
    (hna₁ : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₁ = some v → NotArgvVal v)
    (hna₂ : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₂ = some v → NotArgvVal v)
    (hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → s.mem.labelAt b = false) :
    ∃ v₁ v₂ vres, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₁ = some v₁ ∧
      atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₂ = some v₂ ∧
      Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer) v₁ v₂ =
        pure vres ∧
      ∃ x, (Inst.exec ρ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) [] fp sl : M Val).run o s =
          .ret [] (x, s) ∧ OkOrNoClaim μ.ι (DTYPE_Base (DTYPE_I 1)) vres x := by
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc₁ : Opd.check m Γ a (.ptr 0) = .ok () := hops (a, .ptr 0) (by simp [Inst.opdTys])
  have hc₂ : Opd.check m Γ b (.ptr 0) = .ok () := hops (b, .ptr 0) (by simp [Inst.opdTys])
  obtain ⟨v₁, w₁, hv₁, hev₁, hrel₁, -, -⟩ :=
    Equiv.Sim.OpdF5.opd_sim5 o hE hO₁ ha₁ (by rfl) .ptr hc₁ hL hxa₁ hG hgo₁
  obtain ⟨v₂, w₂, hv₂, hev₂, hrel₂, -, -⟩ :=
    Equiv.Sim.OpdF5.opd_sim5 o hE hO₂ ha₂ (by rfl) .ptr hc₂ hL hxa₂ hG hgo₂
  obtain ⟨pa, rfl⟩ := ValRel.ptr_shape hrel₁
  obtain ⟨pb, rfl⟩ := ValRel.ptr_shape hrel₂
  obtain ⟨vres, hcv, x, hrun, hok⟩ := icmpPtr_exec c ss ρ a b fp sl o s
    (addrAt_of_noArgv hM (hna₁ v₁ hv₁)) (addrAt_of_noArgv hM (hna₂ v₂ hv₂)) hN
    hM.inv.rel.mapped hlab hev₁ hev₂ hrel₁ hrel₂
  exact ⟨v₁, v₂, vres, hv₁, hv₂, hcv, x, hrun, hok⟩

end Combined

end
end Equiv.Sim.InstrF6Ptr
