import Equiv.Whole.MemIntrSim6
import Equiv.Sim.MemIntrSim4Dispatch

/-!
# Operand reads and the excused-rest refutation at `MemF6`

The F6 twins of the parts of `Sim.MemIntrSim4Dispatch` that read `MemF3` or `LocalsLive4`, for
`MemIntrF6.memIntrStep6`'s dispatch:

* `not_rest_access6`/`not_rest_value6`: `Sim.MemIntrRest4.not_rest_access`/`not_rest_value` with
  `MemF6` for `MemF3`. The proofs are F4's: they read only `MemInv.heapNotDead` and
  `VAddrBound.base`, which `MemF6` keeps as `inv`/`vab`; `BlockSane4` is unchanged.
* `addr_opd6`: `InstrF4Mem.addr_opd4` at F6. `LocalsLive6` allows a dangling stack pointer in a
  local (`WalkOkF6.StackPtr6`), so the liveness of an *accessed* local is a premise, `hlive`: if the
  operand is a local `%x` other than `ex` holding the pointer `q`, then `LivePtr4 μ mem q`. At a
  memory-intrinsic head that is `MemIntrF6.LivePtr4AccessMemF6` at the operand (an element of
  `F6.headAccessOps`). `MemF6` has no `nofrag`, so `addr_opd4`'s `NoFrag4` conjunct is dropped;
  `LocalsLive6`'s `NoNoprov` is the only part of it read (the `noprovNil` case).
* `ptr_arg6`/`ptrArg6`: `MemIntrSim4.ptr_arg4`/`MemIntrSim4.ptrArg` through `addr_opd6`.
* The integer operands: `MemIntrSim4.int_arg4`/`intArg` read no memory or locals invariant, so
  the F6 dispatch uses them as they are.
* `memIntr_rest6`: `MemIntrSim4.IntrRestX` is impossible under F6's premises (the F6 form of
  `memIntr_sim4_restX`'s refutation, stated as `→ False`), for the dispatch's
  `BlockExcused ∧ ¬ IntrAccessX` branch. Its liveness premise `hLP` ranges over `intrOps ins`, the
  call's accessed operands; `mem_headAccessOps` puts them in `F6.headAccessOps`, where
  `MemIntrF6.LivePtr4AccessMemF6` gives `hLP`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3
open Equiv.Sim.LocalsLive4 (GlobalsLive4 LivePtr4 atomD4)
open Equiv.Sim.InstrF4Mem (GlobalOpd LivePtrB AddrCase4 EvalsTo run_eval_global)
open Equiv.Sim.MemIntrSim4 (atomD4_of_ptr run_of_evalsTo plainVAt_ptrPoison plainVAt_ptrMeta)
open Equiv.Sim.BlockSane4 (BlockSane4)
open Equiv.Bridge (TyRel MemMap VState)
open LLVM2Lean.IR (Env Ctx Val Module M St Who)
open FVM (Orc)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.WalkOkF6 (LocalsLive6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.MemIntrRest6

/-! ## The excused rest (`MemIntrRest4` at `MemF6`) -/

/-- **No excused-but-not-`IntrAccessX` access through a `LivePtrB` pointer at `MemF6`**
(`MemIntrRest4.not_rest_access` with `MemF6` for `MemF3`; the proof reads only `inv.heapNotDead`
and `vab.base`, which `MemF6` keeps, and, since `BlockMeta.readOnly` also covers
`Fam.libRO` heap blocks (IR/Memory/Mem.lean:218-226), `MemF6.heap`: every heap block is `malloc`'s). -/
theorem not_rest_access6 {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {μ : MemMap} {σ : VState} {mem : LLVM2Lean.IR.Mem}
    (hM : MemF6 μ σ mem wild Ad) (hBK : BlockSane4 μ mem)
    {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta}
    (hlp : Equiv.Sim.InstrF4Mem.LivePtrB μ mem (addr, some [aid]))
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : mem.meta? b = some k)
    {n : Nat} {w : Bool} (hn : 0 < n)
    (hX : BlockExcused μ aid k (addr.toInt - base.toInt) n 1 w)
    (hY : ¬ Equiv.Sim.CodeSim4.IntrAccessX μ mem (Equiv.Ops.vptr (addr, some [aid])) n w) : False := by
  -- the block's kind and lifecycle, from `LivePtrB`
  have hkind : (k.kind = .stack ∧ k.live = .alive ∧ k.hidden = false) ∨
      (∃ fam, k.kind = .heap fam) ∨
      ((k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false) := by
    rcases hlp with ⟨a0, aid0, b0, base0, k0, heq, hι0, hk0, hs, hl, hh, -, -⟩ |
        ⟨a0, aid0, b0, base0, k0, fam, heq, hι0, hk0, hs, -⟩ |
        ⟨a0, aid0, b0, base0, k0, heq, hι0, hk0, hs, hl, hh, -⟩ <;>
    · simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [hι] at hι0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hι0)
      rw [hk] at hk0
      cases hk0
      first
        | exact .inl ⟨hs, hl, hh⟩
        | exact .inr (.inl ⟨fam, hs⟩)
        | exact .inr (.inr ⟨hs, hl, hh⟩)
  have hfour : k.kind = .stack ∨ (∃ fam, k.kind = .heap fam) ∨ k.kind = .global ∨ k.kind = .const := by
    rcases hkind with ⟨h, -⟩ | h | ⟨h | h, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have hnotdead : k.live ≠ .dead := by
    rcases hkind with ⟨-, h, -⟩ | ⟨fam, h⟩ | ⟨-, h, -⟩
    · rw [h]; decide
    · exact hM.inv.heapNotDead b k fam hk h
    · rw [h]; decide
  have hvis : k.hidden = false := by
    rcases hkind with ⟨-, -, h⟩ | ⟨fam, h⟩ | ⟨-, -, h⟩
    · exact h
    · exact BlockSane4.heap_visible hBK hι hk h
    · exact h
  have hal := BlockSane4.align_pos hBK hι hk
  have hvb := hM.vab.base aid b base k hι hk
  -- `¬ IntrAccessX`'s three facts
  have hrange : 0 ≤ addr.toInt ∧ addr.toInt + (n : Int) ≤ 2 ^ 64 :=
    Classical.byContradiction fun h => hY ⟨addr, aid, b, base, k, rfl, hι, hk, .inl h⟩
  have hin : Equiv.Whole.RunHypF3.inAlloc (addr.toInt - base.toInt) n (μ.size aid) = true := by
    cases h : Equiv.Whole.RunHypF3.inAlloc (addr.toInt - base.toInt) n (μ.size aid)
    · exact absurd ⟨addr, aid, b, base, k, rfl, hι, hk, .inr (.inl ⟨hfour, h⟩)⟩ hY
    · rfl
  have hconst : w = true → k.kind ≠ .const := fun hw hc =>
    hY ⟨addr, aid, b, base, k, rfl, hι, hk, .inr (.inr ⟨hw, hc⟩)⟩
  simp only [Equiv.Whole.RunHypF3.inAlloc, Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨hin0, hin1⟩ := hin
  have hnotfunc : k.kind ≠ .func := by
    rcases hfour with h | ⟨_, h⟩ | h | h <;> rw [h] <;> simp
  rcases hX with h | h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨hw, -, h⟩ | ⟨-, h⟩ | h | h
  · exact h ⟨hin0, by omega⟩
  · exact hnotdead h
  · rw [hvis] at h; cases h
  · exact h ⟨hal, Nat.mod_one _, Nat.mod_one _⟩
  · simp only [LLVM2Lean.IR.BlockMeta.readOnly, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact hconst hw h
    · exact hnotfunc h
    · -- `readOnly` also holds for the C library's `Fam.libRO` heap blocks
      -- (IR/Memory/Mem.lean:218-226); `MemF6.heap` (`HeapMalloc`) makes every heap block `malloc`'s
      cases hM.heap b k _ hk h
  · omega
  · exact hnotfunc h
  · omega

/-- **`not_rest_access6` at an operand value** in `ptrArg6`'s shape (`MemIntrRest4.not_rest_value` at
`MemF6`): `poison`, empty provenance, or an allocation's `LivePtrB` pointer. -/
theorem not_rest_value6 {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {μ : MemMap} {σ : VState} {mem : LLVM2Lean.IR.Mem}
    (hM : MemF6 μ σ mem wild Ad) (hBK : BlockSane4 μ mem)
    {av : Vellvm.Semantics.DynamicValues.dvalue}
    (hp : (av = .DVALUE_Base .DVALUE_Poison ∨ ∃ addr : Z, av = Equiv.Ops.vptr (addr, some [])) ∨
      ∃ (addr : Z) (aid : N), av = Equiv.Ops.vptr (addr, some [aid]) ∧
        Equiv.Sim.InstrF4Mem.LivePtrB μ mem (addr, some [aid]))
    {n : Nat} {w : Bool} (hn : 0 < n)
    (hX : Equiv.Sim.InstrF3.AccessExcused μ mem av n 1 w)
    (hY : ¬ Equiv.Sim.CodeSim4.IntrAccessX μ mem av n w) : False := by
  obtain ⟨addr, aid, b, base, k, rfl, hι, hk, hX⟩ := hX
  rcases hp with (h | ⟨a', h⟩) | ⟨a', aid', h, hlp⟩
  · cases h
  · simp only [Equiv.Ops.vptr, Vellvm.Semantics.DynamicValues.dvalue.DVALUE_Base.injEq,
      Vellvm.Semantics.DynamicValues.dvalue_base.DVALUE_Pointer.injEq] at h
    cases h
  · simp only [Equiv.Ops.vptr, Vellvm.Semantics.DynamicValues.dvalue.DVALUE_Base.injEq,
      Vellvm.Semantics.DynamicValues.dvalue_base.DVALUE_Pointer.injEq] at h
    cases h
    exact not_rest_access6 hM hBK hlp hι hk hn hX hY

/-! ## The pointer operands (`addr_opd4`, `ptr_arg4`, `ptrArg` at F6) -/

section Block
variable [Who]

/-- **The address operand of a memory intrinsic at F6** (`InstrF4Mem.addr_opd4` with `LocalsLive6`
and the accessed local's liveness `hlive`, without the `NoFrag4` conjunct): an F4 atom at `ptr`
that is not `argv` evaluates (`EvalsTo`) to poison, to `null`, or to a live stack, heap or global
pointer (`AddrCase4`). -/
theorem addr_opd6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {e : exp dtyp} {p : LLVM2Lean.IR.Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    (ha : atomD4 e = true)
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ)
    (hlive : ∀ (x : local_id) (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local x) →
      Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x → LivePtr4 μ s.mem q)
    (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok ()) :
    ∃ (a : dvalue) (w : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some a ∧
      EvalsTo ρ p o s (.ptr w) ∧ AddrCase4 μ s.mem a w := by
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
      have hfin : LivePtrB μ s.mem q → ∃ (a : dvalue) (w' : LLVM2Lean.IR.PPtr),
          Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer))
            (.EXP_Ident (.ID_Local x)) = some a ∧
          EvalsTo ρ (.loc lvl) o s (.ptr w') ∧ AddrCase4 μ s.mem a w' := by
        intro hlv
        obtain ⟨addr, aid, b, base, rfl, hb⟩ := hlv.shape
        cases hq with
        | alloc _ _ b' base' hb' =>
          rw [hb] at hb'; cases hb'
          exact ⟨_, _, hav, hev, .inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩)⟩
      rcases hlive x q rfl hl hex with hlive | hlive | hlive | hq0
      · exact hfin (.inl hlive)
      · exact hfin (.inr (.inl hlive))
      · exact hfin (.inr (.inr hlive))
      · obtain ⟨addr, pr⟩ := q
        simp only at hq0; subst hq0
        cases hq with
        | nullBlock => exact ⟨_, _, hav, hev, .inr (.inl ⟨addr, rfl, rfl⟩)⟩
        | noprovNil _ res sole =>
          exfalso
          have := hL.2 _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ))
          simp [Equiv.Whole.RelF3.valNoprov] at this
    | poison _ t hty =>
      cases hty
      exact ⟨_, _, hav, EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ), .inl ⟨rfl, rfl⟩⟩
  | const hK =>
    cases hK with
    | undef ht =>
      cases ht
      exact ⟨_, _, by simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2,
          atomVal, poison_of_dtyp, dtyp_is_empty],
        EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl), .inl ⟨rfl, rfl⟩⟩
    | poison ht =>
      cases ht
      exact ⟨_, _, by simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2,
          atomVal, poison_of_dtyp, dtyp_is_empty],
        EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl), .inl ⟨rfl, rfl⟩⟩
    | zero ht hz =>
      cases ht
      cases hz with
      | zero =>
        exact ⟨_, _, by
          simp only [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2]
          rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
          simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl,
          EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
          .inr (.inl ⟨0, rfl, rfl⟩)⟩
      | null =>
        exact ⟨_, _, by
          simp only [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2]
          rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
          simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl,
          EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
          .inr (.inl ⟨0, rfl, rfl⟩)⟩
    | null =>
      exact ⟨_, _, rfl, EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
        .inr (.inl ⟨0, rfl, rfl⟩)⟩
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
        exact ⟨_, _, hlk, run_eval_global ρ g _ o s hgl,
          .inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩)⟩

/-- **A pointer operand of a memory intrinsic at F6** (`MemIntrSim4.ptr_arg4` through `addr_opd6`):
Vellvm reads a base value `d`, LLVM2Lean evaluates to `.ptr q` quietly, `q` passes the empty
attribute checks, and the two are `AddrCase4`-related. -/
theorem ptr_arg6 {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} (o : Orc) {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {ex : Option local_id} (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF6 μ σ s.mem false Ad)
    (hL : LocalsLive6 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    {e : exp dtyp} {a : LLVM2Lean.IR.Arg}
    (hlive : ∀ (x : local_id) (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local x) →
      Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x → LivePtr4 μ s.mem q)
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e a.val)
    (hxa : NotArgv ex e) (hgo : GlobalOpd m e) (hc : LLVM2Lean.IR.Opd.check m Γ a.val (.ptr 0) = .ok ()) :
    ∃ (d : dvalue_base) (q : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some (.DVALUE_Base d) ∧
      AddrCase4 μ s.mem (.DVALUE_Base d) q ∧
      (a.val.eval ρ : M Val).run o s = .ret [] (.ok (.ptr q), s) ∧
      Equiv.Sim.HeapCallSim4.PlainVAt o s (.ptr q) := by
  obtain ⟨av, w, hv, hev, hcase⟩ :=
    addr_opd6 o hE hO (atomD4_of_ptr hO) hL hlive hxa hG hgo hc
  have hrun := run_of_evalsTo hev
  have hwf : 0 < s.mem.blocks.size := hM.inv.wf.nonnull
  rcases hcase with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩
  · exact ⟨_, _, hv, .inl ⟨rfl, rfl⟩, hrun, plainVAt_ptrPoison o s⟩
  · have hk0 : s.mem.meta? (⟨0, BitVec.ofInt 64 addr.toInt, []⟩ : LLVM2Lean.IR.Ptr).blk =
        some s.mem.blocks[0] := by
      simp [LLVM2Lean.IR.Mem.meta?, hwf]
    exact ⟨_, _, hv, .inr (.inl ⟨addr, rfl, rfl⟩), hrun, plainVAt_ptrMeta hk0⟩
  · obtain ⟨k, hk, -⟩ := hlv.meta hb
    exact ⟨_, _, hv, .inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩), hrun,
      plainVAt_ptrMeta (q := Equiv.Ops.blockPtr b addr base) hk⟩

/-- **`MemIntrSim4.ptrArg` at F6** (through `addr_opd6`): the operand's value is `poison`, an
empty-provenance pointer, or an allocation's `LivePtrB` pointer with its block record, no padding,
and the empty attribute checks; the shape `not_rest_value6` reads. -/
theorem ptrArg6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {e : exp dtyp} {p : LLVM2Lean.IR.Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ)
    (hlive : ∀ (x : local_id) (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local x) →
      Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x → LivePtr4 μ s.mem q)
    (hxa : ∀ y, ex = some y → Equiv.Corr.mentionsD y e = false)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok ()) :
    ∃ (a : dvalue) (w : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some a ∧
      (p.eval ρ : M Val).run o s = .ret [] (.ok (.ptr w), s) ∧
      ((a = .DVALUE_Base .DVALUE_Poison ∨ ∃ addr : Z, a = Equiv.Ops.vptr (addr, some [])) ∨
       ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
         a = Equiv.Ops.vptr (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧
         w = .val (Equiv.Ops.blockPtr b addr base) ∧ LivePtrB μ s.mem (addr, some [aid]) ∧
         s.mem.meta? b = some k ∧ (∀ o, μ.pad b o = false) ∧
         Equiv.Sim.HeapCallSim4.PlainVAt o s (.ptr w)) := by
  obtain ⟨a, w, hav, hev, hcase⟩ := addr_opd6 o hE hO (atomD4_of_ptr hO) hL hlive
    (NotArgv.of_not_mentions hxa) hG hgo hc
  refine ⟨a, w, hav, run_of_evalsTo hev, ?_⟩
  rcases hcase with ⟨ha, -⟩ | ⟨addr, ha, -⟩ | ⟨addr, aid, b, base, ha, hι, hw, hlp⟩
  · exact .inl (.inl ha)
  · exact .inl (.inr ⟨addr, ha⟩)
  · obtain ⟨k, hk, hp⟩ := hlp.meta hι
    refine .inr ⟨addr, aid, b, base, k, ha, hι, hw, hlp, hk, hp, ?_⟩
    subst hw
    exact Equiv.Sim.HeapCallSim4.plainVAt_ptr (by simp [LLVM2Lean.IR.Mem.addrOf, hk])

end Block

/-! ## The excused-rest case of the dispatch (`memIntr_sim4_restX` at F6) -/

/-- The pointer operands a memory-intrinsic call instruction accesses (`GlueF4.intrAccesses` of
the call's operands; `[]` for any other instruction). At the head of a position this is the
memory-intrinsic part of `F6.headAccessOps` (`mem_headAccessOps`). -/
def intrOps : instr dtyp → List (dtyp × exp dtyp)
  | INSTR_Call (_, EXP_Ident (ID_Global (Name s))) args _ _ =>
      match Equiv.Corr.memIntr? s with
      | some i => (Equiv.Whole.GlueF4.intrAccesses i (args.map Prod.fst)).map Prod.fst
      | none => []
  | _ => []

/-- An operand in `intrOps` of the head instruction is in `F6.headAccessOps`, so
`MemIntrF6.LivePtr4AccessMemF6` applies to it. -/
theorem mem_headAccessOps {x : Equiv.Whole.RunHypF3.VPos} {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd}
    {post : code dtyp} (hc : x.top.code = vi :: post) {o : dtyp × exp dtyp}
    (h : o ∈ intrOps vi.1.2) : o ∈ Equiv.Whole.F6.headAccessOps x := by
  obtain ⟨⟨id, ins⟩, md⟩ := vi
  unfold Equiv.Whole.F6.headAccessOps Equiv.Whole.GlueF4.headMemIntr
  rw [hc]
  apply List.mem_append_right
  revert h
  unfold intrOps
  split
  · rename_i sn args _ _ heq
    simp only at heq
    subst heq
    cases hi : Equiv.Corr.memIntr? sn with
    | none => simp
    | some i => simp [hi]
  · intro h; cases h

section Block
variable [Who]

/-- **`memIntr_sim4_restX`'s case is impossible at F6** (`IntrRestX` refuted): at a memory-intrinsic
call related by `InstRel`, with `MemF6`, `LocalsLive6`, the liveness of the accessed local operands
(`hLP`, from `MemIntrF6.LivePtr4AccessMemF6` through `mem_headAccessOps`), `GlobalsLive4` and
`BlockSane4`, no accessed operand is `AccessExcused` but not `IntrAccessX`. The proof is F4's:
`ptrArg6` reads the operand as `poison`, an empty-provenance pointer or a `LivePtrB` pointer, and
`not_rest_value6` refutes the excuse. -/
theorem memIntr_rest6 {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : Equiv.Corr.InstRel m sc id ins md (.call c))
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ)
    (hLP : ∀ a ∈ intrOps ins, ∀ (x : local_id) (q : Equiv.Bridge.VPtr), a.2 = EXP_Ident (ID_Local x) →
      Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x → LivePtr4 μ s.mem q)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y ins = false)
    (hM : MemF6 μ σ s.mem false Ad)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hBK : BlockSane4 μ s.mem)
    (hrest : Equiv.Sim.MemIntrSim4.IntrRestX genv μ s.mem l ins) : False := by
  obtain ⟨n0, s0, i, a0, a1, a2, e3, at3, anns, fty, largs, tk, rfl, rfl, hi, he, rfl, hpa, hfa, hra,
    hmd, hat, htk, hlen, hpar, hret, hsg, hA⟩ := Equiv.Corr.memIntrCall_parts hI hok hw
  have hck := (Equiv.Sim.Instr.Inst.wf_ok hw).1
  obtain ⟨⟨dt0, e0⟩, pas0⟩ := a0
  obtain ⟨⟨dt1, e1⟩, pas1⟩ := a1
  obtain ⟨⟨dt2, e2⟩, pas2⟩ := a2
  rcases hA with _ | ⟨-, -, ht0, hO0, hA⟩
  rename_i la0 largs
  rcases hA with _ | ⟨-, -, ht1, hO1, hA⟩
  rename_i la1 largs
  rcases hA with _ | ⟨-, -, ht2, hO2, hA⟩
  rename_i la2 largs
  rcases hA with _ | ⟨-, -, ht3, hO3, hA⟩
  rename_i la3 largs
  rcases hA with _ | _
  have hc : ∀ a ∈ [la0, la1, la2, la3], LLVM2Lean.IR.Opd.check m Γ a.val a.ty = .ok () := by
    intro a ha; exact hck (a.val, a.ty) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; simp only [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; rcases ha with rfl | rfl | rfl | rfl <;> simp)
  have hx : ∀ y, ex = some y → Equiv.Corr.mentionsD y e0 = false ∧ Equiv.Corr.mentionsD y e1 = false ∧
      Equiv.Corr.mentionsD y e2 = false ∧ Equiv.Corr.mentionsD y e3 = false := by
    intro y hy; have := hxa y hy
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_cons, List.any_nil,
      Bool.or_false] at this
    exact this.2
  have hg : ∀ e ∈ [e0, e1, e2], GlobalOpd m e := by
    intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl
    · exact hgo (dt0, e) (by simp [Equiv.Corr.instrOpdsD])
    · exact hgo (dt1, e) (by simp [Equiv.Corr.instrOpdsD])
    · exact hgo (dt2, e) (by simp [Equiv.Corr.instrOpdsD])
  obtain ⟨_, -, hsg⟩ := hsg
  simp only [List.map_cons, List.map_nil] at hpar
  obtain ⟨i', a, wr, tl, el, lv, lbv, av, hi', ha, -, -, -, hpos, hav, hX, hY⟩ := hrest
  rw [hi] at hi'; cases hi'
  have hn0 : 0 < (dvalue_base_int_unsigned lbv).toInt.toNat := by omega
  -- the accessed operand is in `intrOps`, so `hLP` gives its liveness
  have hLa := hLP a (by
    simp only [intrOps, hi, List.mem_map]
    exact ⟨(a, wr), ha, rfl⟩)
  -- the value an accessed pointer operand reads is `ptrArg6`'s
  have hop : ∀ {dt : dtyp} {e : exp dtyp} {la : LLVM2Lean.IR.Arg},
      TyRel dt la.ty → Equiv.Corr.OpdRel m sc dt e la.val → dt = .DTYPE_Base .DTYPE_Pointer →
      la.ty = .ptr 0 → LLVM2Lean.IR.Opd.check m Γ la.val la.ty = .ok () →
      (∀ y, ex = some y → Equiv.Corr.mentionsD y e = false) → GlobalOpd m e →
      (∀ (x : local_id) (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local x) →
        Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x → LivePtr4 μ s.mem q) →
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some dt) e = some av → False := by
    intro dt e la _ hO hdt hty hcc hxe hge hle hav'
    subst hdt
    rw [hty] at hcc
    obtain ⟨a', w', hav'', -, hcase⟩ := ptrArg6 o hE hO hL hle hxe hG hge hcc
    rw [hav'] at hav''; cases hav''
    refine not_rest_value6 hM hBK ?_ hn0 hX hY
    rcases hcase with h | ⟨addr, aid, -, -, -, h, -, -, hlp, -⟩
    · exact .inl h
    · exact .inr ⟨addr, aid, h, hlp⟩
  rcases hsg with ⟨rfl, hp⟩ | ⟨hi'', hp⟩
  · rw [hp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, -, -, -⟩ := hpar
    have ha' : a = (dt0, e0) ∧ wr = true := by simpa [Equiv.Whole.GlueF4.intrAccesses] using ha
    obtain ⟨rfl, -⟩ := ha'
    exact hop ht0 hO0 (Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht0 hq0.symm) hq0.symm (hc la0 (by simp))
      (fun y hy => (hx y hy).1) (hg e0 (by simp)) hLa hav
  · rw [hp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, hq1, -, -⟩ := hpar
    have ha' : (a = (dt0, e0) ∧ wr = true) ∨ (a = (dt1, e1) ∧ wr = false) := by
      rcases hi'' with rfl | rfl <;>
        simpa [Equiv.Whole.GlueF4.intrAccesses] using ha
    rcases ha' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hop ht0 hO0 (Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht0 hq0.symm) hq0.symm (hc la0 (by simp))
        (fun y hy => (hx y hy).1) (hg e0 (by simp)) hLa hav
    · exact hop ht1 hO1 (Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht1 hq1.symm) hq1.symm (hc la1 (by simp))
        (fun y hy => (hx y hy).2.1) (hg e1 (by simp)) hLa hav

end Block

end Equiv.Whole.MemIntrRest6
