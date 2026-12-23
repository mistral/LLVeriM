import Equiv.Whole.Scope
import Equiv.Sim.VVarargs
import Equiv.Sim.Term

/-!
# The initial state of `@main`

**Status: proved.** The entry-state facts for `R_init0`/`R_init_argc`, the first
conjuncts of `lock_main0`/`lock_main_argc` (`Equiv/Whole/F0.lean`). The relation `R`
itself is defined in `Equiv/Whole/Rel.lean`; this file gives what holds at `@main`'s
entry on each side, independently of `R`'s shape:

* the entry block (`entry_block`): label `0` is Vellvm's `init`, it has no φ-nodes, its
  parameters are the function's and it inherits nothing; its scope is the arguments, then the
  code's slots (`Scope.scope_entry`);
* Vellvm's locals at entry: empty for `i32 main()` (`locals_callStV_nil`, the varargs call of
  `TopLevel.interpreter`), `argc ↦ 1, argv ↦ pv` for `i32 main(i32, ptr)` (`locals_callSt_main`);
* the environments agree at entry (`envRel_main0`, `envRel_main_argc`). For `argv`, `ι` is
  universal and nothing relates Vellvm's `pv` to LLVM2Lean's `pl`, so `R` has its own map `ι'`:
  `R_init_argc` holds at any `ι'` sending `pv`'s one allocation id to `pl`'s block (`argvMap`),
  given `lock_main_argc`'s premises `pv = (a, some [aid])` and `pl.tags = []`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Corr (FuncRel FnWit Scope VDef VBlock findBlock phiIds codeSlots CodeRel)
open LLVM2Lean.IR (Env Ctx Val Func Module Block Label)
open Equiv.Whole.Scope (vblockOf)

set_option autoImplicit false

namespace Equiv.Whole.RelInit

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

variable {m : Module} {w : FnWit} {d : VDef} {fn : Func}

/-! ## The entry block -/

/-- A checked function has an entry block. -/
theorem entry_exists (hW : Func.wf m fn = .ok ()) : ∃ b, fn.blocks[0]? = some b := by
  have h0 : 0 < fn.blocks.size := by
    simp only [Func.wf, LLVM2Lean.IR.Check.bind_eq_ok, LLVM2Lean.IR.Check.req_eq_ok,
      decide_eq_true_eq] at hW
    exact hW.2.2.2.1
  exact ⟨fn.blocks[0], Array.getElem?_eq_getElem h0⟩

/-- **The entry block.** Label `0` is Vellvm's `init`; it has no φ-nodes, inherits nothing, takes
the function's parameters, its code is related at the arguments' scope, and its scope is the
arguments followed by the code's slots. -/
theorem entry_block (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ()) :
    ∃ b vb, fn.blocks[0]? = some b ∧ vblockOf w d 0 = some vb ∧ vb.blk_id = d.df_instrs.init ∧
      vb ∈ d.df_instrs.blks ∧ vb.blk_phis = [] ∧ b.idom = none ∧ b.inherit = 0 ∧
      b.params = fn.ty.params ∧ fn.inCtx 0 = #[] ∧
      CodeRel m (d.df_args.map some) vb.blk_code b.insts ∧
      w.scopes[0]? = some (d.df_args.map some ++ codeSlots vb.blk_code) := by
  obtain ⟨b, hb⟩ := entry_exists hW
  obtain ⟨vb, hvb, sc0, hif, -, -, hC, hsc, -⟩ := Scope.blockRel_at hR hb
  simp only [↓reduceIte] at hif
  obtain ⟨hid, hinh, hphi, -, rfl⟩ := hif
  obtain ⟨-, h0, -⟩ := Scope.cert hW hb
  obtain ⟨hmem, hlab⟩ := Scope.vblockOf_mem hvb
  have hinit : w.labels[0]? = some d.df_instrs.init := by
    have hl0 := hR.label0
    exact hl0
  have hbid : vb.blk_id = d.df_instrs.init := by
    rw [hlab] at hinit; exact Option.some.inj hinit
  exact ⟨b, vb, hb, hvb, hbid, hmem, hphi, hid, hinh, (h0 rfl).2.2,
    Scope.inCtx_of_none hb hid, hC, hsc⟩

/-! ## Vellvm's locals at entry -/

/-- `i32 main()` is called as a varargs call with no named argument: its local frame is empty. -/
theorem locals_callStV_nil (s0 : FusedS) (σ2 : state) : locals (callStV s0 σ2 []) = Maps.empty :=
  rfl

/-- `i32 main(i32 %argc, ptr %argv)`: `argc ↦ 1`, `argv ↦ pv`. -/
theorem locals_callSt_main (s0 : FusedS) (df : definition dtyp (Vellvm.Syntax.CFG.cfg dtyp))
    {x0 x1 : local_id} (pv : Vellvm.Semantics.Interfaces.Pointer.ptr) (h : df_args df = [x0, x1]) :
    locals (callSt s0 df (mainArgs pv)) =
      Maps.add x0 (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 1)))
        (Maps.add x1 (DVALUE_Base (DVALUE_Pointer pv)) Maps.empty) := by
  simp [locals, callSt, argFrame, h, mainArgs]

/-! ## The environments at entry -/

/-- `argc = 1` on both sides. -/
theorem valRel_argc (ι : PtrMap) :
    ValRel ι (DTYPE_Base (DTYPE_I 32)) (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 1)))
      (.int 32 (.val 1)) := by
  have := ValRel.int (ι := ι) 32 (Integers.repr 32 1)
  rw [Equiv.Bridge.Int.toBV_repr] at this
  exact this

/-- `i32 main()`: no argument, nothing in scope. -/
theorem envRel_main0 (ι : PtrMap) (hargs : d.df_args = []) (l : local_env) :
    EnvRel ι (d.df_args.map some) #[] l #[] := by
  rw [hargs]; exact EnvRel.nil ι l

/-- The pointer map for `argv`: Vellvm's allocation `aid` of `argv`'s array goes to LLVM2Lean's
block `pl.blk`, with the base address that makes `pv`'s address and `pl`'s offset agree; every
other allocation as in `ι`. This is `R`'s own map `ι'` at `@main`'s entry: `ι` itself is
universal, so it cannot be assumed to relate `pv` and `pl`. -/
def argvMap (ι : PtrMap) (aid : N) (a : Z) (pl : LLVM2Lean.IR.Ptr) : PtrMap :=
  ⟨fun x => if x = aid then some (pl.blk, Z.ofInt (a.toInt - pl.off.toInt)) else ι.blockOf x⟩

theorem argvMap_aid (ι : PtrMap) (aid : N) (a : Z) (pl : LLVM2Lean.IR.Ptr) :
    (argvMap ι aid a pl).blockOf aid = some (pl.blk, Z.ofInt (a.toInt - pl.off.toInt)) := by
  simp [argvMap]

theorem argvMap_ne (ι : PtrMap) {aid x : N} (a : Z) (pl : LLVM2Lean.IR.Ptr) (h : x ≠ aid) :
    (argvMap ι aid a pl).blockOf x = ι.blockOf x := by
  simp [argvMap, h]

/-- `argv`'s pointers are related by any map that sends `aid` to `pl`'s block at the right base.
`pl` has no tags (`L.mainSetupL_argc1`). -/
theorem ptrRel_argv (ι' : PtrMap) {a : Z} {aid : N} {pl : LLVM2Lean.IR.Ptr} (hpl : pl.tags = [])
    (hι : ι'.blockOf aid = some (pl.blk, Z.ofInt (a.toInt - pl.off.toInt))) :
    Equiv.Bridge.PtrRel ι' (a, some [aid]) (.val pl) := by
  obtain ⟨blk, off, tags⟩ := pl
  simp only at hpl hι; subst hpl
  have h := Equiv.Bridge.PtrRel.alloc (ι := ι') a aid blk _ hι
  rwa [Z.toInt_ofInt, show a.toInt - (a.toInt - off.toInt) = off.toInt by omega,
    BitVec.ofInt_toInt] at h

/-- `i32 main(i32, ptr)`: `argc` and `argv` are related, `argv` by a map `ι'` that sends its
allocation to `pl`'s block (`ptrRel_argv`). -/
theorem envRel_main_argc (ι' : PtrMap) {x0 x1 : local_id} (hx : x0 ≠ x1)
    {a : Z} {aid : N} {pl : LLVM2Lean.IR.Ptr} (hpl : pl.tags = [])
    (hι : ι'.blockOf aid = some (pl.blk, Z.ofInt (a.toInt - pl.off.toInt))) :
    EnvRel ι' [some x0, some x1] #[.int 32, .ptr]
      (Maps.add x0 (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 1)))
        (Maps.add x1 (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) Maps.empty))
      #[.int 32 (.val 1), .ptr (.val pl)] := by
  refine ⟨rfl, rfl, fun lvl x hx' => ?_⟩
  match lvl, hx' with
  | 0, hx' =>
    simp at hx'; subst hx'
    exact ⟨_, _, _, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl, rfl, _, TyRel.int 32, valRel_argc ι'⟩
  | 1, hx' =>
    simp at hx'; subst hx'
    refine ⟨_, _, _, ?_, rfl, rfl, _, TyRel.ptr, ValRel.ptr _ _ (ptrRel_argv ι' hpl hι)⟩
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hx]
    exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  | n+2, hx' => simp at hx'

/-! ## The block-entry relation and its initial instances (`R_init0`, `R_init_argc`)

`BlockAt` is what holds at the entry of every block of `@main` on both sides: the LLVM2Lean label
`lb` names the Vellvm block `cur`, and the two local environments agree on the block's *entry
scope* `sc0` (its scope without its code's slots, `Scope.scope_entry`/`scope_entry_succ`), against
LLVM2Lean's entry context `fn.inCtx lb ++ b.params`. It is the environment part of `R` at `R`'s own
map; `R_init0` and `R_init_argc` are its instances at `@main`'s entry, the first conjuncts of
`lock_main0` and `lock_main_argc`. -/

/-- The environments agree at the entry of block `lb`, which is Vellvm's block `cur`. -/
def BlockAt (ι : PtrMap) (w : FnWit) (d : VDef) (fn : Func) (lb : Label)
    (cur : block_id) (l : local_env) (ρ : Env) : Prop :=
  ∃ (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope),
    fn.blocks[lb]? = some b ∧ vblockOf w d lb = some vb ∧ vb.blk_id = cur ∧
    w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code) ∧
    EnvRel ι sc0 (fn.inCtx lb ++ b.params.toArray) l ρ

/-- **`R_init0`**: at the entry of `i32 main()`, Vellvm's empty frame (`callStV … []`) and
LLVM2Lean's empty environment agree at label `0`, Vellvm's `init`, at any map. -/
theorem R_init0 (ι : PtrMap) (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ())
    (hargs : d.df_args = []) (hty : fn.ty.params = []) (s0 : FusedS) (σ2 : state) :
    BlockAt ι w d fn 0 d.df_instrs.init (locals (callStV s0 σ2 [])) #[] := by
  obtain ⟨b, vb, hb, hvb, hid, -, -, -, -, hpar, hin, -, hsc⟩ := entry_block hR hW
  refine ⟨b, vb, d.df_args.map some, hb, hvb, hid, hsc, ?_⟩
  rw [hin, hpar, hty, hargs]; exact EnvRel.nil ι _

/-- **`R_init_argc`**: at the entry of `i32 main(i32 %argc, ptr %argv)`, Vellvm's frame
`argc ↦ 1, argv ↦ pv` (`callSt … (mainArgs pv)`) and LLVM2Lean's `#[1, pl]` agree at label `0`,
at any map `ι'` that sends `argv`'s allocation to `pl`'s block (for instance `argvMap`,
`R_init_argc'`). The premises on `pv` (one provenance id) and `pl` (no tags) are those of
`lock_main_argc`. -/
theorem R_init_argc (ι' : PtrMap) (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ())
    {x0 x1 : local_id} (hargs : d.df_args = [x0, x1]) (hty : fn.ty.params = [.int 32, .ptr])
    (s0 : FusedS) {a : Z} {aid : N} {pl : LLVM2Lean.IR.Ptr} (hpl : pl.tags = [])
    (hι : ι'.blockOf aid = some (pl.blk, Z.ofInt (a.toInt - pl.off.toInt))) :
    BlockAt ι' w d fn 0 d.df_instrs.init (locals (callSt s0 d (mainArgs (a, some [aid]))))
      #[.int 32 (.val 1), .ptr (.val pl)] := by
  obtain ⟨b, vb, hb, hvb, hid, -, -, -, -, hpar, hin, -, hsc⟩ := entry_block hR hW
  refine ⟨b, vb, d.df_args.map some, hb, hvb, hid, hsc, ?_⟩
  have hx : x0 ≠ x1 := by
    have := (Equiv.Whole.Scope.ssa hR).1
    rw [hargs] at this; simpa using this
  rw [hin, hpar, hty, locals_callSt_main s0 d _ hargs, hargs]
  exact envRel_main_argc ι' hx hpl hι

/-- `R_init_argc` in `lock_main_argc`'s premise form, with `ι' = argvMap ι aid a pl`. -/
theorem R_init_argc' (ι : PtrMap) (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ())
    {x0 x1 : local_id} (hargs : d.df_args = [x0, x1]) (hty : fn.ty.params = [.int 32, .ptr])
    (s0 : FusedS) (pv : Vellvm.Semantics.Interfaces.Pointer.ptr) (pl : LLVM2Lean.IR.Ptr)
    (hpv : ∃ a aid, pv = (a, some [aid])) (hpl : pl.tags = []) :
    ∃ ι' : PtrMap, BlockAt ι' w d fn 0 d.df_instrs.init (locals (callSt s0 d (mainArgs pv)))
      #[.int 32 (.val 1), .ptr (.val pl)] := by
  obtain ⟨a, aid, rfl⟩ := hpv
  exact ⟨_, R_init_argc _ hR hW hargs hty s0 hpl (argvMap_aid ι aid a pl)⟩

/-- **Mutation (values).** `BlockAt` checks the values, not only the sizes: with `argc = 2` on
LLVM2Lean's side, Vellvm's `argc ↦ 1` frame is related at no map. -/
theorem not_BlockAt_argc_two (ι' : PtrMap) (hR : FuncRel m w d fn)
    {x0 x1 : local_id} (hargs : d.df_args = [x0, x1])
    (s0 : FusedS) (pv : Vellvm.Semantics.Interfaces.Pointer.ptr) (q : Val) :
    ¬ BlockAt ι' w d fn 0 d.df_instrs.init (locals (callSt s0 d (mainArgs pv)))
      #[.int 32 (.val 2), q] := by
  rintro ⟨b, vb, sc0, hb, hvb, -, hsc, hE⟩
  obtain ⟨vb', hvb', hsc'⟩ := Equiv.Whole.Scope.scope_entry hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have h0 : sc0 = d.df_args.map some := List.append_cancel_right (Option.some.inj hsc')
  rw [h0, hargs] at hE
  obtain ⟨dv, v, t, hl, hρ, -, dt, -, hv⟩ := hE.2.2 0 x0 rfl
  rw [locals_callSt_main s0 d pv hargs, Equiv.Sim.RMLaw.lookup_add_eq] at hl
  cases hl
  simp at hρ; subst hρ
  cases hv

end Equiv.Whole.RelInit
