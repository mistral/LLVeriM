import Equiv.Whole.UBFreeF4VecPadOnlyLib

/-!
# `libIoTop_stmt` (hio part C)

The `io` arm of `vecPadOnly_lib` (`puts`/`putchar`), assembled from the hio parts as named
hypotheses:

* **B** `hHead`: `libIo_head`, stated verbatim; its premises
  are projected from `VPOCtx` (`f4`, `suffix.1`, `defs` at the top frame). The real run of the step is the library body `ld cc dt args` from `x.st`, an output run
  to `Ret (s'', .inr v)`, and `x'.st = callWrite id v s''`. Proved on the n5spec side.
* **A** `hRet`: `PrefixLockLibBodyRet.libBody_ret_noAid`. The
  body's return value has no allocation id.
* **A′** `hTop`: `PrefixLockLibBodyRet.libBody_top`. The body keeps the top
  frame `s.2.1.1`, so `locals s'' = locals x.st`.

The tail fact `libBody_tail` (`hTail`) is not needed: `libIoTop_stmt` is about the top
frame only. The three hypotheses are discharged by the n5spec lemmas, and
`vecPadOnly_lib` follows from `libIoTop_of` with no premise left.
-/

namespace Equiv.Whole.UBFreeF4VecPadOnly

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VCaller VInstrT RunsTo LogE)

set_option autoImplicit false

/-- **Part B** (named hypothesis): exactly the statement of
`PrefixLockLibIoHead.libIo_head`, discharged by `libIo_head` itself. Its premises are the
n5spec-side components of `VPOCtx`, projected in `libIoTop_of`. -/
def LibIoHead : Prop :=
  ∀ {q : mcfg dtyp} {F : FTab} {x x' : VPos},
    Equiv.Corr.InF4D q → Equiv.Whole.PrefixLockCodeSuffix.FrmSuffix x.top →
    (∃ d ∈ q.m_definitions, x.top.bmap = ocfg_map (blks (df_instrs d))) →
    Equiv.Whole.GlueF4.LibCallStep F x x' →
    (∀ i c, x.top.code = i :: c → Equiv.Whole.GlueF4.libIntr? i = none) →
    ∃ (id : instr_id) (ld : function_denotation) (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue))
      (w : Equiv.Out) (s'' : FusedS) (v : dvalue),
      (ld = Vellvm.Semantics.Libraries.puts_denotation ∨ ld = Vellvm.Semantics.Libraries.putchar_denotation) ∧
      Equiv.Whole.GlueF4.OutTo (VRun (mcfg_ctx F) (ld cc dt args) x.st) w (Ret (s'', .inr v)) ∧
      x'.st = Equiv.Sim.Call.callWrite id v s''

/-- **Part A** (named hypothesis): exactly the statement of
`PrefixLockLibBodyRet.libBody_ret_noAid`. -/
def LibBodyRetNoAid : Prop :=
  ∀ (ctx : CallE ~> CFGtop) {ld : function_denotation},
    (ld = Vellvm.Semantics.Libraries.puts_denotation ∨ ld = Vellvm.Semantics.Libraries.putchar_denotation) →
    ∀ (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue)) {s s' : FusedS} {w : Equiv.Out} {y : exc ⊕ dvalue},
    Equiv.Whole.GlueF4.OutTo (VRun ctx (ld cc dt args) s) w (Ret (s', y)) → ∀ v, y = .inr v → Equiv.Whole.RelF3.dvAids v = []

/-- **Part A′** (named hypothesis): exactly the statement of
`PrefixLockLibBodyRet.libBody_top`. -/
def LibBodyTop : Prop :=
  ∀ (ctx : CallE ~> CFGtop) {ld : function_denotation},
    (ld = Vellvm.Semantics.Libraries.puts_denotation ∨ ld = Vellvm.Semantics.Libraries.putchar_denotation) →
    ∀ (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue)) {s s' : FusedS} {w : Equiv.Out} {y : exc ⊕ dvalue},
    Equiv.Whole.GlueF4.OutTo (VRun ctx (ld cc dt args) s) w (Ret (s', y)) → s'.2.1.1 = s.2.1.1

/-- **hio part C**: `libIoTop_stmt` from parts B, A and A′. The new binding is the body's return value
`v` (no aid, `hRet`), and every other local of `s''` is a local of `x.st` (`hTop`). -/
theorem libIoTop_of (hHead : LibIoHead) (hRet : LibBodyRetNoAid) (hTop : LibBodyTop) :
    libIoTop_stmt := by
  intro q F x x' hctx hS _hH _hL hni y w hy
  obtain ⟨id, ld, cc, dt, args, o, s'', v, hld, hO, hx'⟩ :=
    hHead hctx.f4 hctx.suffix.1 (hctx.defs _ List.mem_cons_self) hS hni
  rw [hx'] at hy
  rcases LibStep.callWrite_lookup id v s'' y w hy with rfl | hold
  · exact .inl (hRet _ hld cc dt args hO _ rfl)
  · have htop : s''.2.1.1 = x.st.2.1.1 := hTop _ hld cc dt args hO
    have hloc : locals s'' = locals x.st := congrArg (·.stack_vars) htop
    exact .inr (hloc ▸ hold)

/-- `vecPadOnly_lib_stmt` from the hio parts, via `vecPadOnly_lib_of`. -/
theorem vecPadOnly_lib_of_parts (hHead : LibIoHead) (hRet : LibBodyRetNoAid) (hTop : LibBodyTop) :
    vecPadOnly_lib_stmt :=
  vecPadOnly_lib_of (libIoTop_of hHead hRet hTop)

end Equiv.Whole.UBFreeF4VecPadOnly
