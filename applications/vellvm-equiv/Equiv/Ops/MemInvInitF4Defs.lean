import Equiv.Ops.MemInvInitF4L
import Equiv.Ops.GInitF4
import Equiv.Ops.MemInvInitLoop
import Equiv.Ops.MemInitStore
import Equiv.Corr.FragmentF5

/-!
# Shared definitions for `memInv_init` on F4 modules

The module premise `ModF4`, Vellvm's run `VPre`, the conclusions' local copies `GlobalsRel` and
`PadG`, and the interface between the parts of the proof (`MemInvInitF4.lean`'s docstring):
* `VSplit` (`MemInvInitF4V`): Vellvm's run, cut into its memory steps from `build_main_args`'
  state `a4`;
* `padF4`: `μ.pad`, the globals' padding at their blocks (global `j` is block `j + 1`);
* `MapDesc`: the map after the pairing, global `j`'s allocation on block `j + 1`
  (`MemInvInitF4A`);
* `NoFrag`: no LLVM2Lean byte is a pointer fragment (`MemInvInitF4N`);
* `GlobalsLow`: the named premise on Vellvm's global addresses.
-/

namespace Equiv.Ops.MemInvInitF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Corr (atomD2)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **The globals' pointers are related** at `μ.ι` (local copy of `GlueF4.GlobalsInv`): global `i`
of `q` is bound in Vellvm's global environment `genv` to a pointer related
to LLVM2Lean's `s.addrs.globals[i]`. -/
def GlobalsRel (μ : MemMap) (q : mcfg dtyp) (genv : rmap dvalue) (s : St) : Prop :=
  ∀ (i : Nat) (g : global dtyp), q.m_globals[i]? = some g → ∃ pv pl,
    RM.find g.g_ident genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
    s.addrs.globals[i]? = some pl ∧ PtrRel μ.ι pv (.val pl)

/-- **`μ.pad` names existing non-stack blocks** (`InstrF3.MemF3.padG`'s statement). -/
def PadG (μ : MemMap) (m : Mem) : Prop :=
  ∀ b o, μ.pad b o = true → ∃ k, m.meta? b = some k ∧ k.kind ≠ .stack

/-- The F4 premises on the module pair that `memInv_init_F4_*` uses: the globals related by `Corr`
(`GlobalRel`), each initialiser either an F2 atom at a byte-sized memory type (F4's clause) or an F5
atom at an F5 memory type (F5's clause, `Corr.globalOkD5`'s conjuncts: `float`/`double` leaves and
their literals) (`ginit_iniOf`'s `hok`), Vellvm's names distinct, no kernel. -/
structure ModF4 (q : mcfg dtyp) (m : Module) : Prop where
  globals : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList
  ok : ∀ g ∈ q.m_globals, ((∀ e, g.g_exp = some e → atomD2 e = true) ∧
    Equiv.Ops.LayoutMemTy.byteTy g.g_typ = true) ∨
    ((∀ e, g.g_exp = some e → Equiv.Corr.atomD5 (q.m_globals.map (·.g_ident)) e = true) ∧
    Equiv.Corr.memTyD5 g.g_typ = true)
  nodup : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
    q.m_globals.map (·.g_ident)).Nodup
  noKernel : m.kernels = []

/-- Vellvm's run up to `@main`'s call, before the call's frame: `build_main_args ["todo"]` from
the interpreter's initial state to `s1`, then `build_global_environment q` to `s0`
(`interpreter_main_entry_F4` passes through both; `mcfg_ba_F4` gives `hba`). -/
def VPre (q : mcfg dtyp) (s0 : FusedS) : Prop :=
  ∃ s1 a, TopRet (build_main_args [string.ofString "todo"] : MCFGtop _)
      (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) s1 a ∧
    TopRet (build_global_environment q) s1 s0 ()


open Vellvm.Semantics.Implementations.Memory (read_byte_raw_mem)

/-- `μ.pad` for F4: global `j`'s block is `j + 1` (`Mem.empty` has the null block 0), padded where
its type is (`Ty.isPad`, within its store size). -/
def padF4 (m : Module) : BlockId → Nat → Bool
  | 0, _ => false
  | j + 1, i => match m.globals.toList[j]? with
    | some g => decide (i < g.ty.storeSize) && g.ty.isPad i
    | none => false

/-- **Vellvm's run from a start state `σs`, cut into memory steps** (`MemInvInitF4V.vpre_splitG`):
from `σs`, one allocation per declaration slot (`ysD`, to `sD`) and per global (`ysG`, in order, to
`sA`), then one store per global (`ws`, to `s0.1`). Global `j` is bound in `s0`'s global environment
to `ysG[j]`'s address and id, of its store size. `σs` is `build_main_args`' state `a4` for `@main`
(`VSplit`) and `initial_state` for a call (`interpreter_gen`). -/
structure VSplitG (q : mcfg dtyp) (σs : VState) (s0 : FusedS) (sD sA : VState) (ysD ysG : List AllocE)
    (ws : List (dtyp × (Z × N) × dvalue)) : Prop where
  allocsD : VAllocs σs ysD sD
  allocsG : VAllocs sD ysG sA
  lenG : ysG.length = q.m_globals.length
  glob : ∀ j (hj : j < q.m_globals.length), ∃ y, ysG[j]? = some y ∧
    Maps.lookup q.m_globals[j].g_ident s0.2.2 = some (vptr (y.2.1, some [y.1])) ∧
    y.2.2 = MainEntryF4.SS q.m_globals[j].g_typ ∧ 0 < y.2.1.toInt
  stores : VStores sA ws s0.1
  ws_eq : ws = (q.m_globals.zip ysG).map fun gy => (gy.1.g_typ, (gy.2.2.1, gy.2.1), (GInitF4.iniOf gy.1).1)
  /-- No Vellvm byte at address 0. -/
  zero : read_byte_raw_mem (memV s0.1) (Z.ofInt 0) = none
  single : ∃ g, Memory_stack_frame_stack (state_memory_stack s0.1) = .Singleton g
  /-- One allocation per non-intrinsic declaration or definition slot (`declTab`). -/
  lenD : ysD.length = (declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).length

/-- **Vellvm's run to `@main`, cut into memory steps** (`MemInvInitF4V.vpre_split`): `VSplitG` from
`build_main_args`' state `a4`, whose ids 1 and 2 (argv and its string) stay untouched. -/
structure VSplit (q : mcfg dtyp) (s0 : FusedS) (sD sA : VState) (ysD ysG : List AllocE)
    (ws : List (dtyp × (Z × N) × dvalue)) : Prop
    extends VSplitG q MemInvVOnlyExamples.a4 s0 sD sA ysD ysG ws where
  /-- Every new id is above `build_main_args`' ids 1 and 2. -/
  fresh : ∀ y ∈ ysD ++ ysG, 2 < y.1.toNat
  /-- `build_main_args`' bytes (ids 1 and 2) are untouched. -/
  args : ArgsBytes s0.1

/-- **The entry state of a call**: `interpreter_gen`'s initial state after
`build_global_environment q`. It is `VPre` without `build_main_args`, word for word
`Whole.FnF4.VPreCall` (which is stated in `Whole`). -/
def VPreC (q : mcfg dtyp) (s0 : FusedS) : Prop :=
  TopRet (build_global_environment q)
    (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) s0 ()

/-- **The map after the pairing** (`MemInvInitF4A.memInv_core`): exactly the globals are mapped,
global `j`'s allocation `ysG[j]` to block `j + 1` at its Vellvm address, of its store size. -/
structure MapDesc (q : mcfg dtyp) (ysG : List AllocE) (μ : MemMap) : Prop where
  back : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ j y, j < q.m_globals.length ∧
    ysG[j]? = some y ∧ aid = y.1 ∧ b = j + 1 ∧ base = y.2.1
  fwd : ∀ j y, ysG[j]? = some y → μ.ι.blockOf y.1 = some (j + 1, y.2.1) ∧ μ.size y.1 = y.2.2

/-- No LLVM2Lean byte is a pointer fragment (byte-sized globals; `PtrFragCanon` is then vacuous). -/
def NoFrag (m : Mem) : Prop := ∀ b o q j as, m.byteAt b o ≠ .frag q j as

/-- **Vellvm's globals are low**: each global's address `a` in the
global environment has `a + 2·store size < 2^63`, so LLVM2Lean's block (`allocSize ≤ 2·storeSize`)
paired at `a` stays below `2^63` (`VAddrBound`). A named premise of `memInv_init_F4_*` only. -/
def GlobalsLow (q : mcfg dtyp) (genv : rmap dvalue) : Prop :=
  ∀ g ∈ q.m_globals, ∀ a aid, Maps.lookup g.g_ident genv = some (vptr (a, some [aid])) →
    a.toInt + 2 * MainEntryF4.SS g.g_typ < 2 ^ 63

end Equiv.Ops.MemInvInitF4
