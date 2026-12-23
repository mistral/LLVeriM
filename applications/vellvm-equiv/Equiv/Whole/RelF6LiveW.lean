import Equiv.Whole.RelF6Live
import Equiv.Sim.AddrOpdF6W

/-!
# An accessed pointer of F6 at `wild := true`

`RelF6Live.livePtr4_access` reads (L0) of `LiveF6` at `wild := false`: a local's pointer leaf is
`some [aid]` or `some []`. At `wild := true`, (L0) (`RelF6.LeafProv6 true`) also admits `p.2 = none`
(an `inttoptr` result), which is no `LivePtr4`. At an *access* that case is excluded by RunHypF6's
clause 3 (`F6.NoWildAccess`, `F6.BadWild`: an accessed operand has `VPtr.aid? = none`), so:

* `livePtr4_accessW`: `livePtr4_access` over `LiveF6 … wild`, with `¬ F6.BadWild F x` next to
  `¬ F6.BadDangling F x`. The conclusion (`LivePtr4`) is unchanged; this is the load/store/memory
  intrinsic `hLe` at `wild := true`.
* `livePtr4_accessW_memF6`: the same, with `LiveAgree`/`StackOwned` read from `MemF6`.
* `aidOpd_access`: `¬ F6.BadWild F x` gives `AddrOpdF6W.AidOpd` at an accessed operand, the `hW`
  of `AddrOpdF6W.addr_opd6W`.

At `wild := false` `livePtr4_accessW` is `livePtr4_access` (its `hW` unused), so no existing statement
changes. Rule 6: `RelF6LiveWExamples`.
-/

namespace Equiv.Whole.RelF6

open Equiv.Bridge (MemMap)
open Equiv.Sim.InstrF3 (PtrIn)
open Equiv.Sim.LocalsLive4 (LivePtr4)
open Equiv.Whole.RunHypF3 (VPos FTab EvalTo)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV
open Vellvm.Syntax.RawIdMaps Equiv.Sim.VInstr
open LLVM2Lean.IR (Mem Env)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- A local `i` holding `q` evaluates (`EvalTo`) to `q` as the operand `o`. -/
private theorem evalTo_local {F : FTab} {x : VPos} {o : dtyp × exp dtyp} {i : local_id}
    {q : Equiv.Bridge.VPtr} (he : o.2 = EXP_Ident (ID_Local i))
    (hv : Maps.lookup i (locals x.st) = some (DVALUE_Base (DVALUE_Pointer q))) :
    EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer q)) := by
  rw [he]
  exact fun r _ k => Equiv.Sim.InstrF4Mem.VRun_atom4 r (some o.1) _ k x.st _
    (by simpa [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3,
      Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] using hv)

/-- **`¬ BadWild` gives `AidOpd` at an accessed operand** (module docstring): the local an accessed
operand names holds a pointer with one allocation id. -/
theorem aidOpd_access {F : FTab} {x : VPos} (hW : ¬ F6.BadWild F x)
    {o : dtyp × exp dtyp} (ho : o ∈ F6.headAccessOps x) (ex : Option local_id) :
    Equiv.Sim.AddrOpdF6W.AidOpd ex (locals x.st) o.2 :=
  fun _ q he hv _ hq => hW ⟨o, q, ho, evalTo_local he hv, hq⟩

/-- `RelF6.livePtrB_of_vlive` over `LiveF6 … wild`: it reads only `LocalsLiveF6`'s aid clause and
`ArgvOnly4`, which do not depend on `wild`. -/
theorem livePtrB_of_vliveW {μ : MemMap} {ex : Option local_id} {x : VPos} {ρ : Env} {mem : Mem}
    {wild : Bool} (hL : LiveF6 μ ex x ρ mem wild) (hA : LiveAgree μ.ι x.st.1 mem)
    (hO : StackOwned mem)
    {i : local_id} {v : dvalue} (hv : Maps.lookup i (locals x.st) = some v) (hex : ex ≠ some i)
    {addr : Z} {aid : N} (hp : PtrIn (addr, some [aid]) v) (hlv : F6.VLiveAid x.st.1 aid) :
    Equiv.Sim.InstrF4Mem.LivePtrB μ mem (addr, some [aid]) := by
  obtain ⟨⟨-, -, h1, -⟩, -, -, hAO, -⟩ := hL
  have hpm := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hp
  have haid := Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs (p := (addr, some [aid])) rfl hpm
  rcases h1 i v hv aid haid with hG | ⟨b, r, k, fam, hb, hk, hkind, hpad, -⟩ |
      ⟨le, b, k, -, hb, hk, hh, -, hs, hpad⟩
  · obtain ⟨b, r, k, hb, hk, hgc⟩ := hG
    obtain ⟨b', r', k', hb', hk', hl, hh, hpad⟩ := hAO i v hv hex aid haid ⟨b, r, k, hb, hk, hgc⟩
    rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
    exact .inr (.inr ⟨addr, aid, b, r, k, rfl, hb, hk, hgc, hl, hh, hpad⟩)
  · exact .inr (.inl ⟨addr, aid, b, r, k, fam, rfl, hb, hk, hkind, hpad⟩)
  · obtain ⟨k', hk', hal⟩ := (hA aid b le.base hb).1 hlv
    rw [hk] at hk'; cases hk'
    exact .inl ⟨addr, aid, b, le.base, k, rfl, hb, hk, hs, hal, hh, hO b k hk hs hal, hpad⟩

/-- **An accessed local holds a `LivePtr4` pointer, at any `wild`** (module docstring):
`livePtr4_access` over `LiveF6 … wild`, with `¬ F6.BadWild` excluding (L0)'s `p.2 = none` leaf. -/
theorem livePtr4_accessW {μ : MemMap} {ex : Option local_id} {x : VPos} {ρ : Env} {mem : Mem}
    {wild : Bool} {F : FTab} (hL : LiveF6 μ ex x ρ mem wild) (hA : LiveAgree μ.ι x.st.1 mem)
    (hO : StackOwned mem) (hD : ¬ F6.BadDangling F x) (hW : ¬ F6.BadWild F x)
    {o : dtyp × exp dtyp} (ho : o ∈ F6.headAccessOps x)
    {i : local_id} {q : Equiv.Bridge.VPtr} (he : o.2 = EXP_Ident (ID_Local i))
    (hv : Maps.lookup i (locals x.st) = some (DVALUE_Base (DVALUE_Pointer q))) (hex : ex ≠ some i) :
    LivePtr4 μ mem q := by
  have h0 : LeafProv6 true q := by
    have h := hL.1.1 i _ hv q (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn .base)
    cases wild with
    | false => rcases h with h | h; exact .inl h; exact .inr (.inl h)
    | true => exact h
  obtain ⟨addr, pr⟩ := q
  rcases h0 with ⟨aid, ha⟩ | ha | ha
  · simp only at ha; subst ha
    have hlv : F6.VLiveAid x.st.1 aid := by
      refine Classical.byContradiction fun hn => ?_
      exact hD ⟨o, DVALUE_Base (DVALUE_Pointer (addr, some [aid])), addr, aid, ho,
        evalTo_local he hv, rfl, hn⟩
    exact (livePtrB_of_vliveW hL hA hO hv hex .base hlv).live4
  · exact .inr (.inr (.inr ha))
  · exfalso
    simp only at ha; subst ha
    exact hW ⟨o, (addr, none), ho, evalTo_local he hv, rfl⟩

/-- `livePtr4_accessW` with `LiveAgree` and `StackOwned` read from `MemF6` (`.live`, `.owned`), at
any lock flag `wM` (neither field reads the lock). -/
theorem livePtr4_accessW_memF6 {μ : MemMap} {ex : Option local_id} {x : VPos} {ρ : Env} {mem : Mem}
    {wild : Bool} {F : FTab} (hL : LiveF6 μ ex x ρ mem wild) {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {wM : Bool} (hM : MemF6 μ x.st.1 mem wM Ad)
    (hD : ¬ F6.BadDangling F x) (hW : ¬ F6.BadWild F x) {o : dtyp × exp dtyp}
    (ho : o ∈ F6.headAccessOps x)
    {i : local_id} {q : Equiv.Bridge.VPtr} (he : o.2 = EXP_Ident (ID_Local i))
    (hv : Maps.lookup i (locals x.st) = some (DVALUE_Base (DVALUE_Pointer q))) (hex : ex ≠ some i) :
    LivePtr4 μ mem q :=
  livePtr4_accessW hL hM.live hM.owned hD hW ho he hv hex

end Equiv.Whole.RelF6
