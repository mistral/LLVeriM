import Equiv.Sim.StoreW6
import Equiv.Sim.AddrOpdF6W
import Equiv.Whole.RelF6LiveW
import Equiv.Whole.ExcusedF6StoreW
import Equiv.Sim.InstrF6Mem
import Equiv.Whole.RunHypF6XFacts
import Equiv.Whole.RelF6AdCarry
import Equiv.Whole.GepFactsF6

/-!
# The `store` class at `wild := true` (proof)

`storeSim6W : StoreW6.StoreW6Stmt p ws m F genv o`, the store half of G4's load/store slice. The proof
is `InstrF6Mem.storeSim6`'s, with the facts it reads at `false` replaced by their `wild := true` forms:

| F6a fact (at `false`) | here | why |
|---|---|---|
| `InstrF6Mem.store_core6` (`MemF6.store`, `hprov`, `valNoprov w = false`, `SerFragFacing`) | `store_core6W` (`InstrF6StoreW.MemF6.storeW`, `hpr : WildPairV v w`) | `PtrBytesOk … true` asks only `InRange64`; the pairing is `serFragFacingW`'s premise |
| `InstrF6Mem.opd_val6` (provenance from `LocalsLive6`'s (L0), `NoNoprov`) | `opd_val6W` (`WildPairV`) | a local's pairing is `EnvRel6 true`'s `WildPairs6` (read directly) |
| `AddrOpdF6.addr_opd6` (`NoNoprov ρ`) | `AddrOpdF6W.addr_opd6W` (`AidOpd`) | `¬ F6.BadWild` gives `AidOpd` (`RelF6LiveW.aidOpd_access`) |
| `RelF6.livePtr4_access_memF6` | `RelF6.livePtr4_accessW` | over `LiveF6 … true`; reads `MemF6`'s `live`/`owned` only |
| `ExcusedF6.store_excused_bad4` | `ExcusedF6.store_excused_bad4W` | (L0) read only at the operand's local, `MemF6 … true` |
| `EnvRel.push_none` | `EnvRel.push_none` + `wildPairs6_push_none` | `EnvRel6 true` is `EnvRel ∧ WildPairs6` |
| `InstrF6Mem.localsLive6_of_liveF6` | `localsLive6_of_liveF6W` | `GepFactsF6.localsLive6_of_liveF6W` |

`StoreW6Stmt`'s premises are used as in `storeSim6`: `ArgvSealedOpd` gives `store_core6W`'s
`¬ ArgvAid` (kept from `store_core6`), `InF6`'s facts give the store's shape, `¬ Bad6` gives the range
(`BadStoreRange`), the address (`BadWild`, `BadDangling`) and the non-excused head (`Bad4`).

Duplication: `store_core6W`, `opd_val6W`, `store_sim6AW` and `storeSim6W` are twins of
`InstrF6Mem`'s `store_core6`/`opd_val6`/`store_sim6A`/`storeSim6` (about 450 lines) with the changes
above; `localsLive6_of_liveF6W` is `GepFactsF6.localsLive6_of_liveF6W` (the one proof).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Handlers.Memory
open Equiv.Bridge (MemMap VState TyRel ValRel)
open Equiv.Corr (CorrP)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.F6 (RunHypF6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
open Equiv.Sim.InstrF6Mem

namespace Equiv.Sim.StoreW6

/-- **The pairing clause after a `none` slot** (`Instr.EnvRel.push_none` for `WildPairs6`): a level
past `sc` names no local. -/
theorem wildPairs6_push_none {sc : Equiv.Corr.Scope} {l : Vellvm.Semantics.Handlers.local_env}
    {ρ : LLVM2Lean.IR.Env} {w : LLVM2Lean.IR.Val} (hlen : sc.length = ρ.size)
    (h : Equiv.Whole.WildPairsF6.WildPairs6 sc l ρ) :
    Equiv.Whole.WildPairsF6.WildPairs6 (sc ++ [none]) l (ρ.push w) := by
  intro lvl x dv w' hx hl hρ
  by_cases hlt : lvl < sc.length
  · rw [List.getElem?_append_left hlt] at hx
    rw [Array.getElem?_push] at hρ
    simp only [show lvl ≠ ρ.size by omega, ↓reduceIte] at hρ
    exact h lvl x dv w' hx hl hρ
  · rw [List.getElem?_append_right (by omega)] at hx
    rcases Nat.lt_or_ge (lvl - sc.length) 1 with h1 | h1
    · have : lvl - sc.length = 0 := by omega
      rw [this] at hx; simp at hx
    · rw [List.getElem?_eq_none (by simpa using h1)] at hx; cases hx

mutual
/-- **A value with no pointer leaf is paired** (`WildPairsF6.WildPairV` holds off pointer
leaves), under `ValRel`. -/
theorem wildPairV_of_noPtr {ι : Equiv.Bridge.PtrMap} : ∀ {dt : dtyp} {v : dvalue} {w : LLVM2Lean.IR.Val},
    ValRel ι dt v w → (∀ q, ¬ Equiv.Sim.InstrF3.PtrIn q v) → Equiv.Whole.WildPairsF6.WildPairV v w
  | _, _, _, .int _ _, _ => by simp [Equiv.Whole.WildPairsF6.WildPairV, Equiv.Whole.WildPairsF6.WildPair]
  | _, _, _, .float _, _ => by simp [Equiv.Whole.WildPairsF6.WildPairV, Equiv.Whole.WildPairsF6.WildPair]
  | _, _, _, .double _, _ => by simp [Equiv.Whole.WildPairsF6.WildPairV, Equiv.Whole.WildPairsF6.WildPair]
  | _, _, _, .ptr q _ _, h => absurd .base (h q)
  | _, _, _, .none, _ => by simp [Equiv.Whole.WildPairsF6.WildPairV, Equiv.Whole.WildPairsF6.WildPair]
  | _, _, _, .poison _ t _, _ => by cases t <;> simp [Equiv.Whole.WildPairsF6.WildPairV, Equiv.Whole.WildPairsF6.WildPair]
  | _, _, _, .struct _ _ _ _ hf, h => by
      simpa [Equiv.Whole.WildPairsF6.WildPairV] using
        wildPairL_of_noPtrF hf (fun q u hu hq => h q (.struct hu hq))
  | _, _, _, .arr _ _ _ _ _ _ _ he, h => by
      simpa [Equiv.Whole.WildPairsF6.WildPairV] using
        wildPairL_of_noPtrE he (fun q u hu hq => h q (.array hu hq))
  | _, _, _, .vec _ _ _ _ _ _ _ he, h => by
      simpa [Equiv.Whole.WildPairsF6.WildPairV] using
        wildPairL_of_noPtrE he (fun q u hu hq => h q (.array hu hq))

theorem wildPairL_of_noPtrF {ι : Equiv.Bridge.PtrMap} :
    ∀ {dts : List dtyp} {vs : List dvalue} {ws : List LLVM2Lean.IR.Val},
    Equiv.Bridge.ValRelFields ι dts vs ws → (∀ q u, u ∈ vs → ¬ Equiv.Sim.InstrF3.PtrIn q u) →
    Equiv.Whole.WildPairsF6.WildPairV.WildPairL vs ws
  | _, _, _, .nil, _ => by simp [Equiv.Whole.WildPairsF6.WildPairV.WildPairL]
  | _, _, _, .cons hv hf, h => by
      simp only [Equiv.Whole.WildPairsF6.WildPairV.WildPairL]
      exact ⟨wildPairV_of_noPtr hv (fun q hq => h q _ (by simp) hq),
        wildPairL_of_noPtrF hf (fun q u hu hq => h q u (by simp [hu]) hq)⟩

theorem wildPairL_of_noPtrE {ι : Equiv.Bridge.PtrMap} :
    ∀ {dt : dtyp} {vs : List dvalue} {ws : List LLVM2Lean.IR.Val},
    Equiv.Bridge.ValRelElts ι dt vs ws → (∀ q u, u ∈ vs → ¬ Equiv.Sim.InstrF3.PtrIn q u) →
    Equiv.Whole.WildPairsF6.WildPairV.WildPairL vs ws
  | _, _, _, .nil _, _ => by simp [Equiv.Whole.WildPairsF6.WildPairV.WildPairL]
  | _, _, _, .cons hv he, h => by
      simp only [Equiv.Whole.WildPairsF6.WildPairV.WildPairL]
      exact ⟨wildPairV_of_noPtr hv (fun q hq => h q _ (by simp) hq),
        wildPairL_of_noPtrE he (fun q u hu hq => h q u (by simp [hu]) hq)⟩
end

/-- **`RelF6.LiveF6` gives `WalkOkF6.LocalsLive6`**: `GepFactsF6.localsLive6_of_liveF6W`, at any `wild`
(one proof, kept under this name for its callers). -/
theorem localsLive6_of_liveF6W {μ : MemMap} {ex : Option local_id} {x : Equiv.Whole.RunHypF3.VPos}
    {ρ : LLVM2Lean.IR.Env} {mem : LLVM2Lean.IR.Mem} {wild : Bool}
    (h : Equiv.Whole.RelF6.LiveF6 μ ex x ρ mem wild) :
    Equiv.Whole.WalkOkF6.LocalsLive6 μ mem ex (Equiv.Sim.VInstr.locals x.st) ρ wild :=
  Equiv.Whole.GepFactsF6.localsLive6_of_liveF6W h

section Block
variable [LLVM2Lean.IR.Who]

omit [LLVM2Lean.IR.Who] in
/-- **The core of a `store` at `wild := true`** (`InstrF6Mem.store_core6` at `MemF6 … true`, through
`InstrF6StoreW.MemF6.storeW`): the stored value's pointer leaves are in `[0, 2^64)` (`hrange`) and
paired (`hpr`, a wildcard leaf against a `.noprov` value); no provenance premise. -/
theorem store_core6W {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {v : dvalue} {w : LLVM2Lean.IR.Val}
    {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta} {al : Nat}
    (hM : MemF6 μ σ m true Ad) (ht : TyRel dt t) (hd : memTyD6 dt = true) (hs : t.sized = true)
    (hv : ValRel μ.ι dt v w) (hadm : t.admits w = true)
    (hrange : ∀ a ∈ Equiv.Whole.F6.ptrLeaves v, Equiv.Bridge.InRange64 a)
    (hpr : Equiv.Whole.WildPairsF6.WildPairV v w)
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k)
    (hna : ¬ Equiv.Whole.RelF6.ArgvAid aid)
    (hx : ¬ Equiv.Sim.InstrF3.BlockExcused μ aid k (addr.toInt - base.toInt)
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat al true) :
    Equiv.Ops.MemResultRel.Strict (fun (s', _) (_, m') => MemF6 μ s' m' true Ad)
      (Equiv.Ops.runMemE (handle_memoryM (Store dt (Equiv.Ops.vptr (addr, some [aid])) v)) σ)
      ((LLVM2Lean.IR.Mem.store m t (.val (Equiv.Ops.blockPtr b addr base)) w al).map ((), ·)) := by
  obtain ⟨-, hlay, hlo, hbv, hst⟩ := good6_of ht hd
  obtain ⟨hoff, hpos, hacc⟩ := Equiv.Sim.InstrF3.accessOk_of_not_blockExcused hk hx
  rw [hlay.1] at hpos hacc
  refine (Equiv.Ops.MemInv.store μ σ m hM.inv dt t ⟨Equiv.Bridge.toTy?_eq_some_iff.mpr ht, hlo⟩ hbv hst
    hpos v w hv hadm addr aid b base hι hoff al hacc).imp fun ⟨σ', u⟩ ⟨_, m'⟩ hr hL hI => ?_
  obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL; cases he
  have hla : Equiv.Ops.LayoutAgree dt t := ⟨Equiv.Bridge.toTy?_eq_some_iff.mpr ht, hlo⟩
  exact Equiv.Sim.InstrF6StoreW.MemF6.storeW hM hI dt t hla hbv hst v w hv hrange hpr
    addr aid b base hι hoff al hr hL'


open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4 Equiv.Sim.InstrF4Mem
  Equiv.Sim.MemF5Helpers
open Equiv.Sim.LocalsLive4 (atomVal4)
open Equiv.Sim.OpdF5 (atomVal5)

/-- **`store` at `wild := true`** (`InstrF6Mem.store_sim6A` at `EnvRel6 true`, `LocalsLive6 … true` and
`MemF6 … true`): the address through `AddrOpdF6W.addr_opd6W` (`hW : AidOpd` in place of `NoNoprov`), the
stored value's pairing `hval`'s `WildPairV` in place of `valNoprov w = false`, `hpre` without the
provenance conjunct, and `store_core6W`. The output pushes `.unit` on both conjuncts of `EnvRel6 true`
(`wildPairs6_push_none`). Everything else is `store_sim6A`'s. -/
theorem store_sim6AW {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {Γ : LLVM2Lean.IR.Ctx}
    {l : Vellvm.Semantics.Handlers.local_env} {ρ : LLVM2Lean.IR.Env} {σ : VState} {s : LLVM2Lean.IR.St}
    {n : int_ast} {dt : dtyp} {v e : exp dtyp} {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd}
    {t : LLVM2Lean.IR.Ty} {vo p : LLVM2Lean.IR.Opd} {a : Nat}
    (cfg : LLVM2Lean.IR.SemCfg) (f : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (lb : LLVM2Lean.IR.Label) (o : FVM.Orc) (genv : Vellvm.Syntax.RawIdMaps.rmap dvalue)
    (Side : MemMap → Vellvm.Semantics.Handlers.local_env → LLVM2Lean.IR.Env → VState → LLVM2Lean.IR.St → Prop)
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 true μ.ι sc Γ l ρ) (ht : TyRel dt t)
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    (hal : Equiv.Corr.AlignRel anns (Equiv.Corr.accDefaults t) a)
    (hd : memTyD6 dt = true) (hae : Equiv.Sim.LocalsLive4.atomD4 e = true)
    (hacc : Equiv.Corr.accessAnnOkD anns = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.store t vo p a false none {}) = .ok ())
    {ex : Option local_id} (hW : Equiv.Sim.AddrOpdF6W.AidOpd ex l e)
    (hL : Equiv.Whole.WalkOkF6.LocalsLive6 μ s.mem ex l ρ true)
    (hLe : ∀ y (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local y) →
      Maps.lookup y l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some y →
      Equiv.Sim.LocalsLive4.LivePtr4 μ s.mem q)
    (hxa : NotArgv ex e) (hG : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF6 μ σ s.mem true Ad) (hA : s.accessFree = true) (hfr : s.mem.frames ≠ [])
    (hnex : ¬ Equiv.Sim.LocalsLive4.ExcusedRest4 genv μ s.mem l
      ((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md))
    (hval : ∃ (dv : dvalue) (w : LLVM2Lean.IR.Val), atomVal5 l genv (some dt) v = some dv ∧
      EvalsTo ρ vo o s w ∧ ValRel μ.ι dt dv w ∧ Equiv.Whole.WildPairsF6.WildPairV dv w)
    (hpre : ∀ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (dv : dvalue),
      atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some (Equiv.Ops.vptr (addr, some [aid])) →
      μ.ι.blockOf aid = some (b, base) → atomVal5 l genv (some dt) v = some dv →
      (∀ q ∈ Equiv.Whole.F6.ptrLeaves dv, Equiv.Bridge.InRange64 q) ∧
      ¬ Equiv.Whole.RelF6.ArgvAid aid)
    (hside : ∀ (σ' : VState) (m' : LLVM2Lean.IR.Mem) (av dv : dvalue),
      atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some av →
      atomVal5 l genv (some dt) v = some dv →
      Equiv.Ops.runMemE (handle_memoryM (Store dt av dv)) σ = .raise_ret (σ', ()) →
      Equiv.Sim.CodeSim4.RecKeep4 s.mem m' → Side μ l (ρ.push .unit) σ' (s.setMem m')) :
    Equiv.Whole.WalkOkF6.CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md)]
      [.store t vo p a false none {}] true Ad := by
  obtain ⟨hwo, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hcp : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok () :=
    hwo (p, .ptr 0) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hsz : t.sized = true := by
    simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
    exact hsh.1
  obtain ⟨dv, w, hdv3, hwv, hvr, hpr⟩ := hval
  obtain ⟨av, pp, hav3, hpe, hcase⟩ := Equiv.Sim.AddrOpdF6W.addr_opd6W o hE.1 hO hae hLe hW hxa hG hgo hcp
  simp only [Equiv.Sim.LocalsLive4.ExcusedRest4, not_exists, not_and, not_or] at hnex
  obtain ⟨hsz0, hAE, hVA⟩ := hnex av (by simpa [Equiv.Ops.ptrT] using hav3)
  obtain ⟨hty, hlay, hlo, hbv, hstor⟩ := good6_of ht hd
  obtain ⟨hAa, ha0⟩ := accAlign_eqS (dt := dt) hacc hal
  have hao : LLVM2Lean.IR.alignOr t a = a := by simp [LLVM2Lean.IR.alignOr, ha0]
  have hal' := fun hp => assert_alignment_okS av anns (storeAlignMsg md) hVA hp
  have hadm : t.admits w = true := by
    obtain ⟨t', ht', hw'⟩ := hvr.hasTy
    obtain rfl := ht.unique ht'
    exact LLVM2Lean.IR.Sound.admits_of_hasTy t w hw'
  have hspos : 0 < t.storeSize := by rw [← hlay.1]; omega
  rw [hAa] at hAE
  obtain ⟨vbs, c, hser, -, hbr⟩ := Equiv.Ops.ser_ok μ.ι hvr t hty hlo hbv hstor []
  have hdvb : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt dv none = .raise_ret vbs := by
    simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes]
    rw [hser]
    show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
    simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
  have hvbs : vbs ≠ [] := by
    intro h; have := hbr.length; rw [h, LLVM2Lean.IR.length_encode] at this; simp at this; omega
  have hloc : ∀ (st : FusedS), locals st = l → globals st = genv →
      atomVal5 (locals st) (globals st) (some dt) v = some dv ∧
      atomVal4 (locals st) (globals st) (some (.DTYPE_Base .DTYPE_Pointer)) e = some av :=
    fun st h h' => by rw [h, h']; exact ⟨hdv3, hav3⟩
  have hV : ∀ {T : Type} (va : Option _) (kv : Unit → CFGtop T),
      ITree.bind (denote_code [((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md)] va) kv =
        ITree.bind (denote_instr ((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va)
          (fun _ => kv ()) := by
    intro T va kv
    rw [denote_code_cons, bind_bind]
    simp only [denote_code_nil, bind_ret_l]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hι, rfl, hlive⟩
  · -- a poison address: UB on both sides
    refine .inr ⟨storePoisonMsg md, "memory access through a poison pointer", s, ?_, ?_⟩
    · intro T O r _hU _hI va kv st _h1 h2 h3
      rw [hV va kv]
      exact Equiv.Sim.InstrF5Mem.VRun5_store_poison r n dt v e anns md va (fun _ => kv ()) st dv
        (hloc st h2 h3).1 (hloc st h2 h3).2
    · intro call tm rest
      simp only [List.singleton_append]
      exact blockStep_store6_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe (.inl rfl) _
        (by simp [LLVM2Lean.IR.Mem.store, LLVM2Lean.IR.Mem.deref]; rfl)
  · -- empty provenance: UB on both sides; LLVM2Lean's pointer is in block 0
    rcases assert_alignment_cases (Equiv.Ops.vptr (addr, some [])) anns (storeAlignMsg md) with halok | halub
    rotate_left
    · refine .inr ⟨storeAlignMsg md, "null pointer dereference", s, ?_, ?_⟩
      · intro T O r _hU _hI va kv st _h1 h2 h3
        rw [hV va kv]
        exact Equiv.Sim.InstrF5Mem.VRun5_store_misaligned r n dt v e anns md va (fun _ => kv ()) st dv _ _
          (hloc st h2 h3).1 (hloc st h2 h3).2 halub
      · intro call tm rest
        simp only [List.singleton_append]
        exact blockStep_store6_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe
          (.inr (.inl ⟨_, rfl⟩)) _
          (by simp [LLVM2Lean.IR.Mem.store, LLVM2Lean.IR.Mem.deref, hstor, hadm, LLVM2Lean.IR.Mem.check]; rfl)
    obtain ⟨msg, hm⟩ := store_noprov_ub dt σ dv vbs addr hdvb hM.inv.rel hvbs
    refine .inr ⟨msg, "null pointer dereference", s, ?_, ?_⟩
    · intro T O r hU _hI va kv st h1 h2 h3
      rw [hV va kv]
      exact Equiv.Sim.InstrF5Mem.VRun5_store_ub r n dt v e anns md va (fun _ => kv ()) st dv _ msg
        (hloc st h2 h3).1 (hloc st h2 h3).2 (by intro h; cases h) halok (by rw [h1]; exact hm) hU
    · intro call tm rest
      simp only [List.singleton_append]
      exact blockStep_store6_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe
        (.inr (.inl ⟨_, rfl⟩)) _
        (by simp [LLVM2Lean.IR.Mem.store, LLVM2Lean.IR.Mem.deref, hstor, hadm, LLVM2Lean.IR.Mem.check]; rfl)
  · -- an allocation's pointer
    obtain ⟨k, hk, -⟩ := hlive.meta hι
    have hbe : ¬ BlockExcused μ aid k (addr.toInt - base.toInt)
        (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat a true :=
      fun h => hAE ⟨addr, aid, b, base, k, rfl, hι, hk, h⟩
    obtain ⟨hoff, -, -⟩ := accessOk_of_not_blockExcused hk hbe
    obtain ⟨hrange, hna⟩ := hpre addr aid b base dv hav3 hι hdv3
    have hS := store_core6W hM ht hd hsz hvr hadm hrange hpr hι hk hna hbe
    generalize hr : Equiv.Ops.runMemE (handle_memoryM (Store dt (Equiv.Ops.vptr (addr, some [aid])) dv)) σ = R at hS
    generalize hLs : LLVM2Lean.IR.Mem.store s.mem t (.val (Equiv.Ops.blockPtr b addr base)) w a = L at hS
    have hnp : Equiv.Ops.vptr (addr, some [aid]) ≠ DVALUE_Base DVALUE_Poison := by intro h; cases h
    rcases L with eL | m'
    · simp only [Except.map] at hS
      cases hS with
      | ub msg why =>
        refine .inr ⟨msg, why, s, ?_, ?_⟩
        · intro T O r hU _hI va kv st h1 h2 h3
          rw [hV va kv]
          exact Equiv.Sim.InstrF5Mem.VRun5_store_ub r n dt v e anns md va (fun _ => kv ()) st dv _ msg
            (hloc st h2 h3).1 (hloc st h2 h3).2 hnp (hal' (by intro p hp h; cases hp; cases h))
            (by rw [h1]; exact hr) hU
        · intro call tm rest
          simp only [List.singleton_append]
          exact blockStep_store6_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe
            (.inr (.inl ⟨_, rfl⟩)) _ (by rw [hao]; exact hLs)
      | oom msg => exact absurd hLs (store_val_ne_oomS _ _ _ _ _)
    · simp only [Except.map] at hS
      cases hS with
      | val a' b' hMF =>
      obtain ⟨σ', u⟩ := a'
      obtain ⟨bs, hwb⟩ := Equiv.Ops.runMemE_store_write σ dt addr aid dv hr
      have hbase := hM.vab.base aid b base k hι hk
      have hz := write_bytes_zeroS hM.inv.rel addr aid bs hwb (by omega) hM.vab.zero
      obtain ⟨fr, frs, hfrs⟩ : ∃ fr frs, s.mem.frames = fr :: frs := by
        cases h : s.mem.frames with
        | nil => exact absurd h hfr
        | cons fr frs => exact ⟨fr, frs, rfl⟩
      obtain ⟨q, k', hq, -, -, -, rfl⟩ := LLVM2Lean.IR.Mem.store_eq_ok hLs
      refine .inl ⟨μ, l, ρ.push .unit, σ', s.setMem _, ⟨MemMap.Le.refl _, ?_, hMF, ?_,
        AllocaNew.refl _ _ _ _, AllocaFresh.single (fun _ _ h => by cases h),
        Equiv.Whole.GlueF6Step.CodeKeep6.of4 (CodeKeep4.of3 (CodeKeep.same
          (fun b0 k0 hk0 => by simpa using hk0)
          (fun fr0 h0 b0 hb0 => ⟨fr0, by simpa using h0, hb0⟩)
          (fun fr0 h0 b0 hb0 => ⟨fr0, by simpa using h0, hb0⟩))),
        fun fs f0 h => ⟨f0, by rw [hz.1, h]⟩, ⟨⟨fr, fr, frs, hfrs, by simpa using hfrs⟩, rfl, rfl, rfl, rfl, rfl⟩,
        ?_, ?_, ?_⟩, rfl,
        hside _ _ _ _ hav3 hdv3 (by cases u; exact hr) fun b0 k0 hk0 => .inl (by simpa using hk0)⟩
      · exact ⟨by simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, LLVM2Lean.IR.Inst.resultTy] using
          EnvRel.push_none (t := .void) (w := .unit) hE.1,
          by simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf] using wildPairs6_push_none (w := .unit) hE.1.1 hE.2⟩
      · refine ⟨fun x0 v0 hx0 hex0 q0 hq0 => ?_, trivial⟩
        have := hL.1 x0 v0 hx0 hex0 q0 hq0
        simpa [Equiv.Whole.WalkOkF6.LivePtr6, Equiv.Whole.WalkOkF6.StackPtr6,
          Equiv.Sim.LocalsLive4.HeapPtr, Equiv.Sim.LocalsLive4.GlobalPtr] using this
      · intro T O r va kv st h1 h2 h3
        rw [hV va kv]
        have hwl : withLocals (σ', st.2) l = (σ', st.2) := by subst h2; exact withLocals_locals _
        rw [hwl]
        exact Equiv.Sim.InstrF5Mem.VRun5_store_ok r n dt v e anns md va (fun _ => kv ()) st dv _ σ'
          (hloc st h2 h3).1 (hloc st h2 h3).2 hnp (hal' (by intro p hp h; cases hp; cases h))
          (by rw [h1]; exact hr)
      · intro call tm rest
        simp only [List.singleton_append]
        exact blockStep_store6 cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe
          (.inr (.inl ⟨_, rfl⟩)) _ (by rw [hao]; exact hLs)
      · intro x0 v0 hx0 hex0 addr0 aid0 hp0
        exact .inl ⟨x0, v0, addr0, hx0, hex0, hp0⟩

/-- **The stored operand of a `store` at `wild := true`** (`InstrF6Mem.opd_val6` at `EnvRel6 true`):
the same three cases, concluding `WildPairsF6.WildPairV` in place of the provenance facts. A local's
pairing is `EnvRel6 true`'s `WildPairs6` (read directly); a `ptr` constant is
poison, `null` or a global's pointer against `.val`; a pointer-free constant has no pointer leaf
(`wildPairV_of_noPtr`). -/
theorem opd_val6W {μ : MemMap} {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {Γ : LLVM2Lean.IR.Ctx}
    {l : Vellvm.Semantics.Handlers.local_env} {ρ : LLVM2Lean.IR.Env} {s : LLVM2Lean.IR.St}
    {dt : dtyp} {v : exp dtyp} {vo : LLVM2Lean.IR.Opd} {t : LLVM2Lean.IR.Ty} (o : FVM.Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 true μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc dt v vo)
    (ha : Equiv.Corr.atomD5 gl v = true) (hd : memTyD6 dt = true)
    (hk : Equiv.Corr.isLocalD v = true ∨ dt = .DTYPE_Base .DTYPE_Pointer ∨ Equiv.Corr.ptrFreeD dt = true)
    (ht : TyRel dt t) (hc : LLVM2Lean.IR.Opd.check m Γ vo t = .ok ())
    (hG : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s) (hgo : GlobalOpd m v) :
    ∃ (dv : dvalue) (w : LLVM2Lean.IR.Val), atomVal5 l genv (some dt) v = some dv ∧
      EvalsTo ρ vo o s w ∧ ValRel μ.ι dt dv w ∧
      Equiv.Whole.WildPairsF6.WildPairV dv w := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.1.2.2 lvl x hx
    have htt : t' = t := by
      simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
      have hc' : t' = t ∧ t.sized = true := by simpa [LLVM2Lean.IR.req] using hc
      exact hc'.1
    subst htt
    obtain rfl := TyRel.inj ht' ht
    refine ⟨dv, w, by simp [atomVal5, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hl],
      EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ), hv,
      hE.2 lvl x dv w hx hl hρ⟩
  | const hK =>
    rcases hk with hk | rfl | hpf
    · cases hK <;> simp [Equiv.Corr.isLocalD] at hk
    · cases ht
      obtain ⟨a, w, h1, h2, h3⟩ := Equiv.Sim.AddrOpdF6W.addr_opd6W (ex := none) o hE.1 (.const hK)
        (Equiv.Sim.InstrF5Mem.atomD4_of_opdRel_ptr5 (.const (sc := sc) hK) ha)
        (fun _ _ he => by subst he; cases hK) (fun _ _ he => by subst he; cases hK)
        (fun _ h => by cases h) hG hgo hc
      refine ⟨a, .ptr w, Equiv.Sim.OpdF5.atomVal5_of_atomVal4 h1, h2, ?_⟩
      rcases h3 with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hb, rfl, -⟩
      · exact ⟨ValRel.poison _ (.ptr 0) rfl, by simp [Equiv.Whole.WildPairsF6.WildPairV, Equiv.Whole.WildPairsF6.WildPair]⟩
      · exact ⟨.ptr _ _ (.nullBlock addr), by simp [Equiv.Whole.WildPairsF6.WildPairV, Equiv.Whole.WildPairsF6.WildPair]⟩
      · exact ⟨.ptr _ _ (.alloc addr aid b base hb),
          by simp [Equiv.Whole.WildPairsF6.WildPairV, Equiv.Whole.WildPairsF6.WildPair]⟩
    · obtain ⟨dv, w, h1, h2, h3⟩ := Equiv.Sim.OpdF5.opd_sim5_pf (H := LLVM2Lean.IR.Mem) (genv := genv)
        (gl := gl) hE.1 (.const (sc := sc) hK) (by simp [Equiv.Corr.tatomD5, memTyD6_tyD5 _ hd, ha]) hpf ht hc
      exact ⟨dv, w, h1, EvalsTo.of_pure h2, h3,
        wildPairV_of_noPtr h3 (noPtr_of_valRel h3 ht (tyNoPtr_of_ptrFree ht hpf)).1⟩

end Block

section
variable (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : Vellvm.Syntax.RawIdMaps.rmap dvalue)
  (o : FVM.Orc)

/-- **`StoreW6Stmt`'s step at any `Rq`, `Ad` and `Bx`**:
`storeSim6W_rq`'s proof under `RunHypF6X Adm p` and `[AdCarry Ad E New]`. `¬ Bx x` is not read: the
run facts the default proof took from `¬ Bad6` (`Bad4`, `BadStoreRange`, `BadWild`, `BadDangling`)
are `RunHypF6X`'s clauses 0, 2, 3 and 5 at the head's `Reach6` (`RunHypF6XFacts`); `Adm` is not
read. `MemF6 … true Ad` is read through `store_sim6AW` (generic in `Ad`, `store_core6W` by `AdCarry`)
and the `Ad`-free fields (`.live`, `.owned`, `.vab`, `.inv`) of the excuse and liveness lemmas.

The G3 live-run check compares Vellvm's
memory against LLVM2Lean's (`MemRel.bytesV`, `LiveAgree`) after every store head on the
all-premise rows: 0 failures in the list run over population, F6p, F6q and g78probes (3,212,156
bytes and 347,069 live checks). -/
theorem storeSim6W_X (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hAS : Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .store) true (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hP
  cases hI with
  | store ht hann hvo hO hal =>
    rename_i n dt v e anns t vo pL a
    obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
    have hRq : Rq x = [] := by
      rw [hRqN x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode])]
      simp [Equiv.Whole.F6.Rq6, hcode, Equiv.Whole.GlueF4.headMalloc]
    rw [hRq]
    have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
        Equiv.Corr.instrMentionsD y (.INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns) = false := by
      intro y hy
      have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hbm
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
      have := h0.1.2 _ him
      simpa using this
    have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h)
      (Equiv.Corr.InstRel.store (n := n) (md := md) ht hann hvo hO hal)
    have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
    have hA : s.accessFree = true := hFL.2.2.2.2.2.1
    have hfr : s.mem.frames ≠ [] := by
      obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
    have hL : Equiv.Whole.WalkOkF6.LocalsLive6 μ s.mem (Equiv.Corr.argvOf d) (Equiv.Sim.VInstr.locals st) ρ
        true := by
      have := localsLive6_of_liveF6W hinv.1; rwa [hst] at this
    have hMx : MemF6 μ x.st.1 s.mem true Ad := by rw [hst]; exact hMF
    have hD : ¬ Equiv.Whole.F6.BadDangling F x := Equiv.Whole.RunHypF6XFacts.not_dangling_X hrun hR
    have hWd : ¬ Equiv.Whole.F6.BadWild F x := Equiv.Whole.RunHypF6XFacts.not_wild_X hrun hR
    have ho : ((DTYPE_Base DTYPE_Pointer : dtyp), e) ∈ Equiv.Whole.F6.headAccessOps x := by
      simp [Equiv.Whole.F6.headAccessOps, Equiv.Whole.RunHypF3.headAccess, hcode,
        Equiv.Whole.GlueF4.headMemIntr]
    have hAid : Equiv.Sim.AddrOpdF6W.AidOpd (Equiv.Corr.argvOf d) (Equiv.Sim.VInstr.locals st) e := by
      have := Equiv.Whole.RelF6.aidOpd_access hWd ho (Equiv.Corr.argvOf d); rwa [hst] at this
    have hLe : ∀ y (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local y) →
        Maps.lookup y (Equiv.Sim.VInstr.locals st) = some (DVALUE_Base (DVALUE_Pointer q)) →
        Equiv.Corr.argvOf d ≠ some y → Equiv.Sim.LocalsLive4.LivePtr4 μ s.mem q := by
      intro y q he hv hex
      exact Equiv.Whole.RelF6.livePtr4_accessW hinv.1 hMx.live hMx.owned hD hWd ho he
        (by rw [hst]; exact hv) hex
    have hxa : Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) e := by
      refine Equiv.Sim.InstrF3.NotArgv.of_not_mentions fun y hy => ?_
      have := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hbm him
      simp [Equiv.Corr.instrMentionsD] at this
      exact this.2
    letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
    obtain ⟨-, -, hA5, -, hn⟩ := store_facts6 hp hdm hbm him
    have hF : memTyD6 dt = true ∧ Equiv.Sim.LocalsLive4.atomD4 e = true ∧
        Equiv.Corr.accessAnnOkD anns = true ∧ Equiv.Sim.InstrF4Mem.GlobalOpd m e := by
      obtain ⟨h1, -, h2, h3, -⟩ := store_facts6 hp hdm hbm him
      refine ⟨h1, Equiv.Sim.InstrF5Mem.atomD4_of_opdRel_ptr5 hO h2, h3, ?_⟩
      cases e
      case EXP_Ident i =>
        cases i
        case ID_Global g =>
          exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using h2)
        all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
      all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
    have hnex : ¬ Equiv.Sim.LocalsLive4.ExcusedRest4 genv μ s.mem (Equiv.Sim.VInstr.locals st)
        ((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) := by
      -- an excused head is `Bad4` at `x` (`ExcusedF6.store_excused_bad4W`), refuted by clause 0
      intro hE
      refine Equiv.Whole.RunHypF6XFacts.not_bad4_X hrun hR
        (Equiv.Whole.ExcusedF6.store_excused_bad4W hcode hn hF.2.2.1 hMx hinv hD hWd hxa hC hGL ?_
        (by rw [hst]; exact hFV.2.1) hGLog hLG hCG (by rw [hst]; exact hE))
      intro g hg; subst hg
      simpa [Equiv.Corr.atomD5] using hA5
    cases hIm with
    | store ht' hann' hvo' hO' hal' =>
    obtain ⟨-, hv5, -, -, -⟩ := store_facts6 hp hdm hbm him
    have hwf := Equiv.Sim.Instr.Inst.wf_ok hw
    have hcv : LLVM2Lean.IR.Opd.check m _ vo t = .ok () :=
      hwf.1 (vo, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hgv : Equiv.Sim.InstrF4Mem.GlobalOpd m v := by
      cases v
      case EXP_Ident i =>
        cases i
        case ID_Global g =>
          exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using hv5)
        all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
      all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
    have hxv : Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) v := by
      refine Equiv.Sim.InstrF3.NotArgv.of_not_mentions fun y hy => ?_
      have := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hbm him
      simp [Equiv.Corr.instrMentionsD] at this
      exact this.1
    -- `¬ F6.BadStoreRange`: every pointer leaf of the stored value is in `[0, 2^64)`
    have hrange : ∀ dv, Equiv.Sim.OpdF5.atomVal5 (Equiv.Sim.VInstr.locals st) genv (some dt) v = some dv →
        ∀ q ∈ Equiv.Whole.F6.ptrLeaves dv, Equiv.Bridge.InRange64 q := by
      intro dv hdv q hq
      refine Classical.byContradiction fun hr => ?_
      refine Equiv.Whole.RunHypF6XFacts.not_storeRange_X hrun hR ⟨_, dt, v, _, anns, md, c, dv, q, hcode, ?_, hq, hr⟩
      rw [hst]
      exact fun r _ k => Equiv.Sim.OpdF5.VRun_atom5 r _ _ k _ _ (by rw [hFV.2.1]; exact hdv)
    -- `InF6`'s `opdPtrOkD`: no aggregate constant with a `ptr` leaf is stored
    have hk := store_opdPtrOk6 hp hdm hbm him
    obtain ⟨dv0, w0, hdv0, hev0, hrel0, hpr0⟩ := opd_val6W o hE hvo' hv5 hF.1 hk ht' hcv hGL hgv
    refine store_sim6AW {} cl.f cl.fn lb o genv _ hE ht' hO' hal' hF.1 hF.2.1 hF.2.2.1 hw hAid hL hLe hxa hGL
      hF.2.2.2 hMF hA hfr hnex ⟨dv0, w0, hdv0, hev0, hrel0, hpr0⟩ ?pre ?side
    case pre =>
      intro addr aid b base dv hae hb hdv
      rw [hdv0] at hdv; cases hdv
      refine ⟨hrange _ hdv0, ?_⟩
      -- `¬ ArgvAid aid`: the address operand's value carries no `argv` aid (`hAS`, `ArgvSealedF6`)
      have hev : Equiv.Whole.RunHypF3.EvalTo F (some (.DTYPE_Base .DTYPE_Pointer)) e x.st
          (Equiv.Ops.vptr (addr, some [aid])) :=
        fun r _ k => Equiv.Sim.OpdF5.VRun_atom5 r _ _ k _ _ (by
          rw [hst, hFV.2.1]; exact Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hae)
      exact hAS x _ c ((.DTYPE_Base .DTYPE_Pointer : dtyp), e) _ hR hcode (by simp [Equiv.Corr.instrOpdsD]) hev aid
        (by simp [Equiv.Whole.RelF3.dvAids, Equiv.Ops.vptr, Equiv.Bridge.VPtr.aid?])
    case side =>
      -- `StepSide6` after the store: no alloca, the locals are kept, a new byte's aids are the stored
      -- value's (`LeafConcl4`, by `atomAids5`), and the roots are kept (`RecKeep4`, no new slot)
      intro σ' m' av dv hav hdv hR hk
      rw [hdv0] at hdv; cases hdv
      have hgl : Equiv.Sim.VInstr.globals x.st = genv := by rw [hst]; exact hFV.2.1
      have hgp := Equiv.Whole.RelF4.globPtrs_of_inv hG x hgl
      have hav5 : Equiv.Sim.OpdF5.atomVal5 (Equiv.Sim.VInstr.locals x.st) (Equiv.Sim.VInstr.globals x.st)
          (some dt) v = some dv0 := by
        rw [hgl, hst]; exact hdv0
      have hev := Equiv.Sim.OpdF5.VRun_atom5 (Equiv.Sim.VInstr.VRunner (mcfg_ctx F) dvalue) (some dt) v
        ITree.Ret x.st dv0 hav5
      simp only [Equiv.Sim.VInstr.VRunner, ITree.bind_ret_r, Equiv.Sim.VInstr.VRun_ret] at hev
      have hnm : ∀ y, Equiv.Corr.argvOf d = some y → Equiv.Corr.mentionsD y v = false := by
        intro y hy
        have := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hbm him
        simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
        exact this.1
      have horig : ∀ aid ∈ Equiv.Whole.RelF3.dvAids dv0,
          (∃ y u, Maps.lookup y (Equiv.Sim.VInstr.locals x.st) = some u ∧ Equiv.Corr.argvOf d ≠ some y ∧
            aid ∈ Equiv.Whole.RelF3.dvAids u) ∨
          (Equiv.Whole.GlueF4.globalLogE (Equiv.Corr.lower p) x aid).isSome = true ∨
          (x.log aid).isSome = true := by
        intro aid ha
        rcases Equiv.Whole.WalkLeafF5.atomAids5 (mcfg_ctx F) (Equiv.Corr.lower p) x hgp dt v hv5 x.st dv0
          hev aid ha with ⟨y, u, hl, hm, hu⟩ | hg
        · refine .inl ⟨y, u, hl, fun hy => ?_, hu⟩
          have := hnm y hy
          simp only at hm
          rw [this] at hm; cases hm
        · exact .inr (.inl hg)
      have hclean : Equiv.Sim.InstrF6Store.CleanP (fun pp : Equiv.Bridge.VPtr => ∀ aid, Equiv.Bridge.VPtr.aid? pp = some aid →
          (∃ y u, Maps.lookup y (Equiv.Sim.VInstr.locals x.st) = some u ∧ Equiv.Corr.argvOf d ≠ some y ∧
            aid ∈ Equiv.Whole.RelF3.dvAids u) ∨
          (Equiv.Whole.GlueF4.globalLogE (Equiv.Corr.lower p) x aid).isSome = true ∨
          (x.log aid).isSome = true) dv0 :=
        ⟨Equiv.Sim.InstrF6Store.noBV_of_valRel hrel0, fun a ha aid haid =>
          horig aid (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs (vptr_aid?_some haid)
            (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn (ptrIn_of_mem_ptrLeaves _ ha)))⟩
      obtain ⟨hty, -, hlo, hbv, hstor⟩ := good6_of ht' hF.1
      obtain ⟨vbs, c', hser, -, hbr⟩ := Equiv.Ops.ser_ok μ.ι hrel0 _ hty hlo hbv hstor []
      have hdvb : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt dv0 none = .raise_ret vbs := by
        simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes]
        rw [hser]
        show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
        simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
      have hPB := Equiv.Sim.InstrF6Store.ser_ptrs hclean hdvb
      obtain ⟨bs, hbs, hkept⟩ := Equiv.Whole.RelF4.store_kept _ dt av dv0 hR
      rw [hdvb] at hbs; cases hbs
      refine ⟨fun y t0 anns0 h => by simp at h, fun y _ => by rw [hst], fun log' hlog => ?_, ?_⟩
      · have hl' : log' = x.log := hlog
        subst hl'
        refine Equiv.Whole.RelF4.leafConcl4_of_locals _ x _ _ _ (by simp [hst]) fun z mb aid0 hr => ?_
        rcases hkept z _ hr with h | h
        · left; rw [hst]; exact h
        · right
          intro aid ha
          obtain ⟨lb, hlb⟩ := byteRel_of_mem hbr mb h
          obtain ⟨pp, idx, rfl, hpp⟩ := mbAids_ptr hlb ha
          exact hPB _ h pp idx rfl aid hpp
      · rw [Equiv.Whole.RootsF4Walk.codeSlots_snoc]
        have hRt' : Equiv.Whole.RelF4.RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre)
            (Equiv.Sim.VInstr.locals st) ρ (s.setMem m') :=
          fun y hy v0 q0 hv0 hq0 => Equiv.Whole.RootsF4Walk.rootVal_keep (s := s) (s' := s.setMem m') (Equiv.Bridge.MemMap.Le.refl _) hk rfl
            (hRt y hy v0 q0 hv0 hq0)
        exact Equiv.Whole.RelF4.rootsF4_push_nonptr hRt' (fun q h => by cases h)
          (fun i => by simp [Equiv.Corr.slotOf]) rfl rfl
  | op h => rename_i e _; cases e <;> simp [Equiv.Whole.WalkStepF6.cls6] at hP <;> (try split at hP) <;> simp_all
  | call _ => simp [Equiv.Whole.WalkStepF6.cls6] at hP
  | alloca => simp [Equiv.Whole.WalkStepF6.cls6] at hP
  | load => simp [Equiv.Whole.WalkStepF6.cls6] at hP

/-- **`StoreW6Stmt`** (`InstrF6Mem.storeSim6` at `CodeStep6 … true`; module docstring):
`storeSim6W_X` at `AddrAgreeNoArgv` and `Bad6` (`RunHypF6` is `RunHypF6X (AddrAdmissible p) p`). -/
theorem storeSim6W_rq (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hAS : Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq) :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .store) true Rq :=
  storeSim6W_X p ws m F genv o hC hc hp hrun hAS hRqN

/-- **`storeSim6W` at `Rq6`** (`storeSim6W_rq` by `rqStd_rq6`). -/
theorem storeSim6W : StoreW6Stmt p ws m F genv o := fun hC hc hp hrun hAS =>
  storeSim6W_rq p ws m F genv o hC hc hp hrun hAS Equiv.Whole.F6.rqStd_rq6

end

end Equiv.Sim.StoreW6
