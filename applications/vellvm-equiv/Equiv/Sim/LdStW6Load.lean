import Equiv.Sim.LdStW6
import Equiv.Sim.AddrOpdF6W
import Equiv.Whole.RelF6LiveW
import Equiv.Whole.ExcusedF6LoadW
import Equiv.Sim.LoadPostF6W
import Equiv.Sim.InstrF6MemW
import Equiv.Sim.LoadWildPairF6W
import Equiv.Whole.WildPairsF6Push
import Equiv.Whole.RelF6AddrExceptSites
import Equiv.Whole.RelF6AdCarry
import Equiv.Whole.RunHypF6XFacts
import Equiv.Whole.GepFactsF6

/-!
# the `load` class at `wild := true` (proof)

`loadSim6W : LdStW6.LoadW6Stmt p ws m F genv o`, the load half of G4's load/store slice.
The proof is `InstrF6Mem.loadSim6`'s, against the
wild-general twins of the four facts it reads at `false`:

| F6a fact (at `false`) | here | why |
|---|---|---|
| `InstrF6Mem.localsLive6_of_liveF6` | `localsLive6_of_liveF6W` | (L0) at `true` has the `p.2 = none` leaf, which is `NullOrWild6 true` |
| `AddrOpdF6.addr_opd6` (`hN : NoNoprov ρ`) | `AddrOpdF6W.addr_opd6W` (`hW : AidOpd`) | `NoprovOk6 true` is `True`; `¬ F6.BadWild` gives `AidOpd` (`RelF6LiveW.aidOpd_access`) |
| `RelF6.livePtr4_access_memF6` | `RelF6.livePtr4_accessW_memF6` | the same, over `LiveF6 … wild` |
| `ExcusedF6.load_excused_bad4` | `ExcusedF6.load_excused_bad4W` | its (L0) is read only at the operand's local |
| `LoadPostF6.loadPost_livePtr6` | `LoadPostF6W.loadPost_livePtr6_mpW` | `MemPtrsLive6 … true` (G7) has the `p.2 = none` leaf, which is `NullOrWild6 true` |
| `LoadPtrsPostF6.load_leaf_kind` / `load_aids_logG` | `LoadPostF6W.load_leaf_kindW` / `load_aids_logGW` | the same, at `MemPtrsLive6 … true` |
| `OpSimF6.LocalsLive6.add` (`valNoprov w = false`) | `LocalsLive6.addW` | `NoprovOk6 true` is `True` |

`load_sim6AW` is `InstrF6Mem.load_sim6A` at G3's `wild` text (full.walk): the
locals invariant is `EnvRel6 wild` (its `toEnvRel` feeds `addr_opd6W`), the memory input is
`MemF6 … wild` and the pre-state byte lock is `PtrBytesFrag … wild`. The memory facts are
`InstrF6MemW`'s (`load_core6` at `{wild}`, `refusal_none_ptr6W`, `ptr_leaf_run6W`). At `true` a
wildcard byte faces `.bits` and reloads as `.noprov` (`LoadPostF6WExamples.ld_wild_noprov`), so the
post-state's `valNoprov w = false` holds only at `false` (`load_valNoprov6`). At `true` the new local
keeps `WildPairs6` through `EnvRel6.push`, with the loaded value's `WildPairV v' w` from
`LoadWildPairF6W.load_wildPairV6W`. `loadSim6W` reads `MemF6 … true` and `PtrBytesFrag … true` from
`CodeStep6`'s input and drops the old `hNP` premise.

Dedup: the F6a load proof and its `wild` twin share one body.
`load_sim6AC` is the address-generic core (premise `hAC`: the address case given `Opd.check`);
`load_sim6AW` instantiates it through `addr_opd6W`, and `InstrF6Mem.load_sim6A` (stated here, same
name and type) through `addr_opd6`. `loadSim6Wild (wild : Bool)` is the step proof;
`InstrF6Mem.loadSim6`/`loadStep6` are its instances at `false` and `loadSim6W` at `true`.
Remaining duplication:
`ExcusedF6LoadW`'s `access_case_of6W`/`access_case_of_heap6W`/`load_excused_bad4W` repeat the F6a
proofs with `hP0` read at the operand only.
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
open Equiv.Whole.WalkStepF6 (LoadStep6 StoreStep6)
open Equiv.Whole.F6 (RunHypF6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Sim.InstrF6Mem

namespace Equiv.Sim.LdStW6

/-- **`RelF6.LiveF6` gives `WalkOkF6.LocalsLive6`**: `GepFactsF6.localsLive6_of_liveF6W`, at any `wild`
(one proof, kept under this name for its callers). -/
theorem localsLive6_of_liveF6W {μ : MemMap} {ex : Option local_id} {x : Equiv.Whole.RunHypF3.VPos}
    {ρ : LLVM2Lean.IR.Env} {mem : LLVM2Lean.IR.Mem} {wild : Bool}
    (h : Equiv.Whole.RelF6.LiveF6 μ ex x ρ mem wild) :
    Equiv.Whole.WalkOkF6.LocalsLive6 μ mem ex (Equiv.Sim.VInstr.locals x.st) ρ wild :=
  Equiv.Whole.GepFactsF6.localsLive6_of_liveF6W h

/-- **A new local whose pointer leaves are `LivePtr6 … true`** keeps `LocalsLive6 … true`
(`OpSimF6.LocalsLive6.add` at `true`: no `valNoprov` premise, since `NoprovOk6 true` is `True`). -/
theorem LocalsLive6.addW {μ : MemMap} {mem : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : Vellvm.Semantics.Handlers.local_env} {ρ : LLVM2Lean.IR.Env} {x : local_id} {v : dvalue}
    {w : LLVM2Lean.IR.Val} (h : Equiv.Whole.WalkOkF6.LocalsLive6 μ mem ex l ρ true)
    (hv : ex ≠ some x → ∀ p, Equiv.Sim.InstrF3.PtrIn p v → Equiv.Whole.WalkOkF6.LivePtr6 μ mem p true) :
    Equiv.Whole.WalkOkF6.LocalsLive6 μ mem ex (Maps.add x v l) (ρ.push w) true := by
  refine ⟨fun y u hy hey p hp => ?_, trivial⟩
  rw [Equiv.Sim.RMLaw.lookup_add] at hy
  by_cases hxy : x = y
  · subst hxy; simp only [ite_true, Option.some.injEq] at hy; subst hy; exact hv hey p hp
  · simp only [hxy, ite_false] at hy; exact h.1 y u hy hey p hp

section Block
variable [LLVM2Lean.IR.Who]

open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4 Equiv.Sim.InstrF4Mem
  Equiv.Sim.MemF5Helpers
open Equiv.Sim.LocalsLive4 (atomVal4)

/-- **`load` at F6, at any `wild`, from the address operand's case** (the common proof of
`load_sim6AW` and `InstrF6Mem.load_sim6A`): `hAC` is `AddrOpdF6W.addr_opd6W`'s or
`AddrOpdF6.addr_opd6`'s conclusion, given the operand's type check. The locals invariant is
`EnvRel6 wild`, the memory `MemF6 … wild`, the pre-state lock `PtrBytesFrag … wild`; `hpost`
concludes `LocalsLive6 … wild`, and gets `valNoprov w = false` only at `false`. -/
theorem load_sim6AC {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {Γ : LLVM2Lean.IR.Ctx}
    {l : Vellvm.Semantics.Handlers.local_env} {ρ : LLVM2Lean.IR.Env} {σ : VState} {s : LLVM2Lean.IR.St} {x : local_id}
    {dt : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd}
    {t : LLVM2Lean.IR.Ty} {p : LLVM2Lean.IR.Opd} {a : Nat}
    (cfg : LLVM2Lean.IR.SemCfg) (f : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (lb : LLVM2Lean.IR.Label) (o : FVM.Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (Side : MemMap → Vellvm.Semantics.Handlers.local_env → LLVM2Lean.IR.Env → VState → LLVM2Lean.IR.St → Prop)
    {wild : Bool} (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (ht : TyRel dt t)
    (hal : Equiv.Corr.AlignRel anns (Equiv.Corr.accDefaults t) a) (hmd : Equiv.Corr.loadMdNone md = true)
    (hd : memTyD6 dt = true)
    (hacc : Equiv.Corr.accessAnnOkD anns = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ (.load t p a false {} none {}) = .ok ())
    {ex : Option local_id}
    (hM : MemF6 μ σ s.mem wild Ad) (hA : s.accessFree = true) (hfr : s.mem.frames ≠ [])
    (hnex : ¬ Equiv.Sim.LocalsLive4.ExcusedRest4 genv μ s.mem l
      ((.IId x, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md))
    (hpre : ∀ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z),
      atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some (Equiv.Ops.vptr (addr, some [aid])) →
      μ.ι.blockOf aid = some (b, base) →
      PtrLeavesOne σ dt addr ∧ LLVM2Lean.IR.NullBlk s.mem ∧
      (∀ aid' b' base', μ.ι.blockOf aid' = some (b', base') → s.mem.labelAt b' = false) ∧
      Equiv.Ops.PtrBytesFrag μ σ s.mem wild ∧
      (∀ k, s.mem.meta? b = some k → k.live = .alive →
        (Equiv.Ops.blockPtr b addr base).off.toNat + t.storeSize ≤ k.size →
        dt ≠ .DTYPE_Base .DTYPE_Pointer → ∀ i < t.storeSize, ∀ q j as,
        s.mem.byteAt b ((Equiv.Ops.blockPtr b addr base).off.toNat + i) = .frag q j as →
        s.mem.unnamedAt q.blk = false ∧
        ∀ aid' base', μ.ι.blockOf aid' = some (q.blk, base') → ¬ E aid'))
    (hpost : ∀ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (v' : dvalue)
      (w : LLVM2Lean.IR.Val),
      atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some (Equiv.Ops.vptr (addr, some [aid])) →
      μ.ι.blockOf aid = some (b, base) →
      Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ = .raise_ret (σ, v') →
      LLVM2Lean.IR.Mem.loadU s.mem t (.val (Equiv.Ops.blockPtr b addr base)) a = .ok w →
      ValRel μ.ι dt v' w → (wild = false → Equiv.Whole.RelF3.valNoprov w = false) →
      Equiv.Whole.WalkOkF6.LocalsLive6 μ s.mem ex (Maps.add x v' l) (ρ.push w) wild ∧
      Equiv.Whole.WalkOkF6.CodeLeaf6 m μ μ s s ex l (Maps.add x v' l) ∧
      Side μ (Maps.add x v' l) (ρ.push w) σ s)
    (hAC : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok () →
      ∃ (av : dvalue) (w : LLVM2Lean.IR.PPtr),
        atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some av ∧
        EvalsTo ρ p o s (.ptr w) ∧ AddrCase4 μ s.mem av w) :
    Equiv.Whole.WalkOkF6.CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md)] [.load t p a false {} none {}] wild Ad := by
  obtain ⟨hwo, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok () :=
    hwo _ (by simp [LLVM2Lean.IR.Inst.opdTys]; rfl)
  have hsz : t.sized = true := by
    simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
    exact hsh.1.1
  obtain ⟨-, hlay, -, -, hst⟩ := good6_of ht hd
  obtain ⟨hacc', ha0⟩ := accAlign_eqS (dt := dt) hacc hal
  have hao : LLVM2Lean.IR.alignOr t a = a := by simp [LLVM2Lean.IR.alignOr, ha0]
  obtain ⟨av, w, hav, hpw, hcase⟩ := hAC hc
  by_cases hex : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat = 0 ∨
      AccessExcused μ s.mem av (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat
        (accAlign dt anns) false ∨ VAlignFails av anns
  · exact absurd ⟨av, hav, hex⟩ hnex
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
      atomVal4 (locals st) (globals st) (some (.DTYPE_Base .DTYPE_Pointer)) e = some av := by
    intro st h2 h3; rw [h2, h3]; exact hav
  rcases hcase with ⟨rfl, rfl⟩ | hw0 | ⟨addr, aid, b, base, rfl, hι, rfl, hlive⟩
  · -- poison address: UB on both sides
    obtain ⟨msg, hm⟩ := load_nonptr_ub dt (.DVALUE_Base .DVALUE_Poison) σ (by intro q h; cases h)
    obtain ⟨why, hv⟩ := loadU_bad s.mem t .poison (LLVM2Lean.IR.alignOr t a) (.inl rfl)
    refine .inr ⟨msg, why, s, ?_, ?_⟩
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
    · refine .inr ⟨loadAlignMsg md, why, s, ?_, fun call tm rest =>
        blockStep_load4_err cfg m call f fn lb tm ρ rest t p a _ o s hA hpw _ hv⟩
      intro T O r _hU _hI va kv st _h1 h2 h3
      rw [hV va kv]
      exact VRun4_load_misaligned r x dt _ e anns md va _ st _ _ hmd (hav' st h2 h3) halub
    obtain ⟨msg, hm⟩ := load_noprov_ub dt σ addr hM.inv.rel (Nat.pos_of_ne_zero hn0)
    refine .inr ⟨msg, why, s, ?_, fun call tm rest =>
      blockStep_load4_err cfg m call f fn lb tm ρ rest t p a _ o s hA hpw _ hv⟩
    intro T O r hU _hI va kv st h1 h2 h3
    rw [hV va kv]
    exact VRun4_load_ub r x dt _ e anns md va _ st _ msg hmd (hav' st h2 h3) halok'
      (memM_interp_ub_of _ _ _ (by rw [h1]; exact hm)) hU
  · -- a live stack, heap or global pointer
    obtain ⟨k, hk, hpad⟩ := hlive.meta hι
    have hnbe : ¬ BlockExcused μ aid k (addr.toInt - base.toInt)
        (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat a false := by
      intro hbe; exact hnae ⟨addr, aid, b, base, k, rfl, hι, hk, hacc' ▸ hbe⟩
    obtain ⟨hone, hN, hlab, hPF, hfrag⟩ := hpre addr aid b base hav hι
    have hx' := hnbe
    rw [hlay.1] at hx'
    obtain ⟨hoff2, hpos2, hacc2⟩ := Equiv.Sim.InstrF3.accessOk_of_not_blockExcused hk hx'
    -- LLVM2Lean's read check fails: strict (`load_check_err`). It succeeds: the block is alive and
    -- the window fits, so `hfrag` applies and a `ptr`/aggregate load has no refusal
    -- (`refusal_none_ptr6`, from `PtrBytesFrag`).
    have hcore : Equiv.Ops.MemResultRel.Strict
        (fun (s', v) (w, m') => s' = σ ∧ m' = s.mem ∧ ValRel μ.ι dt v w)
        (Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ)
        ((LLVM2Lean.IR.Mem.loadU s.mem t (.val (Equiv.Ops.blockPtr b addr base)) a).map (·, s.mem)) := by
      rcases hck : s.mem.check (Equiv.Ops.blockPtr b addr base) t.storeSize a .read with e' | k'
      · exact Equiv.Sim.InstrF6Load.load_check_err μ σ s.mem hM.inv.rel _ dt t hst hlay.1 hpos2
          addr aid b base hι hoff2 a hacc2 (fun _ _ => hpad _) hck
      · obtain ⟨-, hk', hnf, -, -, hfitL, -⟩ := LLVM2Lean.IR.Mem.check_eq_ok_iff.mp hck
        have hkb : (Equiv.Ops.blockPtr b addr base).blk = b := rfl
        rw [hkb, hk] at hk'; cases hk'
        have hal : k.live = .alive := by
          have hnd := hacc2.notDead k hk
          cases hlv : k.live <;> simp_all
        have hfr := hfrag k hk hal hfitL
        refine (load_core6_except hM (Equiv.Whole.RelF6.AdCarry.read hM.addr) ht hd hsz hι hk hpad
          hnbe hone hN hlab (fun hnp => hfr hnp)).resolve_right fun h => h.2.1 ?_
        -- `PtrBytesFrag … wild`: F6a's lemma at `false`, its wildcard twin at `true`
        have hun := fun hnp i hi q j as he => (hfr hnp i hi q j as he).1
        cases wild
        · exact refusal_none_ptr6 hM.inv.rel hPF hN hlab ht hd hone hι hk hal hpad hoff2 hfitL
            (hacc2.size k hk hfitL) hun
        · exact Equiv.Sim.InstrF6MemW.refusal_none_ptr6W hM.inv.rel hPF hN hlab ht hd hone hι hk hal
            hpad hoff2 hfitL (hacc2.size k hk hfitL) hun
    have hiro : LLVM2Lean.IR.IntReadOK s t (.val (Equiv.Ops.blockPtr b addr base)) a :=
      Equiv.Sim.InstrF6Load.intReadOK_window hM.inv.rel hι hk (hacc2.notDead k hk)
        (hacc2.size k hk) hpad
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
        refine .inr ⟨msg, why, s, ?_, ?_⟩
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
        -- the window: LLVM2Lean's check passed, so the block is alive and the window fits
        have hwin : ∃ k', s.mem.meta? b = some k' ∧ k'.live = .alive ∧
            (Equiv.Ops.blockPtr b addr base).off.toNat + t.storeSize ≤ μ.size aid := by
          rcases hck : s.mem.check (Equiv.Ops.blockPtr b addr base) t.storeSize a .read with e' | k'
          · have hLd' := hLd
            rw [Equiv.Ops.loadU_val _ _ _ _ hst, hck] at hLd'; cases hLd'
          obtain ⟨-, hk', hnf, -, -, hfitL, -⟩ := LLVM2Lean.IR.Mem.check_eq_ok_iff.mp hck
          have hkb : (Equiv.Ops.blockPtr b addr base).blk = b := rfl
          rw [hkb, hk] at hk'; cases hk'
          have hal : k.live = .alive := by
            have hnd := hacc2.notDead k hk
            cases hlv : k.live <;> simp_all
          exact ⟨k, hk, hal, hacc2.size k hk hfitL⟩
        -- (f') at `true`: the loaded pair meets `WildPairV` (`LoadWildPairF6W.load_wildPairV6W`), so
        -- `EnvRel6 true`'s `WildPairs6` survives the push (`WildPairsF6.EnvRel6.push`)
        have hWP : wild = true → Equiv.Whole.WildPairsF6.WildPairV v' v := by
          rintro rfl
          obtain ⟨k', hk', hal', hfitV⟩ := hwin
          exact Equiv.Sim.LoadWildPairF6W.load_wildPairV6W hM.inv.rel hPF ht hd hone hι hk' hal' hpad
            hoff2 hfitV hLd hr hval
        have hE2 := Equiv.Whole.WildPairsF6.EnvRel6.push hE hx ht hval hWP
        -- (f) at `false`: LLVM2Lean's loaded value has no `noprov` leaf
        -- (`InstrF6LoadNoprov.load_valNoprov6`)
        have hNPv : wild = false → Equiv.Whole.RelF3.valNoprov v = false := by
          rintro rfl
          rcases hck : s.mem.check (Equiv.Ops.blockPtr b addr base) t.storeSize a .read with e' | k'
          · have hLd' := hLd
            rw [Equiv.Ops.loadU_val _ _ _ _ hst, hck] at hLd'; cases hLd'
          obtain ⟨-, hk', hnf, -, -, hfitL, -⟩ := LLVM2Lean.IR.Mem.check_eq_ok_iff.mp hck
          have hkb : (Equiv.Ops.blockPtr b addr base).blk = b := rfl
          rw [hkb, hk] at hk'; cases hk'
          have hal : k.live = .alive := by
            have hnd := hacc2.notDead k hk
            cases hlv : k.live <;> simp_all
          exact Equiv.Sim.InstrF6LoadNoprov.load_valNoprov6 hM.inv.rel hPF ht hd hone hι hk hal hpad
            hoff2 (hacc2.size k hk hfitL) hLd
        obtain ⟨hLL, hLeaf, hSide⟩ := hpost addr aid b base v' v hav hι hr hLd hval hNPv
        refine .inl ⟨μ, Maps.add x v' l, ρ.push v, σ, s, ⟨MemMap.Le.refl _, ?_, hM, hLL,
          AllocaNew.refl _ _ _ _, AllocaFresh.single (fun _ _ h => by cases h),
          Equiv.Whole.GlueF6Step.CodeKeep6.of4 (CodeKeep4.of3 (CodeKeep.add (fun _ _ h => h)
            (fun fr h b hb => ⟨fr, h, hb⟩) (fun _ fr h b hb => ⟨fr, h, hb⟩))),
          fun fs fr h => ⟨fr, h⟩, LFrameStep.refl hfr, ?_, ?_, hLeaf⟩, rfl, hSide⟩
        · simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, LLVM2Lean.IR.Inst.resultTy] using hE2
        · intro T O r va kv st h1 h2 h3
          rw [hV va kv]
          have := VRun4_load_ok r x dt _ e anns md va (fun _ => kv ()) st _ v' σ hmd (hav' st h2 h3)
            (halok (by intro p hp h; cases hp; cases h))
            (by rw [Equiv.Ops.memM_interp_eq_runMemE, h1, hr]; rfl)
          rw [h2] at this
          exact this
        · intro call tm rest
          simp only [List.singleton_append]
          exact blockStep_load6 cfg m call f fn lb tm ρ rest t p a _ o s hA hpw v (by rw [hao]; exact hiro)
            (by rw [hao]; exact hLd)
            (run_apply_load6 o s hval hd (addr_ok_of_valRel hM.inv.rel hN hval))

/-- **`load` at F6, at any `wild`** (`InstrF6Mem.load_sim6A` with the locals invariant at `wild`):
the address operand is read by `AddrOpdF6W.addr_opd6W` with `hW : AidOpd ex l e` in place of
`LocalsLive6`'s `NoNoprov ρ` (which is `True` at `wild := true`), and `hpost` concludes
`LocalsLive6 … wild`, which `CodeSim6A … wild` needs. Everything else is `load_sim6A`'s. -/
theorem load_sim6AW {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {Γ : LLVM2Lean.IR.Ctx}
    {l : Vellvm.Semantics.Handlers.local_env} {ρ : LLVM2Lean.IR.Env} {σ : VState} {s : LLVM2Lean.IR.St} {x : local_id}
    {dt : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd}
    {t : LLVM2Lean.IR.Ty} {p : LLVM2Lean.IR.Opd} {a : Nat}
    (cfg : LLVM2Lean.IR.SemCfg) (f : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (lb : LLVM2Lean.IR.Label) (o : FVM.Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (Side : MemMap → Vellvm.Semantics.Handlers.local_env → LLVM2Lean.IR.Env → VState → LLVM2Lean.IR.St → Prop)
    {wild : Bool} (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (ht : TyRel dt t)
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    (hal : Equiv.Corr.AlignRel anns (Equiv.Corr.accDefaults t) a) (hmd : Equiv.Corr.loadMdNone md = true)
    (hd : memTyD6 dt = true) (hae : Equiv.Sim.LocalsLive4.atomD4 e = true)
    (hacc : Equiv.Corr.accessAnnOkD anns = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ (.load t p a false {} none {}) = .ok ())
    {ex : Option local_id} (hW : Equiv.Sim.AddrOpdF6W.AidOpd ex l e)
    (hLe : ∀ y (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local y) →
      Maps.lookup y l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some y →
      Equiv.Sim.LocalsLive4.LivePtr4 μ s.mem q)
    (hxa : NotArgv ex e) (hG : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF6 μ σ s.mem wild Ad) (hA : s.accessFree = true) (hfr : s.mem.frames ≠ [])
    (hnex : ¬ Equiv.Sim.LocalsLive4.ExcusedRest4 genv μ s.mem l
      ((.IId x, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md))
    (hpre : ∀ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z),
      atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some (Equiv.Ops.vptr (addr, some [aid])) →
      μ.ι.blockOf aid = some (b, base) →
      PtrLeavesOne σ dt addr ∧ LLVM2Lean.IR.NullBlk s.mem ∧
      (∀ aid' b' base', μ.ι.blockOf aid' = some (b', base') → s.mem.labelAt b' = false) ∧
      Equiv.Ops.PtrBytesFrag μ σ s.mem wild ∧
      (∀ k, s.mem.meta? b = some k → k.live = .alive →
        (Equiv.Ops.blockPtr b addr base).off.toNat + t.storeSize ≤ k.size →
        dt ≠ .DTYPE_Base .DTYPE_Pointer → ∀ i < t.storeSize, ∀ q j as,
        s.mem.byteAt b ((Equiv.Ops.blockPtr b addr base).off.toNat + i) = .frag q j as →
        s.mem.unnamedAt q.blk = false ∧
        ∀ aid' base', μ.ι.blockOf aid' = some (q.blk, base') → ¬ E aid'))
    (hpost : ∀ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (v' : dvalue)
      (w : LLVM2Lean.IR.Val),
      atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some (Equiv.Ops.vptr (addr, some [aid])) →
      μ.ι.blockOf aid = some (b, base) →
      Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ = .raise_ret (σ, v') →
      LLVM2Lean.IR.Mem.loadU s.mem t (.val (Equiv.Ops.blockPtr b addr base)) a = .ok w →
      ValRel μ.ι dt v' w → (wild = false → Equiv.Whole.RelF3.valNoprov w = false) →
      Equiv.Whole.WalkOkF6.LocalsLive6 μ s.mem ex (Maps.add x v' l) (ρ.push w) wild ∧
      Equiv.Whole.WalkOkF6.CodeLeaf6 m μ μ s s ex l (Maps.add x v' l) ∧
      Side μ (Maps.add x v' l) (ρ.push w) σ s) :
    Equiv.Whole.WalkOkF6.CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md)] [.load t p a false {} none {}] wild Ad := by
  exact load_sim6AC cfg f fn lb o genv Side hE ht hal hmd hd hacc hx hw hM hA hfr hnex hpre hpost
    fun hc => Equiv.Sim.AddrOpdF6W.addr_opd6W o hE.toEnvRel hO hae hLe hW hxa hG hgo hc

/-- **`load` at F6** (`InstrF5Mem.load_sim5A` at `MemF6`, through `load_core6`), with the facts that
`¬ Bad6` gives as premises: the head is not excused (`hnex`); at a live allocation's pointer, one
pointer under each `ptr` leaf (`PtrLeavesOne`), `NullBlk`, no label block, `PtrBytesFrag` (LockF6's
third conjunct) and, where LLVM2Lean's read check passes (block alive, window inside it), the
fragment premises of `load_core6` (`hpre`). No `Fixed.loadRefusal` is proved: a failed check is strict
(`load_check_err`), an int/fp load has none (`load_scalar_frag_strict`), a `ptr`/aggregate load has
none by `refusal_none_ptr6`; no address-capture refusal, `IntReadOK`, by `intReadOK_window`; and, for the loaded
value, F6's locals invariant, `CodeLeaf6` and the step's `Side` (`hpost`; LLVM2Lean's empty metadata
check is proved, `run_apply_load6`). The memories, `μ` and the counter are unchanged. -/
theorem _root_.Equiv.Sim.InstrF6Mem.load_sim6A {μ : MemMap} {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {Γ : LLVM2Lean.IR.Ctx}
    {l : Vellvm.Semantics.Handlers.local_env} {ρ : LLVM2Lean.IR.Env} {σ : VState} {s : LLVM2Lean.IR.St} {x : local_id}
    {dt : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd}
    {t : LLVM2Lean.IR.Ty} {p : LLVM2Lean.IR.Opd} {a : Nat}
    (cfg : LLVM2Lean.IR.SemCfg) (f : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (lb : LLVM2Lean.IR.Label) (o : FVM.Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (Side : MemMap → Vellvm.Semantics.Handlers.local_env → LLVM2Lean.IR.Env → VState → LLVM2Lean.IR.St → Prop)
    (hE : EnvRel μ.ι sc Γ l ρ) (ht : TyRel dt t)
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    (hal : Equiv.Corr.AlignRel anns (Equiv.Corr.accDefaults t) a) (hmd : Equiv.Corr.loadMdNone md = true)
    (hd : memTyD6 dt = true) (hae : Equiv.Sim.LocalsLive4.atomD4 e = true)
    (hacc : Equiv.Corr.accessAnnOkD anns = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ (.load t p a false {} none {}) = .ok ())
    {ex : Option local_id} (hL : Equiv.Whole.WalkOkF6.LocalsLive6 μ s.mem ex l ρ)
    (hLe : ∀ y (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local y) →
      Maps.lookup y l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some y →
      Equiv.Sim.LocalsLive4.LivePtr4 μ s.mem q)
    (hxa : NotArgv ex e) (hG : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF6 μ σ s.mem) (hA : s.accessFree = true) (hfr : s.mem.frames ≠ [])
    (hnex : ¬ Equiv.Sim.LocalsLive4.ExcusedRest4 genv μ s.mem l
      ((.IId x, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md))
    (hpre : ∀ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z),
      atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some (Equiv.Ops.vptr (addr, some [aid])) →
      μ.ι.blockOf aid = some (b, base) →
      PtrLeavesOne σ dt addr ∧ LLVM2Lean.IR.NullBlk s.mem ∧
      (∀ aid' b' base', μ.ι.blockOf aid' = some (b', base') → s.mem.labelAt b' = false) ∧
      Equiv.Ops.PtrBytesFrag μ σ s.mem ∧
      (∀ k, s.mem.meta? b = some k → k.live = .alive →
        (Equiv.Ops.blockPtr b addr base).off.toNat + t.storeSize ≤ k.size →
        dt ≠ .DTYPE_Base .DTYPE_Pointer → ∀ i < t.storeSize, ∀ q j as,
        s.mem.byteAt b ((Equiv.Ops.blockPtr b addr base).off.toNat + i) = .frag q j as →
        s.mem.unnamedAt q.blk = false ∧
        ∀ aid' base', μ.ι.blockOf aid' = some (q.blk, base') → ¬ Equiv.Whole.RelF6.ArgvAid aid'))
    (hpost : ∀ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (v' : dvalue)
      (w : LLVM2Lean.IR.Val),
      atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some (Equiv.Ops.vptr (addr, some [aid])) →
      μ.ι.blockOf aid = some (b, base) →
      Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ = .raise_ret (σ, v') →
      LLVM2Lean.IR.Mem.loadU s.mem t (.val (Equiv.Ops.blockPtr b addr base)) a = .ok w →
      ValRel μ.ι dt v' w → Equiv.Whole.RelF3.valNoprov w = false →
      Equiv.Whole.WalkOkF6.LocalsLive6 μ s.mem ex (Maps.add x v' l) (ρ.push w) ∧
      Equiv.Whole.WalkOkF6.CodeLeaf6 m μ μ s s ex l (Maps.add x v' l) ∧
      Side μ (Maps.add x v' l) (ρ.push w) σ s) :
    Equiv.Whole.WalkOkF6.CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md)] [.load t p a false {} none {}] :=
  load_sim6AC (wild := false) cfg f fn lb o genv Side hE ht hal hmd hd hacc hx hw hM hA hfr hnex hpre
    (fun addr aid b base v' w hav hι hr hLd hval hnp =>
      hpost addr aid b base v' w hav hι hr hLd hval (hnp rfl))
    fun hc => Equiv.Sim.AddrOpdF6.addr_opd6 o hE hO hae hLe hL.2 hxa hG hgo hc

end Block

section
variable (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : Vellvm.Syntax.RawIdMaps.rmap dvalue)
  (o : FVM.Orc)

/-- **The `load` class at F6, at any `wild`, `Rq`, `Ad` and `Bx`** (the common proof of
`InstrF6Mem.loadSim6` and `loadSim6W`). `¬ Bx x`
is not read: the run facts the default proof took from `¬ Bad6` (`Bad4`, `BadWild`, `BadDangling`,
`BadPtrMix`, `BadUnnamedObs`) are `RunHypF6X`'s clauses at the head's `Reach6` (`RunHypF6XFacts`);
`Adm` is not read. `MemF6 … wild Ad` is read through `load_sim6AW` (`load_core6_except` by
`AdCarry.read`), and the fragment premise (c) is `LoadFragHead E` (head-local: only the bytes a non-`ptr` load reads). The locals invariant is read at `wild` (`localsLive6_of_liveF6W`); the address
operand's local holds a one-allocation pointer by `¬ F6.BadWild` (`RelF6LiveW.aidOpd_access`), which
gives `load_sim6AW`'s `hW`, `livePtr4_accessW_memF6`'s `LivePtr4` and `load_excused_bad4W`. The
loaded value's leaves are `LivePtr6 … wild` by `MemPtrsLive6 … wild` (`LoadPostF6.loadPost_livePtr6_mp`
at `false`, `LoadPostF6W.loadPost_livePtr6_mpW` at `true`); the new local keeps `LocalsLive6 … wild`
(`OpSimF6.LocalsLive6.add` with `valNoprov w = false` at `false`, `LocalsLive6.addW` at `true`). -/
theorem loadSim6Wild_X (wild : Bool) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hFH : Equiv.Sim.InstrF6LoadArgv.LoadFragHead E p F)
    {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .load) wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hP
  cases hI with
  | load ht hann hO hal hmd =>
    rename_i x0 dt e anns t pL a
    obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
    have hRq : Rq x = [] := by
      rw [hRqN x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode])]
      simp [Equiv.Whole.F6.Rq6, hcode, Equiv.Whole.GlueF4.headMalloc]
    rw [hRq]
    have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
        Equiv.Corr.instrMentionsD y (.INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns) = false := by
      intro y hy
      have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hbm
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
      have := h0.1.2 _ him
      simpa using this
    have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h) (Equiv.Corr.InstRel.load (x := x0) ht hann hO hal hmd)
    have hN0 := Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
    have hN : ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
        [Equiv.Corr.slotOf (.IId x0)]).filterMap _root_.id).Nodup := by
      refine hN0.sublist ?_
      rw [List.filterMap_append, List.filterMap_append]
      exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
    have hx : x0 ∉ (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre)).filterMap id := by
      rw [List.filterMap_append] at hN
      intro hm
      exact (List.nodup_append.1 hN).2.2 _ hm _ (by simp [Equiv.Corr.slotOf]) rfl
    have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
    have hA : s.accessFree = true := hFL.2.2.2.2.2.1
    have hfr : s.mem.frames ≠ [] := by
      obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
    have hL : Equiv.Whole.WalkOkF6.LocalsLive6 μ s.mem (Equiv.Corr.argvOf d) (Equiv.Sim.VInstr.locals st) ρ
        wild := by
      have := localsLive6_of_liveF6W hinv.1; rwa [hst] at this
    have hMx : MemF6 μ x.st.1 s.mem wild Ad := by rw [hst]; exact hMF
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
      exact Equiv.Whole.RelF6.livePtr4_accessW_memF6 hinv.1 hMx hD hWd ho he (by rw [hst]; exact hv) hex
    have hxa : Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) e := by
      refine Equiv.Sim.InstrF3.NotArgv.of_not_mentions fun y hy => ?_
      have := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hbm him
      simpa [Equiv.Corr.instrMentionsD] using this
    letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
    obtain ⟨-, hA5, -, hn⟩ := load_facts6 hp hdm hbm him
    have hF : memTyD6 dt = true ∧ Equiv.Sim.LocalsLive4.atomD4 e = true ∧
        Equiv.Corr.accessAnnOkD anns = true ∧ Equiv.Sim.InstrF4Mem.GlobalOpd m e := by
      obtain ⟨h1, h2, h3, -⟩ := load_facts6 hp hdm hbm him
      refine ⟨h1, Equiv.Sim.InstrF5Mem.atomD4_of_opdRel_ptr5 hO h2, h3, ?_⟩
      cases e
      case EXP_Ident i =>
        cases i
        case ID_Global g =>
          exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using h2)
        all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
      all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
    have hnex : ¬ Equiv.Sim.LocalsLive4.ExcusedRest4 genv μ s.mem (Equiv.Sim.VInstr.locals st)
        ((.IId x0, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md) := by
      -- an excused head is `Bad4` at `x` (`ExcusedF6.load_excused_bad4W`), refuted by clause 0
      intro hE
      refine Equiv.Whole.RunHypF6XFacts.not_bad4_X hrun hR
        (Equiv.Whole.ExcusedF6.load_excused_bad4W hcode hn hF.2.2.1 hMx hinv hD hWd hxa hC hGL ?_
        (by rw [hst]; exact hFV.2.1) hGLog hLG hCG (by rw [hst]; exact hE))
      intro g hg; subst hg
      simpa [Equiv.Corr.atomD5] using hA5
    cases hIm with
    | load ht' hann' hO' hal' hmd' =>
    refine load_sim6AW {} cl.f cl.fn lb o genv _ hE ht' hO' hal' hmd' hF.1 hF.2.1 hF.2.2.1 hx hw hAid hLe hxa hGL
      hF.2.2.2 hMF hA hfr hnex ?pre ?post
    case pre =>
      intro addr aid b' base hav hι
      have hv : Equiv.Whole.RunHypF3.EvalTo F (some (.DTYPE_Base .DTYPE_Pointer)) e x.st
          (Equiv.Ops.vptr (addr, some [aid])) :=
        Equiv.Whole.RelF4.evalTo_atom4 (by rw [hst, hFV.2.1]; exact hav)
      have hPM : ¬ Equiv.Whole.F6.BadPtrMix F x := Equiv.Whole.RunHypF6XFacts.not_ptrMix_X hrun hR
      refine ⟨by have := ptrLeavesOne_of_not_badPtrMix hcode hv hPM; rwa [hst] at this,
        ?nullBlk, ?noLabel, ?ptrBytes, ?frag⟩
      -- `IntReadOK` is proved inside `load_sim6A` (`InstrF6Load.intReadOK_window`); an int/fp load
      -- has no refusal (`InstrF6Load.load_scalar_frag_strict`). Left: four named premises.
      case nullBlk =>
        -- (a) `MemF6.glue`'s `NullBlk`
        exact hMF.glue.1
      case noLabel =>
        -- (a) `MemF6.glue`'s `NoLabelMapped`
        exact hMF.glue.2
      case ptrBytes =>
        -- (d) `PtrBytesFrag μ st.1 s.mem`: LockF6's third conjunct.
        -- With it, `load_sim6A` proves no refusal (`refusal_none_ptr6`).
        exact hMF.lock.2.2
      case frag =>
        -- in the fit form (the block alive, the window inside it; LLVM2Lean's check passed)
        intro k hk hal hfitL hnp i hi q j as hby
        have hss := (good6_of ht' hF.1).2.1.1
        have hnbe : ¬ Equiv.Sim.InstrF3.BlockExcused μ aid k (addr.toInt - base.toInt)
            (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat
            (Equiv.Sim.InstrF3.accAlign dt anns) false :=
          fun hbe => hnex ⟨_, hav, .inr (.inl ⟨addr, aid, b', base, k, rfl, hι, hk, hbe⟩)⟩
        obtain ⟨hoff, -, hacc⟩ := Equiv.Sim.InstrF3.accessOk_of_not_blockExcused hk hnbe
        have hU : ¬ Equiv.Whole.F6.BadUnnamedObs (Equiv.Corr.lower p) F x :=
          Equiv.Whole.RunHypF6XFacts.not_unnamed_X hrun hR
        refine ⟨?_, ?_⟩
        · -- (b) `unnamedAt = false`: `InstrF6LoadPre.load_frag_named6`
          exact Equiv.Sim.InstrF6LoadPre.load_frag_named6 hMx.inv.rel hMx.lock.2.1 hMF.glue.1 hUO hU
            hcode hnp hv hι hk hal hoff hss (hss ▸ hacc.size k hk (by rw [hss]; exact hfitL)) i hi q j as hby
        · -- (c) not in `E`: `InstrF6LoadArgv.load_frag_head6` with `LoadFragHead E` (`hFH`) at this
          -- head (at the default, `loadFragHead_of_argvSealedMem` of `ArgvSealedMem`)
          exact Equiv.Sim.InstrF6LoadArgv.load_frag_head6 hFH hR
            (Equiv.Whole.AALogClosed.logClosedAt_of hcode (fun y hy => by
              have := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm)
                hy hbm him
              exact this) hLG hMIL)
            hMx.inv.rel hMx.lock.2.1
            hcode hnp hv hι hk hal hoff hss (hss ▸ hacc.size k hk (by rw [hss]; exact hfitL)) i hi q j as hby
    case post =>
      intro addr aid b' base v' wv hav hι hr hLd hval hNPw
      -- The loaded value's facts (named premises; the memory side of `MemF6`'s lock, `MemPtrsF6`):
      -- (e) its pointer leaves are `LivePtr6`; (f) LLVM2Lean's value has no `noprov` leaf (as (d));
      -- (g) its allocations are an old local's, a global's, or a stack/heap block's (`CodeLeaf6`);
      -- (h) its allocations are logged, a global's or an old local's (`LeafConcl4`, `MemInLogG`).
      -- At a non-`ptr` base type all four hold (`scalar_val_facts`). At `ptr`/aggregate loads (e) is
      -- `LoadPostF6.loadPost_livePtr6`, (g) `LoadPtrsPostF6.load_leaf_kind` and (h)
      -- `LoadPtrsPostF6.load_aids_logG` (`MemPtrsLive6`, `MemInLogG`); (f) remains.
      have hscal := fun h => scalar_val_facts hval h
      have hr' : Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) x.st.1 =
          .raise_ret (st.1, v') := by rw [hst]; exact hr
      have hR' : Equiv.Bridge.MemRel μ x.st.1 s.mem := hMx.inv.rel
      have hMP : Equiv.Whole.MemPtrsF6Defs.MemPtrsLive6 μ x s.mem wild := hinv.1.2.2.2.2.2.2
      have hMPt : Equiv.Whole.MemPtrsF6Defs.MemPtrsLive6 μ x s.mem true := by
        cases wild
        · exact hMP.weaken
        · exact hMP
      have hLP : ∀ q, Equiv.Sim.InstrF3.PtrIn q v' → Equiv.Whole.WalkOkF6.LivePtr6 μ s.mem q wild := by
        by_cases hb : ∃ dtb, dt = .DTYPE_Base dtb ∧ dtb ≠ .DTYPE_Pointer
        · exact fun q h => absurd h ((hscal hb).1 q)
        -- (e) at `InvF6 … wild`'s `MemPtrsLive6 … wild`: `LoadPostF6.loadPost_livePtr6_mp` at `false`,
        -- `LoadPostF6W.loadPost_livePtr6_mpW` at `true` (G7)
        cases wild
        · exact Equiv.Sim.LoadPostF6.loadPost_livePtr6_mp hMP hι hr'
        · exact Equiv.Sim.LoadPostF6W.loadPost_livePtr6_mpW hMP hι hr'
      have hCL : ∀ addr' aid', Equiv.Sim.InstrF3.PtrIn (addr', some [aid']) v' →
          (∃ y u a', Maps.lookup y (Equiv.Sim.VInstr.locals st) = some u ∧ Equiv.Corr.argvOf d ≠ some y ∧
            Equiv.Sim.InstrF3.PtrIn (a', some [aid']) u) ∨
          (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base' : Z),
            m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
            μ.ι.blockOf aid' = some (pl.blk, base')) ∨
          (∀ b'' base', μ.ι.blockOf aid' = some (b'', base') →
            ∃ k, s.mem.meta? b'' = some k ∧ (k.kind = .stack ∨ (∃ f, k.kind = .heap f) ∨
              ((k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false))) := by
        by_cases hb : ∃ dtb, dt = .DTYPE_Base dtb ∧ dtb ≠ .DTYPE_Pointer
        · exact fun _ _ h => absurd h ((hscal hb).1 _)
        -- (g) `LoadPtrsPostF6.load_leaf_kind`: a loaded leaf's block is a stack or heap block, or an
        -- alive, visible global/const block (`CodeLeaf6`'s third disjunct, widened)
        exact fun addr' aid' hu => .inr (.inr
          (Equiv.Sim.LoadPostF6W.load_leaf_kindW hR' hMPt hι hr' addr' aid' hu))
      have hleaf : ∀ aid' ∈ Equiv.Whole.RelF3.dvAids v',
          (∃ y u, Maps.lookup y (Equiv.Sim.VInstr.locals x.st) = some u ∧ Equiv.Corr.argvOf d ≠ some y ∧
            aid' ∈ Equiv.Whole.RelF3.dvAids u) ∨
          (Equiv.Whole.GlueF4.globalLogE (Equiv.Corr.lower p) x aid').isSome = true ∨
          (x.log aid').isSome = true := by
        by_cases hb : ∃ dtb, dt = .DTYPE_Base dtb ∧ dtb ≠ .DTYPE_Pointer
        · intro aid' ha; rw [(hscal hb).2.1] at ha; cases ha
        -- the operand's allocation is in `logG` (`LocalsInLogG` for a local, `globalLogE` for `@g`),
        -- so the loaded bytes' are (`MemInLogG`, `LoadPtrsPostF6.load_aids_logG`)
        have hop : (Equiv.Whole.GlueF4.logG (Equiv.Corr.lower p) x aid).isSome = true := by
          rcases Equiv.Whole.RelF4.atomVal4_ptr_origin _ _ _ _ _ hav with h | ⟨y, u, hm, hl, hpu⟩ |
              ⟨g, rfl, hl⟩
          · cases h
          · refine hLG y u (by rw [hst]; exact hl) (fun hy => ?_) aid
              (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs rfl hpu)
            have := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm)
              hy hbm him
            simp only [Equiv.Corr.instrMentionsD] at this
            rw [this] at hm; cases hm
          · exact Equiv.Whole.RelF4.logG_global (by simpa [Equiv.Corr.atomD5] using hA5)
              (by rw [hst, hFV.2.1]; exact hl) (by simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?])
        intro aid' ha
        rcases Equiv.Sim.LoadPtrsPostF6.logG_isSome_iff.1
            (Equiv.Sim.LoadPostF6W.load_aids_logGW hR' hMPt hMIL hι hop hr' aid' ha) with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      -- (f) at `false`: `load_sim6AW` supplies `valNoprov wv = false` (`InstrF6LoadNoprov.load_valNoprov6`)
      have hLL : Equiv.Whole.WalkOkF6.LocalsLive6 μ s.mem (Equiv.Corr.argvOf d)
          (Maps.add x0 v' (Equiv.Sim.VInstr.locals st)) (ρ.push wv) wild := by
        cases wild
        · exact Equiv.Whole.OpSimF6.LocalsLive6.add hL (fun _ => hLP) (hNPw rfl)
        · exact LocalsLive6.addW hL (fun _ => hLP)
      refine ⟨hLL, ?_, ?_⟩
      · intro y u hy hey addr' aid' hu
        rw [Equiv.Sim.RMLaw.lookup_add] at hy
        by_cases hxy : x0 = y
        · subst hxy
          simp only [ite_true, Option.some.injEq] at hy
          subst hy
          rcases hCL addr' aid' hu with h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
        · simp only [hxy, ite_false] at hy
          exact .inl ⟨y, u, addr', hy, hey, hu⟩
      · have hlen : (sc0 ++ Equiv.Corr.codeSlots pre).length = ρ.size := by
          simpa only [Equiv.Whole.RelF4.maskSc_length] using hE.toEnvRel.1
        have hnr := Equiv.Whole.StepSideF6.notRoot_of_code hH hvb hcodeV
          (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
        have := Equiv.Whole.StepSideF6.stepSide6_fresh hC hH hb hvb hsc hcodeV
          (fun _ _ h => by cases h) (v := v') (wv := wv) (by rw [← hst] at hRt; exact hRt) hlen
          (MemMap.Le.refl μ) (Equiv.Whole.GlueF6Step.RecKeep6.refl _) rfl
          (fun h => absurd h hnr) hleaf
        rw [← hst]; exact this
  | op h => rename_i e _; cases e <;> simp [Equiv.Whole.WalkStepF6.cls6] at hP <;> (try split at hP) <;> simp_all
  | call _ => simp [Equiv.Whole.WalkStepF6.cls6] at hP
  | alloca => simp [Equiv.Whole.WalkStepF6.cls6] at hP
  | store => simp [Equiv.Whole.WalkStepF6.cls6] at hP

/-- **`loadSim6Wild_X` at `AddrAgreeNoArgv` and `Bad6`** (`RunHypF6` is `RunHypF6X (AddrAdmissible p) p`;
`LoadFragHead ArgvAid` from `ArgvSealedMem`, `loadFragHead_of_argvSealedMem`). -/
theorem loadSim6Wild_rq (wild : Bool) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hASM : Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq) :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .load) wild Rq :=
  loadSim6Wild_X p ws m F genv o wild hC hc hp hrun hRqN
    (Equiv.Sim.InstrF6LoadArgv.loadFragHead_of_argvSealedMem hASM)

/-- **`loadSim6Wild` at `Rq6`** (`loadSim6Wild_rq` by `rqStd_rq6`). -/
theorem loadSim6Wild (wild : Bool) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hASM : Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F) :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .load) wild :=
  loadSim6Wild_rq p ws m F genv o wild hC hc hp hrun hASM Equiv.Whole.F6.rqStd_rq6

/-- **The per-instruction simulation of a `load`** (`cls6 = load`; `InstrF5Mem.load_sim5A` at
`MemF6`, through `load_core6`). -/
theorem _root_.Equiv.Sim.InstrF6Mem.loadSim6 (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hASM : Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F) :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .load) :=
  loadSim6Wild p ws m F genv o false hC hc hp hrun hASM

/-- **`LoadStep6`** (module docstring: route and premises). -/
theorem _root_.Equiv.Sim.InstrF6Mem.loadStep6 (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m) (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o)
    (hASM : Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F) :
    LoadStep6 p ws m F genv o :=
  Equiv.Whole.WalkOkF6.walkStep6On_of_sim p ws m F genv o hC hc hp hrun hMPS hSBR
    (fun _ h => Equiv.Whole.WalkOkF6.libIntr_none_of_cls h (by decide))
    (Equiv.Sim.InstrF6Mem.loadSim6 p ws m F genv o hC hc hp hrun hASM)

/-- **The `load` class at full F6** (`LoadW6Stmt`; `loadSim6Wild` at `wild := true`). -/
theorem loadSim6W : LoadW6Stmt p ws m F genv o := by
  intro hC hc hp hrun hASM
  exact loadSim6Wild p ws m F genv o true hC hc hp hrun hASM
end

end Equiv.Sim.LdStW6
