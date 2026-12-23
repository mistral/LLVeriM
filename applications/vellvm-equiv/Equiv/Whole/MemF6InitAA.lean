import Equiv.Whole.MemF6InitF6Ext6Argc
import Equiv.Whole.RelF6AdCarry

/-!
# The entry producers at `AdAA R K`

The relocation route runs F6's simulation at `MemF6 … (AdAA R K)` (`RelF6AdCarry`). The entry
producers (A) prove `MemF6` at the default `AddrAgreeNoArgv` (`MemF6InitF6Ext6.memF6_init_main0_ext6`,
`MemF6InitF6Ext6Argc.memF6_init_argc_ext6`). Here they are moved to `AdAA R K` by `adAA_of_noArgv`.
Its two premises are proved at the real entry memory, without any new premise:

* **`hR`, nothing relocated is mapped**: from `R`'s freshness at the entry, `hfresh : ∀ aid,
  aid.toNat ≤ σ.state_provenance.toNat → ¬ R aid` (every relocated id is allocated after the entry),
  through `MemF6.inv.prov` (a mapped id is at most the provenance counter).
* **`hg : RegionsR R μ0.ι mem`, the placement regions at the entry**:
  * `low` (`regionsR_init_low`): a mapped non-`argv` id is a global's (the back map), at Vellvm's base
    (`AddrAgreeNoArgv`), with size `allocSize` (`GlobalsBlk`); `¬ BadPlaceInit` says that
    `base + allocSize < argvLow`.
  * `band`: at `i32 @main()` `argv`'s ids are Vellvm-only (unmapped), so the clause is vacuous; at
    `i32 @main(i32, ptr)` `argv`'s blocks are the last two (the back map) and end below
    `argvLow + 2^34` (`argvBlocksBand_of_run'`: the string's `5` bytes at `argvLow`, the array's `16`
    at `argvLow + 2^33`).
  * `reloc`: vacuous, by `hR`.

The results are `regionsR_init_main0` / `regionsR_init_argc` (the regions) and
`memF6_init_main0_ext6_AA` / `memF6_init_argc_ext6_AA` ((A)'s conclusions, and `MemF6` at
`AdAA R K` for the same map). `MemF6.of_memF3` is `Ad`-generic, and the
`ModF4` route's producers (`MemF6InitF6.memF6_init_*_ext`) conclude the same `Ext6` statements
(`MemPtrsEntry6Init.ext6Main0_of_noPtrGlob6`), so these two cover the entry.

Rule 6 is in `MemF6InitAAExamples`.
-/

namespace Equiv.Whole.MemF6InitAA

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr
open Equiv.Bridge (MemMap PtrMap VState)
open Equiv.Whole.RelF6 (MemF6 ArgvAid AddrAgreeNoArgv AdAA adAA_of_noArgv)
open Equiv.Whole.RelF6.Reloc (RegionsR)
open Equiv.Whole.MemPtrsEntry6Init (Ext6Main0 Ext6Argc)
open Equiv.Whole.MemF6InitF6Ext6 (NullEntry6Main0 NullEntry6Argc GRel)
open Equiv.Whole.F6 (Entry6 BadPlaceInit argvLow initAns6)
open Equiv.Whole.GlueF6 (StartsInit6)
open Equiv.Fragment (InF6)
open Equiv.Corr (CorrP lower)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Equiv.Ops.MemF3InitF4Live (GlobalsLiveE)
open Equiv.Ops.MemInvInitF4 (GlobalsBlk)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The regions' clauses -/

/-- **`RegionsR.low` at the entry**: a mapped non-`argv` id is a global's (`hback`), at Vellvm's
base (`hA`), with the global's `allocSize` (`hB`); `¬ BadPlaceInit` puts its end below `argvLow`.
`MemF6InitF6Ext6.allocSize_eq_SS6`'s use of `hbad`, at its second disjunct. -/
theorem regionsR_init_low {q : mcfg dtyp} {m : Module} (hR : GRel q m) {s0 : FusedS}
    (hbad : ¬ BadPlaceInit q s0) {μ : MemMap} {σ : VState} {mem : Mem}
    (hvab : Equiv.Ops.VAddrBound μ σ mem) (hA : AddrAgreeNoArgv μ.ι mem)
    (hinj : ∀ a1 a2 b o1 o2, μ.ι.blockOf a1 = some (b, o1) → μ.ι.blockOf a2 = some (b, o2) →
      a1 = a2)
    (hB : GlobalsBlk μ q m s0.2.2 mem)
    (hback : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ¬ ArgvAid aid →
      ∃ j, j < q.m_globals.length ∧ b = j + 1) :
    ∀ aid b base k, ¬ ArgvAid aid → μ.ι.blockOf aid = some (b, base) → mem.meta? b = some k →
      k.addr.toNat + k.size ≤ argvLow := by
  intro aid b base k hna hb hk
  obtain ⟨j, hj, rfl⟩ := hback _ _ _ hb hna
  obtain ⟨aid', base', k', gl, hfind, hb', -, hgl, hk', -, hks⟩ :=
    hB j _ (List.getElem?_eq_getElem hj)
  obtain rfl := hinj aid aid' _ _ _ hb hb'
  rw [hb] at hb'; cases hb'
  rw [hk] at hk'; cases hk'
  have haddr := hA aid _ base k hna hb hk
  obtain ⟨hb1, hb2⟩ := hvab.base aid _ base k hb hk
  have hkn : k.addr.toNat = base.toInt.toNat := by
    rw [haddr, BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hkn, hks]
  have hr := Equiv.Ops.MemInvInitF4.forall2_getElem? hR (List.getElem?_eq_getElem hj) hgl
  have ht := Equiv.Bridge.toTy?_complete hr.2.1
  have hsplit : q.m_globals = q.m_globals.take j ++ q.m_globals[j] :: q.m_globals.drop (j + 1) := by
    simp
  refine Classical.byContradiction fun hlt => ?_
  exact hbad (.inl ⟨_, _, _, _, _, base, aid, hsplit, ht, hfind, by
    simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?], .inr (.inl (by omega))⟩)

/-- **`argv`'s two blocks end below `argvLow + 2^34`**: `MemPtrsEntry6Init.argvBlocksHigh_of_run'`
with the blocks' sizes (`MemInvInitF4.allocGlobal_eq`): the string `"todo"` (`5` bytes) at `argvLow`,
the array (`16` bytes) at `argvLow + 2^33`. -/
theorem argvBlocksBand_of_run' {q : mcfg dtyp} {m : Module}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    {s0 : FusedS} (hbad : ¬ BadPlaceInit q s0) (hGP : Equiv.Whole.GlueF4.GenvPin q s0)
    {f : FnId} {fn : Func} (hmi : Equiv.Whole.mainIdx m = some f)
    (hf : m.funcs[f]? = some fn) (hty : fn.ty = Equiv.Whole.F6OracleTick.argcTy) {o : Orc}
    (ho : ∀ j (hj : j < (initAns6 m s0).length), o.int j = (initAns6 m s0)[j])
    {pl : Ptr} {sL : St}
    (hrun : (Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∀ b k, sL.mem.blocks.size ≤ b + 2 → sL.mem.meta? b = some k →
      k.addr.toNat + k.size ≤ argvLow + 2 ^ 34 := by
  letI : Who := Who.main
  obtain ⟨s1, hi1, ha1⟩ := MemF6InitF6.mainSetupL_split hrun
  have hlow := MemPtrsEntry6Init.lowOcc_initModule6 hR hbad hGP ho hi1
  have ht : s1.ticks.int = 0 + Equiv.Whole.F6OracleTick.initTicks m := by
    have := (Equiv.Whole.F6OracleTick.kt_initModule_tick m 0).run (o := o) (s := St.init) rfl
    rw [hi1] at this; exact this
  rw [Nat.zero_add] at ht
  have hA := MemF6InitArgvHigh.argvSetupL_oracle o s1 s1 rfl
  rw [ha1] at hA
  obtain ⟨str, pl', m1, mB, e1, e2, e3⟩ := hA
  obtain ⟨c0, c1⟩ := MemF6InitArgvHigh.initAns6_argv hmi hf hty s0 ho
  rw [ht, c0] at e1
  rw [ht, c1] at e2
  have hL : argvLow = 2 ^ 46 := rfl
  have h4 : "todo".toUTF8.toList.length = 4 := by decide +kernel
  rw [h4] at e1
  obtain ⟨-, hs1, -, ⟨k1, hk1, ha1'⟩, ho1⟩ :=
    MemF6InitArgvHigh.allocGlobal_at (MemF6InitArgvHigh.admissible_high hlow (Nat.le_refl _)
      (by rw [hL] <;> omega) (by rw [hL] <;> omega) (by rw [hL] <;> omega)) e1
  obtain ⟨-, -, -, x1, hx1⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e1
  have hsz1 : k1.size = 4 + 1 := by
    have := hk1.symm.trans hx1; cases this; rfl
  have hlow1 : MemF6InitArgvHigh.LowOccAt (argvLow + 2 ^ 33)
      (m1.writeBytes str.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes "todo")) :=
    MemF6InitArgvHigh.lowOccAt_snoc hlow (by omega) (r := ⟨argvLow, 4 + 1⟩) (by simp only; omega)
      (by rw [MemF6InitArgvHigh.occupied_writeBytes, ho1])
  obtain ⟨-, hs2, hold2, ⟨k2, hk2, ha2⟩, -⟩ :=
    MemF6InitArgvHigh.allocGlobal_at (MemF6InitArgvHigh.admissible_high hlow1 (Nat.le_refl _)
      (by rw [hL] <;> omega) (by rw [hL] <;> omega) (by rw [hL] <;> omega)) e2
  obtain ⟨-, -, -, x2, hx2⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e2
  have hsz2 : k2.size = 16 := by
    have := hk2.symm.trans hx2; cases this; rfl
  rw [LLVM2Lean.IR.Mem.blocks_writeBytes, hs1] at hs2 hold2 hk2
  intro b k hb hk
  rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
  rw [e3, LLVM2Lean.IR.Mem.blocks_writeBytes, hs2] at hb
  have hlt := Equiv.Ops.MemInvInitF4.lt_of_meta hk
  rw [hs2] at hlt
  rcases Nat.lt_or_ge b (s1.mem.blocks.size + 1) with h | h
  · rw [hold2 b h, LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
    obtain rfl : b = s1.mem.blocks.size := by omega
    rw [hk1] at hk; cases hk
    rw [ha1', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hL] <;> omega), hsz1, hL]
    omega
  · have hb' : b = s1.mem.blocks.size + 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) h
    subst hb'
    rw [hk2] at hk; cases hk
    rw [ha2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hL] <;> omega), hsz2, hL]
    omega

/-! ## The regions at the two entries -/

/-- **The entry map's regions at `i32 @main()`**: for a map with (A)'s `i32 @main()` conjuncts
(`MemF6` at the default, injective, `GlobalsBlk`, every mapped id a global's, `argv` Vellvm-only)
and an `R` with no mapped id, `RegionsR R`. -/
theorem regionsR_init_main0 {q : mcfg dtyp} {m : Module} (hR : GRel q m) {s0 : FusedS}
    (hbad : ¬ BadPlaceInit q s0) {R : N → Prop} {μ : MemMap} {σ : VState} {mem : Mem}
    (hM : MemF6 μ σ mem) (hinj : μ.ι.Injective) (hB : GlobalsBlk μ q m s0.2.2 mem)
    (hback : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      ∃ j, j < q.m_globals.length ∧ b = j + 1)
    (hargv : ∀ aid, ArgvAid aid → Equiv.Bridge.VOnly μ.ι μ.vo aid)
    (hRn : ∀ aid e, μ.ι.blockOf aid = some e → ¬ R aid) : RegionsR R μ.ι mem where
  low aid b base k hna _ hb hk :=
    regionsR_init_low hR hbad hM.vab hM.addr hinj.2 hB (fun aid b base hb _ => hback aid b base hb)
      aid b base k hna hb hk
  band aid _ _ _ ha hb _ := by
    have := (hargv aid ha).2; rw [this] at hb; cases hb
  reloc aid _ _ _ hr hb _ := absurd hr (hRn aid _ hb)

/-- **The entry map's regions at `i32 @main(i32, ptr)`**: for a map with (A)'s `i32 @main(i32, ptr)`
conjuncts (`MemF6` at the default, injective, `GlobalsBlk`) and its back map (a global's block, or
`argv`'s at one of the last two blocks), with `argv`'s blocks below `argvLow + 2^34` (`hband`,
`argvBlocksBand_of_run'`), and an `R` with no mapped id, `RegionsR R`. -/
theorem regionsR_init_argc {q : mcfg dtyp} {m : Module} (hR : GRel q m) {s0 : FusedS}
    (hbad : ¬ BadPlaceInit q s0) {R : N → Prop} {μ : MemMap} {σ : VState} {mem : Mem}
    (hM : MemF6 μ σ mem) (hinj : μ.ι.Injective) (hB : GlobalsBlk μ q m s0.2.2 mem)
    (hback : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      (∃ j, j < q.m_globals.length ∧ b = j + 1 ∧ ¬ ArgvAid aid) ∨
      (ArgvAid aid ∧ mem.blocks.size ≤ b + 2))
    (hband : ∀ b k, mem.blocks.size ≤ b + 2 → mem.meta? b = some k →
      k.addr.toNat + k.size ≤ argvLow + 2 ^ 34)
    (hRn : ∀ aid e, μ.ι.blockOf aid = some e → ¬ R aid) : RegionsR R μ.ι mem where
  low aid b base k hna _ hb hk :=
    regionsR_init_low hR hbad hM.vab hM.addr hinj.2 hB
      (fun aid b base hb hna => by
        rcases hback aid b base hb with ⟨j, hj, h, -⟩ | ⟨ha, -⟩
        · exact ⟨j, hj, h⟩
        · exact absurd ha hna)
      aid b base k hna hb hk
  band aid b base k ha hb hk := by
    rcases hback aid b base hb with ⟨-, -, -, hna⟩ | ⟨-, hs⟩
    · exact absurd ha hna
    · exact hband b k hs hk
  reloc aid _ _ _ hr hb _ := absurd hr (hRn aid _ hb)

/-- **No mapped id is in a fresh `R`**: a mapped id is at most the provenance counter
(`MemInv.prov`), so an `R` past it has no mapped id. -/
theorem unmapped_of_fresh {R : N → Prop} {μ : MemMap} {σ : VState} {mem : Mem} {wild : Bool}
    {Ad : PtrMap → Mem → Prop} (hM : MemF6 μ σ mem wild Ad)
    (hfresh : ∀ aid, aid.toNat ≤ σ.state_provenance.toNat → ¬ R aid) :
    ∀ aid e, μ.ι.blockOf aid = some e → ¬ R aid :=
  fun aid e hb => hfresh aid (hM.inv.prov.1 aid e hb)

/-! ## (A) at `AdAA R K` -/

/-- **(A) at `i32 @main()`, at `AdAA R K`**: `MemF6InitF6Ext6.memF6_init_main0_ext6`'s conclusion
(`Ext6Main0`'s body), plus, at the same map, `MemF6` at `AdAA R K` and the regions, for every `R`
fresh at the entry state `σ2` (`hfresh`) and every `K`. -/
theorem memF6_init_main0_ext6_AA (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p)
    (hc : CorrP p m) (hB0 : Equiv.Whole.MemInvInitF6Back.MemInvInitBack6Main0Stmt)
    (hnull : NullEntry6Main0 p m) (R : N → Prop) (K : Int) :
    ∀ e, Entry6 p e → ¬ BadPlaceInit (lower p) e.2.2.2.1 → ∀ o : Orc, StartsInit6 m e.2.2.2.1 o →
    ∀ sL : St, (letI : Who := Who.main; (initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL) →
    ∀ (σ1 σ2 : state) (va : ptr),
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none))
        (mkState (pushMS e.2.2.2.1.1.state_memory_stack) e.2.2.2.1.1.state_provenance) =
          Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) →
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT
        (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg mainVaT (List.map Prod.snd e.2.2.1)))) σ1 =
          Ret (σ2, ()) →
      (∀ aid, aid.toNat ≤ σ2.state_provenance.toNat → ¬ R aid) →
      ∃ μ0, (Equiv.Whole.RelF6.MemF6 μ0 σ2 sL.mem.pushFrame ∧ sL.accessFree = true ∧
        Equiv.Ops.MemInvInitMain.NoStack sL.mem ∧ Equiv.Whole.GlueF3.PadG μ0 sL.mem ∧
        Equiv.Ops.MemInvInitF4.GlobalsRel μ0 (lower p) e.2.2.2.1.2.2 sL ∧
        GlobalsLiveE μ0 m e.2.2.2.1.2.2 sL ∧
        μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
        Equiv.Whole.GlueF4.GlobalsLogInv μ0 (lower p) e.2.2.2.1.2.2 sL.mem ∧
        Equiv.Whole.GlueF4.ConstGlobals μ0 (lower p) e.2.2.2.1.2.2 sL.mem ∧
        μ0.ι.Injective ∧ Equiv.Ops.MemInvInitF4.GlobalsBlk μ0 (lower p) m e.2.2.2.1.2.2 sL.mem ∧
        (∀ aid b base, μ0.ι.blockOf aid = some (b, base) →
          ∃ j, j < (lower p).m_globals.length ∧ b = j + 1) ∧
        (∀ aid, Equiv.Whole.RelF6.ArgvAid aid → Equiv.Bridge.VOnly μ0.ι μ0.vo aid) ∧
        (∀ pv aid, DVALUE_Base (DVALUE_Pointer va) = Equiv.Ops.vptr pv →
          Equiv.Bridge.VPtr.aid? pv = some aid → Equiv.Bridge.VOnly μ0.ι μ0.vo aid)) ∧
      MemF6 μ0 σ2 sL.mem.pushFrame false (AdAA R K) ∧ RegionsR R μ0.ι sL.mem.pushFrame := by
  intro e he hbad o hstart sL hrun σ1 σ2 va hal hst hfresh
  have he' := he
  rcases e with ⟨F, fv, a, s0, x0⟩
  obtain ⟨-, -, -, -, -, hP4⟩ := he
  obtain ⟨-, -, -, rfl⟩ := hP4
  obtain ⟨μ0, hE⟩ := MemF6InitF6Ext6.memF6_init_main0_ext6 p m hp hc hB0 hnull _ he' hbad o hstart
    sL hrun σ1 σ2 va hal hst
  obtain ⟨hM, -, -, -, -, -, -, -, -, hinj, hB, hback, hargv, -⟩ := id hE
  have hRn := unmapped_of_fresh hM hfresh
  have hg : RegionsR R μ0.ι sL.mem.pushFrame :=
    regionsR_init_main0 (MemPtrsEntry6Init.hR_of_corr hc.1) hbad hM hinj
      (mem := sL.mem.pushFrame) hB hback hargv hRn
  exact ⟨μ0, hE, { hM with addr := adAA_of_noArgv hRn hM.addr hg }, hg⟩

/-- **(A) at `i32 @main(i32, ptr)`, at `AdAA R K`**: `MemF6InitF6Ext6Argc.memF6_init_argc_ext6`'s
conclusion (`Ext6Argc`'s body, without its premise `ArgvBlocksHigh`, which the run gives:
`argvBlocksHigh_of_run'`), plus, at the same map, `MemF6` at `AdAA R K` and the regions, for every
`R` fresh at the entry state (`hfresh`) and every `K`. -/
theorem memF6_init_argc_ext6_AA (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p)
    (hc : CorrP p m) (hBa : Equiv.Whole.MemInvInitF6Back.MemInvInitBack6ArgcStmt)
    (hnull : NullEntry6Argc p m) (R : N → Prop) (K : Int) :
    ∀ e, Entry6 p e → ¬ BadPlaceInit (lower p) e.2.2.2.1 → ∀ o : Orc,
    StartsInit6 m e.2.2.2.1 o →
    ∀ (f : FnId) (pl : Ptr) (sL : St), Equiv.Whole.mainIdx m = some f →
    ∀ fn : Func, m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) →
    (∀ aid, aid.toNat ≤ e.2.2.2.1.1.state_provenance.toNat → ¬ R aid) →
    ∃ μ0, (Equiv.Whole.RelF6.MemF6 μ0 e.2.2.2.1.1 sL.mem ∧
      Equiv.Bridge.PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      sL.accessFree = true ∧ Equiv.Ops.MemInvInitMain.NoStack sL.mem ∧
      Equiv.Whole.GlueF3.PadG μ0 sL.mem ∧
      Equiv.Ops.MemInvInitF4.GlobalsRel μ0 (lower p) e.2.2.2.1.2.2 sL ∧
      GlobalsLiveE μ0 m e.2.2.2.1.2.2 sL ∧
      (sL.mem.meta? pl.blk).isSome = true ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] ∧ (∀ o, μ0.pad pl.blk o = false) ∧ μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
      Equiv.Whole.GlueF4.GlobalsLogInv μ0 (lower p) e.2.2.2.1.2.2 sL.mem ∧
      Equiv.Whole.GlueF4.ConstGlobals μ0 (lower p) e.2.2.2.1.2.2 sL.mem ∧
      (∃ b r k, μ0.ι.blockOf (N.ofNat 2) = some (b, r) ∧ sL.mem.meta? b = some k ∧
        (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false ∧
        ∀ o, μ0.pad b o = false) ∧
      μ0.ι.Injective ∧ Equiv.Ops.MemInvInitF4.GlobalsBlk μ0 (lower p) m e.2.2.2.1.2.2 sL.mem ∧
      (∀ aid b base, μ0.ι.blockOf aid = some (b, base) → sL.mem.unnamedAt b = true →
        ∃ j, j < (lower p).m_globals.length ∧ b = j + 1)) ∧
    MemF6 μ0 e.2.2.2.1.1 sL.mem false (AdAA R K) ∧ RegionsR R μ0.ι sL.mem := by
  intro e he hbad o hstart f pl sL hmi fn hf hty hrun hfresh
  have he' := he
  rcases e with ⟨F, fv, a, s0, x0⟩
  obtain ⟨-, -, -, hGP, -, -⟩ := he
  have hR := MemPtrsEntry6Init.hR_of_corr hc.1
  have hAH := MemPtrsEntry6Init.argvBlocksHigh_of_run' hR hbad hGP hmi hf hty hstart hrun
  have hband := argvBlocksBand_of_run' hR hbad hGP hmi hf hty hstart hrun
  obtain ⟨μ0, hE, hback⟩ := MemF6InitF6Ext6Argc.memF6_init_argc_ext6_back p m hp hc hBa hnull _ he'
    hbad o hstart f pl sL hmi fn hf hty hrun hAH
  obtain ⟨hM, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hinj, hB, -⟩ := id hE
  have hRn := unmapped_of_fresh hM hfresh
  have hg : RegionsR R μ0.ι sL.mem :=
    regionsR_init_argc hR hbad hM hinj hB hback hband hRn
  exact ⟨μ0, hE, { hM with addr := adAA_of_noArgv hRn hM.addr hg }, hg⟩

end Equiv.Whole.MemF6InitAA
