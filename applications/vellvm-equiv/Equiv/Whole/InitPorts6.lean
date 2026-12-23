import Equiv.Whole.MemPtrsEntry6Init
import Equiv.Whole.GlueF6NullBlk
import Equiv.Ops.MemF3InitF4Const
import Equiv.Ops.MemInvInitF6LExamples

/-!
# The `initModule` consumer ports over `IChain6`

The entry facts that (A) (`memF6_init_{main0,argc}_ext6`) reads off LLVM2Lean's
`initModule` / `mainSetupL` run, restated over `MemInvInitF6L`'s heval-free inversion
(`initModule_run_inv6` / `mainSetupL_run_inv6` / `IChain6`) so that they hold for modules with
pointer initialisers (`@p = global ptr @g`), where the originals' `heval` is false
(`not_heval_mB`).

Each port is its original with:
* `heval` dropped where the original already takes `hR : Forall2 (GlobalRel m) q.m_globals
  m.globals.toList` (the `RelF6Entry` ones, through `MemPtrsEntry6Init.initModule_oracle6` with
  `hfix := initFixes_of_globals hR`), or replaced by `hfix`, `MemInvInitF6L`'s premise text
  (the `GlueF6NullBlk` ones);
* `IChain` replaced by `IChain6 A` (any address table `A`; only `IChain6.meta?` is read).

Conclusions are the originals' verbatim. The originals are instances: each original's premises
imply the port's (`initFixes_of_globals hM.globals`, and `heval` is simply dropped), so rule 6 is
covered by the originals' examples, plus `MemInvInitF6LExamples.initModule_inv6_PB_o0` /
`not_hfix_gp` for `hfix` and `MemPtrsEntry6Init.hR_PB` for `hR` on `entry_f4_ptrinit.ll`.

| port | original |
|---|---|
| `initModule_places6` | `RelF6Entry.initModule_places` |
| `addrLive_entry6` | `RelF6Entry.addrLive_entry` |
| `addrLive_entry_excl6` | `RelF6Entry.addrLive_entry_excl` |
| `addrLive_entry_argv6` | `RelF6Entry.addrLive_entry_argv` |
| `glueInvF6_initModule6` | `GlueF6NullBlk.glueInvF6_initModule` |
| `glueInvF6_mainSetupL6` | `GlueF6NullBlk.glueInvF6_mainSetupL` |
| `globalsMeta_init6` | `MemF3InitF4Live.globalsMeta_init` |
| `const_init6` | `MemF3InitF4Const.const_init` |
-/

namespace Equiv.Whole.InitPorts6

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept
open Equiv.Ops.MemInvInitF4
open Equiv.Ops.MemInvInitF6L (IChain6 initModule_run_inv6 mainSetupL_run_inv6 initFixes_of_globals)
open Equiv.Whole.RelF6Entry
open Equiv.Whole.MemPtrsEntry6Init (initModule_oracle6)

section Places
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer
open Equiv.Whole.F6 (BadPlaceInit globalAlignL argvLow initAns6)
open Equiv.Whole.RunHypF3 (ptrOf)
open Vellvm.Syntax.CFG
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **`RelF6Entry.initModule_places` without `heval`**: the F6 witness oracle places every global
at Vellvm's address, through `initModule_oracle6` (`hfix := initFixes_of_globals hR`). -/
theorem initModule_places6 {q : mcfg dtyp} {m : Module} {env : FusedS} {o : Orc}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    (hbad : ¬ BadPlaceInit q env) (hG : Equiv.Whole.GlueF4.GenvPin q env)
    (ho : ∀ j (hj : j < (initAns6 m env).length), o.int j = (initAns6 m env)[j])
    {sL : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), sL)) :
    ∀ j (hj : j < q.m_globals.length), ∃ (a : Z) (aid : N),
      Maps.lookup q.m_globals[j].g_ident env.2.2 = some (Equiv.Ops.vptr (a, some [aid])) ∧
      0 < a.toInt ∧ ∃ k, sL.mem.meta? (1 + j) = some k ∧ k.addr = BitVec.ofInt 64 a.toInt ∧
        k.live = .alive := by
  letI : Who := Who.main
  have hO := initModule_oracle6 (initFixes_of_globals hR) o St.init St.init rfl
  rw [hrun] at hO
  obtain ⟨ps, mG, mC, hgc, hfc, -, hic⟩ := hO
  have ht0 : HasTicks.tick St.init .int = 0 := rfl
  rw [ht0] at hgc
  have hlen := Equiv.Ops.MemInvInitF4.forall2_length hR
  have hpin : ∀ i (hi : i < q.m_globals.length), ∃ (a : Z) (aid : N),
      Maps.lookup q.m_globals[i].g_ident env.2.2 = some (Equiv.Ops.vptr (a, some [aid])) ∧
      0 < a.toInt ∧ o.int (0 + i) = a.toInt.toNat := by
    intro i hi
    obtain ⟨a, aid, hlk, hpos, -⟩ := hG _ (List.getElem_mem hi)
    have hi' : i < m.globals.toList.length := hlen ▸ hi
    have hr := Equiv.Ops.MemInvInitF4.forall2_getElem? hR (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem hi')
    have hA := initAns6_glob hr.1 (List.getElem?_eq_getElem hi') hlk
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hA
    exact ⟨a, aid, hlk, hpos, by rw [Nat.zero_add, ho i hlt, heq]⟩
  have hadm := admissible_of_not_bad hR hbad (oi := o.int) (t := 0)
    fun i hi => by obtain ⟨a, aid, h1, -, h2⟩ := hpin i hi; exact ⟨a, aid, h1, h2⟩
  obtain ⟨-, -, hk⟩ := hgc.placed Mem.Wf.empty hadm
  obtain ⟨-, hsz, -, -⟩ := hgc.toGChain.blocks
  obtain ⟨-, hold⟩ := hfc.meta?_old
  intro j hj
  obtain ⟨a, aid, hlk, hpos, hoa⟩ := hpin j hj
  have hj' : j < m.globals.toList.length := hlen ▸ hj
  obtain ⟨k, hmk, hka, -, hkl⟩ := hk j hj'
  have he1 : St.init.mem.blocks.size = 1 := by decide
  rw [he1] at hmk hsz
  refine ⟨a, aid, hlk, hpos, k, ?_, ?_, hkl⟩
  · rw [IChain6.meta? hic, hold _ (by rw [hsz]; omega), hmk]
  · rw [hka, hoa, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg (by omega)]

/-- **`RelF6Entry.addrLive_entry` without `heval`** (through `initModule_places6`). -/
theorem addrLive_entry6 {q : mcfg dtyp} {m : Module} {env : FusedS} {o : Orc}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    (hbad : ¬ BadPlaceInit q env) (hG : Equiv.Whole.GlueF4.GenvPin q env)
    (ho : ∀ j (hj : j < (initAns6 m env).length), o.int j = (initAns6 m env)[j])
    {sL : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), sL))
    {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState} {mem : Mem}
    (hmeta : ∀ b, mem.meta? b = sL.mem.meta? b) (hrel : Equiv.Bridge.MemRel μ σ mem)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ j, ∃ hj : j < q.m_globals.length,
      b = j + 1 ∧ Maps.lookup q.m_globals[j].g_ident env.2.2 = some (Equiv.Ops.vptr (base, some [aid])))
    (hsz : ∀ aid e, μ.ι.blockOf aid = some e → 0 < μ.size aid) :
    Equiv.Whole.RelF6.AddrAgree μ.ι mem ∧ Equiv.Whole.RelF6.LiveAgree μ.ι σ mem := by
  have hP := initModule_places6 hR hbad hG ho hrun
  have key : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, mem.meta? b = some k ∧
      k.addr = BitVec.ofInt 64 base.toInt ∧ k.live = .alive := by
    intro aid b base hb
    obtain ⟨j, hj, rfl, hl⟩ := hmap aid b base hb
    obtain ⟨a, aid', hl', -, k, hk, hka, hkl⟩ := hP j hj
    rw [hl] at hl'
    cases hl'
    exact ⟨k, by rw [hmeta, Nat.add_comm]; exact hk, hka, hkl⟩
  refine ⟨fun aid b base k hb hk => ?_, fun aid b base hb => ⟨fun _ => ?_, fun ⟨k, hk, hkl⟩ => ?_⟩⟩
  · obtain ⟨k', hk', hka, -⟩ := key aid b base hb
    rw [hk] at hk'; cases hk'; exact hka
  · obtain ⟨k, hk, -, hkl⟩ := key aid b base hb
    exact ⟨k, hk, hkl⟩
  · obtain ⟨mb, hmb⟩ := hrel.bytesL aid b base k 0 hb hk hkl (hsz aid _ hb)
    exact ⟨_, mb, hmb⟩

/-- **`addrLive_entry_excl6` from the placement fact**: the address and
liveness agreement at the entry needs of the run only `initModule_places6`'s conclusion `hP`, so
callers that already have it (or obtain it otherwise) pass it directly. -/
theorem addrLive_of_places6 {q : mcfg dtyp} {env : FusedS} {sL : St}
    (hP : ∀ j (hj : j < q.m_globals.length), ∃ (a : Z) (aid : N),
      Maps.lookup q.m_globals[j].g_ident env.2.2 = some (Equiv.Ops.vptr (a, some [aid])) ∧
      0 < a.toInt ∧ ∃ k, sL.mem.meta? (1 + j) = some k ∧ k.addr = BitVec.ofInt 64 a.toInt ∧
        k.live = .alive)
    (A : N → Prop) {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState} {mem : Mem}
    (hmeta : ∀ b, b < sL.mem.blocks.size → mem.meta? b = sL.mem.meta? b)
    (hrel : Equiv.Bridge.MemRel μ σ mem)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      (∃ j, ∃ hj : j < q.m_globals.length, b = j + 1 ∧
        Maps.lookup q.m_globals[j].g_ident env.2.2 = some (Equiv.Ops.vptr (base, some [aid]))) ∨
      (A aid ∧ ∃ k, mem.meta? b = some k ∧ k.live = .alive))
    (hsz : ∀ aid e, μ.ι.blockOf aid = some e → 0 < μ.size aid) :
    (∀ aid b base k, ¬ A aid → μ.ι.blockOf aid = some (b, base) → mem.meta? b = some k →
      k.addr = BitVec.ofInt 64 base.toInt) ∧ Equiv.Whole.RelF6.LiveAgree μ.ι σ mem := by
  have keyG : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ¬ A aid → ∃ k, mem.meta? b = some k ∧
      k.addr = BitVec.ofInt 64 base.toInt ∧ k.live = .alive := by
    intro aid b base hb hA
    rcases hmap aid b base hb with ⟨j, hj, rfl, hl⟩ | ⟨hA', -⟩
    · obtain ⟨a, aid', hl', -, k, hk, hka, hkl⟩ := hP j hj
      rw [hl] at hl'
      cases hl'
      rw [Nat.add_comm] at hk
      exact ⟨k, by rw [hmeta _ (Mem.meta?_lt hk)]; exact hk, hka, hkl⟩
    · exact absurd hA' hA
  have keyL : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, mem.meta? b = some k ∧
      k.live = .alive := by
    intro aid b base hb
    by_cases hA : A aid
    · rcases hmap aid b base hb with ⟨j, hj, rfl, hl⟩ | ⟨-, hk⟩
      · obtain ⟨a, aid', hl', -, k, hk, -, hkl⟩ := hP j hj
        rw [Nat.add_comm] at hk
        exact ⟨k, by rw [hmeta _ (Mem.meta?_lt hk)]; exact hk, hkl⟩
      · exact hk
    · obtain ⟨k, hk, -, hkl⟩ := keyG aid b base hb hA
      exact ⟨k, hk, hkl⟩
  refine ⟨fun aid b base k hA hb hk => ?_, fun aid b base hb => ⟨fun _ => keyL aid b base hb,
    fun ⟨k, hk, hkl⟩ => ?_⟩⟩
  · obtain ⟨k', hk', hka, -⟩ := keyG aid b base hb hA
    rw [hk] at hk'; cases hk'; exact hka
  · obtain ⟨mb, hmb⟩ := hrel.bytesL aid b base k 0 hb hk hkl (hsz aid _ hb)
    exact ⟨_, mb, hmb⟩

/-- **`RelF6Entry.addrLive_entry_excl` without `heval`**: `addrLive_of_places6` at
`initModule_places6`. -/
theorem addrLive_entry_excl6 {q : mcfg dtyp} {m : Module} {env : FusedS} {o : Orc}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    (hbad : ¬ BadPlaceInit q env) (hG : Equiv.Whole.GlueF4.GenvPin q env)
    (ho : ∀ j (hj : j < (initAns6 m env).length), o.int j = (initAns6 m env)[j])
    {sL : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), sL))
    (A : N → Prop) {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState} {mem : Mem}
    (hmeta : ∀ b, b < sL.mem.blocks.size → mem.meta? b = sL.mem.meta? b)
    (hrel : Equiv.Bridge.MemRel μ σ mem)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      (∃ j, ∃ hj : j < q.m_globals.length, b = j + 1 ∧
        Maps.lookup q.m_globals[j].g_ident env.2.2 = some (Equiv.Ops.vptr (base, some [aid]))) ∨
      (A aid ∧ ∃ k, mem.meta? b = some k ∧ k.live = .alive))
    (hsz : ∀ aid e, μ.ι.blockOf aid = some e → 0 < μ.size aid) :
    (∀ aid b base k, ¬ A aid → μ.ι.blockOf aid = some (b, base) → mem.meta? b = some k →
      k.addr = BitVec.ofInt 64 base.toInt) ∧ Equiv.Whole.RelF6.LiveAgree μ.ι σ mem :=
  addrLive_of_places6 (initModule_places6 hR hbad hG ho hrun) A hmeta hrel hmap hsz

/-- **`RelF6Entry.addrLive_entry_argv` without `heval`**: `addrLive_entry_excl6` at `A := ArgvAid`. -/
theorem addrLive_entry_argv6 {q : mcfg dtyp} {m : Module} {env : FusedS} {o : Orc}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    (hbad : ¬ BadPlaceInit q env) (hG : Equiv.Whole.GlueF4.GenvPin q env)
    (ho : ∀ j (hj : j < (initAns6 m env).length), o.int j = (initAns6 m env)[j])
    {sL : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), sL))
    {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState} {mem : Mem}
    (hmeta : ∀ b, b < sL.mem.blocks.size → mem.meta? b = sL.mem.meta? b)
    (hrel : Equiv.Bridge.MemRel μ σ mem)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      (∃ j, ∃ hj : j < q.m_globals.length, b = j + 1 ∧
        Maps.lookup q.m_globals[j].g_ident env.2.2 = some (Equiv.Ops.vptr (base, some [aid]))) ∨
      (Equiv.Whole.RelF6.ArgvAid aid ∧ ∃ k, mem.meta? b = some k ∧ k.live = .alive))
    (hsz : ∀ aid e, μ.ι.blockOf aid = some e → 0 < μ.size aid) :
    Equiv.Whole.RelF6.AddrAgreeNoArgv μ.ι mem ∧ Equiv.Whole.RelF6.LiveAgree μ.ι σ mem :=
  addrLive_entry_excl6 hR hbad hG ho hrun Equiv.Whole.RelF6.ArgvAid hmeta hrel hmap hsz

end Places

/-! ## `GlueInvF6` at the entry (`GlueF6NullBlk`) -/

section Glue
open Equiv.Bridge (MemMap)
open Equiv.Whole.GlueF6NullBlk

/-- `GlueF6NullBlk.nullBlk_chains` over `IChain6`. -/
theorem nullBlk_chains6 {gs : List Global} {ps : List Ptr} {gps : List (Global × Ptr)}
    {mG mC mI : Mem} {A : Addrs} (hG : GChain Mem.empty gs ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain6 A mC gps mI)) : NullBlk mI := by
  letI : Who := Who.main
  have h0 : (0 : Nat) < Mem.empty.blocks.size := by decide
  obtain ⟨-, -, hGo, -⟩ := hG.blocks
  have hGs : Mem.empty.blocks.size ≤ mG.blocks.size := by
    obtain ⟨-, hsz, -⟩ := hG.blocks; omega
  obtain ⟨-, hFo⟩ := hF.meta?_old
  refine nullBlk_of_meta nullBlk_empty ?_
  rw [hI.meta? 0, hFo 0 (by omega), hGo 0 h0]

/-- `GlueF6NullBlk.LabelFunc.ichain` over `IChain6`. -/
theorem labelFunc_ichain6 [Who] {m m' : Mem} {A : Addrs} {gps : List (Global × Ptr)}
    (hc : IChain6 A m gps m') (h : LabelFunc m) : LabelFunc m' :=
  fun b k hk => h b k (by rw [← hc.meta? b]; exact hk)

/-- **`GlueF6NullBlk.nullBlk_initModule` with `hfix` for `heval`.** -/
theorem nullBlk_initModule6 {m : Module}
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      (letI : Who := Who.main; Fixes StG.mem (Const.eval c : M Val)))
    {o : Orc} {s1 : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret l (.ok (), s1)) :
    NullBlk s1.mem := by
  letI : Who := Who.main
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := initModule_run_inv6 hfix hrun
  exact nullBlk_chains6 hG hF hI

/-- **`GlueF6NullBlk.labelFunc_initModule` with `hfix` for `heval`.** -/
theorem labelFunc_initModule6 {m : Module}
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      (letI : Who := Who.main; Fixes StG.mem (Const.eval c : M Val)))
    {o : Orc} {s1 : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret l (.ok (), s1)) :
    LabelFunc s1.mem := by
  letI : Who := Who.main
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := initModule_run_inv6 hfix hrun
  exact labelFunc_ichain6 hI ((labelFunc_empty.gchain hG).fchain hF)

/-- **`GlueF6NullBlk.nullBlk_mainSetupL` with `hfix` for `heval`.** -/
theorem nullBlk_mainSetupL6 {m : Module}
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      (letI : Who := Who.main; Fixes StG.mem (Const.eval c : M Val)))
    {f : FnId} {o : Orc} {pl : Ptr} {s1 : St}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1)) :
    NullBlk s1.mem := by
  letI : Who := Who.main
  obtain ⟨ps, mG, mC, mI, hG, hF, -, hI, c, c2, str, m1, mB, h1, h2, hm⟩ :=
    mainSetupL_run_inv6 hfix hrun
  have hN : NullBlk mI := nullBlk_chains6 hG hF hI
  rw [hm]
  unfold Mem.allocGlobal at h1 h2
  exact nullBlk_writeBytes (nullBlk_alloc (nullBlk_writeBytes (nullBlk_alloc hN h1) _ _ _) h2) _ _ _

/-- **`GlueF6NullBlk.labelFunc_mainSetupL` with `hfix` for `heval`.** -/
theorem labelFunc_mainSetupL6 {m : Module}
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      (letI : Who := Who.main; Fixes StG.mem (Const.eval c : M Val)))
    {f : FnId} {o : Orc} {pl : Ptr} {s1 : St}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1)) :
    LabelFunc s1.mem := by
  letI : Who := Who.main
  obtain ⟨ps, mG, mC, mI, hG, hF, -, hI, c, c2, str, m1, mB, h1, h2, hm⟩ :=
    mainSetupL_run_inv6 hfix hrun
  have hL : LabelFunc mI := labelFunc_ichain6 hI ((labelFunc_empty.gchain hG).fchain hF)
  rw [hm]
  exact (((hL.allocGlobal h1).writeBytes _ _ _).allocGlobal h2).writeBytes _ _ _

/-- **`GlueF6NullBlk.glueInvF6_initModule` with `hfix` for `heval`**: `GlueInvF6` at
`i32 main()`'s entry, for every map onto non-code blocks of `initModule`'s end memory. -/
theorem glueInvF6_initModule6 {m : Module}
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      (letI : Who := Who.main; Fixes StG.mem (Const.eval c : M Val)))
    {o : Orc} {s1 : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret l (.ok (), s1))
    {μ : MemMap} (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      ∃ k, s1.mem.meta? b = some k ∧ k.kind ≠ .func) :
    GlueInvF6 μ s1.mem :=
  ⟨nullBlk_initModule6 hfix hrun,
    noLabelMapped_of_labelFunc (labelFunc_initModule6 hfix hrun) hmap⟩

/-- **`GlueF6NullBlk.glueInvF6_mainSetupL` with `hfix` for `heval`**: `GlueInvF6` at
`i32 main(i32, ptr)`'s entry. -/
theorem glueInvF6_mainSetupL6 {m : Module}
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      (letI : Who := Who.main; Fixes StG.mem (Const.eval c : M Val)))
    {f : FnId} {o : Orc} {pl : Ptr} {s1 : St}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1))
    {μ : MemMap} (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      ∃ k, s1.mem.meta? b = some k ∧ k.kind ≠ .func) :
    GlueInvF6 μ s1.mem :=
  ⟨nullBlk_mainSetupL6 hfix hrun,
    noLabelMapped_of_labelFunc (labelFunc_mainSetupL6 hfix hrun) hmap⟩

end Glue

/-! ## Globals' block records after the chains (`MemF3InitF4Live` / `MemF3InitF4Const`) -/

section Meta
open Equiv.Ops.MemF3InitF4Live (GlobalsMeta)

/-- **`MemF3InitF4Live.globalsMeta_init` over `IChain6`.** -/
theorem globalsMeta_init6 {m : Module} {ps : List Ptr} {mG mC mI : Mem} {A : Addrs}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain6 A mC (m.globals.toList.zip ps) mI)) :
    GlobalsMeta m mI := by
  intro i gl hgl
  obtain ⟨-, x, hx⟩ := global_block hG hF hgl
  refine ⟨_, by letI : Who := Who.main; rw [hI.meta?]; exact hx, ?_, rfl, rfl⟩
  by_cases hc : gl.isConst <;> simp [hc]

/-- **`MemF3InitF4Const.const_init` over `IChain6`**: the `.const` blocks after the chains are
constant globals' blocks. -/
theorem const_init6 {m : Module} {ps : List Ptr} {mG mC mI : Mem} {A : Addrs}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain6 A mC (m.globals.toList.zip ps) mI)) :
    ∀ b k, mI.meta? b = some k → k.kind = .const → b ≠ 0 →
      ∃ j gl, b = j + 1 ∧ m.globals.toList[j]? = some gl ∧ gl.isConst = true := by
  intro b k hk hc hb0
  have hk' : mC.meta? b = some k := by letI : Who := Who.main; rw [← hI.meta?]; exact hk
  exact Equiv.Ops.MemF3InitF4Const.GChain.const_block hG
    (Equiv.Ops.MemF3InitF4Const.FChain.meta?_const hF b k hk' hc) hc hb0

end Meta

/-! ## Rule 6: a corpus instance at a pointer initialiser -/

section Rule6
open Equiv.Ops.MemInvInitF4ModExamples (mB)
open Equiv.Whole.GlueF6NullBlk
open Equiv.Ops.MemF3InitF4Live (GlobalsMeta)

/-- **Rule 6**: on `entry_f4_ptrinit.ll` (`mB`, `@p = global ptr @g`, where `ModF4` fails,
`not_modF4_PB`), the actual `initModule mB` run at the zero oracle ends in a memory where the ports'
conclusions hold: `globalsMeta_init6` over `initModule_inv6_PB_o0`'s chains, and
`glueInvF6_initModule6` with `hfix := hfix_PB` (`NullBlk` and `LabelFunc`, hence `GlueInvF6` for
every map onto non-code blocks). -/
theorem ports_PB : ∃ l sL, (letI : Who := Who.main; (IR.initModule mB : M Unit)).run
      Equiv.Ops.MemInvInitF6LExamples.o0 St.init = .ret l (.ok (), sL) ∧
    GlobalsMeta mB sL.mem ∧ NullBlk sL.mem ∧
    Equiv.Whole.GlueF6NullBlk.LabelFunc sL.mem ∧
    ∀ μ : Equiv.Bridge.MemMap, (∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      ∃ k, sL.mem.meta? b = some k ∧ k.kind ≠ .func) →
      Equiv.Whole.GlueF6NullBlk.GlueInvF6 μ sL.mem := by
  obtain ⟨l, sL, ps, mG, mC, hrun, h1, h2, -, h4⟩ := Equiv.Ops.MemInvInitF6LExamples.initModule_inv6_PB_o0
  have hf := Equiv.Ops.MemInvInitF6LExamples.hfix_PB
  exact ⟨l, sL, hrun, globalsMeta_init6 h1 h2 h4, nullBlk_initModule6 hf hrun,
    labelFunc_initModule6 hf hrun, fun _ hmap => glueInvF6_initModule6 hf hrun hmap⟩

end Rule6

end Equiv.Whole.InitPorts6
