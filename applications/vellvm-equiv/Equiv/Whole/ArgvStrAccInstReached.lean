import Equiv.Whole.ArgvStrAccInstExamples
import Equiv.Whole.ArgvStrPlaceAllocaExamples
import Equiv.Whole.ArgvStrLockExamples
import Equiv.Whole.GlueF6GeneralAssembly
import Equiv.Whole.MemF6InitF6Ext6Argc
import Equiv.Whole.ArgvStrLink
import Equiv.Whole.RunHypF6ArgcStore

/-!
# The reached `strAcc_inst_of_mid` instance

`ArgvStrAccInst.strAcc_inst_of_mid` applied at a reached `MidBlockF6At` position whose head is an
access. The instance is for an `argc` program with a `store` head, `RunHypF6` taken as a
hypothesis, and `Reach6`, `MidBlockF6At`, `h2` and `h1` reached rather than assumed.

The program is `docs/hypotheses/argc-drop-lockex/argc_store_a4.ll`: `i32 @main(i32 %argc, ptr %argv)`
whose first instruction is `store i32 %argc, ptr @g, align 4`. It is in F6.

* `ArgvHigh`, `AdHigh`, `ext6Argc_high`: (A)'s argc conclusion (`memF6_init_argc_ext6_back`) at a
  memory-agreement parameter that also records where `argv`'s ids sit (in the two newest blocks) and
  that `argv`'s string (id 2) is mapped. `GlueF6General.entryArgcF6_of_partsI` and
  `MemPtrsEntry6Init.memF6InitArgc_of_ext6` are generic in `Ad`, so this placement reaches the entry
  without new copies of the entry chain.
* `pl_blk`: after `mainSetupL "todo"`, `argv`'s array is the block one above `initModule`'s last,
  and L's memory has two more blocks than after `initModule`.
* `mid_store_inst`: at a mid-block position whose Vellvm code starts with a `store`, the L instruction
  at `isp.length` is a plain `store`.
* `as_strAcc_inst_reached`: from `RunHypF6 asP`, there is a reached main entry `x` (`Reach6`) with
  `HeadF1` and `MidBlockF6At` at `wild := true` (from `RelF6EntryProof.R_F6_entry_argc`, weakened,
  `atBlock_mid6`), an injective entry map with `argv`'s string at `sb := sI.mem.blocks.size`
  (`sI` is `initModule`'s state) and its array at `sb + 1`, an L head that is a `store`, and every
  value of that store's address operand is `AccOffP sb` (`strAcc_inst_of_mid`).

`h2` is derived, not assumed: `ArgvHigh` puts id 2's block at `sb` or above, `MemRel.mapped` and
`lt_of_meta` put it below `sb + 2`, and injectivity with id 1 at `sb + 1` (`PtrRel.alloc` of
`argv`'s array) excludes `sb + 1`.

The rule-6 mutation for the core this goes through (`accOffP_of_valRel`, `hI` needed) is
`ArgvStrAccInstExamples.not_accOffP_witness_ret_store_nonInj`.

**The premise `RunHypF6 asP`.** `as_strAcc_inst_reached` takes it as `hrun`. It is proved by
`RunHypF6ArgcStore.runHypF6_as`. `asP`, `asV`, `asM`, `inF6_as`,
`lower_as`, `corrP_as`, `asDf` and `asB0` are that file's declarations (opened here), so they
speak of one program term. `as_strAcc_inst_reached'` is the instance without the premise
(`hrun := runHypF6_as`).

`as_strAcc_inst_reached` and `as_strAcc_inst_reached'` depend on the axioms `propext`,
`Classical.choice` and `Quot.sound`.
-/

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal
open Vellvm.Syntax.ModuleRefs Vellvm.Numeric Vellvm.Semantics.DynamicValues

open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Whole.ArgvStrAccInstReached

/-! The program, its lowering and `CorrP` are `RunHypF6ArgcStore`'s (one term for `asP`, so
`runHypF6_as` instantiates `hrun` below). -/
open Equiv.Whole.RunHypF6ArgcStore (asP asV asM inF6_as lower_as corrP_as asDf asB0 runHypF6_as)

set_option maxRecDepth 10000 in
theorem as_facts : asV.m_definitions = [asDf] ∧
    RM.find (init (df_instrs asDf)) (ocfg_map (blks (df_instrs asDf))) = some asB0 ∧
    (df_args asDf).length = 2 ∧
    ∃ v e anns md c, asB0.blk_code = ((IVoid 0, INSTR_Store v e anns), md) :: c :=
  ⟨by unfold asDf asV; rfl, rfl, by unfold asDf asV; rfl, _, _, _, _, _, rfl⟩

/-! ## The entry's `argv` placement, carried in the memory-agreement parameter -/

open LLVM2Lean.IR FVM in
/-- `argv`'s ids sit in the two newest blocks of `mem`. -/
def ArgvHigh (ι : Equiv.Bridge.PtrMap) (mem : Mem) : Prop :=
  ∀ aid b base, ι.blockOf aid = some (b, base) → Equiv.Whole.RelF6.ArgvAid aid → mem.blocks.size ≤ b + 2

open LLVM2Lean.IR FVM in
/-- `AddrAgreeNoArgv` together with `ArgvHigh` and `argv`'s string (id 2) being mapped. -/
def AdHigh (ι : Equiv.Bridge.PtrMap) (mem : Mem) : Prop :=
  Equiv.Whole.RelF6.AddrAgreeNoArgv ι mem ∧ ArgvHigh ι mem ∧ ∃ b r, ι.blockOf (N.ofNat 2) = some (b, r)

open LLVM2Lean.IR FVM in
/-- (A)'s argc conclusion at `AdHigh`: `memF6_init_argc_ext6_back`'s back-map, restricted to `argv`'s
ids, is put into `MemF6`'s address field. -/
theorem ext6Argc_high (p : Equiv.Fragment.Prog) (m : Module) (hp : Equiv.Fragment.InF6 p)
    (hc : CorrP p m) : Equiv.Whole.MemPtrsEntry6Init.Ext6Argc p m (Ad := AdHigh) := by
  intro e he hbad o hstart f pl sL hmi fn hf hty hrun hAH
  obtain ⟨μ0, ⟨hMF, rest⟩, hback⟩ :=
    Equiv.Whole.MemF6InitF6Ext6Argc.memF6_init_argc_ext6_back p m hp hc
      Equiv.Whole.GlueF6GeneralAssembly.backA_leaf
      (Equiv.Whole.GlueF6GeneralAssembly.nullA_leaf p m hp hc) e he hbad o hstart f pl sL hmi fn hf hty
      hrun hAH
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨b2, r2, -, hb2, -⟩, -⟩ := id rest
  refine ⟨μ0, { hMF with addr := ⟨hMF.addr, fun aid b base hb hA => ?_, b2, r2, hb2⟩ }, rest⟩
  rcases hback aid b base hb with ⟨-, -, -, hn⟩ | ⟨-, h⟩
  · exact absurd hA hn
  · exact h

open LLVM2Lean.IR FVM in
/-- **`argv`'s array block**: after `mainSetupL "todo"`, the array `pl` is the block one above
`initModule`'s last. -/
theorem pl_blk {m : Module} {f : FnId} {o : Orc} {sL : St} {pl : Ptr}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ sI, (letI : Who := Who.main; (LLVM2Lean.IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sI) ∧
      pl.blk = sI.mem.blocks.size + 1 ∧ sL.mem.blocks.size = sI.mem.blocks.size + 2 := by
  letI : Who := Who.main
  obtain ⟨sI, hi, ha⟩ := Equiv.Whole.MemF6InitF6.mainSetupL_split hrun
  refine ⟨sI, hi, ?_, Equiv.Whole.ArgvStrEq.sL_size hrun hi⟩
  have := (Equiv.Ops.MemInvInitF4.argvSetupL_inv sI.mem sI.addrs).run (o := o) (s := sI) ⟨rfl, rfl⟩
  rw [ha] at this
  obtain ⟨-, pl', c', c2', str', m1', mB', hv, e1', e2', -⟩ := this
  cases hv
  obtain ⟨-, hsz1, -, -⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e1'
  obtain ⟨hpl, -, -, -⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e2'
  rw [hpl]
  simp [LLVM2Lean.IR.Mem.blocks_writeBytes, hsz1]

open LLVM2Lean.IR FVM Equiv.Whole.ArgvStrEq in
/-- The store at a mid-block position's head: `CodeRel`'s head is `InstRel.store`, so the L
instruction at `isp.length` is a plain `store` whose address operand is `accOpds`' only element. -/
theorem mid_store_inst {q : mcfg dtyp} {μ : Equiv.Bridge.MemMap}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {genv : rmap Vellvm.Semantics.DynamicValues.dvalue} {w : FnWit} {d : VDef} {dead : List local_id}
    {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL}
    {Tr : Nat → Prop} {inv : Env → Mem → Prop} {x : Equiv.Whole.RunHypF3.VPos} {wild : Bool}
    {lb : Label} {isp : List Inst} {ρ : Env} {s : St} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    (hM : MidBlockF6At q μ F m o genv w d dead cv cl Tr inv (some x) wild lb isp ρ s Ad)
    {n : int_ast} {v e : exp dtyp} {dt et : dtyp} {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd}
    {c : code dtyp}
    (hx : x.top.code = ((IVoid n, INSTR_Store (dt, v) (et, e) anns), md) :: c) :
    ∃ b t vo pa al, cl.fn.blocks[lb]? = some b ∧
      b.insts[isp.length]? = some (.store t vo pa al false none {}) := by
  obtain ⟨b, vb, sc0, pre, rest, isr, st, hb, -, -, -, -, hins, hCR, -, -, -, -, -, -, -, -, -, -,
    -, hPos, -, -, -, -, -, -⟩ := hM
  obtain ⟨-, hcode, -, -⟩ := hPos x rfl
  rw [hx] at hcode
  subst hcode
  cases hCR with
  | @cons _ _ _ _ _ i is hI _ _ =>
  cases hI with
  | @store _ _ _ _ _ _ t vo pa al _ _ _ _ _ =>
  refine ⟨b, t, vo, pa, al, hb, ?_⟩
  rw [hins, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

open LLVM2Lean.IR FVM Equiv.Whole.ArgvStrEq
open Equiv.Whole.F6 (Reach6 RunHypF6 oracleOf6 Rq6 OracleFrom6 VStep6)
open Equiv.Whole.GlueF3 (mainPosArgc)
open Equiv.Whole.RelF1 (HeadF1) in
set_option maxHeartbeats 2000000 in
/-- **The reached `strAcc_inst_of_mid` instance**: under
`RunHypF6 asP`, the main entry of `argc_store_a4.ll` is reached at a `MidBlockF6At` position whose L
head is a `store`, with `argv`'s string at `sI.mem.blocks.size` and its array one above under an
injective map, and every value of the store's address operand is `AccOffP` of `argv`'s string
block. `hrun` is a premise here; `RunHypF6ArgcStore.runHypF6_as` proves it, and
`as_strAcc_inst_reached'` is the instance without it. -/
theorem as_strAcc_inst_reached (hrun : RunHypF6 asP) :
    ∃ (ws : List FnWit) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
      (genv : rmap Vellvm.Semantics.DynamicValues.dvalue) (μ : Equiv.Bridge.MemMap)
      (x : Equiv.Whole.RunHypF3.VPos) (w : FnWit) (d : VDef) (cv : Equiv.Whole.GlueF1.SegV)
      (cl : Equiv.Whole.GlueF1.SegL) (lb : Label) (isp : List Inst) (ρ : Env) (s : St)
      (sI : St) (b1 b2 : Z),
      CorrWith ws (lower asP) asM ∧ Reach6 asP F x ∧ HeadF1 (lower asP) ws asM F genv w d cv cl ∧
      MidBlockF6At (lower asP) μ F asM (oracleOf6 asP asM "todo") genv w d
        (Equiv.Corr.deadF4 (lower asP) d) cv cl
        (OracleFrom6 (VStep6 (lower asP) F) Rq6 (oracleOf6 asP asM "todo") x)
        (fun ρ mem => Equiv.Whole.RelF6.InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem true) (some x) true
        lb isp ρ s ∧
      (letI : Who := Who.main; (LLVM2Lean.IR.initModule asM : M Unit)).run (oracleOf6 asP asM "todo")
        St.init = .ret [] (.ok (), sI) ∧
      μ.ι.Injective ∧ μ.ι.blockOf (N.ofNat 2) = some (sI.mem.blocks.size, b2) ∧
      μ.ι.blockOf (N.ofNat 1) = some (sI.mem.blocks.size + 1, b1) ∧
      (∃ t vo pa al, headInst asM { fn := cl.f, blk := lb, pc := isp.length, env := ρ } =
        some (.store t vo pa al false none {})) ∧
      ∀ i, headInst asM { fn := cl.f, blk := lb, pc := isp.length, env := ρ } = some i → ∀ op ∈ accOpds i, ∀ v,
        OpdVal (oracleOf6 asP asM "todo") s ρ op v → AccOffP sI.mem.blocks.size v := by
  letI : Who := Who.main
  have hp := inF6_as
  have hc := corrP_as
  obtain ⟨ws, hC⟩ := hc.1
  have ha := hrun.2.1
  obtain ⟨hE, df, f, fn, hdf, -, -, hn, -, -, -, -, hmi, hf, -, ⟨b0, hb0⟩, hcase⟩ :=
    (Equiv.Whole.EntryF6Ptr.entryOf_scopedP
      (Equiv.Whole.GlueF6GeneralAssembly.partsN
        Equiv.Whole.GlueF6GeneralAssembly.lRet6_leaf).vEntry asP asM trivial hp hc ha)
  obtain ⟨hdfs, hfind, hargs2, sv, se, sanns, smd, sc, hcodeB⟩ := as_facts
  have hdf' := hdf
  rw [lower_as, hdfs] at hdf'
  have hdfe : df = asDf := by
    rcases f with _ | f
    · simpa using hdf'.symm
    · simp at hdf'
  subst hdfe
  have hb0e : b0 = asB0 := by rw [hfind] at hb0; exact (Option.some.inj hb0).symm
  subst hb0e
  have hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ := by
    rcases hcase with ⟨h0, -, -⟩ | ⟨-, hty, -⟩
    · rw [h0] at hargs2; simp at hargs2
    · exact hty
  have hEnt := Equiv.Whole.GlueF6General.entryArgcF6_of_partsI
    (Equiv.Whole.GlueF6GeneralAssembly.partsN Equiv.Whole.GlueF6GeneralAssembly.lRet6_leaf)
    asP asM "todo" hp hc ha.1
    (Equiv.Whole.MemPtrsEntry6Init.memF6InitArgc_of_ext6 asP asM hp hc
      (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc) (ext6Argc_high asP asM hp hc))
  obtain ⟨⟨F, fv, pa, s0, x0⟩, he, hstart, hOF⟩ := F6.oracleFrom6_oracleOf6 hp asM "todo" hE
  obtain ⟨pl, s1, μ0, hx0, hfv, hchk, hpa', hs1, hFT, hfs0, hls0, hh1, ha1, hac1, hm1, hkind, hlive, htg,
    hM, hAF, hNS, hNH, hPG, hpad, hpr, hLT, hGI, hGL, hLogI, hMLG, hCG, hUO, hBK, hpadF, hMP⟩ :=
    hEnt asDf asB0 f fn hdf hf hmi rfl hb0 hargs2 hty _ he (oracleOf6 asP asM "todo") hstart
  obtain ⟨h1, hVE, hpin4, hgenv, hap, hP4⟩ := he
  simp only at hx0 hfv hchk hpa' h1 hVE hpin4 hgenv hap hP4 hOF hFT hLT hGI hGL hLogI hMLG hCG hfs0 hls0
  subst hx0 hpa'
  have hT1 := Equiv.Whole.GlueF6OracleParts.tickSetup6Stmt asM f fn hmi hf hty "todo" s0
    (oracleOf6 asP asM "todo") s1 [] _ hs1
  rw [← hT1] at hOF
  have hReach : Reach6 asP F (mainPosArgc asDf asB0 s0 (Z.ofInt 8, some [N.ofNat 1])) :=
    ⟨fv, _, s0, _, h1, hVE, .refl _, hpin4, hgenv, hap, hP4⟩
  obtain ⟨n0, hR0⟩ := RelF6EntryProof.R_F6_entry_argc (Rq := Rq6) (Ad := Equiv.Whole.RelF6.AddrAgreeNoArgv)
    asP ws asM hC hp asDf asB0 f fn hdf hf hb0 hargs2 hty (Equiv.Whole.EntryF6.main_name_F6 hp hc hdf hmi)
    (oracleOf6 asP asM "todo") F s0 _ pl s1 μ0 hFT hfs0 hls0 hh1 ha1 hac1 hm1 hkind hlive ⟨_, _, rfl⟩ htg
    (Equiv.Whole.RelF6.MemF6.mapAd hM (fun _ _ h => h.1)) hAF hNS hNH hPG hpad hpr hLT hGI hGL
    hLogI hMLG hCG hUO hBK hpadF hMP hOF
    (Equiv.Whole.RelF4.os_of_run (Equiv.Whole.RelF6EntryProof.keepsOs_mainSetupL _ _ _) hs1 rfl)
  have hI : μ0.ι.Injective := hM.inv.rel.inj
  obtain ⟨-, hHigh, b2, r2, hb2⟩ := hM.addr
  obtain ⟨sI, hsI, hplb, hs1sz⟩ := pl_blk hs1
  have h1' : ∃ r1, μ0.ι.blockOf (N.ofNat 1) = some (sI.mem.blocks.size + 1, r1) := by
    cases hpr with
    | alloc _ _ b base hb => exact ⟨base, by rw [hb]; simp_all⟩
  obtain ⟨r1, h1⟩ := h1'
  have hb2lo : s1.mem.blocks.size ≤ b2 + 2 := hHigh _ _ _ hb2 (Or.inr rfl)
  obtain ⟨k2, hk2⟩ := hM.inv.rel.mapped _ _ _ hb2
  have hb2hi := Equiv.Ops.MemInvInitF4.lt_of_meta hk2
  have hb2ne : b2 ≠ sI.mem.blocks.size + 1 := by
    intro he
    subst he
    have := hI.2 _ _ _ _ _ hb2 h1
    exact absurd this (by decide)
  have hb2e : b2 = sI.mem.blocks.size := by
    rw [hs1sz] at hb2lo hb2hi
    have u1 : (b2 : Nat) < sI.mem.blocks.size + 2 := hb2hi
    have u2 : sI.mem.blocks.size + 2 ≤ (b2 : Nat) + 2 := hb2lo
    have u3 : (b2 : Nat) ≠ sI.mem.blocks.size + 1 := hb2ne
    exact Nat.le_antisymm
      (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u1) u3))
      (Nat.le_of_add_le_add_right u2)
  subst hb2e
  obtain ⟨-, d, w, hH, -, -, -, hAM⟩ := hR0.weaken
  have hMid := hAM.elim (fun hA => Equiv.Whole.RelF6Lock.atBlock_mid6 _ ws asM F _ _ hH hA.toAt) (fun hM => hM.toMid)
  obtain ⟨lb, isp, ρ, s, hMA⟩ := midBlockF6_iff.1 hMid
  have hx : (mainPosArgc asDf asB0 s0 (Z.ofInt 8, some [N.ofNat 1])).top.code =
      ((IVoid 0, INSTR_Store sv se sanns), smd) :: sc := by
    show asB0.blk_code = _; rw [hcodeB]
  refine ⟨ws, F, _, μ0, _, w, d, _, _, lb, isp, ρ, s, sI, r1, r2, hC, hReach, hH, hMA, hsI, hI, hb2, h1,
    ?_, ?_⟩
  · obtain ⟨b, t, vo, pa, al, hb, hi⟩ := mid_store_inst hMA hx
    refine ⟨t, vo, pa, al, ?_⟩
    simp only [headInst, hH.1, hb, Option.bind_eq_bind, Option.bind_some, hi]
  exact strAcc_inst_of_mid (fr := { fn := _, blk := lb, pc := isp.length, env := ρ }) hC hp hrun
    (Equiv.Whole.MemF6InitF6Ext6.entrySealedP_of_inF6 hp hc) hReach hH ⟨_, hH.1, rfl⟩ hMA rfl hI hb2 h1

open Equiv.Whole.RelF1 (HeadF1) in
/-- **The reached `strAcc_inst_of_mid` instance, unconditional**:
`as_strAcc_inst_reached` at `hrun := RunHypF6ArgcStore.runHypF6_as`. -/
theorem as_strAcc_inst_reached' :
    ∃ (ws : List FnWit) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
      (genv : rmap Vellvm.Semantics.DynamicValues.dvalue) (μ : Equiv.Bridge.MemMap)
      (x : Equiv.Whole.RunHypF3.VPos) (w : FnWit) (d : VDef) (cv : Equiv.Whole.GlueF1.SegV)
      (cl : Equiv.Whole.GlueF1.SegL) (lb : Label) (isp : List Inst) (ρ : Env) (s : St)
      (sI : St) (b1 b2 : Z),
      CorrWith ws (lower asP) asM ∧ Reach6 asP F x ∧ HeadF1 (lower asP) ws asM F genv w d cv cl ∧
      MidBlockF6At (lower asP) μ F asM (oracleOf6 asP asM "todo") genv w d
        (Equiv.Corr.deadF4 (lower asP) d) cv cl
        (OracleFrom6 (VStep6 (lower asP) F) Rq6 (oracleOf6 asP asM "todo") x)
        (fun ρ mem => Equiv.Whole.RelF6.InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem true) (some x) true
        lb isp ρ s ∧
      (letI : Who := Who.main; (LLVM2Lean.IR.initModule asM : M Unit)).run (oracleOf6 asP asM "todo")
        St.init = .ret [] (.ok (), sI) ∧
      μ.ι.Injective ∧ μ.ι.blockOf (N.ofNat 2) = some (sI.mem.blocks.size, b2) ∧
      μ.ι.blockOf (N.ofNat 1) = some (sI.mem.blocks.size + 1, b1) ∧
      (∃ t vo pa al, headInst asM { fn := cl.f, blk := lb, pc := isp.length, env := ρ } =
        some (.store t vo pa al false none {})) ∧
      ∀ i, headInst asM { fn := cl.f, blk := lb, pc := isp.length, env := ρ } = some i → ∀ op ∈ accOpds i, ∀ v,
        OpdVal (oracleOf6 asP asM "todo") s ρ op v → AccOffP sI.mem.blocks.size v :=
  as_strAcc_inst_reached runHypF6_as

end Equiv.Whole.ArgvStrAccInstReached
