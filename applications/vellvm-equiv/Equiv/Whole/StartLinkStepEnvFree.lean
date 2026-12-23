import Equiv.Whole.StartLinkStepEnvPuts
import Equiv.Whole.StartLinkFreeEnvGen
import Equiv.Whole.StartLinkByteReadReach
import Equiv.Sim.FreePoisonSite

/-!
# `stepSim_stmt .env`: the `free` arm

`envCase_free : EnvCase (QFn .free)` (`StartLinkStepEnv`), under the address-free `MemRen` (option (4)).
It is proved from the following, with no new premise:

* the kit's named statements `ActsReachU_stmt`, `AttrsReachU_stmt` and `StartActPlain_stmt`;
* `FreeOff0U` (an `EnvCase` premise): offset 0, `StartLinkStepEnvFreeOff.free_off0`;
* the memory core `StartLinkFreePair`: `MemRen.free_cases`, `fixedOf_pair`, `cxxMismatch_pair` /
  `cxxUnsettled_pair`, `addrOf_ne_zero_of_placed`;
* the step `StartLinkFreeEnvGen.free_env_gen` (each side by itself) and its pairings
  `StartLinkStepEnvFreeOff.fnNofreeOnly_pair` and `placed_pair`;
* `.noprov` is excluded by `StartLinkByteReadReach.topNPReachU` (proved from `Hyp` and `ArgcFileOk`).

| argument of the reached `free` frame | both sides | why |
|---|---|---|
| `.ptr .poison` | the prelude's UB, state unchanged (`free_env_poison`) | — |
| `.ptr (.val q)` with no address | the prelude's UB, state unchanged (`free_env_noaddr`) | `addrOf_isSome_pair` |
| `.ptr (.val q)` at the address 0 (null, or block 0 with tags) | return, state unchanged | `addr_zero_pair`: `off = 0`, `ren 0 = 0`, `Placed` on each side |
| C++'s verdict (`freeCxx`) | the same error | `freeCxx_pair` |
| `Mem.free` fails | the same error | `MemRen.free_cases` |
| only a function's `nofree` forbids it | UB `fnNofreeWhy` | `fnNofreeOnly_pair` |
| otherwise | return, with the freed memories (`MemRen` after, `Z' = Z`) | `stRen_setMem` |
| `.ptr (.noprov ..)` | none: `topNPReachU` | — |
| any other | none: `EnvFrame.ArgsOk` and `free`'s prototype `void (ptr)` | — |

`free` draws nothing, so the counters are unchanged. No `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
namespace Equiv.Whole.StartLinkStepEnvFree
open Equiv.Whole.StartLinkRel Equiv.Whole.StartLinkStepEnv Equiv.Whole.StartLinkStepEnvArms
open Equiv.Whole.StartLinkStepEnvKit Equiv.Whole.StartLinkStepEnvPutchar
open Equiv.Whole.StartLinkStepEnvFreeOff Equiv.Whole.StartLinkFreeEnvGen
open Equiv.Ops.HeapSite (PlainActs pushed EnvPlain)
set_option autoImplicit false

/-! ## Memory-level pairings -/

/-- At block 0 and offset 0 a placed memory's address is 0 (`Placed.null`). -/
theorem addr_blk0 {mm : Mem} (hP : mm.Placed) {p : Ptr} {x : BitVec 64} (hb : p.blk = 0)
    (ho : p.off = 0) (hx : mm.addrOf p = some x) : x = 0 := by
  unfold Mem.addrOf at hx
  rw [hb] at hx
  cases hk : mm.meta? 0 with
  | none => rw [hk] at hx; cases hx
  | some k =>
    rw [hk] at hx
    simp only [Option.map_some, Option.some.injEq] at hx
    rw [← hx, (hP.null k hk).1, ho]
    rfl

/-- In a placed memory, a pointer whose address is not 0 is not null. -/
theorem ne_null_of_addr {mm : Mem} (hP : mm.Placed) {q : Ptr} {a : BitVec 64}
    (h : mm.addrOf q = some a) : a ≠ 0 → q ≠ Ptr.null := by
  intro ha hq
  subst hq
  exact ha (addr_blk0 hP rfl rfl h)

/-- **The address-0 test of `deallocArg` has the same verdict on both sides**, at offset 0: block 0
on both sides (`ren 0 = 0`, `Placed.null`), or a nonzero base on both sides (`Placed.base`). -/
theorem addr_zero_pair {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop}
    {Z : List (BlockId × Nat)} {mU mL : Mem} (h : MemRen ren δ extra Z mU mL) (hPU : mU.Placed)
    (hPL : mL.Placed) {q : Ptr} (hoff : q.off = 0) {a aL : BitVec 64} (ha : mU.addrOf q = some a)
    (haL : mL.addrOf (renPtr ren q) = some aL) : a = 0 ↔ aL = 0 := by
  by_cases hb : q.blk = 0
  · have e1 := addr_blk0 hPU hb hoff ha
    have e2 := addr_blk0 hPL (by rw [renPtr_blk, hb, h.ren_zero]) (by rw [renPtr_off, hoff]) haL
    exact ⟨fun _ => e2, fun _ => e1⟩
  · have n1 := addrOf_ne_zero_of_placed hPU hb hoff
    have n2 := addrOf_ne_zero_of_placed hPL (h.renPtr_blk_ne_zero hb) (by rw [renPtr_off, hoff])
    constructor
    · intro e; subst e; exact absurd ha n1
    · intro e; subst e; exact absurd haL n2

/-- **C++'s verdict is the same on both sides**: the fixed fields agree but for the address, and
the liveness's `live` field agrees (`fixedOf_pair`, `livenessOf_live_pair`). -/
theorem freeCxx_pair {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop}
    {Z : List (BlockId × Nat)} {mU mL : Mem} (h : MemRen ren δ extra Z mU mL) (dc : Decl)
    (q : Ptr) : freeCxx dc mL (renPtr ren q) = freeCxx dc mU q := by
  unfold freeCxx
  rw [renPtr_off, renPtr_blk]
  have hl := h.livenessOf_live_pair q.blk
  rcases h.fixedOf_pair q.blk with ⟨h1, h2⟩ | ⟨k, kL, h1, h2, e⟩
  · rw [h1, h2]
  · rw [h1, h2, e]
    dsimp only
    rw [cxxMismatch_pair _ _ _ _ _ _ _ hl, cxxUnsettled_pair _ _ _ _ _ _ hl]

/-! ## Activations -/

/-- **The linked activations are plain**: the renamed unlinked ones and the start activation
(`StartActPlain_stmt`'s form). -/
theorem plainL_of_rel {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)} {sf : FnId}
    {sU sL : St} (hS : StRen c k δ Z sf sU sL) (hPl : PlainActs sU.acts)
    (hsa : ∀ a ∈ sL.acts.getLast?, PlainActs [a] ∧ a.nofree = false) : PlainActs sL.acts := by
  obtain ⟨sa, hsa'⟩ := hS.acts
  rw [hsa'] at hsa ⊢
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2, h3⟩ := hPl y hy
    exact ⟨by simp [renAct, h1], by simp [renAct, h2], by rw [kindsFree_renAct]; exact h3⟩
  · rw [List.mem_singleton] at hx; subst hx
    exact (hsa x (by simp)).1 x (by simp)

/-- **`StRen` after the `free` step**: new memories related by `MemRen`, nothing else changed. -/
theorem stRen_setMem {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)} {sf : FnId}
    {sU sL : St} {mU' mL' : Mem} (hS : StRen c k δ Z sf sU sL)
    (hm : MemRen c.ren δ c.extra Z mU' mL') : StRen c k δ Z sf (sU.setMem mU') (sL.setMem mL') :=
  { hS with mem := hm }

/-! ## The `free` step with no address -/

section L
local instance : Who := Who.main
open Equiv.Whole.LibIOF4.L Equiv.Whole.LibIOPlainF4 Equiv.Whole.LibIOEnvAt

/-- `free`'s prelude at a pointer with no address: `applyLeaf` makes it `poison`, which is UB. -/
theorem free_prelude_noaddr (e : EnvFrame) (dc : Decl) (p : PPtr) (o : Orc) (s : St)
    (hargs : e.args = [.ptr p]) (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hp : p.addr? s.mem = none) :
    (Libc.prelude .free e dc : M (List Val)).run o s =
      .ret [] (.error (.ub "poison argument to a library function"), s) := by
  have hc : (checkArgs "library call argument" Libc.builtinChecks [] [Val.ptr p] :
      M (List Val)).run o s = .ret [] (.ok [Val.ptr .poison], s) := by
    have ha : paramAt [] 0 = {} := rfl
    simp [checkArgs, checkAttrs, List.zipIdx, ha, Libc.builtinChecks, ParamAttrs.unchecked,
      ValMd.applyPoison, Val.noFPClass, ValMd.applyLeaf_ptr_mem, SemM.run_bind, run_getMem', hp]
  have h1 : Val.hasPoisonList [Val.ptr .poison] = true := rfl
  simp [Libc.prelude, hargs, checkArgs_empty _ _ hpa, SemM.run_bind, hc, h1]
  rfl

/-- `free`'s environment step at a pointer with no address: the prelude's UB. -/
theorem free_env_noaddr (m : Module) (e : EnvFrame) (dc : Decl) (p : PPtr) (o : Orc) (s : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .free)
    (hst : e.started = false) (hex : e.exit = none)
    (hargs : e.args = [.ptr p]) (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hp : p.addr? s.mem = none) :
    (envStep {} m e : M StepRes).run o s =
      .ret [] (.error (.ub "poison argument to a library function"), s) := by
  simp [envStep, hex, Module.decl?, hd, hb, hst, SemM.run_bind,
    free_prelude_noaddr e dc p o s hargs hpa hp]

end L

/-! ## The argument of a reached `free` frame -/

/-- **A reached `free` frame has one pointer argument** (`EnvFrame.ArgsOk` of `MachOk`, along
`ReachL`, and `free`'s prototype). -/
theorem free_args {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o) (hA : GlueF3.ArgcFileOk m file)
    {e : EnvFrame} {st : List CallFrame} {s : St} {dc : Decl}
    (hx : ReachL m f args (oU m lm file o) (.exec (.env e) st, s)) (hne : st ≠ [])
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .free) :
    ∃ q : PPtr, e.args = [.ptr q] := by
  have hC := inSetting_of_hyp h hA
  obtain ⟨c₀, hM⟩ := UBFreeOracleIndepAFnStepRetPlaced.machOk_of_reach hC
    (UBFreeOracleIndepAFnStepRetEnv.frameSteps_setting _ _ _ _ hC) hx
  obtain ⟨fr, st', rfl⟩ : ∃ fr st', st = fr :: st' := by
    cases st with
    | nil => exact absurd rfl hne
    | cons fr st' => exact ⟨fr, st', rfl⟩
  obtain ⟨g, c, -, ⟨-, -, dc', hd', h1, h2, -⟩, -⟩ := hM
  rw [hd] at hd'; cases hd'
  have hty := Equiv.Corr.ty_of_builtin hb
  rw [hty] at h1 h2
  simp only [Libc.Fn.ty] at h1 h2
  have hl : e.args.length = 1 := by simpa using h2
  rw [List.take_of_length_le (by simp [hl])] at h1
  obtain ⟨a, ha, hat⟩ := LLVM2Lean.IR.Sound.args_one h1
  obtain ⟨q, rfl⟩ := LLVM2Lean.IR.Sound.Typing.ptr_iff.mp hat
  exact ⟨q, ha⟩

/-! ## The arm -/

local instance : Who := Who.main

/-- **The `free` arm** of `stepSim_stmt .env`, under the kit's three named statements. -/
theorem envCase_free (hAc : ActsReachU_stmt) (hAt : AttrsReachU_stmt)
    (hSP : StartActPlain_stmt) : EnvCase (QFn .free) := by
  intro p m lm file f args o h hA hF δ Z sf xU xL e st hP hIn hx hQ hO hR
  obtain ⟨hex, hst, dc, hd, hb⟩ := hQ
  have hH : StartLinkStepMem.Hyp p m lm file f args o :=
    ⟨h.inF4, h.sp, h.corr, h.run, h.fileOk, h.gep, h.refusal, h.link, h.start, h.lib⟩
  have hNPx : ∀ v ∈ e.args, StartLinkRelCtlStep.TopNP v :=
    StartLinkByteReadReach.topNPReachU hH hA xU (.env e) st hP.1.1 hx
  obtain ⟨hPU, hPL⟩ := placed_pair h hA hP
  have hsa := hSP p m lm file f args o h _ hP.1.2
  obtain ⟨stL, hxL, hSt⟩ := linked_env hR.cfg hx
  obtain ⟨cU, sU⟩ := xU
  obtain ⟨cL, sL⟩ := xL
  simp only at hx hxL hPU hPL hsa
  subst hx hxL
  have hne : st ≠ [] := hIn
  have hReach : ReachL m f args (oU m lm file o) (.exec (.env e) st, sU) := hP.1.1
  have hpa := paramAttrsU h hA hd
  have hdL := decls_link h.link hd
  obtain ⟨q, hargs⟩ := free_args h hA hReach hne hd hb
  have hdL' : lm.decls[(renEnvFrame (Cut.ofLink m lm).ren e).decl]? = some dc := hdL
  have hstL : (renEnvFrame (Cut.ofLink m lm).ren e).started = false := hst
  have hexL : (renEnvFrame (Cut.ofLink m lm).ren e).exit = none := hex
  have hargsL : (renEnvFrame (Cut.ofLink m lm).ren e).args =
      [.ptr (renPPtr (Cut.ofLink m lm).ren q)] := by
    simp [renEnvFrame, hargs]
  -- the argument has an address on both sides or on neither (`addrOf_isSome_pair`)
  have key : (q.addr? sU.mem = none ∧ (renPPtr (Cut.ofLink m lm).ren q).addr? sL.mem = none) ∨
      ∃ q' a aL, q = .val q' ∧ sU.mem.addrOf q' = some a ∧
        sL.mem.addrOf (renPtr (Cut.ofLink m lm).ren q') = some aL := by
    cases q with
    | poison => exact .inl ⟨rfl, rfl⟩
    | noprov a r s' st' =>
      exact absurd rfl (hNPx _ (by simp [hargs]) a r s' st')
    | val q' =>
      cases ha : sU.mem.addrOf q' with
      | none =>
        refine .inl ⟨by simp [ha], ?_⟩
        have := hR.st.mem.addrOf_isSome_pair q'
        rw [ha] at this
        simpa [renPPtr] using this
      | some a =>
        obtain ⟨aL, haL⟩ := hR.st.mem.addrOf_some_pair ha
        exact .inr ⟨q', a, aL, rfl, ha, haL⟩
  rcases key with ⟨hp, hpL⟩ | ⟨q', a, aL, rfl, ha, haL⟩
  · -- no address (`poison`, or no block): the prelude's UB on both sides, state unchanged
    have hU := machineT_env_err m (oU m lm file o) e st sU sU _ _
      (free_env_noaddr m e dc q _ sU hd hb hst hex hargs hpa hp)
    have hL := machineT_env_err lm (oL m lm file o) _ stL sL sL _ _
      (free_env_noaddr lm (renEnvFrame (Cut.ofLink m lm).ren e) dc _ _ sL hdL' hb hstL hexL hargsL
        hpa hpL)
    refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
    · rw [hU] at hy; cases hy
    · rw [hU] at hy; cases hy
      exact ⟨_, hL, rfl⟩
    · rw [hU] at hy; cases hy
  · have hargsL' : (renEnvFrame (Cut.ofLink m lm).ren e).args =
        [.ptr (.val (renPtr (Cut.ofLink m lm).ren q'))] := hargsL
    -- attributes and activations
    have hpl := hAt p m lm file f args o h e st sU hReach
    have hE : EnvPlain e.attrs :=
      ⟨hpl.mem, hpl.noreturn, hpl.willreturn, hpl.fpEnv, hpl.returnsTwice⟩
    have hEL : EnvPlain (renEnvFrame (Cut.ofLink m lm).ren e).attrs := hE
    have hPl : PlainActs sU.acts := hAc p m lm file f args o h _ hReach
    have hPlL : PlainActs sL.acts := plainL_of_rel hR.st hPl hsa
    have hK := kinds_of_plain hPl
    have hKL := kinds_of_plain hPlL
    have hoff : q'.off = 0 := free_off0 hF hReach hex hd hb hargs
    have hz := addr_zero_pair hR.st.mem hPU hPL hoff ha haL
    have hU := free_env_gen m e dc q' a (oU m lm file o) sU hd hb rfl hst hex hE hargs hpa hK
      (mayRunThreadsU h) ha (ne_null_of_addr hPU ha)
      (Equiv.Ops.HeapSite.hcut_of_plain hPl e.attrs q'.blk) (noParams_of_plain hPl)
    have hL := free_env_gen lm (renEnvFrame (Cut.ofLink m lm).ren e) dc _ aL (oL m lm file o) sL hdL'
      hb rfl hstL hexL hEL hargsL' hpa hKL (mayRunThreadsL h) haL (ne_null_of_addr hPL haL)
      (Equiv.Ops.HeapSite.hcut_of_plain hPlL e.attrs _) (noParams_of_plain hPlL)
    by_cases a0 : a = 0
    · -- address 0: nothing is freed, state unchanged, on both sides
      have aL0 : aL = 0 := hz.1 a0
      simp only [a0, aL0, ↓reduceIte] at hU hL
      have hU' := machineT_env_ok m (oU m lm file o) e st sU _ _ _ hU
      have hL' := machineT_env_ok lm (oL m lm file o) _ stL sL _ _ _ hL
      refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
      · rw [hU'] at hy; cases hy
        exact ⟨Z, _, hL', ⟨hR.st, by simp [renRet], hSt⟩⟩
      · rw [hU'] at hy; cases hy
      · rw [hU'] at hy; cases hy
    · have aL0 : aL ≠ 0 := fun e => a0 (hz.2 e)
      simp only [a0, aL0, ↓reduceIte] at hU hL
      rw [freeCxx_pair hR.st.mem dc q'] at hL
      -- C++'s verdict
      cases hcx : freeCxx dc sU.mem q' with
      | some err =>
        rw [hcx] at hU hL
        obtain ⟨sU', hsU⟩ := hU
        obtain ⟨sL', hsL⟩ := hL
        have hU' := machineT_env_err m (oU m lm file o) e st sU sU' _ _ hsU
        have hL' := machineT_env_err lm (oL m lm file o) _ stL sL sL' _ _ hsL
        refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
        · rw [hU'] at hy; cases hy
        · rw [hU'] at hy; cases hy
          exact ⟨_, hL', rfl⟩
        · rw [hU'] at hy; cases hy
      | none =>
        rw [hcx] at hU hL
        rcases hR.st.mem.free_cases .malloc q' with ⟨err, h1, h2⟩ | ⟨mU', mL', h1, h2, hm⟩
        · -- `Mem.free`'s error
          rw [h1] at hU
          rw [h2] at hL
          obtain ⟨sU', hsU⟩ := hU
          obtain ⟨sL', hsL⟩ := hL
          have hU' := machineT_env_err m (oU m lm file o) e st sU sU' _ _ hsU
          have hL' := machineT_env_err lm (oL m lm file o) _ stL sL sL' _ _ hsL
          refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
          · rw [hU'] at hy; cases hy
          · rw [hU'] at hy; cases hy
            exact ⟨_, hL', rfl⟩
          · rw [hU'] at hy; cases hy
        · rw [h1] at hU
          rw [h2] at hL
          have hnf := fnNofreeOnly_pair hR.st hPl hsa e.attrs q'
          change (if (pushed e.attrs sL).fnNofreeOnly (renPtr (Cut.ofLink m lm).ren q').blk
              (some (renPtr (Cut.ofLink m lm).ren q')) then _ else _) at hL
          rw [hnf] at hL
          cases hfn : (pushed e.attrs sU).fnNofreeOnly q'.blk (some q') with
          | true =>
            -- only a function's `nofree` forbids the free: UB after it, on both sides
            simp only [hfn, ↓reduceIte] at hU hL
            obtain ⟨sU', hsU⟩ := hU
            obtain ⟨sL', hsL⟩ := hL
            have hU' := machineT_env_err m (oU m lm file o) e st sU sU' _ _ hsU
            have hL' := machineT_env_err lm (oL m lm file o) _ stL sL sL' _ _ hsL
            refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
            · rw [hU'] at hy; cases hy
            · rw [hU'] at hy; cases hy
              exact ⟨_, hL', rfl⟩
            · rw [hU'] at hy; cases hy
          | false =>
            -- the free: return, with the freed memories
            rw [hfn] at hU hL
            simp only [Bool.false_eq_true, ↓reduceIte] at hU hL
            have hU' := machineT_env_ok m (oU m lm file o) e st sU _ _ _ hU
            have hL' := machineT_env_ok lm (oL m lm file o) _ stL sL _ _ _ hL
            refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
            · rw [hU'] at hy; cases hy
              exact ⟨Z, _, hL', ⟨stRen_setMem hR.st hm, by simp [renRet], hSt⟩⟩
            · rw [hU'] at hy; cases hy
            · rw [hU'] at hy; cases hy

end Equiv.Whole.StartLinkStepEnvFree
