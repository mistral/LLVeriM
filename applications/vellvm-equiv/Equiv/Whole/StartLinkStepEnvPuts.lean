import Equiv.Whole.StartLinkStepEnvPutchar
import Equiv.Whole.StartLinkPutsPair
import Equiv.Whole.StartLinkStepMemProps
import Equiv.Whole.StartLinkRelCtlArms
import Equiv.Whole.PutsUbF4L
import Equiv.Whole.StartLinkByteReadReach

/-!
# `stepSim_stmt .env`: the `puts` arm

`envCase_puts : EnvCase (QFn .puts)` (`StartLinkStepEnv`) under the address-free `MemRen`
(option (4)). It is proved from the kit (`StartLinkStepEnvKit`), the memory core
(`StartLinkPutsPair`: `MemRen.readCStr_pair`, `MemRen.addrOf_isSome_pair`) and these named premises:

* the kit's `ActsReachU_stmt`, `AttrsReachU_stmt` and `StartActPlain_stmt`;
* P1 `StartLinkStepMem.accessFreeL_stmt` (both states on the fast path, `accessFree_pair`);
* P2 `StartLinkStepMem.byteReadReach_stmt RdCStr` (the cells `readCStr` loads are
  renaming-safe, `cstrCells_of_rd`);
* F3 `StartLinkRelCtlArms.TopNPReachU_stmt` (no `.noprov` argument), proved from `Hyp` and
  `ArgcFileOk` by `StartLinkByteReadReach.topNPReachU`.

| argument of the reached `puts` frame | both sides | why |
|---|---|---|
| `.ptr p` with no address (`p = .poison`, or `.val q` with `addrOf q = none`) | the prelude's UB, state unchanged (`puts_env_noaddr`) | `addr?` has the same verdict (`addrOf_isSome_pair`) |
| `.ptr (.val q)` with an address, and `readCStr` fails with `err` | the same error `err` (`PutsUbF4L.puts_env_err`) | `readCStr_pair`: equal reads |
| `.ptr (.val q)` with an address, and `readCStr` gives `bs` | write `bs ++ [10]` and return `1`, with two environment draws (`puts_env_eq`) | `OutOkAt` on both sides, linked answer `0` (`putsRetL`) |
| `.ptr (.noprov ..)` | none: `TopNPReachU_stmt` | — |
| any other | none: `EnvFrame.ArgsOk` and `puts`'s prototype `i32 (ptr)` | — |

The linked frame is the unlinked one with its arguments renamed (`linked_env`). The memory is not
changed, so `Z' = Z`, and `StRen` holds after the two draws (`stRen_bumpE`). No `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
namespace Equiv.Whole.StartLinkStepEnvPuts
open Equiv.Whole.StartLinkRel Equiv.Whole.StartLinkStepEnv Equiv.Whole.StartLinkStepEnvArms
open Equiv.Whole.StartLinkStepEnvKit Equiv.Whole.StartLinkStepEnvPutchar
set_option autoImplicit false

/-! ## The `puts` step -/

section L
local instance : Who := Who.main
open Equiv.Whole.LibIOF4.L Equiv.Whole.LibIOPlainF4 Equiv.Whole.LibIOEnvAt

/-- `puts`' prelude at a pointer with no address: `applyLeaf` makes it `poison`, which is UB. -/
theorem puts_prelude_noaddr (e : EnvFrame) (dc : Decl) (p : PPtr) (o : Orc) (s : St)
    (hargs : e.args = [.ptr p]) (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hp : p.addr? s.mem = none) :
    (Libc.prelude .puts e dc : M (List Val)).run o s =
      .ret [] (.error (.ub "poison argument to a library function"), s) := by
  have hc : (checkArgs "library call argument" Libc.builtinChecks [] [Val.ptr p] :
      M (List Val)).run o s = .ret [] (.ok [Val.ptr .poison], s) := by
    have ha : paramAt [] 0 = {} := rfl
    simp [checkArgs, checkAttrs, List.zipIdx, ha, Libc.builtinChecks, ParamAttrs.unchecked,
      ValMd.applyPoison, Val.noFPClass, ValMd.applyLeaf_ptr_mem, SemM.run_bind, run_getMem', hp]
  have h1 : Val.hasPoisonList [Val.ptr .poison] = true := rfl
  simp [Libc.prelude, hargs, checkArgs_empty _ _ hpa, SemM.run_bind, hc, h1]
  rfl

/-- `puts`' environment step at a pointer with no address: the prelude's UB. -/
theorem puts_env_noaddr (m : Module) (e : EnvFrame) (dc : Decl) (p : PPtr) (o : Orc) (s : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .puts)
    (hst : e.started = false) (hex : e.exit = none)
    (hargs : e.args = [.ptr p]) (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hp : p.addr? s.mem = none) :
    (envStep {} m e : M StepRes).run o s =
      .ret [] (.error (.ub "poison argument to a library function"), s) := by
  simp [envStep, hex, Module.decl?, hd, hb, hst, SemM.run_bind,
    puts_prelude_noaddr e dc p o s hargs hpa hp]

/-- `LibIOEnvAt.L.puts_env_full'` with the final state named: two environment draws. -/
theorem puts_env_eq (m : Module) (e : EnvFrame) (dc : Decl) (p : PPtr) (bs : List UInt8)
    (o : Orc) (s : St)
    (hk : OutOkAt e.attrs o s) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hst : e.started = false) (hex : e.exit = none)
    (hpre : (Libc.prelude .puts e dc : M (List Val)).run o s = .ret [] (.ok [.ptr p], s))
    (hnr : e.attrs.noreturn = false) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hpend : Libc.pending .puts e dc s.acts m = none)
    (hc : (Libc.cStr p : M (List UInt8)).run o
        (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) =
      .ret [] (.ok bs, s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)))
    (hos : s.os.started = false) :
    (envStep {} m e : M StepRes).run o s =
      .ret [Event.out 1 (bs ++ [10])]
        (.ok (.inr (.inl (.ret (putsRet o (HasTicks.tick s .env))))),
          HasTicks.bump (HasTicks.bump s .env) .env) := by
  have hk' : OutOkAt e.attrs o (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) :=
    hk.congr (tick_setActs _ _ _)
  have hr := puts_run' {} e dc p bs o _ _ hk' hc hos
  rw [tick_setActs] at hr
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind, hpre, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, run_memRead_size, hr, builtinResult, hnr,
    exitParams_empty _ _ _ _ _ hpa, hpend]
  simp [HasTicks.bump]
  rfl

end L

/-! ## The argument of a reached `puts` frame -/

/-- **A reached `puts` frame has one pointer argument** (`EnvFrame.ArgsOk` of `MachOk`, along
`ReachL`, and `puts`' prototype). -/
theorem puts_args {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o) (hA : GlueF3.ArgcFileOk m file)
    {e : EnvFrame} {st : List CallFrame} {s : St} {dc : Decl}
    (hx : ReachL m f args (oU m lm file o) (.exec (.env e) st, s)) (hne : st ≠ [])
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .puts) :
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

/-! ## The linked result -/

/-- **The linked `puts` returns `1`**: its `writeOrFail` answer is the unlinked one (`OrcRel`,
`StRen.tickE`, `e0 = lm.declaredBytes = 0` on F4), which `LibOk` makes `0`. -/
theorem putsRetL {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o)
    {oL' : Orc} {δ : Nat} {Z : List (BlockId × Nat)} {sf : FnId} {c : Cut} {sU sL : St}
    (hO : OrcRel (Off.ofLink m lm file) (oU m lm file o) oL')
    (hS : StRen c (Off.ofLink m lm file) δ Z sf sU sL) :
    LibIOEnvAt.putsRet oL' (HasTicks.tick sL .env) = .int 32 (.val (BitVec.ofNat 32 1)) := by
  have ht : HasTicks.tick sL .env = HasTicks.tick sU .env + (Off.ofLink m lm file).kE := hS.tickE
  have hz : oL'.env (HasTicks.tick sL .env + 1) = 0 := by
    rw [ht, Nat.add_right_comm, hO.1 _ (by simp [Off.ofLink, declaredBytes_link h]), oU_env]
    exact h.lib.2 _
  simp [LibIOEnvAt.putsRet, hz]

/-! ## The arm -/

/-- **The `puts` arm** of `stepSim_stmt .env`, under the kit's three named statements, P1
(`accessFreeL_stmt`) and P2 (`byteReadReach_stmt RdCStr`); F3 (`TopNPReachU_stmt`) is
`StartLinkByteReadReach.topNPReachU`. -/
theorem envCase_puts (hAc : ActsReachU_stmt) (hAt : AttrsReachU_stmt)
    (hSP : StartActPlain_stmt) (hAF : StartLinkStepMem.accessFreeL_stmt)
    (hBR : StartLinkStepMem.byteReadReach_stmt RdCStr) :
    EnvCase (QFn .puts) := by
  have hSK := startActKinds_of_plain hSP
  intro p m lm file f args o h hA _hF δ Z sf xU xL e st hP hIn hx hQ hO hR
  obtain ⟨hex, hst, dc, hd, hb⟩ := hQ
  have hH : StartLinkStepMem.Hyp p m lm file f args o :=
    ⟨h.inF4, h.sp, h.corr, h.run, h.fileOk, h.gep, h.refusal, h.link, h.start, h.lib⟩
  have hPM : StartLinkStepMem.PairEB m lm file f args o xU xL := hP
  have hAFp := StartLinkStepMem.accessFree_pair hAF hH hPM hR
  have hC0 : ∀ q, e.args = [.ptr (.val q)] →
      CStrCells (Cut.ofLink m lm).ren Z xU.2.mem xL.2.mem q := fun q hargs =>
    cstrCells_of_rd hx hex hst hd hb hargs
      (fun q' n hrd => hBR p m lm file f args o hH hA δ Z sf xU xL hPM hR q' n hrd)
  have hNPx : ∀ v ∈ e.args, StartLinkRelCtlStep.TopNP v :=
    StartLinkByteReadReach.topNPReachU hH hA xU (.env e) st hP.1.1 hx
  obtain ⟨stL, hxL, hSt⟩ := linked_env hR.cfg hx
  obtain ⟨cU, sU⟩ := xU
  obtain ⟨cL, sL⟩ := xL
  simp only at hx hxL hAFp hC0
  subst hx hxL
  have hne : st ≠ [] := hIn
  have hReach : ReachL m f args (oU m lm file o) (.exec (.env e) st, sU) := hP.1.1
  have hpa := paramAttrsU h hA hd
  have hdL := decls_link h.link hd
  obtain ⟨q, hargs⟩ := puts_args h hA hReach hne hd hb
  have hdL' : lm.decls[(renEnvFrame (Cut.ofLink m lm).ren e).decl]? = some dc := hdL
  have hstL : (renEnvFrame (Cut.ofLink m lm).ren e).started = false := hst
  have hexL : (renEnvFrame (Cut.ofLink m lm).ren e).exit = none := hex
  have hargsL : (renEnvFrame (Cut.ofLink m lm).ren e).args =
      [.ptr (renPPtr (Cut.ofLink m lm).ren q)] := by
    simp [renEnvFrame, hargs]
  have hpl := hAt p m lm file f args o h e st sU hReach
  have hplL : LibIOPlainF4.PlainAttrs (renEnvFrame (Cut.ofLink m lm).ren e).attrs := hpl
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
  · -- no address: the prelude's UB on both sides, state unchanged
    have hU := machineT_env_err m (oU m lm file o) e st sU sU _ _
      (puts_env_noaddr m e dc q _ sU hd hb hst hex hargs hpa hp)
    have hL := machineT_env_err lm (oL m lm file o) _ stL sL sL _ _
      (puts_env_noaddr lm (renEnvFrame (Cut.ofLink m lm).ren e) dc _ _ sL hdL' hb hstL hexL hargsL
        hpa hpL)
    refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
    · rw [hU] at hy; cases hy
    · rw [hU] at hy; cases hy
      exact ⟨_, hL, rfl⟩
    · rw [hU] at hy; cases hy
  · have hargsL' : (renEnvFrame (Cut.ofLink m lm).ren e).args =
        [.ptr (.val (renPtr (Cut.ofLink m lm).ren q'))] := hargsL
    have hK : sU.acts.all (·.kindsFree) = true := kinds_of_plain (hAc p m lm file f args o h _ hReach)
    have hKL := kindsL_of_rel hR.st hK (hSK p m lm file f args o h _ hP.1.2)
    have hpre := LibIOPutsPlainF4.puts_prelude e dc q' a (oU m lm file o) sU hpl hargs hpa hK ha
    have hpreL := LibIOPutsPlainF4.puts_prelude (renEnvFrame (Cut.ofLink m lm).ren e) dc _ aL
      (oL m lm file o) sL hplL hargsL' hpa hKL haL
    have hrd := hR.st.mem.readCStr_pair (hC0 q' hargs)
    cases hr : sU.mem.readCStr (.val q') none with
    | error err =>
      -- the string read fails: the same error on both sides (`readCStr_pair`)
      have hrL : sL.mem.readCStr (.val (renPtr (Cut.ofLink m lm).ren q')) none = .error err := by
        rw [hrd, hr]
      obtain ⟨sU', hsU⟩ := PutsUbF4L.puts_env_err m e dc _ (oU m lm file o) sU err hd hb
        (replaces_puts m) hst hex hpre (PutsUbF4L.run_cStr_err hr)
      obtain ⟨sL', hsL⟩ := PutsUbF4L.puts_env_err lm _ dc _ (oL m lm file o) sL err hdL' hb
        (replaces_puts lm) hstL hexL hpreL (PutsUbF4L.run_cStr_err hrL)
      have hU := machineT_env_err m (oU m lm file o) e st sU sU' _ _ hsU
      have hL := machineT_env_err lm (oL m lm file o) _ stL sL sL' _ _ hsL
      refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
      · rw [hU] at hy; cases hy
      · rw [hU] at hy; cases hy
        exact ⟨_, hL, rfl⟩
      · rw [hU] at hy; cases hy
    | ok bs =>
      -- the string read gives `bs`: write it and return `1` on both sides
      have hrL : sL.mem.readCStr (.val (renPtr (Cut.ofLink m lm).ren q')) none = .ok bs := by
        rw [hrd, hr]
      have hos := osU_hyp h hReach
      have hosL := osL_of_rel hR.st hos
      have hcU := Equiv.Whole.LibIOF4.Puts.run_cStr_free (w := Who.main) (o := oU m lm file o)
        (s := LLVM2Lean.IR.Own.pushEnv e sU) hr
        (Equiv.Whole.LibIOF4.Puts.accessFree_pushEnv_mem hpl.mem hAFp.1)
      have hcL := Equiv.Whole.LibIOF4.Puts.run_cStr_free (w := Who.main) (o := oL m lm file o)
        (s := LLVM2Lean.IR.Own.pushEnv (renEnvFrame (Cut.ofLink m lm).ren e) sL) hrL
        (Equiv.Whole.LibIOF4.Puts.accessFree_pushEnv_mem hplL.mem hAFp.2)
      have hU := machineT_env_ok m (oU m lm file o) e st sU _ _ _
        (puts_env_eq m e dc _ bs _ sU (outOkU h _ _) hd hb (replaces_puts m) hst hex hpre
          hpl.noreturn hpa
          (LibIOPlainF4.pending_none .puts e dc m sU.acts hpl hK (mayRunThreadsU h)) hcU hos)
      have hL := machineT_env_ok lm (oL m lm file o) _ stL sL _ _ _
        (puts_env_eq lm (renEnvFrame (Cut.ofLink m lm).ren e) dc _ bs _ sL (outOkL h hO hR.st _)
          hdL' hb (replaces_puts lm) hstL hexL hpreL hplL.noreturn hpa
          (LibIOPlainF4.pending_none .puts (renEnvFrame (Cut.ofLink m lm).ren e) dc lm sL.acts hplL
            hKL (mayRunThreadsL h)) hcL hosL)
      rw [LibIOEnvAt.putsRet_of_zero h.lib.2] at hU
      rw [putsRetL h hO hR.st] at hL
      refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
      · rw [hU] at hy; cases hy
        exact ⟨Z, _, hL, ⟨stRen_bumpE (stRen_bumpE hR.st), by simp [renRet], hSt⟩⟩
      · rw [hU] at hy; cases hy
      · rw [hU] at hy; cases hy

end Equiv.Whole.StartLinkStepEnvPuts
