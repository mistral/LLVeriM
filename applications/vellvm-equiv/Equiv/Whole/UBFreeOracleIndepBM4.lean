import Equiv.Whole.UBFreeOracleIndepBRun
import Equiv.Whole.UBFreeOracleIndepBMemJ
import Equiv.Whole.UBFreeOracleIndepBInits
import Equiv.Whole.UBFreeOracleIndepBLeaves
import Equiv.Whole.UBFreeVCArgs
import Equiv.Sim.HeapDeclF4
import Equiv.Whole.UBFreeOracleIndep
import Equiv.Whole.UBFreeOracleIndepBBridge
import Equiv.Whole.UBFreeOracleIndepBClose

/-!
# Oracle independence (B): the assembly

`ubfreeL_of_zero_noalloc_of` proves
`UBFreeOracleIndep.ubfreeL_of_zero_noalloc_stmt` from two named hypotheses:
* `RunMStmt` (`UBFreeOracleIndepBRun`): the machine of `sem {} m` is related to itself
  under `InvB A`;
* `ModBridgeStmt`: the LLVM2Lean images of `NoDynAlloc p` and `NoWrapGep p` (`NoDynAllocL m`,
  `NoWrapGepL m`), which the bridges give. `modBridge` proves it from
  `syntaxL_of_setting`, so `ubfreeL_of_zero_noalloc_of_run` needs only `RunMStmt`.

`ubfreeL_of_zero_noalloc` discharges `RunMStmt` with the closed `runM_ok`
(`UBFreeOracleIndepBClose`), so it takes no hypothesis.

`ModOkL`'s sixth conjunct `VolFalseL m` is
`volFalseL_of_setting`, applied in `modOkL_of_setting`.

The run: `main`'s set-up at the two oracles (`setup_ren`) ends in `oom`, in the same error, or
in the same call target with renamed states. In the last case `setup_memJ` gives the
argv blocks `A` with `MemJ A` and `AddrsA A` on the `o` side. The zero side's memory satisfies
`MemJ A` too: its layout invariant (`MemInv.placed`, which does not mention `A`) holds at the
zero side, and every other field is address-blind, so it transfers across the renaming
(`MemJ.of_ren`). `RunMStmt` at `.call t rootStack` then relates the two machine runs.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false

/-! ## `MemJ A` across a renaming -/

/-- `MemJ A` transfers to a renamed memory that has its own layout invariant: `noFrag`, `noFrame`,
`noHeap` and liveness are address-blind. -/
theorem MemJ.of_ren {A : List BlockId} {m m' : Mem} (h : AddrRen m m') (hJ : MemJ A m)
    (hp : m'.Placed) : MemJ A m' where
  inv := ⟨hp, MemInv.alive_ren h hJ.inv.alive⟩
  noFrag b hb o := by
    have := hJ.noFrag b hb o
    simpa [Mem.byteAt, AddrRen.contents h] using this
  noFrame fr hfr := hJ.noFrame fr (by rw [AddrRen.frames h]; exact hfr)
  noHeap b k fam hk := by
    have hs := AddrRen.meta?_blind h b
    rw [hk] at hs
    cases hmb : m.meta? b with
    | none => rw [hmb] at hs; simp at hs
    | some k0 =>
      rw [hmb] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      have hk' := congrArg (fun k : BlockMeta => k.kind) hs
      simp only [BlockMeta.blind] at hk'
      rw [← hk']
      exact hJ.noHeap b k0 fam hmb

/-- `InvB A` transfers across `StRen` to a state whose memory has its own layout invariant. -/
theorem InvB.of_ren {A : List BlockId} {s s' : St} (h : StRen s s') (hI : InvB A s)
    (hp : s'.mem.Placed) (hh : s'.atexit.handlers = []) : InvB A s' :=
  ⟨MemJ.of_ren (StRen.mem h) hI.1 hp, StRen.addrs h ▸ hI.2.1, hh⟩

/-! ## The set-up's call target -/

/-- `main`'s set-up calls `f` and keeps the exit state. -/
theorem setup_code (m : Module) (f : FnId) {file : String} {fn : Func} {args : M (List Val)}
    (ha : Equiv.Whole.mainArgsL file fn = .ok args) :
    LLVM2Lean.IR.CallKept.KT (fun s => s.atexit = St.init.atexit)
      (Equiv.Whole.mainSetupG m f args) (fun t s => t.code = .fn f ∧ s.atexit = St.init.atexit) := by
  have hF : Fixes StG.atexit (Equiv.Whole.mainSetupG m f args) := by
    unfold Equiv.Whole.mainSetupG
    exact Fixes.bind (@keeps_initModule Who.main m) fun _ =>
      Fixes.bind (@Equiv.Whole.UBFreeVC.keeps_mainArgsL Who.main _ _ _ ha) fun _ => Fixes.pure' _
  have hc : LLVM2Lean.IR.CallKept.KT (fun _ => True) (Equiv.Whole.mainSetupG m f args)
      (fun t _ => t.code = .fn f) := by
    unfold Equiv.Whole.mainSetupG
    refine (kt_true _).bind fun _ => ?_
    refine (kt_true _).bind fun vs => ?_
    exact LLVM2Lean.IR.CallKept.KT.pure _ fun _ _ => rfl
  refine LLVM2Lean.IR.CallKept.KT.of_run fun o s hs => ?_
  have h1 := hc.run (o := o) (s := s) trivial
  split
  · rename_i l t s' hr
    rw [hr] at h1
    exact ⟨h1, (hF.run hr).trans hs⟩
  · trivial
  · trivial

/-! ## Runs of `runL` -/

/-- `runL`'s machine run before `finish`: `runSetup {} m (mainSetupG m f args)`. -/
def mainRun (m : Module) (f : FnId) (args : M (List Val)) : M Ret :=
  haveI : Who := Who.main
  Equiv.Whole.mainSetupG m f args >>= fun c => FVM.runM (sem {} m) (.call c rootStack)

theorem runL_eq (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) :
    Equiv.Whole.runL m f args o = Exec.finish <$>
      (mainRun m f args).run o St.init :=
  rfl

/-- A `ub` end of `runL` is a `ub` end of the machine run (`finish` changes only an unwinding). -/
theorem runL_ub {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {evs : List Event}
    {why : String} {s : St} (h : Equiv.Whole.runL m f args o = .ret evs (.error (.ub why), s)) :
    (mainRun m f args).run o St.init =
      .ret evs (.error (.ub why), s) := by
  rw [runL_eq] at h
  revert h
  cases ((mainRun m f args).run o St.init) with
  | div d => intro h; cases h
  | ret l p =>
    rw [T.map_ret]
    obtain ⟨r, t⟩ := p
    intro h
    have h2 := (T.ret.inj h).2
    rcases r with e | (v | v) <;> simp [Exec.finish] at h2 <;> simp [(T.ret.inj h).1, h2]

/-- An error end of the machine run is the same end of `runL`. -/
theorem runL_of_error {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {evs : List Event}
    {e : Outcome} {s : St}
    (h : (mainRun m f args).run o St.init =
      .ret evs (.error e, s)) :
    Equiv.Whole.runL m f args o = .ret evs (.error e, s) := by
  rw [runL_eq, h, T.map_ret]
  rfl

/-! ## The module facts -/

/-- **The LLVM2Lean images of `NoDynAlloc` and `NoWrapGep`**
(`noAllocaL_of_setting`, `noMallocCallL_of_setting`, `noWrapGepL_of_setting`). -/
def ModBridgeStmt : Prop :=
  ∀ p m file, UBFreeF4.Setting p m file → UBFreeOracleIndep.NoWrapGep p →
    UBFreeOracleIndep.NoDynAlloc p → NoDynAllocL m ∧ NoWrapGepL m

/-- Declarations of an F4 module have no parameter or return attributes. -/
theorem declAttrsNilL_of_setting {p : Equiv.Fragment.Prog} {m : Module} {file : String}
    (hs : UBFreeF4.Setting p m file) : DeclAttrsNilL m := by
  obtain ⟨hp, -, hc, -, -⟩ := hs
  obtain ⟨ws, hCW⟩ := hc.1
  have hD : Equiv.Corr.f4frD? false (Equiv.Corr.lower p) = true := Equiv.Corr.lower_F4 p hp
  intro dc hdc
  obtain ⟨d, hd⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hdc)
  obtain ⟨vd, -, hr, hok⟩ := Equiv.Sim.HeapDeclF4.declRel_of_mem hCW hD hd
  refine ⟨Equiv.Sim.HeapDeclF4.paramAttrs_empty hr hok, ?_⟩
  have hnil : vd.dc_param_attrs.1 = [] := by
    simp only [Equiv.Corr.declOkD, Bool.and_eq_true, List.isEmpty_iff] at hok
    exact hok.1.1.1.1.2
  have h2 := hr.2.1
  rw [hnil] at h2
  exact Equiv.Corr.PAttrRel.nil_eq h2

theorem modOkL_of_setting (hB : ModBridgeStmt) {p : Equiv.Fragment.Prog} {m : Module}
    {file : String} (hs : UBFreeF4.Setting p m file) (hw : UBFreeOracleIndep.NoWrapGep p)
    (hn : UBFreeOracleIndep.NoDynAlloc p) : ModOkL m := by
  have hs' := hs
  obtain ⟨hp, hi, hc, -, -⟩ := hs'
  have hD := Equiv.Corr.lower_F4 p hp
  obtain ⟨h1, h2⟩ := hB p m file hs hw hn
  exact ⟨Equiv.Corr.inF4L_of_corrP hD hp hi hc, h1, h2, declAttrsNilL_of_setting hs,
    Equiv.Corr.declsBuiltin_of_corr hc.1 hD, volFalseL_of_setting hs⟩

/-! ## `startL` -/

theorem startL_inv {m : Module} {file : String} {f : FnId} {args : M (List Val)}
    (hs : Equiv.Whole.startL m file = some (f, args)) :
    ∃ fn, m.funcs[f]? = some fn ∧ fn.name = "main" ∧ Equiv.Whole.mainArgsL file fn = .ok args := by
  unfold Equiv.Whole.startL at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨f₀, hf₀, fn, hfn, h⟩ := hs
  revert h
  split
  · rename_i a ha
    intro h
    cases h
    have hn := Array.of_findIdx?_eq_some hf₀
    rw [hfn] at hn
    exact ⟨fn, hfn, beq_iff_eq.1 hn, ha⟩
  · intro h; cases h

/-! ## The assembly -/

/-- **M4**: `ubfreeL_of_zero_noalloc_stmt` from share G (`RunMStmt`) and the module bridges. -/
theorem ubfreeL_of_zero_noalloc_of (hR : @RunMStmt Who.main) (hB : ModBridgeStmt) :
    UBFreeOracleIndep.ubfreeL_of_zero_noalloc_stmt := by
  intro p m file hs hw hn hz hoom f args hst o ho evs why s hrun
  obtain ⟨fn, hfn, hname, ha⟩ := startL_inv hst
  have hmod := modOkL_of_setting hB hs hw hn
  have hb : InitsBlind m := initsBlind_of_inF4 hs.1 hs.2.2.1
  have hUB := runL_ub hrun
  -- the zero run ends neither in `ub` nor in `oom`
  have hz' : ∀ l e t, (mainRun m f args).run Orc.zero
        St.init = .ret l (.error e, t) → OutRel (.ub why) e → False := by
    intro l e t h he
    rcases he with he | ⟨w, w', -, rfl⟩
    · subst he; exact hz f args hst l why t (runL_of_error h)
    · exact hz f args hst l w' t (runL_of_error h)
  have hoom' : ∀ l t, (mainRun m f args).run Orc.zero
        St.init = .ret l (.error .oom, t) → False :=
    fun l t h => hoom f args hst l t (runL_of_error h)
  unfold mainRun at hUB
  rw [run_bind] at hUB
  cases hset : (Equiv.Whole.mainSetupG m f args).run o St.init with
  | div d => rw [hset] at hUB; cases hUB
  | ret l₁ p₁ =>
    obtain ⟨r₁, t₁⟩ := p₁
    rcases setup_ren hb f (RS.mainArgsL ha) o Orc.zero hset with h | ⟨l', t', h⟩ | ⟨r', t', h, hr, ht⟩
    · -- the `o` set-up ooms: then the run ends in `oom`, not `ub`
      subst h; rw [hset] at hUB; simp at hUB
    · exact hoom' l' t' (by unfold mainRun; exact run_bind_error h)
    · rw [hset] at hUB
      cases r₁ with
      | error e =>
        simp at hUB
        obtain ⟨rfl, rfl, rfl⟩ := hUB
        cases r' with
        | ok _ => exact hr.elim
        | error e' =>
          cases hr
          exact hz' _ _ _ (by unfold mainRun; exact run_bind_error h) (.inl rfl)
      | ok c =>
        cases r' with
        | error _ => exact hr.elim
        | ok c' =>
          cases hr
          simp only [T.ret_bind] at hUB
          obtain ⟨l₂, hm, -⟩ := T.prepend_eq_ret hUB
          -- the invariant on both sides
          obtain ⟨A, hJ, hAA, hargs⟩ := setup_memJ m f fn file args o l₁ c t₁ hmod.1 hfn ha hset
          obtain ⟨A', hJ', -, -⟩ := setup_memJ m f fn file args Orc.zero l₁ c t' hmod.1 hfn ha h
          have hk := (setup_code m f ha).run (o := o) (s := St.init) rfl
          rw [hset] at hk
          have hk' := (setup_code m f ha).run (o := Orc.zero) (s := St.init) rfl
          rw [h] at hk'
          have hI : InvB A t₁ := ⟨hJ, hAA, by rw [hk.2]; rfl⟩
          have hI' : InvB A t' := InvB.of_ren ht hI hJ'.inv.placed (by rw [hk'.2]; rfl)
          have hct : CTAvoidM m A c := by
            refine ⟨fun i v hv => ?_, fun d hd => ?_⟩
            · rcases hargs i v hv with h1 | ⟨rfl, hty⟩
              · exact .inl h1
              · exact .inr ⟨f, fn, hk.1, hfn, rfl, hname, by rw [hty]; rfl⟩
            · rw [hk.1] at hd; cases hd
          have hcf : CFAvoid m A (.env EnvFrame.start) := by
            refine ⟨fun v hv => ?_, fun v hv => ?_, fun hv => ?_⟩
            · simp [EnvFrame.start] at hv
            · simp [EnvFrame.start] at hv
            · simp [EnvFrame.start] at hv
          have hM := (hR {} rfl m A hmod).1 (.call c rootStack) (.call c rootStack)
            ⟨⟨rfl, hct⟩, .cons ⟨rfl, hcf⟩ .nil⟩
          have he : o.env = Orc.zero.env := funext fun n => ho.2 n
          rcases hM o Orc.zero t₁ t' l₂ (.error (.ub why)) s he hI hI' ht hm with
            h1 | ⟨l'', t'', h1⟩ | ⟨r'', t'', h1, hr1, -⟩
          · cases h1
          · exact hoom' (l₁ ++ l'') t'' (by unfold mainRun; rw [run_bind_ok h, h1]; rfl)
          · cases r'' with
            | ok _ => exact hr1.elim
            | error e'' =>
              exact hz' (l₁ ++ l₂) e'' t'' (by unfold mainRun; rw [run_bind_ok h, h1]; rfl) hr1

/-- `ModBridgeStmt` holds by `syntaxL_of_setting` over the bridges. -/
theorem modBridge : ModBridgeStmt :=
  fun _ _ _ hs hg hd => syntaxL_of_setting hs hg hd

/-- **M4** with the module bridges discharged: only share G (`RunMStmt`) remains. -/
theorem ubfreeL_of_zero_noalloc_of_run (hR : @RunMStmt Who.main) :
    UBFreeOracleIndep.ubfreeL_of_zero_noalloc_stmt :=
  ubfreeL_of_zero_noalloc_of hR modBridge

/-- **(B), proved**: UB-freedom and no `oom` at `Orc.zero` give `UBFreeL` for every F4 program with
`NoWrapGep` and no dynamic allocation. Share G's machine-level statement is the closed `runM_ok`
(M3, `UBFreeOracleIndepBClose`). No hypothesis. -/
theorem ubfreeL_of_zero_noalloc : UBFreeOracleIndep.ubfreeL_of_zero_noalloc_stmt :=
  ubfreeL_of_zero_noalloc_of_run (@runM_ok Who.main)

end Equiv.Whole.UBFreeOracleIndepB
