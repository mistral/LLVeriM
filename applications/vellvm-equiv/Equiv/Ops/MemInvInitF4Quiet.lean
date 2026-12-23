import Equiv.Ops.MemInvInitF4Free

/-!
# LLVM2Lean's set-up is quiet: no exit handler, no active function, no activation

`GlueF4.entry_main0_F4`/`entry_main_argc_F4` conclude, for LLVM2Lean's state after `initModule`
(`i32 main()`) or `mainSetupL` (`main(i32, ptr)`), `s1.atexit.handlers = []` and `s1.active = []`.
The set-up writes neither field (tick bumps, `setMem`, `setAddrs`), nor the activations `acts`
(the `ActsF4` conjunct), and `St.init` has all three empty. Same `KT` pattern as
`MemInvInitF4Free` (`accessFree`).

* `initModule_keepsQuiet`, `argvSetupL_keepsQuiet`: `KT` triples keeping `Quiet`;
* `initModule_quiet`, `mainSetupL_quiet`: on returning runs from `St.init`.
-/

namespace Equiv.Ops.MemInvInitF4

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept

/-- **Quiet**: no active function, no exit handler, no activation. -/
def Quiet (s : St) : Prop := s.active = [] ∧ s.atexit.handlers = [] ∧ s.acts = []

section
variable [Who]

omit [Who] in
private theorem q_bump (s : St) (k : ChoiceKind) (h : Quiet s) : Quiet (HasTicks.bump s k) := by
  simpa [Quiet, HasTicks.bump, HasTicks.setTicks] using h

omit [Who] in
private theorem q_setMem (s : St) (m : Mem) (h : Quiet s) : Quiet (s.setMem m) := by
  simpa [Quiet] using h

private theorem kt_chooseInt_q : KT Quiet (chooseInt : M Nat) (fun _ => Quiet) :=
  KT.chooseInt'.conseq (fun _ h => h) fun _ _ ⟨s₀, h₀, e⟩ => e ▸ q_bump s₀ _ h₀

omit [Who] in
private theorem kt_liftMem_q {α : Type} {f : Mem → Except Outcome (α × Mem)} :
    KT Quiet (IR.liftMem f) (fun _ => Quiet) :=
  KT.liftMem fun s hs _ _ _ => q_setMem s _ hs

omit [Who] in
private theorem kt_memWrite_q {f : Mem → Except Outcome Mem} :
    KT Quiet (IR.memWrite f) (fun _ => Quiet) :=
  KT.memWrite fun s hs _ _ => q_setMem s _ hs

/-- **`initModule` keeps `Quiet`**, when every initialiser evaluates purely. -/
theorem initModule_keepsQuiet {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c → ∃ v, (Const.eval c : M Val) = pure v) :
    KT Quiet (IR.initModule m : M Unit) (fun _ => Quiet) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact KT.unsupported _
  refine KT.bind (R := fun _ => Quiet) ?_ fun gs => ?_
  · refine KT.forIn_list (fun _ => Quiet) fun x _ b => ?_
    refine kt_chooseInt_q.bind fun c => ?_
    exact kt_liftMem_q.bind fun p => KT.pure _ fun _ h => h
  have ha : ∀ s c u l p mm, Quiet s → s.mem.allocFunc c u l = .ok (p, mm) → Quiet (s.setMem mm) :=
    fun s _ _ _ _ _ h _ => q_setMem s _ h
  refine (kt_allocCode Quiet (fun s k h => q_bump s k h) ha _ _).bind fun funcs => ?_
  refine (kt_allocCode Quiet (fun s k h => q_bump s k h) ha _ _).bind fun decls => ?_
  refine KT.bind (R := fun _ => Quiet) ?_ fun bl => ?_
  · refine KT.forIn_list (fun _ => Quiet) fun x _ b => ?_
    refine (KT.forIn_list (fun _ => Quiet) fun l _ b' => ?_).bind fun r => KT.pure _ fun s h => h
    refine kt_chooseInt_q.bind fun c => ?_
    exact kt_liftMem_q.bind fun p => KT.pure _ fun _ h => h
  refine (KT.modify (Q := fun _ => Quiet) fun s h => by simpa [Quiet] using h).bind fun _ => ?_
  refine (KT.forIn_prefix (fun x => x.1 ∈ m.globals.toList) (fun _ _ => Quiet)
    (fun pre x _ hx => ?_) (m.globals.toList.zip gs.toList) [] PUnit.unit
    (fun x hx => (List.of_mem_zip hx).1)).bind fun _ => KT.pure () fun _ h => h
  obtain ⟨g, p⟩ := x
  dsimp only at hx ⊢
  split
  · rename_i c hc
    obtain ⟨v, hv⟩ := heval g hx c hc
    rw [hv, pure_bind]
    exact kt_memWrite_q.bind fun _ => KT.pure _ fun _ h => ⟨_, rfl, h⟩
  · -- `init = none`: environment answers, then their bytes (LLVM2Lean
    -- `IR/Sem/Run.lean`)
    refine (KT.chooseEnvs' (fun s h => q_bump s _ h) _).bind fun _ => ?_
    exact kt_memWrite_q.bind fun _ => KT.pure _ fun _ h => ⟨_, rfl, h⟩

/-- **`argvSetupL` keeps `Quiet`**: two allocations and two writes. -/
theorem argvSetupL_keepsQuiet (file : String) :
    KT Quiet (Sim.L.argvSetupL file : M Val) (fun _ => Quiet) := by
  unfold Sim.L.argvSetupL
  refine kt_chooseInt_q.bind fun _ => ?_
  refine kt_liftMem_q.bind fun _ => ?_
  refine kt_memWrite_q.bind fun _ => ?_
  refine kt_chooseInt_q.bind fun _ => ?_
  refine kt_liftMem_q.bind fun _ => ?_
  exact kt_memWrite_q.bind fun _ => KT.pure _ fun _ h => h

end

/-- `St.init` is quiet. -/
theorem init_quiet : Quiet St.init := ⟨rfl, rfl, rfl⟩

/-- **`initModule`'s end state is quiet** (`i32 main()`'s entry). -/
theorem initModule_quiet {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {o : Orc} {sL : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), sL)) :
    Quiet sL := by
  letI : Who := Who.main
  have := (initModule_keepsQuiet heval).run (o := o) (s := St.init) init_quiet
  rw [hrun] at this
  exact this

/-- **`mainSetupL`'s end state is quiet** (`main(i32, ptr)`'s entry). -/
theorem mainSetupL_quiet {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {f : FnId} {file : String} {o : Orc} {sL : St} {l : List Event} {ct : CallTarget}
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init = .ret l (.ok ct, sL)) :
    Quiet sL := by
  letI : Who := Who.main
  have hk : KT Quiet (Sim.L.mainSetupL m f file : M CallTarget) (fun _ => Quiet) := by
    unfold Sim.L.mainSetupL
    refine (initModule_keepsQuiet heval).bind fun _ => ?_
    rw [bind_assoc]
    exact (argvSetupL_keepsQuiet file).bind fun _ => by
      rw [pure_bind]; exact KT.pure _ fun _ h => h
  have := hk.run (o := o) (s := St.init) init_quiet
  rw [hrun] at this
  exact this

end Equiv.Ops.MemInvInitF4
