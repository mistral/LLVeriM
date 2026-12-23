import Equiv.Ops.MemInvInitF4L

/-!
# LLVM2Lean's set-up keeps the effect-check fast path

The entry locks `GlueF3` and `GlueF4` take `s1.accessFree = true` for
LLVM2Lean's state after `initModule` (`i32 main()`) or `mainSetupL` (`main(i32, ptr)`).
`StG.accessFree` (`IR/Sem/State.lean:1365-1367`) reads `tagged`, the
activations and whether there is an `errno` object; the set-up writes neither of the first two
(tick bumps, `setMem`, `setAddrs`), and it sets the third (`IR/Sem/Run.lean:164-166`) with no
activation, where the `errnomem` conjunct is vacuous: `initModule_keepsFree` carries `acts = []`.
`St.init` is on the fast path.

* `initModule_keepsFree` (`accessFree` and no activation), `argvSetupL_keepsFree`: `KT` triples
  keeping `accessFree`;
* `initModule_accessFree`, `mainSetupL_accessFree`: on returning runs from `St.init`, the form
  the locks take.
-/

namespace Equiv.Ops.MemInvInitF4

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept

section
variable [Who]

/-- The invariant: on the fast path. -/
private abbrev AF (s : St) : Prop := s.accessFree = true

omit [Who] in
private theorem af_bump (s : St) (k : ChoiceKind) (h : AF s) : AF (HasTicks.bump s k) := by
  simpa [AF, HasTicks.bump, HasTicks.setTicks] using h

private theorem kt_chooseInt_af : KT AF (chooseInt : M Nat) (fun _ => AF) :=
  KT.chooseInt'.conseq (fun _ h => h) fun _ _ ⟨s₀, h₀, e⟩ => e ▸ af_bump s₀ _ h₀

omit [Who] in
private theorem kt_liftMem_af {α : Type} {f : Mem → Except Outcome (α × Mem)} :
    KT AF (IR.liftMem f) (fun _ => AF) :=
  KT.liftMem fun s hs _ _ _ => by simpa [AF] using hs

omit [Who] in
private theorem kt_memWrite_af {f : Mem → Except Outcome Mem} :
    KT AF (IR.memWrite f) (fun _ => AF) :=
  KT.memWrite fun s hs _ _ => by simpa [AF] using hs

/-- `initModule`'s invariant: on the fast path with no activation. LLVM2Lean
`initModule` sets the `errno` object (`IR/Sem/Run.lean`), and `accessFree` then asks every
activation for `errnomem = readwrite` (`IR/Sem/State.lean:1365-1367`): vacuous with none. -/
private abbrev AFI (s : St) : Prop := s.accessFree = true ∧ s.acts = []

omit [Who] in
private theorem afi_bump (s : St) (k : ChoiceKind) (h : AFI s) : AFI (HasTicks.bump s k) := by
  simpa [AFI, HasTicks.bump, HasTicks.setTicks] using h

private theorem kt_chooseInt_afi : KT AFI (chooseInt : M Nat) (fun _ => AFI) :=
  KT.chooseInt'.conseq (fun _ h => h) fun _ _ ⟨s₀, h₀, e⟩ => e ▸ afi_bump s₀ _ h₀

omit [Who] in
private theorem kt_liftMem_afi {α : Type} {f : Mem → Except Outcome (α × Mem)} :
    KT AFI (IR.liftMem f) (fun _ => AFI) :=
  KT.liftMem fun s hs _ _ _ => by simpa [AFI] using hs

omit [Who] in
private theorem kt_memWrite_afi {f : Mem → Except Outcome Mem} :
    KT AFI (IR.memWrite f) (fun _ => AFI) :=
  KT.memWrite fun s hs _ _ => by simpa [AFI] using hs

/-- **`initModule` keeps `accessFree`**, when every initialiser evaluates purely (as in
`initModule_inv`). -/
theorem initModule_keepsFree {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c → ∃ v, (Const.eval c : M Val) = pure v) :
    KT AFI (IR.initModule m : M Unit) (fun _ => AFI) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact KT.unsupported _
  refine KT.bind (R := fun _ => AFI) ?_ fun gs => ?_
  · refine KT.forIn_list (fun _ => AFI) fun x _ b => ?_
    refine kt_chooseInt_afi.bind fun c => ?_
    exact kt_liftMem_afi.bind fun p => KT.pure _ fun _ h => h
  have ha : ∀ s c u l p mm, AFI s → s.mem.allocFunc c u l = .ok (p, mm) → AFI (s.setMem mm) :=
    fun s _ _ _ _ _ h _ => by simpa [AFI] using h
  refine (kt_allocCode AFI (fun s k h => afi_bump s k h) ha _ _).bind fun funcs => ?_
  refine (kt_allocCode AFI (fun s k h => afi_bump s k h) ha _ _).bind fun decls => ?_
  refine KT.bind (R := fun _ => AFI) ?_ fun bl => ?_
  · refine KT.forIn_list (fun _ => AFI) fun x _ b => ?_
    refine (KT.forIn_list (fun _ => AFI) fun l _ b' => ?_).bind fun r => KT.pure _ fun s h => h
    refine kt_chooseInt_afi.bind fun c => ?_
    exact kt_liftMem_afi.bind fun p => KT.pure _ fun _ h => h
  -- `setAddrs` sets the `errno` object (`IR/Sem/Run.lean:164-166`): no activation, so vacuous
  refine (KT.modify (Q := fun _ => AFI) fun s ⟨h, h0⟩ =>
    ⟨by revert h; simp [StG.accessFree, h0], by simpa using h0⟩).bind fun _ => ?_
  refine (KT.forIn_prefix (fun x => x.1 ∈ m.globals.toList) (fun _ _ => AFI)
    (fun pre x _ hx => ?_) (m.globals.toList.zip gs.toList) [] PUnit.unit
    (fun x hx => (List.of_mem_zip hx).1)).bind fun _ => KT.pure () fun _ h => h
  obtain ⟨g, p⟩ := x
  dsimp only at hx ⊢
  split
  · rename_i c hc
    obtain ⟨v, hv⟩ := heval g hx c hc
    rw [hv, pure_bind]
    exact kt_memWrite_afi.bind fun _ => KT.pure _ fun _ h => ⟨_, rfl, h⟩
  · -- `init = none`: the environment's bytes (`IR/Sem/Run.lean:172-175`)
    refine (KT.conseq (ST.toKT (LLVM2Lean.IR.Sound.ST.chooseEnvs (P := AFI)
      (fun s h => afi_bump s _ h) g.ty.allocSize)) (fun _ h => h) fun _ _ h => h.2).bind fun _ => ?_
    exact kt_memWrite_afi.bind fun _ => KT.pure _ fun _ h => ⟨_, rfl, h⟩

/-- **`argvSetupL` keeps `accessFree`**: two allocations and two writes. -/
theorem argvSetupL_keepsFree (file : String) :
    KT AF (Sim.L.argvSetupL file : M Val) (fun _ => AF) := by
  unfold Sim.L.argvSetupL
  refine kt_chooseInt_af.bind fun _ => ?_
  refine kt_liftMem_af.bind fun _ => ?_
  refine kt_memWrite_af.bind fun _ => ?_
  refine kt_chooseInt_af.bind fun _ => ?_
  refine kt_liftMem_af.bind fun _ => ?_
  exact kt_memWrite_af.bind fun _ => KT.pure _ fun _ h => h

end

/-- `St.init` is on the fast path. -/
theorem init_accessFree : St.init.accessFree = true := by decide

/-- **`initModule`'s end state is on the fast path** (`i32 main()`'s entry lock, `s1.accessFree`). -/
theorem initModule_accessFree {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {o : Orc} {sL : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), sL)) :
    sL.accessFree = true := by
  letI : Who := Who.main
  have := (initModule_keepsFree heval).run (o := o) (s := St.init) ⟨init_accessFree, rfl⟩
  rw [hrun] at this
  exact this.1

/-- **`mainSetupL`'s end state is on the fast path** (`main(i32, ptr)`'s entry lock). -/
theorem mainSetupL_accessFree {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {f : FnId} {file : String} {o : Orc} {sL : St} {l : List Event} {ct : CallTarget}
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init = .ret l (.ok ct, sL)) :
    sL.accessFree = true := by
  letI : Who := Who.main
  have hk : KT AFI (Sim.L.mainSetupL m f file : M CallTarget) (fun _ => AF) := by
    unfold Sim.L.mainSetupL
    refine ((initModule_keepsFree heval).conseq (fun _ h => h) fun _ _ h => h.1).bind fun _ => ?_
    rw [bind_assoc]
    exact (argvSetupL_keepsFree file).bind fun _ => by
      rw [pure_bind]; exact KT.pure _ fun _ h => h
  have := hk.run (o := o) (s := St.init) ⟨init_accessFree, rfl⟩
  rw [hrun] at this
  exact this

end Equiv.Ops.MemInvInitF4
