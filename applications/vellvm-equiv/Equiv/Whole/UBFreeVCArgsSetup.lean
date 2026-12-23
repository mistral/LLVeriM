import Equiv.Whole.UBFreeVCArgs

/-!
# `argvSetupL` has no UB

The argument set-up of an `i32 main(i32, ptr)` (`Equiv.Sim.L.argvSetupL`, llubi's `argvSetup`)
allocates two global blocks (`Mem.allocGlobal`) and writes their bytes. An allocation may fail with
`oom` when no address is admissible, so the set-up is not a total triple (LLVM2Lean's
`TST.liftMem` asks for success). It is a `noUB` triple: `allocGlobal` fails only with `oom`
(`allocGlobal_error`), which `noUB` allows, and `writeBytes` cannot fail.

* `liftMem_noUB`, `memWrite_noUB`: the `noUB` forms of `TST.liftMem`/`TST.memWrite`, where an error
  outcome other than `ub` is allowed.
* `argvSetupL_noUB`: from any invariant `I` kept by the oracle's tick, by an `allocGlobal` and by a
  `writeBytes`, the set-up ends in `I` with a pointer to a block, or with an outcome other than `ub`.
-/

namespace Equiv.Whole.UBFreeVC

open Std.WP LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole

set_option autoImplicit false

/-- `allocGlobal` fails only with `oom`. -/
theorem allocGlobal_error {m : Mem} {size align : Nat} {ro : Bool} {c : Nat} {e : Outcome}
    (h : m.allocGlobal size align ro c = .error e) : e = .oom := by
  unfold Mem.allocGlobal Mem.alloc at h
  split at h
  · cases h
  · cases h; rfl

section
variable {α : Type}

/-- **A memory operation with a result, in `noUB` form**: it may fail, with an outcome other than
`ub`. -/
theorem liftMem_noUB {f : Mem → Except Outcome (α × Mem)} {P : St → Prop} {Q : α → St → Prop}
    (h : ∀ s, P s → match f s.mem with | .ok (a, m) => Q a (s.setMem m) | .error e => NotUB e) :
    Triple (IR.liftMem f) (fun _ s _ => P s) (fun a _ s _ => Q a s) noUB :=
  ⟨fun o s hh hs => by
    have := h s hs
    rw [noUB, SemM.wp_eq]
    unfold IR.liftMem
    rw [run_bind_ret (rfl : (getMem : M Mem).run o s = .ret [] (.ok s.mem, s)), St.view_eq]
    revert this
    cases f s.mem with
    | error e => intro he; exact he
    | ok p => obtain ⟨a, mm⟩ := p; intro hq; exact hq⟩

/-- **A memory update, in `noUB` form**. -/
theorem memWrite_noUB {f : Mem → Except Outcome Mem} {P : St → Prop} {Q : Unit → St → Prop}
    (h : ∀ s, P s → match f s.mem with | .ok m => Q () (s.setMem m) | .error e => NotUB e) :
    Triple (IR.memWrite f) (fun _ s _ => P s) (fun a _ s _ => Q a s) noUB :=
  ⟨fun o s hh hs => by
    have := h s hs
    rw [noUB, SemM.wp_eq]
    unfold IR.memWrite
    rw [run_bind_ret (rfl : (getMem : M Mem).run o s = .ret [] (.ok s.mem, s)), St.view_eq]
    revert this
    cases f s.mem with
    | error e => intro he; exact he
    | ok mm => intro hq; exact hq⟩

/-- A `TST` is a `noUB` triple. -/
theorem noUB_of_TST [Who] {x : M α} {P : St → Prop} {Q : α → St → Prop} (h : TST P x Q) :
    Triple x (fun _ s _ => P s) (fun a _ s _ => Q a s) noUB :=
  triple_noUB_of_ET _ x _ _ h

/-- An `allocGlobal` from a state in `I`, in `noUB` form. -/
theorem allocGlobal_noUB {I : St → Prop} (size align : Nat) (ro : Bool) (c : Nat)
    (ha : ∀ s p mm, I s → s.mem.allocGlobal size align ro c = .ok (p, mm) → I (s.setMem mm)) :
    Triple (IR.liftMem (·.allocGlobal size align ro c)) (fun _ s _ => I s)
      (fun _ _ s _ => I s) noUB :=
  liftMem_noUB fun s hs => by
    cases h : s.mem.allocGlobal size align ro c with
    | ok p => exact ha s p.1 p.2 hs h
    | error e => rw [allocGlobal_error h]; trivial

/-- A `writeBytes` from a state in `I`, in `noUB` form. -/
theorem writeBytes_noUB {I : St → Prop} (b : BlockId) (off : Nat) (bs : List Byte)
    (hw : ∀ s, I s → I (s.setMem (s.mem.writeBytes b off bs))) :
    Triple (IR.memWrite fun mm => .ok (mm.writeBytes b off bs)) (fun _ s _ => I s)
      (fun _ _ s _ => I s) noUB :=
  memWrite_noUB fun s hs => hw s hs

end

/-- **`argvSetupL` has no UB** (`noUB`, any oracle): from an invariant kept by the oracle's tick, by
`allocGlobal` and by `writeBytes`, the set-up ends in the invariant with `argv`, a pointer, or with an
outcome other than `ub` (an `oom` of either allocation). -/
theorem argvSetupL_noUB [Who] (file : String) (I : St → Prop)
    (hb : ∀ s k, I s → I (HasTicks.bump s k))
    (ha : ∀ s size c p mm, I s → s.mem.allocGlobal size 8 false c = .ok (p, mm) → I (s.setMem mm))
    (hw : ∀ s b off bs, I s → I (s.setMem (s.mem.writeBytes b off bs))) :
    Triple (Equiv.Sim.L.argvSetupL file : M Val) (fun _ s _ => I s)
      (fun v _ s _ => (∃ p, v = .ptr (.val p)) ∧ I s) noUB := by
  unfold Equiv.Sim.L.argvSetupL
  have hc : Triple (chooseInt : M Nat) (fun _ s _ => I s) (fun _ _ s _ => I s) noUB :=
    noUB_of_TST (TST.chooseInt.post fun _ _ ⟨s₀, h, e⟩ => e ▸ hb s₀ _ h)
  refine Triple.bind _ _ _ hc fun c => ?_
  refine Triple.bind _ _ _ (allocGlobal_noUB _ 8 false c fun s p mm h e => ha s _ c p mm h e)
    fun str => ?_
  refine Triple.bind _ _ _ (writeBytes_noUB _ 0 _ fun s h => hw s _ _ _ h) fun _ => ?_
  refine Triple.bind _ _ _ hc fun c => ?_
  refine Triple.bind _ _ _ (allocGlobal_noUB _ 8 false c fun s p mm h e => ha s _ c p mm h e)
    fun arr => ?_
  refine Triple.bind _ _ _ (writeBytes_noUB _ 0 _ fun s h => hw s _ _ _ h) fun _ => ?_
  exact Triple.pure _ fun _ _ _ h => ⟨⟨_, rfl⟩, h⟩

/-- **Every argument set-up `mainArgsL` builds has no UB**: `argvSetupL_noUB` for
`i32 (i32, ptr)`, `pure` otherwise. This is the argument triple `ha` of `vc_of_call_args_split`. -/
theorem mainArgsL_noUB [Who] {file : String} {fn : Func} {a : M (List Val)}
    (h : mainArgsL file fn = .ok a) (I : St → Prop)
    (hb : ∀ s k, I s → I (HasTicks.bump s k))
    (ha : ∀ s size c p mm, I s → s.mem.allocGlobal size 8 false c = .ok (p, mm) → I (s.setMem mm))
    (hw : ∀ s b off bs, I s → I (s.setMem (s.mem.writeBytes b off bs))) :
    Triple a (fun _ s _ => I s) (fun _ _ s _ => I s) noUB := by
  unfold mainArgsL at h
  split at h
  · cases h
    exact Triple.bind _ _ _ (argvSetupL_noUB file I hb ha hw) fun _ =>
      Triple.pure _ fun _ _ _ h => h.2
  · revert h
    cases (fn.ty.params.mapM _ : Except String (List Val)) with
    | error e => intro h; cases h
    | ok vs => intro h; cases h; exact Triple.pure _ fun _ _ _ h => h

/-- **`startL`'s argument set-up has no UB**, from any invariant kept by ticks, `allocGlobal` and
`writeBytes`. -/
theorem startL_args_noUB {m : Module} {file : String} {f : FnId} {args : M (List Val)}
    (hs : startL m file = some (f, args)) (I : St → Prop)
    (hb : ∀ s k, I s → I (HasTicks.bump s k))
    (ha : ∀ s size c p mm, I s → s.mem.allocGlobal size 8 false c = .ok (p, mm) → I (s.setMem mm))
    (hw : ∀ s b off bs, I s → I (s.setMem (s.mem.writeBytes b off bs))) :
    haveI : Who := Who.main
    Triple args (fun _ s _ => I s) (fun _ _ s _ => I s) noUB := by
  letI : Who := Who.main
  unfold startL at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨f₀, -, fn, -, h⟩ := hs
  revert h
  split
  · rename_i a hma
    intro h
    cases h
    exact mainArgsL_noUB hma I hb ha hw
  · intro h; cases h

/-- **Instance**: `mainargs.ll`'s real set-up (`argvSetupL`, `startL_mainArgs`) has no UB from any
state, the triple `vc_of_call_args_split` takes with `R₀ = R vs = True`. -/
theorem mainArgs_args_noUB : ∃ f args, startL mainArgsM "mainargs.ll" = some (f, args) ∧
    (haveI : Who := Who.main
     Triple args (fun _ _ _ => True) (fun _ _ _ _ => True) noUB) := by
  obtain ⟨f, a, hs⟩ := startL_mainArgs
  exact ⟨f, a, hs, startL_args_noUB hs (fun _ => True) (fun _ _ h => h) (fun _ _ _ _ _ h _ => h)
    (fun _ _ _ _ h => h)⟩

end Equiv.Whole.UBFreeVC

namespace Equiv.Whole.UBFreeVC

open Std.WP LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole

/-- **The `initModule` triple of a module without globals or kernels**, in the shape
`vc_of_call_args_split` takes: from `StartPre`, it ends with no exit handler, and with any
invariant `I` that holds at `St.init` and that ticks, memory updates and address-table updates keep
(`TST.initModule_of_globals`, which cannot fail). -/
theorem initModule_noUB_of_globals {m : Module} (file : String) (hg : m.globals = #[])
    (hk : m.kernels = []) (I : St → Prop) (h0 : I St.init)
    (hb : ∀ s k, I s → I (HasTicks.bump s k)) (hm : ∀ s mm, I s → I (s.setMem mm))
    (ha : ∀ s a, I s → I (s.setAddrs a)) :
    haveI : Who := Who.main
    Triple (initModule m : M Unit) (StartPre m file)
      (fun _ _ s _ => I s ∧ s.atexit.handlers = []) noUB := by
  letI : Who := Who.main
  have h := TST.initModule_of_globals (w := Who.main)
    (I := fun s => I s ∧ s.atexit.handlers = []) hg hk
    (fun s k ⟨h1, h2⟩ => ⟨hb s k h1, h2⟩) (fun s mm ⟨h1, h2⟩ => ⟨hm s mm h1, h2⟩)
    (fun s a ⟨h1, h2⟩ => ⟨ha s a h1, h2⟩)
  exact ⟨fun o s hh ⟨_, hs⟩ => (noUB_of_TST h).le_wp o s hh (hs ▸ ⟨h0, rfl⟩)⟩

/-- `mainargs.ll` has no globals and no kernels (kernel evaluation). -/
theorem mainArgs_globals : mainArgsM.globals = #[] ∧ mainArgsM.kernels = [] := by decide +kernel

/-- **Instance**: `mainargs.ll`'s `initModule` triple, ending with no exit handler. -/
theorem mainArgs_init_noUB :
    haveI : Who := Who.main
    Triple (initModule mainArgsM : M Unit) (StartPre mainArgsM "mainargs.ll")
      (fun _ _ s _ => True ∧ s.atexit.handlers = []) noUB :=
  initModule_noUB_of_globals "mainargs.ll" mainArgs_globals.1 mainArgs_globals.2 (fun _ => True)
    trivial (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)

end Equiv.Whole.UBFreeVC
