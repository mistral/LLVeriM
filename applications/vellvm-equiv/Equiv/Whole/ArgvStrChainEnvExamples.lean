import Equiv.Whole.ArgvStrChainEnv
import Equiv.Whole.F6Corpus

/-!
# Rule 6 for argc-drop C, case 6

Case 6's L side (`ArgvStrChainEnv`) is the pending call of a declaration (`.call c st`,
`c.code = .decl d`), its environment frame's steps, and the return above the same stack `st`
(`EnvChain`, `envChain_step`), plus exit processing (`exitEnv_step`). Here these lemmas are applied
to real configurations of LLVM2Lean's run from `@main`'s call (`Exec.callSetup m 0 []`) at
`Orc.zero`. Every run fact is kernel evaluation (`envB`, `exitB`).

**Instances** (each a reached `.call ⟨.decl d, …⟩`, then its environment frame's step, then the
return above the same stack; `envChain_step` twice gives `EnvChain`'s `done`, i.e. the pending call's
`Module.call` run at the caller's state):
* `puts_global`: `putsglobal.ll` (`PutsF4Examples.globalM`), step 2, `puts(@s)` on a global string:
  one output event, memory blocks unchanged.
* `malloc_dangle`: `dangle_load.ll` (`F6Corpus.dangle_loadM`), step 3, `malloc(i64 4)`: no event,
  one new memory block.
* `free_dangle`: `dangle_load.ll`, step 9, `free(ptr %p)`: no event.
* `exit_global`: `putsglobal.ll`, step 7, the start frame in exit processing with no handler:
  `exitEnv_step`'s shape (no event, same state, a return on the empty stack).

**Mutations**
* `ax_exit_callback` (`exitEnv_step`/`envStep_stack_nh` need `handlers = []`):
  `atexit_handler.ll`'s run (`UBFreeVCNoHandlers.axM`), step 7: the start frame in exit processing
  with one registered handler steps to a call **above** the frame (`.call c [.env e]`), not to a
  return on the empty stack.
* `malloc_not_frozen` (`EnvCallF6` must speak about the call's result, not the caller's state): at
  `malloc_dangle`'s call, `EnvCallF6` with `R := "the result state is the caller's s0"` is false,
  since `malloc`'s run adds a block.
* `malloc_dangle_no_decl` (`machineT_init_decl_inv`: the declaration must exist): at
  `malloc_dangle`'s reached pending call, with the module's declarations dropped, the step does not
  continue (`init` throws).

The runs are at `Orc.zero`, while the aa route uses `oracleOf6` / `oracleOf6AA`. That is enough for
these L-side stack-shape lemmas, which hold at every oracle.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrChainEnvExamples

open Equiv.Whole.ArgvStrEq

/-- The configuration after `n` machine steps of `m`'s `@f` call (if the run has not ended). -/
def cfgAt (m : Module) (f : FnId) (n : Nat) : Option MCfg :=
  match Exec.run {} m (Exec.callSetup m f []) Orc.zero (fun _ _ _ => ()) n () with
  | (.outOfFuel _ x, _) => some x
  | _ => none

/-- After `n` steps, the machine is at a pending call of a declaration with built-in `b`, no exit
handler is registered, and the environment frame's step returns with `nl` events and `dsz` new
memory blocks. -/
def envB (m : Module) (n : Nat) (b : Libc.Fn) (nl dsz : Nat) : Bool :=
  match cfgAt m 0 n with
  | some (.call c st, s) =>
    match c.code with
    | .decl d =>
      match m.decls[d]? with
      | some dc =>
        dc.builtin? == some b && s.atexit.handlers.isEmpty &&
          (match machineT {} m Orc.zero (.exec (.env (envOf c d dc)) st, s) with
           | .ret l (.inl (.ret _ _, s')) =>
             l.length == nl && s'.mem.blocks.size == s.mem.blocks.size + dsz
           | _ => false)
      | none => false
    | _ => false
  | _ => false

theorem of_envB {m : Module} {n : Nat} {b : Libc.Fn} {nl dsz : Nat}
    (h : envB m n b nl dsz = true) :
    ∃ c st s d dc l r st' s', cfgAt m 0 n = some (.call c st, s) ∧ c.code = .decl d ∧
      m.decls[d]? = some dc ∧ dc.builtin? = some b ∧ s.atexit.handlers = [] ∧
      machineT {} m Orc.zero (.exec (.env (envOf c d dc)) st, s) = .ret l (.inl (.ret r st', s')) ∧
      l.length = nl ∧ s'.mem.blocks.size = s.mem.blocks.size + dsz := by
  unfold envB at h
  split at h <;> try cases h
  rename_i c st s hx
  split at h <;> try cases h
  rename_i d hc
  split at h <;> try cases h
  rename_i dc hd
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨hb, hs⟩, h⟩ := h
  generalize hM : machineT {} m Orc.zero (.exec (.env (envOf c d dc)) st, s) = R at h
  rcases R with ⟨l, (⟨y, s'⟩ | e)⟩ | dv
  · rcases y with c' | ⟨fr', st'⟩ | ⟨r, st'⟩ <;> simp at h
    exact ⟨c, st, s, d, dc, l, r, st', s', hx, hc, hd, hb, hs, hM, h.1, h.2⟩
  · simp at h
  · simp at h

/-- What case 6 gives at a reached pending call after `n` steps (`envInst`). -/
def EnvInst (m : Module) (n : Nat) (b : Libc.Fn) (nl dsz : Nat) : Prop :=
  ∃ c st s d dc l r s', cfgAt m 0 n = some (.call c st, s) ∧ c.code = .decl d ∧
    m.decls[d]? = some dc ∧ dc.builtin? = some b ∧
    machineT {} m Orc.zero (.call c st, s) = .ret [] (.inl (.exec (.env (envOf c d dc)) st, s)) ∧
    machineT {} m Orc.zero (.exec (.env (envOf c d dc)) st, s) = .ret l (.inl (.ret r st, s')) ∧
    (haveI : Who := Who.main; Module.call {} m c).run Orc.zero s = .ret l (.ok r, s') ∧
    l.length = nl ∧ s'.mem.blocks.size = s.mem.blocks.size + dsz

/-- **Case 6 on a reached call**: at an `envB` configuration of a `DeclsBuiltin` module, the pending
call, its environment frame and its return are `EnvChain` (`envChain_start`, then `envChain_step`
twice: `machineT_init_decl`, then the evaluated step), so the return is above the same stack and
is the pending call's `Module.call` run at the caller's state (`EnvChain.done`). -/
theorem envInst {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m) {n : Nat} {b : Libc.Fn}
    {nl dsz : Nat} (h : envB m n b nl dsz = true) : EnvInst m n b nl dsz := by
  obtain ⟨c, st, s, d, dc, l, r, st', s', hx, hc, hd, hb, hs, hM, hl, hz⟩ := of_envB h
  have h0 : EnvChain m Orc.zero c s st (.call c st, s) [] := envChain_start
  have hI := machineT_init_decl (o := Orc.zero) (st := st) (s := s) hc hd
  have h1 := envChain_step hdb hc h0 (fun _ he => by cases he) hs hI
  have h2 := envChain_step hdb hc h1 (fun _ he => by cases he) hs hM
  have hst : st' = st := by
    cases h2 with
    | done _ => rfl
  subst hst
  have hrun : (haveI : Who := Who.main; Module.call {} m c).run Orc.zero s = .ret l (.ok r, s') := by
    cases h2 with
    | done h3 => simpa using h3
  exact ⟨c, st', s, d, dc, l, r, s', hx, hc, hd, hb, hI, hM, hrun, hl, hz⟩

/-! ## Instances -/

/-- `dangle_load.ll` is `DeclsBuiltin` (`malloc`, `free`). -/
theorem declsBuiltin_dangle : Equiv.Corr.DeclsBuiltin Equiv.Whole.F6Corpus.dangle_loadM :=
  Equiv.Whole.UBFreeVCNoHandlers.declsBuiltin_of_B (by decide +kernel)

set_option maxRecDepth 100000 in
theorem puts_globalB : envB Equiv.Whole.PutsF4Examples.globalM 2 .puts 1 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem malloc_dangleB : envB Equiv.Whole.F6Corpus.dangle_loadM 3 .malloc 0 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem free_dangleB : envB Equiv.Whole.F6Corpus.dangle_loadM 9 .free 0 0 = true := by
  decide +kernel

/-- **Instance, `puts` on a global string** (`putsglobal.ll`, step 2): the reached pending call of
`puts` enters its environment frame, which returns above the same stack after one output event;
that is `Module.call`'s run of the call at the caller's state. -/
theorem puts_global : EnvInst Equiv.Whole.PutsF4Examples.globalM 2 .puts 1 0 :=
  envInst declsBuiltin_globalM puts_globalB

/-- **Instance, `malloc`** (`dangle_load.ll`, step 3): no event, one new block. -/
theorem malloc_dangle : EnvInst Equiv.Whole.F6Corpus.dangle_loadM 3 .malloc 0 1 :=
  envInst declsBuiltin_dangle malloc_dangleB

/-- **Instance, `free`** (`dangle_load.ll`, step 9): no event. -/
theorem free_dangle : EnvInst Equiv.Whole.F6Corpus.dangle_loadM 9 .free 0 0 :=
  envInst declsBuiltin_dangle free_dangleB

/-- After `n` steps of `m`'s `@f` call, the machine is at the start frame in exit processing on the
empty stack, with `nh` handlers registered, and its step continues at a return on the empty stack
(`ret = true`) or at a call above the frame (`ret = false`). -/
def exitB (m : Module) (f : FnId) (n nh : Nat) (ret : Bool) : Bool :=
  match cfgAt m f n with
  | some (.exec (.env e) [], s) =>
    e.exit.isSome && s.atexit.handlers.length == nh &&
      (match machineT {} m Orc.zero (.exec (.env e) [], s), ret with
       | .ret _ (.inl (.ret _ [], _)), true => true
       | .ret _ (.inl (.call _ [.env _], _)), false => true
       | _, _ => false)
  | _ => false

theorem of_exitB {m : Module} {f : FnId} {n nh : Nat} {ret : Bool}
    (h : exitB m f n nh ret = true) :
    ∃ e s l x', cfgAt m f n = some (.exec (.env e) [], s) ∧ e.exit.isSome ∧
      s.atexit.handlers.length = nh ∧ machineT {} m Orc.zero (.exec (.env e) [], s) = .ret l (.inl x') ∧
      (if ret then ∃ r, x'.1 = .ret r [] else ∃ c e', x'.1 = .call c [.env e']) := by
  unfold exitB at h
  split at h <;> try cases h
  rename_i e s hx
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨he, hn⟩, h⟩ := h
  generalize hM : machineT {} m Orc.zero (.exec (.env e) [], s) = R at h
  rcases R with ⟨l, (⟨y, s'⟩ | _)⟩ | _
  · refine ⟨e, s, l, (y, s'), hx, he, hn, hM, ?_⟩
    cases ret <;> rcases y with ⟨c, st⟩ | ⟨fr, st⟩ | ⟨r, st⟩ <;>
      (try rcases st with _ | ⟨f0, _ | _⟩) <;> (try rcases f0 with _ | e') <;>
      simp (failIfUnchanged := false) at h ⊢
  · cases ret <;> simp at h
  · cases ret <;> simp at h

set_option maxRecDepth 100000 in
theorem exit_globalB : exitB Equiv.Whole.PutsF4Examples.globalM 0 7 0 true = true := by
  decide +kernel

/-- **Instance, exit processing** (`putsglobal.ll`, step 7): the start frame in exit processing with
no handler; `exitEnv_step` applies: no event, same state, a return on the empty stack. -/
theorem exit_global : ∃ e s l x', cfgAt Equiv.Whole.PutsF4Examples.globalM 0 7 = some (.exec (.env e) [], s) ∧
    e.exit.isSome ∧ machineT {} Equiv.Whole.PutsF4Examples.globalM Orc.zero (.exec (.env e) [], s) =
      .ret l (.inl x') ∧ l = [] ∧ x'.2 = s ∧ ∃ r, x'.1 = .ret r [] := by
  obtain ⟨e, s, l, x', hx, he, hn, hM, -⟩ := of_exitB exit_globalB
  have hs : s.atexit.handlers = [] := List.eq_nil_of_length_eq_zero hn
  exact ⟨e, s, l, x', hx, he, hM, exitEnv_step he hs hM⟩

/-! ## Mutations -/

set_option maxRecDepth 100000 in
theorem ax_exitB : exitB Equiv.Whole.UBFreeVCNoHandlers.axM 1 7 1 false = true := by
  decide +kernel

/-- **Mutation, a registered handler** (`exitEnv_step` and `envStep_stack_nh` assume
`handlers = []`): in `atexit_handler.ll`'s run, at step 7 the start frame is in exit processing with
one handler, and its step is a call **above** the frame, not a return on the empty stack: the
conclusion of `exitEnv_step` fails there. -/
theorem ax_exit_callback : ∃ e s l x', cfgAt Equiv.Whole.UBFreeVCNoHandlers.axM 1 7 = some (.exec (.env e) [], s) ∧
    e.exit.isSome ∧ s.atexit.handlers ≠ [] ∧
    machineT {} Equiv.Whole.UBFreeVCNoHandlers.axM Orc.zero (.exec (.env e) [], s) = .ret l (.inl x') ∧
    ¬ ∃ r, x'.1 = .ret r [] := by
  obtain ⟨e, s, l, x', hx, he, hn, hM, c, e', hc⟩ := of_exitB ax_exitB
  refine ⟨e, s, l, x', hx, he, fun h0 => by simp [h0] at hn, hM, ?_⟩
  rintro ⟨r, hr⟩
  rw [hc] at hr; cases hr

/-- **Mutation, `EnvCallF6`'s `R` is about the call's result** (not the caller's state): at
`malloc_dangle`'s pending call, the fact "the result state is the caller's `s0`" fails, since
`malloc`'s run adds a block. -/
theorem malloc_not_frozen : ∃ c st s,
    cfgAt Equiv.Whole.F6Corpus.dangle_loadM 0 3 = some (.call c st, s) ∧
    ¬ EnvCallF6 Equiv.Whole.F6Corpus.dangle_loadM Orc.zero c s (fun _ _ s' => s' = s) := by
  obtain ⟨c, st, s, d, dc, l, r, s', hx, -, -, -, -, -, hrun, -, hz⟩ := malloc_dangle
  refine ⟨c, st, s, hx, fun hR => ?_⟩
  have := hR l r s' hrun
  subst this
  omega

/-- **Mutation, the declaration must exist** (`machineT_init_decl_inv`): take
`malloc_dangle`'s reached pending call `.call c st` (`c.code = .decl d`) and drop the module's
declarations. At the same configuration the step no longer continues: no event list and no
successor configuration, because `init` throws "call: no such declaration". -/
theorem malloc_dangle_no_decl : ∃ c st s d,
    cfgAt Equiv.Whole.F6Corpus.dangle_loadM 0 3 = some (.call c st, s) ∧ c.code = .decl d ∧
    (Equiv.Whole.F6Corpus.dangle_loadM.decls[d]?).isSome ∧
    ({ Equiv.Whole.F6Corpus.dangle_loadM with decls := #[] } : Module).decls[d]? = none ∧
    ∀ l x', machineT {} { Equiv.Whole.F6Corpus.dangle_loadM with decls := #[] } Orc.zero
      (.call c st, s) ≠ .ret l (.inl x') := by
  obtain ⟨c, st, s, d, dc, -, -, -, hx, hc, hd, -⟩ := malloc_dangle
  refine ⟨c, st, s, d, hx, hc, by simp [hd], by simp, fun l x' h => ?_⟩
  obtain ⟨dc', hd', -⟩ := machineT_init_decl_inv hc h
  simp at hd'

end Equiv.Whole.ArgvStrChainEnvExamples
