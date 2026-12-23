import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Sem.Env
import LLVM2Lean.IR.Memory.Model.Sep

/-!
# The call of a built-in library function, over owned memory

A call whose target is a built-in's declaration (`.decl d` with `Decl.builtin? = some f`,
`IR/Syntax/Builtin.lean`) sets up an environment frame (`init`) whose one step (`envStep`) runs the
built-in: its argument and attribute checks (`Libc.prelude`), its semantics under its own limits
(`withLimits (Libc.exec …)`), then the checks of its result (`builtinResult`) and its `unsupported`
answers (`Libc.pending`, read from the activations live when it starts); the frame returns at
once. `call_builtin_steps` states the call as these steps (`builtinK` for the frame's end: a
return, exit processing for `exit`, or a trap), and `ltripleL_call_builtin` composes their local
triples into one of the call.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable [Who]

/-- The environment frame a call of declaration `d` (`dc`) sets up (`init`): the arguments, the
call site's argument types, the declaration's attributes met with the call site's. -/
def envOf (d : DeclId) (dc : Decl) (args : List Val) (tys : List Ty) (site : FnAttrs) : EnvFrame :=
  { decl := d, args := args, argTys := tys, attrs := dc.attrs.meet site }

/-- The call's `unsupported` answers (`Libc.pending`), raised: the first, if any. -/
def raisePending (pend : Option String) : M Unit :=
  match pend with
  | some why => unsupported why
  | none => pure ()

/-- **How a built-in's frame ends** once its semantics ran, its `unsupported` answers `pend`
(`Libc.pending`) raised after the UB its step decides: a returned value goes through its checks
(`builtinResult`) and the call returns it; `exit` begins exit processing, after which the frame
loop goes on (`beginExit`, then the machine's loop with calls by `Module.call`); a trap ends the
run; a call that never returns leaves the frame stepping silently for ever (`Libc.Res.hang`); a
system call that goes on keeps its next phase in the frame, which the machine's loop runs next
(`Libc.Res.next`). -/
def builtinK (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (as : List Val)
    (pend : Option String) : Libc.Res → M Ret
  | .ret v => builtinResult e dc as v >>= fun v => raisePending pend >>= fun _ => pure (.ret v)
  | .exit c => raisePending pend >>= fun _ =>
      (beginExit e (.status c) : M StepRes) >>= bigK (sem cfg m) (Module.call cfg m) >>=
      kont (iter (bigStep (sem cfg m) (Module.call cfg m)))
  | .trap => raisePending pend >>= fun _ => throw .trap
  | .hang => raisePending pend >>= fun _ =>
      (pure (.inl (.env { e with started := true })) : M StepRes) >>=
        bigK (sem cfg m) (Module.call cfg m) >>= kont (iter (bigStep (sem cfg m) (Module.call cfg m)))
  | .next c => raisePending pend >>= fun _ =>
      (pure (.inl (.env { e with sys := some c })) : M StepRes) >>=
        bigK (sem cfg m) (Module.call cfg m) >>=
        kont (iter (bigStep (sem cfg m) (Module.call cfg m)))

end

section
variable {w : Who}

/-- **The call of a built-in, as its steps**: for a declaration of the module that designates the
built-in `f` and whose default form calls no function the module defines, the call is the
built-in's checks (`Libc.prelude`), the activations it starts under (`get`, for its `unsupported`
answers, `Libc.pending`), its semantics under its own limits (`withLimits`), then the frame's end
(`builtinK`). -/
theorem call_builtin_steps (cfg : SemCfg) (m : Module) {d : DeclId} {dc : Decl} {f : Libc.Fn}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some f) (hr : m.replaces? f = none)
    (args : List Val) (tys : List Ty) (site : FnAttrs) :
    Module.call cfg m ⟨.decl d, args, tys, site⟩ =
      (Libc.prelude f (envOf d dc args tys site) dc >>= fun as =>
        get >>= fun s =>
        withLimits (envOf d dc args tys site)
          (Libc.exec cfg m f (envOf d dc args tys site) dc as) Libc.Res.endsRun >>=
        builtinK cfg m (envOf d dc args tys site) dc as
          (Libc.pending f (envOf d dc args tys site) dc s.acts m)) := by
  have hdecl : (m.decl? d : M Decl) = pure dc := by simp [Module.decl?, hd]
  rw [Module.call, callBig_unfold]
  show init cfg m ⟨.decl d, args, tys, site⟩ >>= _ = _
  simp only [init, hdecl, pure_bind]
  rw [iter_unfold]
  simp only [bigStep]
  simp only [envOf]
  rw [show (sem cfg m).fstep (.env { decl := d, args := args, argTys := tys, attrs := dc.attrs.meet site }) =
    (envStep cfg m { decl := d, args := args, argTys := tys, attrs := dc.attrs.meet site } : M StepRes)
    from rfl]
  simp only [envStep, hdecl, pure_bind, hf, hr, bind_assoc, Bool.false_eq_true, ↓reduceIte]
  congr 1; funext as; congr 1; funext s; congr 1; funext r
  generalize Libc.pending f _ dc s.acts m = pend
  cases r <;> cases pend <;> simp [builtinK, raisePending, Module.call]

end

/-! ## Steps that read the state, and the built-in's limits -/

section
variable [Who]

/-- **`s'` is `s` with another memory**: what a built-in that reads no oracle (`strlen`, the
copies, `memset`, the `<math.h>` built-ins without a NaN result) leaves of the state outside the
memory. One that reads an oracle (an allocation's success and address, an output's success, a NaN's
choice: `chooseInt`, `chooseEnv`, `pick`) also advances the counters: `MemTicksOnly`. -/
def MemOnly (s s' : St) : Prop := s.setMem s'.mem = s'

/-- **`s'` is `s` with another memory and other oracle counters**: what any built-in that returns
leaves of the state outside the memory (the allocators, the output built-ins and the `<math.h>`
ones read an oracle, which advances `ticks`). -/
def MemTicksOnly (s s' : St) : Prop := (s.setMem s'.mem).setTicks s'.ticks = s'

/-- **The state under the built-in's limits** (`withLimits`): its activation (`FnAttrs.envAct`,
marked with the block count) pushed above the caller's. -/
def pushEnv (e : EnvFrame) (s : St) : St :=
  s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)

end

section
variable {w : Who}

theorem MemOnly.refl (s : St) : MemOnly s s := by cases s; rfl

/-- A state that differs from `s` at most in its memory differs from it at most in its memory and
its counters. -/
theorem MemOnly.memTicksOnly {s s' : St} (h : MemOnly s s') : MemTicksOnly s s' := by
  unfold MemOnly at h; unfold MemTicksOnly; rw [← h]; rfl

theorem MemTicksOnly.refl (s : St) : MemTicksOnly s s := by cases s; rfl

/-- A state that differs from `s` at most in its memory, with the memory of `s`, is `s`. -/
theorem MemOnly.eq {s s' : St} (h : MemOnly s s') (hm : s'.mem = s.mem) : s' = s := by
  unfold MemOnly at h; rw [← h, hm]; cases s; rfl

/-- A run read off a `wp` at the empty history: the answer `a`, the state as it was, no event. -/
theorem run_of_wp {α : Type} {x : M α} {o : Orc} {s : St} {a : α}
    (h : wp x (fun v _ s' h' => v = a ∧ s' = s ∧ h' = []) ET o s []) :
    x.run o s = .ret [] (.ok a, s) := by
  rw [wp_eq] at h
  revert h
  cases x.run o s with
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    cases r with
    | ok v => rintro ⟨rfl, rfl, hl⟩; simp only [List.nil_append] at hl; subst hl; rfl
    | error e => exact fun h => h.elim
  | div t => exact fun h => h.elim

/-- **A step whose run is known and leaves the memory alone**, as a local triple: from a state of
`P`, it returns `a` without an event in a state of `Q a` with the same memory; any owned frame
passes, and no error. -/
theorem ltripleL_of_run {α : Type} {x : M α} (P : St → Prop) (Q : α → St → Prop)
    (h : ∀ o s, P s → ∃ a s', x.run o s = .ret [] (.ok a, s') ∧ s'.mem = s.mem ∧ Q a s')
    (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL x (fun _ s _ r => P s ∧ F r) (fun v _ s _ r => Q v s ∧ F r) QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hP, hF⟩ => ?_⟩
  obtain ⟨a, s', hx, hm, hQ⟩ := h o s hP
  rw [wp_eq, hx]
  show Wf s'.mem ∧ own _ s'.mem
  rw [hm]
  exact ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hQ, hF⟩

/-- **A step under the built-in's limits** (`withLimits`), for any relation `K` of the state
`x` starts in to the one it ends in that the activation's pop carries over (`hK`): from the caller's
state `s₀`, the activation is pushed (`pushEnv`), `x` runs, and, when its result does not keep the
activation open (`stays`), the activation is popped: a contract of `x` from `pushEnv e s₀` that
ends in `K (pushEnv e s₀)` (the memory in `C`) gives one of `withLimits` from `s₀` that ends in
`K s₀`. Its instances: `ltripleL_withLimits` (`MemOnly`), `ltripleL_withLimitsT`
(`MemTicksOnly`). -/
theorem ltripleL_withLimits_of {α : Type} (K : St → St → Prop) (e : EnvFrame) (x : M α)
    (stays : α → Bool) (s₀ : St)
    (hK : ∀ s, K (pushEnv e s₀) s → K s₀ (s.setActs s.acts.tail))
    {F : LProp} {B : α → Prop} {C : Mem → Prop} {F' : α → LProp}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hx : LTriple stL x (fun _ s _ r => s = pushEnv e s₀ ∧ F r)
      (fun v _ s _ r => (B v ∧ K (pushEnv e s₀) s ∧ C s.mem) ∧ F' v r) QE D)
    (hst : ∀ v, B v → stays v = false) :
    LTriple stL (withLimits e x stays) (fun _ s _ r => s = s₀ ∧ F r)
      (fun v _ s _ r => (B v ∧ K s₀ s ∧ C s.mem) ∧ F' v r) QE D := by
  unfold withLimits
  refine LTriple.bind (ltripleL_of_run (fun s => s = s₀)
    (fun mark s => mark = s₀.mem.blocks.size ∧ s = s₀) (fun o s hs => ⟨s.mem.blocks.size, s,
      by rfl, rfl, by subst hs; exact ⟨rfl, rfl⟩⟩) F QE D) fun mark => ?_
  refine LTriple.bind (ltripleL_of_run (fun s => mark = s₀.mem.blocks.size ∧ s = s₀)
    (fun _ s => s = pushEnv e s₀) (fun o s ⟨hm, hs⟩ =>
      ⟨(), s.setActs (e.attrs.envAct mark :: s.acts), rfl, rfl, by subst hs hm; rfl⟩) F QE D)
    fun _ => ?_
  refine LTriple.bind hx fun v => ?_
  refine LTriple.bind (ltripleL_of_run (fun s => B v ∧ K (pushEnv e s₀) s ∧ C s.mem)
    (fun _ s => B v ∧ K s₀ s ∧ C s.mem) (fun o s ⟨hB, hM, hC⟩ => ?_) (F' v) QE D)
    fun _ => ?_
  · refine ⟨(), s.setActs s.acts.tail, ?_, rfl, hB, hK s hM, hC⟩
    simp only [exitLimits, hst v hB, Bool.false_eq_true, ↓reduceIte, access_actExit_mem,
      pure_bind]
    rfl
  · exact LTriple.pure (L := stL) (Q := fun v _ s _ r => (B v ∧ K s₀ s ∧ C s.mem) ∧ F' v r) v

/-- **A step under the built-in's limits that changes only the memory** (`MemOnly`): a built-in
that reads no oracle (`ltripleL_withLimits_of`). -/
theorem ltripleL_withLimits {α : Type} (e : EnvFrame) (x : M α) (stays : α → Bool) (s₀ : St)
    {F : LProp} {B : α → Prop} {C : Mem → Prop} {F' : α → LProp}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hx : LTriple stL x (fun _ s _ r => s = pushEnv e s₀ ∧ F r)
      (fun v _ s _ r => (B v ∧ MemOnly (pushEnv e s₀) s ∧ C s.mem) ∧ F' v r) QE D)
    (hst : ∀ v, B v → stays v = false) :
    LTriple stL (withLimits e x stays) (fun _ s _ r => s = s₀ ∧ F r)
      (fun v _ s _ r => (B v ∧ MemOnly s₀ s ∧ C s.mem) ∧ F' v r) QE D :=
  ltripleL_withLimits_of MemOnly e x stays s₀ (fun s h => by
    unfold MemOnly at h ⊢; rw [← h]; rfl) hx hst

/-- **A step under the built-in's limits that changes only the memory and the oracle counters**
(`MemTicksOnly`): a built-in that reads an oracle, an allocator, an output built-in, a `<math.h>`
built-in choosing a NaN (`ltripleL_withLimits_of`). -/
theorem ltripleL_withLimitsT {α : Type} (e : EnvFrame) (x : M α) (stays : α → Bool) (s₀ : St)
    {F : LProp} {B : α → Prop} {C : Mem → Prop} {F' : α → LProp}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hx : LTriple stL x (fun _ s _ r => s = pushEnv e s₀ ∧ F r)
      (fun v _ s _ r => (B v ∧ MemTicksOnly (pushEnv e s₀) s ∧ C s.mem) ∧ F' v r) QE D)
    (hst : ∀ v, B v → stays v = false) :
    LTriple stL (withLimits e x stays) (fun _ s _ r => s = s₀ ∧ F r)
      (fun v _ s _ r => (B v ∧ MemTicksOnly s₀ s ∧ C s.mem) ∧ F' v r) QE D :=
  ltripleL_withLimits_of MemTicksOnly e x stays s₀ (fun s h => by
    unfold MemTicksOnly at h ⊢; rw [← h]; rfl) hx hst

end

/-! ## The effect check under the built-in's activation -/

/-- **The built-in's own activation lets an access pass** (a write when `w`; `FnAttrs.envAct`): its
`memory(...)`, the declaration's met with the call site's, when uniform, allows the access and,
for a write, does not track writes (`memory(write)`); one that tells location kinds apart binds
nothing (`Libc.prelude` judges it). Decided on the literal attributes (by `rfl`). -/
def envPasses (a : FnAttrs) (w : Bool) : Bool := (a.envAct 0).passes [] w

section
variable {w : Who}

/-- The built-in's activation judges an access by its attributes alone: it has no parameter and
no root (`FnAttrs.envAct`). -/
theorem envAct_passes (a : FnAttrs) (n : Nat) (T : List Root) (wr : Bool) :
    (a.envAct n).passes T wr = envPasses a wr := by
  simp [envPasses, Act.passes, Act.basedOn, FnAttrs.envAct, FnAttrs.act, Act.right,
    Act.tracksWrites]

/-- **An access that passes passes under one more activation** that lets it pass (`Act.passes`),
in a memory with the same records: the activation pushed by a call (`FnAttrs.act`,
`FnAttrs.envAct`). -/
theorem passesPtr_pushAct {s s' : St} {a : Act} {q : Ptr} {wr : Bool} (h : s.passesPtr q wr = true)
    (hs : s'.acts = a :: s.acts) (hm : ∀ b, s'.mem.meta? b = s.mem.meta? b)
    (ha : a.passes q.tags wr = true) (hen : s'.addrs.errno = s.addrs.errno := by errno_free) :
    s'.passesPtr q wr = true := by
  have hen₀ := St.notErrno_of_passesPtr h
  have hen' : s'.errnoAt q.blk = false := by
    rw [StG.errnoAt_congr hen q.blk (by rw [hm])]; exact hen₀
  have hsub : ∀ c ∈ s.acts, c ∈ s'.acts := fun c hc => hs ▸ List.mem_cons_of_mem _ hc
  have hl : q.tags.all (Root.live s'.acts) = true :=
    List.all_eq_true.mpr fun r hr =>
      Root.live_mono hsub (List.all_eq_true.mp (St.live_of_passesPtr h) r hr)
  cases hk : s.mem.meta? q.blk with
  | none =>
    simp only [StG.passesPtr, hen', Bool.not_false, Bool.true_and]
    rw [hm, hk]
    exact hl
  | some k =>
    rw [St.passesPtr_of_meta hk _ hen₀] at h
    rw [St.passesPtr_of_meta (by rw [hm]; exact hk) _ hen']
    simp only [StG.passesAt, Bool.and_eq_true] at h ⊢
    refine ⟨hl, ?_⟩
    rw [hs, List.all_cons, h.2, Bool.and_true]
    simp [Act.passesAt, ha]

/-- **An access that passes the caller's activations passes under the built-in's** (`pushEnv`),
when the built-in's own activation lets it pass (`envPasses`). -/
theorem passesPtr_pushEnv {e : EnvFrame} {s : St} {q : Ptr} {wr : Bool}
    (h : s.passesPtr q wr = true) (he : envPasses e.attrs wr = true) :
    (pushEnv e s).passesPtr q wr = true :=
  passesPtr_pushAct h rfl (fun _ => rfl) (by rw [envAct_passes]; exact he) rfl

end

/-! ## The call of a built-in, from its steps' local triples -/

section
variable {w : Who}

/-- **Reading the state**, as a local triple: the precondition holds on, the value read is the
state. -/
theorem ltripleL_get (P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (get : M St) P (fun v o s hi r => v = s ∧ P o s hi r) QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, hown⟩ => ?_⟩
  rw [wp_eq, run_get]
  show Wf (stL.get s) ∧ own (R ∗ fun r => s = s ∧ P o s (hi ++ []) r) (stL.get s)
  rw [List.append_nil]
  exact ⟨hwf, own_mono (sep_mono fun _ h => ⟨rfl, h⟩) hown⟩

/-- **The call of a built-in, as a local triple**: from local triples of its checks
(`Libc.prelude`), of its semantics under its limits (`withLimits (Libc.exec …)`, which returns a
value, `Res.ret`, or ends the run with a trap, `Res.trap`, which `QE` must allow), and of its
result's checks (`builtinResult`), with no `unsupported` answer (`Libc.pending`, `hpend`) in the
states its checks end in. `exit` (`Res.exit`) and a call that never returns (`Res.hang`) are not
covered. -/
theorem ltripleL_call_builtin {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl} {f : Libc.Fn}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some f) (hr : m.replaces? f = none)
    {args : List Val} {tys : List Ty} {site : FnAttrs}
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {A : List Val → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {B : List Val → Val → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hP : LTriple stL (Libc.prelude f (envOf d dc args tys site) dc : M (List Val)) P A QE D)
    (hpend : ∀ as o s h res, A as o s h res →
      Libc.pending f (envOf d dc args tys site) dc s.acts m = none)
    (hX : ∀ as, LTriple stL (withLimits (envOf d dc args tys site)
        (Libc.exec cfg m f (envOf d dc args tys site) dc as) Libc.Res.endsRun : M Libc.Res) (A as)
        (fun r o s h res => (∃ v, r = .ret v ∧ B as v o s h res) ∨
          (r = .trap ∧ QE .trap s h res))
        QE D)
    (hR : ∀ as v, LTriple stL (builtinResult (envOf d dc args tys site) dc as v : M Val)
        (B as v) (fun v => Q (.ret v)) QE D) :
    LTriple stL (Module.call cfg m ⟨.decl d, args, tys, site⟩) P Q QE D := by
  rw [call_builtin_steps cfg m hd hf hr]
  refine LTriple.bind hP fun as => LTriple.bind (ltripleL_get (A as) QE D) fun s₀ => ?_
  by_cases hp : Libc.pending f (envOf d dc args tys site) dc s₀.acts m = none
  · rw [hp]
    refine LTriple.bind ((hX as).pre fun _ _ _ _ h => h.2) fun r => ?_
    cases r with
    | ret v =>
      simp only [builtinK, raisePending, pure_bind]
      refine (LTriple.bind (hR as v) fun v' => LTriple.pure (Ret.ret v')).pre ?_
      rintro o s h res (⟨v', hv, hB⟩ | ⟨hv, -⟩)
      · cases hv
        exact hB
      · cases hv
    | exit c =>
      exact LTriple.of_false fun _ _ _ _ h => by
        rcases h with ⟨_, hv, _⟩ | ⟨hv, _⟩ <;> cases hv
    | hang =>
      exact LTriple.of_false fun _ _ _ _ h => by
        rcases h with ⟨_, hv, _⟩ | ⟨hv, _⟩ <;> cases hv
    | next c =>
      exact LTriple.of_false fun _ _ _ _ h => by
        rcases h with ⟨_, hv, _⟩ | ⟨hv, _⟩ <;> cases hv
    | trap =>
      simp only [builtinK, raisePending, pure_bind]
      exact LTriple.throw _ fun _ _ _ _ h => by
        rcases h with ⟨_, hv, _⟩ | ⟨-, hq⟩
        · cases hv
        · exact hq
  · exact LTriple.of_false fun o s h res ⟨hs, hA⟩ =>
      hp (by subst hs; exact hpend as o _ h res hA)

end

/-! ## The built-in's checks: arguments, attributes, result -/

/-- **The checks of `Libc.prelude` that read no state**, decided on the literal declaration and
call site (`e.attrs`, the declaration's attributes met with the call site's): the effective
`memory(...)` allows the built-in's accesses (`Fn.effects`), no `willreturn` on a built-in that
ends the program, no parameter guarantee the built-in breaks (`Fn.argEffect`), and no `<math.h>`
built-in in a floating-point environment that may not be the default one. -/
def preludeOK (f : Libc.Fn) (e : EnvFrame) (dc : Decl) : Bool :=
  e.attrs.mem.covers f.effects && !(e.attrs.willreturn && f.endsRun) &&
    dc.paramAttrs.zipIdx.all (fun (a, i) => ((f.argEffect i).breaks a).isNone) &&
    !(e.attrs.fpEnvNonDefault && (f matches .math ..))

/-- **The checks of `builtinResult`**, decided on the literal declaration and call site: the
built-in is not said `noreturn`, and no parameter is `dead_on_return` or `dead_on_unwind` (no
memory to poison after the call). A `returned` parameter passes: `builtinResult` does not judge it.
The caller judges it after its checks of the result (`callResult`, `CalleeLate.retdBad`), and a
built-in that returns its first argument meets it there (`retdBad_of_first`). LLVM infers
`returned` on the destination of `strcpy`, `strncpy`, `strcat`, `strncat`, `memcpy` and
`memmove`. -/
def resultOK (e : EnvFrame) (dc : Decl) : Bool :=
  !e.attrs.noreturn && dc.paramAttrs.all (fun a => !(a.deadOnReturn || a.deadOnUnwind))

/-- **The static checks of a call of the built-in `f`** declared `dc`, from a call site with
attributes `site` (`preludeOK`, `resultOK`): they read only the attributes, not the arguments. -/
def callOK (f : Libc.Fn) (dc : Decl) (site : FnAttrs) : Bool :=
  preludeOK f (envOf 0 dc [] [] site) dc && resultOK (envOf 0 dc [] [] site) dc

/-- **A pointer parameter the built-in's argument check passes on any pointer whose block
exists**: its declared attributes, as the built-in checks them (`Libc.builtinChecks`), ask no
`nonnull`, `align` or byte, and no root (`ParamAttrs.ptrOK`; Clang's `ptr noundef captures(none)`).
Decided on the literal declaration (by `rfl`). -/
def ptrParamOK (a : ParamAttrs) : Bool :=
  (Libc.builtinChecks a).ptrOK && !(Libc.builtinChecks a).nonnull &&
    (Libc.builtinChecks a).align.isNone &&
    max (Libc.builtinChecks a).deref (Libc.builtinChecks a).derefOrNull == 0

/-- **A pointer parameter whose declared attributes the built-in's argument check reads on the
state**: as `ptrParamOK`, but its `nonnull`, `align` and `dereferenceable(_or_null)` stay, checked
on the argument (`PtrArgOK` of `Libc.builtinChecks`, the declaration side of the call-site rule
`ptrArgsOK_of_range`). Decided on the literal declaration (by `rfl`). -/
def ptrDeclOK (a : ParamAttrs) : Bool := (Libc.builtinChecks a).ptrOK

/-- **The declaration's check of the pointer argument `p` at parameter `a` passes in `m`**: the
memory side of `checkAttrs` on the attributes the built-in checks (`PtrArgOK`). -/
def DeclPtrOK (a : ParamAttrs) (m : Mem) (p : Ptr) : Prop := PtrArgOK m (Libc.builtinChecks a) p

/-- **A declaration that marks at most its first parameter `returned`**, of the call's return
type: LLVM's inference marks the destination of `strcpy`, `strncpy`, `strcat`, `strncat`,
`memcpy` and `memmove` so. Decided on the literal declaration (by `rfl`). -/
def retdFirst (dc : Decl) : Bool :=
  (dc.paramAttrs.drop 1).all (fun a => !a.returned) && dc.ty.params[0]? == some dc.ty.ret

section
variable {w : Who}

theorem callOK.prelude {f : Libc.Fn} {dc : Decl} {site : FnAttrs} (h : callOK f dc site = true)
    (d : DeclId) (args : List Val) (tys : List Ty) : preludeOK f (envOf d dc args tys site) dc = true :=
  (Bool.and_eq_true _ _ ▸ h).1

theorem callOK.result {f : Libc.Fn} {dc : Decl} {site : FnAttrs} (h : callOK f dc site = true)
    (d : DeclId) (args : List Val) (tys : List Ty) : resultOK (envOf d dc args tys site) dc = true :=
  (Bool.and_eq_true _ _ ▸ h).2

/-- A `memory(...)` that covers every access of `need` covers its writes. -/
theorem _root_.LLVM2Lean.IR.MemEffects.coversWrites_of_covers {e need : MemEffects}
    (h : e.covers need = true) : e.coversWrites need = true := by
  have ha : ∀ a n : Access, a.covers n = true → (!n.writes || a.writes) = true := by
    intro a n; cases a <;> cases n <;> decide
  simp only [MemEffects.covers, Bool.and_eq_true] at h
  simp only [MemEffects.coversWrites, Bool.and_eq_true]
  exact ⟨⟨⟨ha _ _ h.1.1.1, ha _ _ h.1.1.2⟩, ha _ _ h.1.2⟩, ha _ _ h.2⟩

/-- A `memory(...)` that covers every access of `need` excludes none of its reads. -/
theorem _root_.LLVM2Lean.IR.MemEffects.readExcluded?_of_covers {e need : MemEffects}
    (h : e.covers need = true) : e.readExcluded? need = none := by
  have ha : ∀ a n : Access, a.covers n = true → (n.covers .read && !a.covers .read) = false := by
    intro a n; cases a <;> cases n <;> decide
  simp only [MemEffects.covers, Bool.and_eq_true] at h
  simp only [MemEffects.readExcluded?, ha _ _ h.1.1.1, ha _ _ h.1.1.2, ha _ _ h.1.2, ha _ _ h.2,
    Bool.false_eq_true, ↓reduceIte]

/-- A `memory(...)` that covers every access of `need` gives none of its reads the right `none`. -/
theorem _root_.LLVM2Lean.IR.MemEffects.readNoneExcluded?_of_covers {e need : MemEffects}
    (h : e.covers need = true) : e.readNoneExcluded? need = none := by
  have ha : ∀ a n : Access, a.covers n = true → (n.covers .read && a == .none) = false := by
    intro a n; cases a <;> cases n <;> decide
  simp only [MemEffects.covers, Bool.and_eq_true] at h
  simp only [MemEffects.readNoneExcluded?, ha _ _ h.1.1.1, ha _ _ h.1.1.2, ha _ _ h.1.2, ha _ _ h.2,
    Bool.false_eq_true, ↓reduceIte]

/-- **No `unsupported` answer** (`Libc.pending`) for a call whose static checks pass
(`preludeOK`: its `memory(...)` covers the built-in's accesses) of a built-in that does not
synchronise (`Fn.maySync`) and reads no location kind that no block holds (`Fn.effects`, which a
live activation may bar, `kindReadExcluded?`), whatever the live activations and the module. -/
theorem pending_eq_none {f : Libc.Fn} {e : EnvFrame} {dc : Decl} (acts : List Act) (m : Module)
    (h : preludeOK f e dc = true)
    (hs : (f.maySync || f.effects.inaccessiblemem.covers .read ||
      f.effects.errnomem.covers .read) = false) : Libc.pending f e dc acts m = none := by
  simp only [preludeOK, Bool.and_eq_true] at h
  simp only [Bool.or_eq_false_iff] at hs
  simp [Libc.pending, MemEffects.readExcluded?_of_covers (Libc.Fn.covers_effectsOn e.args h.1.1.1),
    kindReadExcluded?_of_reads hs.1.2 hs.2, hs.1.1]

theorem callOK.pending {f : Libc.Fn} {dc : Decl} {site : FnAttrs} (h : callOK f dc site = true)
    (hs : (f.maySync || f.effects.inaccessiblemem.covers .read ||
      f.effects.errnomem.covers .read) = false) (d : DeclId) (args : List Val) (tys : List Ty)
    (acts : List Act) (m : Module) : Libc.pending f (envOf d dc args tys site) dc acts m = none :=
  pending_eq_none acts m (callOK.prelude h d args tys) hs

/-- A `forIn` over a list whose body yields at once on every element `P` accepts: nothing. -/
theorem forIn_pure_of {β : Type} (P : β → Bool) (g : β → PUnit → M (ForInStep PUnit))
    (hg : ∀ x, P x = true → g x PUnit.unit = pure (.yield PUnit.unit)) :
    ∀ l : List β, l.all P = true → forIn l PUnit.unit g = pure PUnit.unit
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.forIn_cons, hg a h.1, pure_bind]
    exact forIn_pure_of P g hg as h.2

/-- A `mapM` each of whose steps returns its element's first component and keeps the state. -/
theorem run_mapM_fst {β : Type} (g : Val × β → M Val) (o : Orc) (s : St) :
    ∀ l : List (Val × β), (∀ x ∈ l, (g x).run o s = .ret [] (.ok x.1, s)) →
      (l.mapM g).run o s = .ret [] (.ok (l.map Prod.fst), s)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, run_bind_ok (h x List.mem_cons_self), T.prepend_nil,
      run_bind_ok (run_mapM_fst g o s l fun y hy => h y (List.mem_cons_of_mem x hy)),
      T.prepend_nil]
    rfl

/-- **A call's argument checks that pass every argument unchanged** (`checkArgs`): each check of
argument `v` at position `i` returns `v` and keeps the state. -/
theorem run_checkArgs_of (what : String) (f : ParamAttrs → ParamAttrs) (params : List ParamAttrs)
    (args : List Val) (o : Orc) (s : St)
    (h : ∀ x ∈ args.zipIdx,
      (checkAttrs what (f (paramAt params x.2)) x.1 : M Val).run o s = .ret [] (.ok x.1, s)) :
    (checkArgs what f params args : M (List Val)).run o s = .ret [] (.ok args, s) := by
  unfold checkArgs
  rw [run_mapM_fst _ o s _ h]
  simp

/-- **A pointer argument's attribute check** (`checkAttrs`) under `ptrOK` attributes and
`PtrArgOK`: the pointer, the state unchanged, no event. -/
theorem run_checkAttrs_ptr (what : String) {a : ParamAttrs} (ha : a.ptrOK = true) (p : Ptr)
    (o : Orc) (s : St) (hp : PtrArgOK s.mem a p) :
    (checkAttrs what a (.ptr (.val p)) : M Val).run o s = .ret [] (.ok (.ptr (.val p)), s) :=
  run_of_wp (wp_checkAttrs_ptr what ha p _ ET o s [] hp ⟨rfl, rfl, rfl⟩)

/-- **A defined integer argument's attribute check** under attributes `plain` but for a `range`
that holds of it: the integer, the state unchanged, no event. -/
theorem run_checkAttrs_int (what : String) {a : ParamAttrs}
    (ha : ({ a with range := none } : ParamAttrs).plain = true) {wd : Nat} (x : BitVec wd)
    (hr : a.range.all (fun r => inRange x r.1 r.2) = true) (o : Orc) (s : St) :
    (checkAttrs what a (.int wd (.val x)) : M Val).run o s = .ret [] (.ok (.int wd (.val x)), s) := by
  rw [checkAttrs_int_range what ha x hr]; rfl

/-- `PtrArgOK` of attributes asking no `nonnull`, `align` or byte: the block exists. -/
theorem ptrArgOK_of_meta {m : Mem} {a : ParamAttrs} {q : Ptr} (h : (m.meta? q.blk).isSome = true)
    (hn : a.nonnull = false) (hal : a.align = none) (hd : max a.deref a.derefOrNull = 0) :
    PtrArgOK m a q := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
  exact ⟨⟨k.addr + q.off, by simp [Mem.addrOf, hk], by simp [hn], by simp [hal]⟩, Or.inl hd⟩

/-- A pointer argument at a parameter of `ptrParamOK` attributes, whose block exists, passes the
built-in's check unchanged. -/
theorem run_checkAttrs_ptrParam {a : ParamAttrs} (ha : ptrParamOK a = true) (p : Ptr) (o : Orc)
    (s : St) (hb : (s.mem.meta? p.blk).isSome = true) :
    (checkAttrs "library call argument" (Libc.builtinChecks a) (.ptr (.val p)) : M Val).run o s =
      .ret [] (.ok (.ptr (.val p)), s) := by
  simp only [ptrParamOK, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq] at ha
  obtain ⟨⟨⟨hok, hn⟩, hal⟩, hd⟩ := ha
  exact run_checkAttrs_ptr _ hok p o s (ptrArgOK_of_meta hb hn hal hd)

/-- **`Libc.prelude`, its checks passing**: the arguments checked unchanged (`hargs`), none poison,
the static checks (`preludeOK`), and no live activation whose `memory(...)` excludes the location
kinds no block holds that the built-in reaches (`kindExcluded?`, the caller's `memory(...)` on
allocation state and I/O): the arguments, the state unchanged, no event. -/
theorem run_prelude {f : Libc.Fn} {e : EnvFrame} {dc : Decl} {o : Orc} {s : St}
    (hargs : (checkArgs "library call argument" Libc.builtinChecks dc.paramAttrs e.args :
      M (List Val)).run o s = .ret [] (.ok e.args, s))
    (hp : Val.hasPoisonList e.args = false) (hst : preludeOK f e dc = true)
    (hk : kindExcluded? s.acts f.effects = none) :
    (Libc.prelude f e dc : M (List Val)).run o s = .ret [] (.ok e.args, s) := by
  simp only [preludeOK, Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨⟨⟨hc, hw⟩, ha⟩, hfp⟩ := hst
  have hc' := Libc.Fn.covers_effectsOn e.args hc
  unfold Libc.prelude
  rw [run_bind_ok hargs, T.prepend_nil]
  simp only [hp, MemEffects.coversWrites_of_covers hc', MemEffects.readNoneExcluded?_of_covers hc',
    Option.isNone_none, Bool.and_self, hw, Bool.false_eq_true, ↓reduceIte]
  rw [M.run_get_bind]
  simp only [hk, pure_bind]
  have ha' : dc.paramAttrs.zipIdx.all
      (fun x => ((f.argEffectOn e.args x.2).breaks x.1).isNone) = true := by
    simp only [List.all_eq_true] at ha ⊢
    exact fun x hx => Libc.Fn.breaks_argEffectOn e.args (ha x hx)
  rw [forIn_pure_of (fun x => ((f.argEffectOn e.args x.2).breaks x.1).isNone) _ ?_ _ ha']
  · rw [pure_bind]
    revert hfp; cases f <;> simp (config := { contextual := true })
  · intro x hx
    simp only [Option.isNone_iff_eq_none] at hx
    simp only [hx]

/-- **No location kind that no block holds is excluded** from a built-in that reaches none of them
(`Fn.effects` with `inaccessiblemem` and `errnomem` at `none`: the string and memory built-ins). -/
theorem kindExcluded?_of_none (acts : List Act) {need : MemEffects}
    (hi : need.inaccessiblemem = .none) (he : need.errnomem = .none) :
    kindExcluded? acts need = none := by
  have hx : ∀ a : Access, a.excludes .none = false := fun a => by
    cases a <;> rfl
  simp [kindExcluded?, hi, he, hx]

/-- **`builtinResult`, its checks passing** (`resultOK`): the value, the state unchanged, no
event. -/
theorem run_builtinResult {e : EnvFrame} {dc : Decl} {args : List Val} {v : Val} {o : Orc}
    {s : St} (h : resultOK e dc = true) :
    (builtinResult e dc args v : M Val).run o s = .ret [] (.ok v, s) := by
  simp only [resultOK, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hn, ha⟩ := h
  unfold builtinResult
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  have hx : ∀ (as : List ParamAttrs) (i : Nat),
      as.all (fun a => !(a.deadOnReturn || a.deadOnUnwind)) = true →
      (exitParams false false (args[·]?) as i : M Unit) = pure () := by
    intro as
    induction as with
    | nil => intro _ _; rfl
    | cons a as ih =>
      intro i h
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
      simp only [exitParams, h.1.1, h.1.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        Bool.false_and, ih (i + 1) h.2]
  rw [hx _ 0 ha, pure_bind]
  rfl

/-- `ptrParamOK` attributes are `ptrDeclOK`. -/
theorem ptrDeclOK_of_ptrParamOK {a : ParamAttrs} (h : ptrParamOK a = true) : ptrDeclOK a = true := by
  simp only [ptrParamOK, Bool.and_eq_true] at h
  exact h.1.1.1

/-- At `ptrParamOK` attributes the declaration's check of a pointer whose block exists passes. -/
theorem DeclPtrOK.of_ptrParamOK {a : ParamAttrs} (h : ptrParamOK a = true) {m : Mem} {p : Ptr}
    (hb : (m.meta? p.blk).isSome = true) : DeclPtrOK a m p := by
  simp only [ptrParamOK, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq] at h
  exact ptrArgOK_of_meta hb h.1.1.2 h.1.2 h.2

/-- **A pointer argument at a parameter of `ptrDeclOK` attributes** whose declared checks pass
(`DeclPtrOK`: `nonnull`, `align`, `dereferenceable` on the argument) passes the built-in's check
unchanged. -/
theorem run_checkAttrs_ptrDecl {a : ParamAttrs} (ha : ptrDeclOK a = true) (p : Ptr) (o : Orc)
    (s : St) (hp : DeclPtrOK a s.mem p) :
    (checkAttrs "library call argument" (Libc.builtinChecks a) (.ptr (.val p)) : M Val).run o s =
      .ret [] (.ok (.ptr (.val p)), s) :=
  run_checkAttrs_ptr _ ha p o s hp

/-- The `returned` parameters past the first, of attributes none of which is `returned`: none. -/
theorem returnedParams_of_none (t : FnTy) (args : List Val) :
    ∀ (as : List ParamAttrs) (i : Nat), as.all (fun a => !a.returned) = true →
      returnedParams t args as i = []
  | [], _, _ => rfl
  | a :: as, i, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [returnedParams, h.1, Bool.false_eq_true, ↓reduceIte]
    exact returnedParams_of_none t args as (i + 1) h.2

/-- **The caller's `returned` check of a built-in that returns its first argument**
(`callResult`, `CalleeLate.retdBad`): under a declaration that marks at most its first parameter
`returned`, of the call's return type (`retdFirst`), the first argument `x` as the result passes.
`strcpy`, `strncpy`, `strcat`, `memcpy` and `memmove` return it. -/
theorem retdBad_of_first {m : Module} {d : DeclId} {dc : Decl} {site : Bool}
    (hd : m.decls[d]? = some dc) (h : retdFirst dc = true) (x : Val) (xs : List Val) :
    (CalleeLate.of m (x :: xs) site (.decl d)).retdBad x = false := by
  simp only [retdFirst, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hn, ht⟩ := h
  have hr : ∀ y ∈ returnedParams dc.ty (x :: xs) dc.paramAttrs 0,
      isReturned y.1 dc.ty.ret y.2 x = true := by
    intro y hy
    cases hps : dc.paramAttrs with
    | nil => rw [hps] at hy; cases hy
    | cons a as =>
      rw [hps] at hy hn
      simp only [List.drop_succ_cons, List.drop_zero] at hn
      simp only [returnedParams, returnedParams_of_none _ _ as 1 hn] at hy
      split at hy
      · simp only [List.mem_singleton] at hy
        subst hy
        simp [isReturned, ht, sameBits]
      · cases hy
  simp only [CalleeLate.of, hd]
  split
  · split
    · rfl
    · simp only [CalleeLate.retdBad, List.any_eq_false, Bool.not_eq_true', Bool.not_eq_false]
      exact hr
  · split
    · rfl
    · split
      · rfl
      · simp only [CalleeLate.retdBad, List.any_eq_false, Bool.not_eq_true', Bool.not_eq_false]
        exact hr

/-- **The caller's other check of a built-in's claims passes** (`callResult`, `CalleeLate.why?`)
on a built-in that returns its first argument, under `retdFirst`: a declaration's result is never
`noalias` there (`CalleeLate.of`) without a call site's `noalias`. -/
theorem why?_of_first {m : Module} {d : DeclId} {dc : Decl} (hd : m.decls[d]? = some dc)
    (h : retdFirst dc = true) (x : Val) (xs : List Val) :
    (CalleeLate.of m (x :: xs) false (.decl d)).why? x = none := by
  have hb := retdBad_of_first (site := false) hd h x xs
  have hn : (CalleeLate.of m (x :: xs) false (.decl d)).noalias = false := by
    simp only [CalleeLate.of, hd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split <;> rfl
  simp only [CalleeLate.retdBad] at hb
  simp [CalleeLate.why?, hb, hn]

end

/-! ## The call of a built-in, from its semantics' local triple -/

section
variable {w : Who}

/-- The activation's pop keeps "only the memory changed" (`MemOnly`). -/
theorem MemOnly.pop (e : EnvFrame) {s₀ s : St} (h : MemOnly (pushEnv e s₀) s) :
    MemOnly s₀ (s.setActs s.acts.tail) := by
  unfold MemOnly at h ⊢; rw [← h]; rfl

/-- The activation's pop keeps "only the memory and the counters changed" (`MemTicksOnly`). -/
theorem MemTicksOnly.pop (e : EnvFrame) {s₀ s : St} (h : MemTicksOnly (pushEnv e s₀) s) :
    MemTicksOnly s₀ (s.setActs s.acts.tail) := by
  unfold MemTicksOnly at h ⊢; rw [← h]; rfl

/-- **The call of a built-in, from a local triple of its semantics** (`ltripleL_call_builtin`
with the steps around the semantics discharged): for a declaration of the module that designates
the built-in `f` (`hd`, `hf`, `hr`), whose static checks pass at the call site (`callOK`), of a
built-in that does not synchronise and reaches no location kind that no block holds (`hs`, `hi`,
`he`: the string and memory built-ins, by `rfl`), with arguments `args` without poison (`hp`) that
the declaration's checks pass unchanged in every state of `Φ` (`hargs`), a total local triple of
the semantics under the built-in's activation (`hx`), from such a state, that returns a value of
`R` and ends in a state `K`-related to the one it started in, a relation the activation's pop
keeps (`hK`), gives the call's: it returns a value of `R` and ends in a state `K`-related to the
caller's `s₀`; no UB, no divergence. Its relations: `MemOnly` (`MemOnly.pop`), `MemTicksOnly` for
a built-in that reads an oracle (`MemTicksOnly.pop`), and those with a fact on the memory. -/
theorem ltripleL_call_builtin_of {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {f : Libc.Fn} (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some f)
    (hr : m.replaces? f = none) {site : FnAttrs} (hok : callOK f dc site = true)
    (hs : (f.maySync || f.effects.inaccessiblemem.covers .read ||
      f.effects.errnomem.covers .read) = false)
    (hi : f.effects.inaccessiblemem = .none) (he : f.effects.errnomem = .none)
    {args : List Val} {tys : List Ty} (Φ : St → Prop) (P Q : LProp) (R : Val → Prop)
    (K : St → St → Prop)
    (hK : ∀ s₀ s, K (pushEnv (envOf d dc args tys site) s₀) s → K s₀ (s.setActs s.acts.tail))
    (hp : Val.hasPoisonList args = false)
    (hargs : ∀ o s, Φ s → (checkArgs "library call argument" Libc.builtinChecks dc.paramAttrs
      args : M (List Val)).run o s = .ret [] (.ok args, s))
    (hx : ∀ s₀, Φ s₀ → LTriple stL
      (Libc.exec cfg m f (envOf d dc args tys site) dc args : M Libc.Res)
      (fun _ s _ r => s = pushEnv (envOf d dc args tys site) s₀ ∧ P r)
      (fun v _ s _ r => ((∃ w, v = .ret w ∧ R w) ∧
        K (pushEnv (envOf d dc args tys site) s₀) s) ∧ Q r)
      (fun _ _ _ _ => False) DivPost.total) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, args, tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ Φ s) ∧ P r)
      (fun v _ s _ r => ((∃ w, v = .ret w ∧ R w) ∧ K s₀ s) ∧ Q r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_builtin hd hf hr
    (A := fun as _ s _ r => (as = args ∧ s = s₀ ∧ Φ s₀) ∧ P r)
    (B := fun _ v _ s _ r => (R v ∧ K s₀ s) ∧ Q r) ?_
    (fun _ _ _ _ _ _ => callOK.pending hok hs _ _ _ _ _) (fun as => ?_) (fun as v => ?_)
  · exact ltripleL_of_run (fun s => s = s₀ ∧ Φ s) (fun as s => as = args ∧ s = s₀ ∧ Φ s₀)
      (fun o s ⟨hs', hΦ⟩ => ⟨_, s, run_prelude (e := envOf d dc args tys site) (hargs o s hΦ) hp
        (callOK.prelude hok _ _ _) (kindExcluded?_of_none _ hi he), rfl, rfl, hs', hs' ▸ hΦ⟩) _ _ _
  · refine (LTriple.pure_pre fun (has : as = args ∧ Φ s₀) => ?_).pre
      fun _ _ _ _ h => ⟨⟨h.1.1, h.1.2.2⟩, h⟩
    obtain ⟨has, hΦ⟩ := has
    subst as
    refine (ltripleL_withLimits_of K (envOf d dc args tys site)
      (Libc.exec cfg m f (envOf d dc args tys site) dc args : M Libc.Res) Libc.Res.endsRun s₀ (hK s₀)
      (B := fun v => ∃ w, v = .ret w ∧ R w) (C := fun _ => True)
      ((hx s₀ hΦ).conseq (fun _ _ _ _ h => h)
        (fun _ _ _ _ _ ⟨⟨hv, hk⟩, hq⟩ => ⟨⟨hv, hk, trivial⟩, hq⟩) (fun _ _ _ _ h => h))
      (fun v ⟨w, hv, _⟩ => by subst hv; rfl)).conseq
      (fun _ _ _ _ ⟨⟨_, hs', _⟩, hr⟩ => ⟨hs', hr⟩)
      (fun _ _ _ _ _ ⟨⟨⟨w, hv, hR⟩, hk, _⟩, hq⟩ => Or.inl ⟨w, hv, ⟨hR, hk⟩, hq⟩)
      (fun _ _ _ _ h => h)
  · exact ltripleL_of_run (fun s => R v ∧ K s₀ s)
      (fun v' s => (∃ w, Ret.ret v' = .ret w ∧ R w) ∧ K s₀ s)
      (fun o s ⟨hv, hs'⟩ => ⟨v, s, run_builtinResult (callOK.result hok _ _ _), rfl,
        ⟨v, rfl, hv⟩, hs'⟩) _ _ _

end

/-! ## The begin of a direct call to a declaration -/

/- A declaration's return attributes, read off the literal module, for the walk. -/
attribute [lspec_pres] Spec.code_retAttrs_decl

/-- **The static checks of a direct call to the declaration `d`**, decided on the literal module
(by `rfl`), as `directOK` for a definition (`IR/Spec/Call.lean`): no unmodelled return attribute,
the call's type is the declaration's, no call-site `initializes`, not a varargs call, the call
site's ABI attributes are the declaration's (`abiMismatch`), no argument the call refuses by its
attributes (`argsRefusal?`), and the call enters no declaration
that may return twice (the call site's `site` or the declaration's `returns_twice`,
`Code.returnsTwice`: `Callee.resolve` refuses that call). A varargs call (`printf`) needs a
version that takes the extra arguments' sources (`varargSources`). -/
def declOK (m : Module) (d : DeclId) (fty : FnTy) (args : List Arg) (ra : ParamAttrs)
    (site : FnAttrs) : Bool :=
  ra.unchecked.isNone && (match m.decls[d]? with | some dc => dc.ty == fty | none => false) &&
    args.all (fun a => a.attrs.initializes.isEmpty) && !fty.varargs &&
    (match m.decls[d]? with
      | some dc => (abiMismatch (args.map (·.attrs)) ra (dc.paramAttrs.map ParamAttrs.valueChecks)
          dc.retAttrs fty.params.length).isNone &&
        (argsRefusal? (dc.paramAttrs.map ParamAttrs.valueChecks) 0 args).isNone &&
        (siteDeadRefusal? (!dc.isEnvFrame) (!dc.isEnvFrame) dc.paramAttrs 0 args).isNone
      | none => false) &&
    !Code.returnsTwice m site (.decl d)

section
variable {w : Who}

/-- **A direct call to a declaration** (a built-in, the C++ runtime or an environment frame): its
arguments checked against the call site's and the declaration's value attributes, then the call
target `.decl d`, its attributes the call's with, under a call-site `noalias` on a declaration the
environment runs, the call's return attributes (`Code.siteAttrs`). The static checks are a side
condition decided on the literal module (`declOK`). -/
@[lspec_pres] theorem Spec.beginCall_decl (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env)
    (d : DeclId) (fty : FnTy) (args : List Arg) (attrs : FnAttrs) (ra : ParamAttrs) (tk : TailKind)
    (md : ValMd) (cc : Option CallConv) (h : declOK m d fty args ra attrs = true)
    (Q : CallTarget ⊕ Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (beginCall cfg m fn ρ ⟨.external d, fty, args, attrs, ra, tk, md, cc⟩)
      (wp (do
          let vs ← evalCallArgs cfg
            (Call.copyCharge ⟨.external d, fty, args, attrs, ra, tk, md, cc⟩ cfg) ρ
            ((m.decls[d]?.map (·.paramAttrs.map ParamAttrs.valueChecks)).getD []) 0 args
          pure (Sum.inl ⟨.decl d, vs, args.map (·.ty), Code.siteAttrs m attrs ra (.decl d)⟩) :
            M (CallTarget ⊕ Val)) Q E) Q E := by
  apply triple_of_eq
  simp only [declOK, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hra, hty⟩, hini⟩, hva⟩, habi⟩, hrt⟩ := h
  have hany : args.any (fun a => !a.attrs.initializes.isEmpty) = false :=
    List.any_eq_false.mpr fun a ha => by simp [List.all_eq_true.mp hini a ha]
  cases hd : m.decls[d]? with
  | none => simp [hd] at hty
  | some dc =>
    simp only [hd, beq_iff_eq] at hty
    simp only [hd, Bool.and_eq_true, Option.isNone_iff_eq_none] at habi
    obtain ⟨⟨habi, hargs⟩, hdead⟩ := habi
    have hdc : (m.decl? d : M Decl) = pure dc := by simp [Module.decl?, hd]
    simp only [beginCall, hra, hany, Callee.resolve, codeTy, Code.paramAttrs, Code.retAttrs,
      hdc, pure_bind, hty, beq_self_eq_true, ↓reduceIte, Option.map_some,
      Option.getD_some, Bool.false_eq_true, hva, habi, abiMismatchReads_none habi, hargs, hrt,
      Code.envDecl, Code.declParams, hd, Bool.true_and, hdead, Option.orElse_none, Option.isSome_none, vaNoteCall, Bool.true_or, Call.targetRefusal?, Call.refusal?,
      bne_self_eq_false, Bool.false_and]

end

end LLVM2Lean.IR.Own
