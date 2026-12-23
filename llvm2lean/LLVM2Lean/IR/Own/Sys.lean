import LLVM2Lean.IR.Own.WithOs
import LLVM2Lean.IR.Own.BuiltinErrno

/-!
# The POSIX entry, over owned memory and owned kernel objects

The contracts of the POSIX entry (`Libc.PosixFn`, `IR/Sem/Sys/Posix.lean`) as local triples
through the pair of the memory and the OS state (`stOsL`, `IR/Spec/MemModel/OS.lean`), whose
memory model is the product of LLVM's memory and FVM's OS model (one block per kernel object,
its one cell the object's contents; fvm docs: operating system, "The OS state as a memory").

* **The points-to of a kernel object** `osPt k p c`: the cell of object `k` at permission `p`,
  holding contents `c`, on the product's second side (`.inr`). The descriptor table
  (`fdTable p slots`) is the table's cell with its slots, at a fraction for a lookup and whole for
  a change; its count of sharing threads is at most one, as on the main thread alone.
* **A call spans steps.** The kernel's table runs one critical section per step of the calling
  thread, and a call that goes on keeps its next phase in its environment frame (`EnvFrame.sys`)
  for the frame's next step (`Libc.Res.next`, `builtinK`). `ltripleO_frame_posix` is the rule of
  one step of a built-in's frame, through any lens, whose semantics may go on: from a triple of
  each later step's frame loop (`frameLoop`), the frame's. `ltripleO_call_posix` is the rule of
  the call, the first step's. A contract chains its sections, one rule per section.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst
open scoped FVM.Memory.Product

/-! ## Steps through any lens -/

section Lens

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {L : Lens St μ}

/-- **Reading the state**, as a local triple through any lens: the precondition holds on, the
value read is the state. -/
theorem ltripleG_get (P : SAssn Blk Loc Cell Info St Event)
    (QE : SEAssn Blk Loc Cell Info Outcome St Event) (D : DivPost Event) :
    LTriple L (get : M St) P (fun v o s hi r => v = s ∧ P o s hi r) QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, hown⟩ => ?_⟩
  rw [wp_eq, run_get]
  show Wf (L.get s) ∧ own (R ∗ fun r => s = s ∧ P o s (hi ++ []) r) (L.get s)
  rw [List.append_nil]
  exact ⟨hwf, own_mono (sep_mono fun _ h => ⟨rfl, h⟩) hown⟩

/-- **A step whose run is known and leaves the lens's part alone**, as a local triple through
any lens: from a state of `P`, it returns `a` without an event in a state of `Q a` with the same
part; any owned frame passes, and no error. -/
theorem ltripleG_of_run {α : Type} {x : M α} (P : St → Prop) (Q : α → St → Prop)
    (h : ∀ o s, P s → ∃ a s', x.run o s = .ret [] (.ok a, s') ∧ L.get s' = L.get s ∧ Q a s')
    (F : MProp Blk Loc Cell Info) (QE : SEAssn Blk Loc Cell Info Outcome St Event)
    (D : DivPost Event) :
    LTriple L x (fun _ s _ r => P s ∧ F r) (fun v _ s _ r => Q v s ∧ F r) QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hP, hF⟩ => ?_⟩
  obtain ⟨a, s', hx, hm, hQ⟩ := h o s hP
  rw [wp_eq, hx]
  show Wf (L.get s') ∧ own _ (L.get s')
  rw [hm]
  exact ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hQ, hF⟩

end Lens

/-! ## The frame loop of a built-in -/

section Frame
variable [Who]

/-- **The rest of a call from environment frame `e`**: the frame loop of the machine, from `e`
(`iter (bigStep …)`), each call inside by `Module.call`. -/
def frameLoop (cfg : SemCfg) (m : Module) (e : EnvFrame) : M Ret :=
  iter (bigStep (sem cfg m) (Module.call cfg m)) (.env e)

end Frame

section Steps
variable {w : Who}

/-- **A call of a declaration is its frame loop**, from the frame the call sets up (`envOf`). -/
theorem call_eq_frameLoop (cfg : SemCfg) (m : Module) {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (args : List Val) (tys : List Ty) (site : FnAttrs) :
    Module.call cfg m ⟨.decl d, args, tys, site⟩ =
      frameLoop cfg m (envOf d dc args tys site) := by
  have hdecl : (m.decl? d : M Decl) = pure dc := by simp [Module.decl?, hd]
  rw [Module.call, callBig_unfold]
  show init cfg m ⟨.decl d, args, tys, site⟩ >>= _ = _
  simp only [init, hdecl, pure_bind]
  rfl

/-- **One step of a built-in's frame, as its parts**: for a frame `e` outside exit processing
that has not stepped silently (`e.started`), of a declaration that designates the built-in `f`
whose default form calls no function the module defines, the frame loop is the built-in's checks
(`Libc.prelude`), the activations it starts under, its semantics under its own limits
(`withLimits`), then the frame's end (`builtinK`), whose `Libc.Res.next c` is the frame loop
from the frame that keeps phase `c` (`builtinK_next`). -/
theorem frameLoop_builtin_steps (cfg : SemCfg) (m : Module) {e : EnvFrame} {dc : Decl}
    {f : Libc.Fn} (hex : e.exit = none) (hst : e.started = false)
    (hd : m.decls[e.decl]? = some dc) (hf : dc.builtin? = some f) (hr : m.replaces? f = none) :
    frameLoop cfg m e =
      (Libc.prelude f e dc >>= fun as =>
        get >>= fun s =>
        withLimits e (Libc.exec cfg m f e dc as) Libc.Res.endsRun >>=
        builtinK cfg m e dc as (Libc.pending f e dc s.acts m)) := by
  have hdecl : (m.decl? e.decl : M Decl) = pure dc := by simp [Module.decl?, hd]
  rw [frameLoop, iter_unfold]
  simp only [bigStep]
  rw [show (sem cfg m).fstep (.env e) = (envStep cfg m e : M StepRes) from rfl]
  simp only [envStep, hex, hdecl, pure_bind, hf, hst, hr, bind_assoc, Bool.false_eq_true,
    ↓reduceIte]
  congr 1; funext as; congr 1; funext s; congr 1; funext r
  generalize Libc.pending f _ dc s.acts m = pend
  cases r <;> cases pend <;> simp [builtinK, raisePending, Module.call, hex, hst]

/-- **A frame that goes on** runs its frame loop from the frame that keeps the next phase. -/
theorem builtinK_next (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (as : List Val)
    (pend : Option String) (c : OS.Linux.Call Val) :
    builtinK cfg m e dc as pend (.next c) =
      (raisePending pend >>= fun _ => frameLoop cfg m { e with sys := some c }) := by
  simp only [builtinK, pure_bind, bigK_inl, kont_inl, frameLoop]

end Steps

/-! ## The rule of a step that may go on -/

section Rule
variable {w : Who} {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {L : Lens St μ}

/-- **One step of a built-in's frame, as a local triple through any lens**, when its semantics
may go on: from local triples of its checks (`Libc.prelude`), of its semantics under its limits
(which returns a value, `Res.ret`, goes on with phase `c`, `Res.next`, or traps, which `QE` must
allow), of its result's checks (`builtinResult`), and of the frame loop from each frame that keeps
a phase it goes on with (`hN`), with no `unsupported` answer (`Libc.pending`) in the states its
checks end in, the frame loop's. `exit` and a call that never returns are not covered. -/
theorem ltripleO_frame_posix {cfg : SemCfg} {m : Module} {e : EnvFrame} {dc : Decl}
    {f : Libc.Fn} (hex : e.exit = none) (hst : e.started = false)
    (hd : m.decls[e.decl]? = some dc) (hf : dc.builtin? = some f) (hr : m.replaces? f = none)
    {P : SAssn Blk Loc Cell Info St Event}
    {A : List Val → SAssn Blk Loc Cell Info St Event}
    {B : List Val → Val → SAssn Blk Loc Cell Info St Event}
    {N : OS.Linux.Call Val → SAssn Blk Loc Cell Info St Event}
    {Q : Ret → SAssn Blk Loc Cell Info St Event}
    {QE : SEAssn Blk Loc Cell Info Outcome St Event} {D : DivPost Event}
    (hP : LTriple L (Libc.prelude f e dc : M (List Val)) P A QE D)
    (hpend : ∀ as o s h res, A as o s h res → Libc.pending f e dc s.acts m = none)
    (hX : ∀ as, LTriple L (withLimits e (Libc.exec cfg m f e dc as) Libc.Res.endsRun :
        M Libc.Res) (A as)
        (fun r o s h res => (∃ v, r = .ret v ∧ B as v o s h res) ∨
          (∃ c, r = .next c ∧ N c o s h res) ∨ (r = .trap ∧ QE .trap s h res))
        QE D)
    (hR : ∀ as v, LTriple L (builtinResult e dc as v : M Val) (B as v) (fun v => Q (.ret v))
        QE D)
    (hN : ∀ c, LTriple L (frameLoop cfg m { e with sys := some c }) (N c) Q QE D) :
    LTriple L (frameLoop cfg m e) P Q QE D := by
  rw [frameLoop_builtin_steps cfg m hex hst hd hf hr]
  refine LTriple.bind hP fun as => LTriple.bind (ltripleG_get (A as) QE D) fun s₀ => ?_
  by_cases hp : Libc.pending f e dc s₀.acts m = none
  · rw [hp]
    refine LTriple.bind ((hX as).pre fun _ _ _ _ h => h.2) fun r => ?_
    cases r with
    | ret v =>
      simp only [builtinK, raisePending, pure_bind]
      refine (LTriple.bind (hR as v) fun v' => LTriple.pure (Ret.ret v')).pre ?_
      rintro o s h res (⟨v', hv, hB⟩ | ⟨c, hc, -⟩ | ⟨hv, -⟩)
      · cases hv
        exact hB
      · cases hc
      · cases hv
    | next c =>
      rw [builtinK_next]
      simp only [raisePending, pure_bind]
      refine (hN c).pre ?_
      rintro o s h res (⟨v', hv, -⟩ | ⟨c', hc, hN'⟩ | ⟨hv, -⟩)
      · cases hv
      · cases hc
        exact hN'
      · cases hv
    | exit c =>
      exact LTriple.of_false fun _ _ _ _ h => by
        rcases h with ⟨_, hv, _⟩ | ⟨_, hv, _⟩ | ⟨hv, _⟩ <;> cases hv
    | hang =>
      exact LTriple.of_false fun _ _ _ _ h => by
        rcases h with ⟨_, hv, _⟩ | ⟨_, hv, _⟩ | ⟨hv, _⟩ <;> cases hv
    | trap =>
      simp only [builtinK, raisePending, pure_bind]
      exact LTriple.throw _ fun _ _ _ _ h => by
        rcases h with ⟨_, hv, _⟩ | ⟨_, hv, _⟩ | ⟨-, hq⟩
        · cases hv
        · cases hv
        · exact hq
  · exact LTriple.of_false fun o s h res ⟨hs, hA⟩ =>
      hp (by subst hs; exact hpend as o _ h res hA)

/-- **The call of a built-in whose semantics may go on, as a local triple through any lens**: the
first step's rule (`ltripleO_frame_posix`) on the frame the call sets up (`envOf`). -/
theorem ltripleO_call_posix {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl} {f : Libc.Fn}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some f) (hr : m.replaces? f = none)
    {args : List Val} {tys : List Ty} {site : FnAttrs}
    {P : SAssn Blk Loc Cell Info St Event}
    {A : List Val → SAssn Blk Loc Cell Info St Event}
    {B : List Val → Val → SAssn Blk Loc Cell Info St Event}
    {N : OS.Linux.Call Val → SAssn Blk Loc Cell Info St Event}
    {Q : Ret → SAssn Blk Loc Cell Info St Event}
    {QE : SEAssn Blk Loc Cell Info Outcome St Event} {D : DivPost Event}
    (hP : LTriple L (Libc.prelude f (envOf d dc args tys site) dc : M (List Val)) P A QE D)
    (hpend : ∀ as o s h res, A as o s h res →
      Libc.pending f (envOf d dc args tys site) dc s.acts m = none)
    (hX : ∀ as, LTriple L (withLimits (envOf d dc args tys site)
        (Libc.exec cfg m f (envOf d dc args tys site) dc as) Libc.Res.endsRun : M Libc.Res)
        (A as)
        (fun r o s h res => (∃ v, r = .ret v ∧ B as v o s h res) ∨
          (∃ c, r = .next c ∧ N c o s h res) ∨ (r = .trap ∧ QE .trap s h res))
        QE D)
    (hR : ∀ as v, LTriple L (builtinResult (envOf d dc args tys site) dc as v : M Val)
        (B as v) (fun v => Q (.ret v)) QE D)
    (hN : ∀ c, LTriple L (frameLoop cfg m { envOf d dc args tys site with sys := some c })
        (N c) Q QE D) :
    LTriple L (Module.call cfg m ⟨.decl d, args, tys, site⟩) P Q QE D := by
  rw [call_eq_frameLoop cfg m hd]
  exact ltripleO_frame_posix rfl rfl hd hf hr hP hpend hX hR hN

end Rule

/-! ## Kernel objects as owned resources -/

/-- The assertions of the pair of the memory and the OS state (`stOsL`). -/
abbrev OProp := MProp (BlockId ⊕ OS.Key) ((BlockId × Nat) ⊕ OS.Key)
  (Option Byte ⊕ OS.Contents PosixExt) (Live ⊕ OS.Life)

/-- **The points-to of a kernel object** (OS-model §6): the cell of object `k` at permission `p`,
holding contents `c`, on the OS side of the pair. -/
def osPt (k : OS.Key) (p : Perm) (c : OS.Contents PosixExt) : OProp :=
  cellPt (.inr k) p (.inr c)

/-- **The descriptor table at permission `p`**, with slots `slots`: the table's cell, its count
of sharing threads at most one (the main thread alone; a lookup reads it), its words' versions
any. A fraction lets a call look a descriptor up; `close` needs it whole. -/
def fdTable (p : Perm) (slots : List OS.Slot) : OProp := fun r =>
  ∃ c : OS.Contents PosixExt, c.object = .table slots ∧ c.counters .tableSharers ≤ 1 ∧
    osPt .table p c r

/-- **An open file description at permission `p`**: description `d`'s cell, its fields `e`, its
words' versions and counters any. A fraction lets a call read it; `close` needs it whole. -/
def descPt (p : Perm) (d : Nat) (e : OS.Description) : OProp := fun r =>
  ∃ c : OS.Contents PosixExt, c.object = .description e ∧ osPt (.description d) p c r

/-- **The record of a kernel object** at permission `p`: its life `l` (open, or closed for good),
on the OS side of the pair. -/
def osRec (k : OS.Key) (p : Perm) (l : OS.Life) : OProp := recPt (.inr k) p (.inr l)

/-- **An owned kernel object's cell is the state's**: from ownership of `osPt k p c` in the pair's
view of a state, the OS state's cell of `k` is `c`. -/
theorem osPt_contents {s : St} {R F : OProp} {k : OS.Key} {p : Perm} {c : OS.Contents PosixExt}
    (h : own (R ∗ (osPt k p c ∗ F)) (stOsL.get s)) : s.os.contents? k = some c := by
  obtain ⟨b, ctx, hj, r₁, r₂, hr, -, a₁, a₂, ha, hpt, -⟩ := h
  obtain ⟨ctx', hv⟩ := ViewPart.of_join ha (ViewPart.split hr hj.viewPart).2
  have hc := Res.cell_of_join hv hpt.1
  change (s.os.contents? k).map Sum.inr = some (Sum.inr c) at hc
  simpa using hc

/-! ## Steps through the pair -/

/-- The pair reads the memory and the OS state. -/
theorem stOsL_get (s : St) : stOsL.get s = (s.mem, s.os) := rfl

section Pair
variable [Who]

omit [Who] in
/-- **A step whose run is known and leaves the memory and the OS state alone**, as a local triple
through the pair (`ltripleG_of_run`). -/
theorem ltripleO_of_run {α : Type} {x : M α} (P : St → Prop) (Q : α → St → Prop)
    (h : ∀ o s, P s → ∃ a s', x.run o s = .ret [] (.ok a, s') ∧ s'.mem = s.mem ∧ s'.os = s.os ∧
      Q a s')
    (F : OProp) (QE : SEAssn (BlockId ⊕ OS.Key) ((BlockId × Nat) ⊕ OS.Key)
      (Option Byte ⊕ OS.Contents PosixExt) (Live ⊕ OS.Life) Outcome St Event)
    (D : DivPost Event) :
    LTriple stOsL x (fun _ s _ r => P s ∧ F r) (fun v _ s _ r => Q v s ∧ F r) QE D :=
  ltripleG_of_run P Q (fun o s hs => by
    obtain ⟨a, s', hx, hm, ho, hq⟩ := h o s hs
    exact ⟨a, s', hx, by rw [stOsL_get, stOsL_get, hm, ho], hq⟩) F QE D

/-- **A step under the built-in's limits** (`withLimits`), through the pair, for any relation `K`
the activation's pop carries over (`hK`), as `ltripleL_withLimits_of` through the memory. -/
theorem ltripleO_withLimits_of {α : Type} (K : St → St → Prop) (e : EnvFrame) (x : M α)
    (stays : α → Bool) (s₀ : St)
    (hK : ∀ s, K (pushEnv e s₀) s → K s₀ (s.setActs s.acts.tail))
    {F : OProp} {B : α → Prop} {F' : α → OProp}
    {QE : SEAssn (BlockId ⊕ OS.Key) ((BlockId × Nat) ⊕ OS.Key)
      (Option Byte ⊕ OS.Contents PosixExt) (Live ⊕ OS.Life) Outcome St Event}
    {D : DivPost Event}
    (hx : LTriple stOsL x (fun _ s _ r => s = pushEnv e s₀ ∧ F r)
      (fun v _ s _ r => (B v ∧ K (pushEnv e s₀) s) ∧ F' v r) QE D)
    (hst : ∀ v, B v → stays v = false) :
    LTriple stOsL (withLimits e x stays) (fun _ s _ r => s = s₀ ∧ F r)
      (fun v _ s _ r => (B v ∧ K s₀ s) ∧ F' v r) QE D := by
  unfold withLimits
  refine LTriple.bind (ltripleO_of_run (fun s => s = s₀)
    (fun mark s => mark = s₀.mem.blocks.size ∧ s = s₀) (fun o s hs => ⟨s.mem.blocks.size, s,
      by rfl, rfl, rfl, by subst hs; exact ⟨rfl, rfl⟩⟩) F QE D) fun mark => ?_
  refine LTriple.bind (ltripleO_of_run (fun s => mark = s₀.mem.blocks.size ∧ s = s₀)
    (fun _ s => s = pushEnv e s₀) (fun o s ⟨hm, hs⟩ =>
      ⟨(), s.setActs (e.attrs.envAct mark :: s.acts), rfl, rfl, rfl, by subst hs hm; rfl⟩) F QE D)
    fun _ => ?_
  refine LTriple.bind hx fun v => ?_
  refine LTriple.bind (ltripleO_of_run (fun s => B v ∧ K (pushEnv e s₀) s)
    (fun _ s => B v ∧ K s₀ s) (fun o s ⟨hB, hM⟩ => ?_) (F' v) QE D)
    fun _ => ?_
  · refine ⟨(), s.setActs s.acts.tail, ?_, rfl, rfl, hB, hK s hM⟩
    simp only [exitLimits, hst v hB, Bool.false_eq_true, ↓reduceIte, access_actExit_mem,
      pure_bind]
    rfl
  · exact LTriple.pure (L := stOsL) (Q := fun v _ s _ r => (B v ∧ K s₀ s) ∧ F' v r) v

end Pair

/-! ## A POSIX call's static facts -/

/-- **What a contract of a POSIX entry takes of its call and its caller's state `s₀`**: the
declaration designates the entry `op` (`decl`, `builtin`) with no replacement in the module;
its static checks pass (`preludeOK`, `resultOK`); the arguments pass their checks unchanged in
every state with the caller's memory and activations, none poison; no live activation excludes a
location kind the entry reaches; no `unsupported` answer (`Libc.pending`); the thread is the main
thread outside any launch (`Sys.mainOnly`); the OS state has started. -/
structure PosixCall [Who] (m : Module) (d : DeclId) (dc : Decl) (op : Libc.PosixFn)
    (args : List Val) (tys : List Ty) (site : FnAttrs) (s₀ : St) : Prop where
  decl : m.decls[d]? = some dc
  builtin : dc.builtin? = some (.posix op)
  replaces : m.replaces? (.posix op) = none
  prelude : preludeOK (.posix op) (envOf d dc args tys site) dc = true
  result : resultOK (envOf d dc args tys site) dc = true
  checked : ∀ o (s : St), s.mem = s₀.mem → s.acts = s₀.acts →
    (checkArgs "library call argument" Libc.builtinChecks dc.paramAttrs args :
      M (List Val)).run o s = .ret [] (.ok args, s)
  poison : Val.hasPoisonList args = false
  kinds : kindExcluded? s₀.acts (Libc.Fn.posix op).effects = none
  pending : Libc.pending (.posix op) (envOf d dc args tys site) dc s₀.acts m = none
  main : Sys.mainOnly ‹Who› = true
  started : s₀.os.started = true

/-- **What a POSIX call keeps of its caller's state `s₀`** in the state `s` it returns in: the
activations, the addresses the built-ins read (`errno`'s), the memory's global part, and the OS
state started. A contract's postcondition states it, so that the next call's `PosixCall` follows. -/
def PosixKept (s₀ s : St) : Prop :=
  s.acts = s₀.acts ∧ s.addrs = s₀.addrs ∧ globOf s.mem = globOf s₀.mem ∧ s.os.started = true

/-! ## A descriptor that names no description -/

section Lookup
variable [Who]

/-- **The lookup of a descriptor that names no description fails with `EBADF`**, in one section:
with slot `k` free, the section reads the table's words, takes no reference (whatever the count of
sharing threads), changes no state and emits nothing. -/
theorem run_runSection_lookup_free (cfg : SemCfg) (k : Nat)
    (op : OS.Linux.DescriptorCall Val) (o : Orc) (s : St) (hk : s.os.slotAt k = .free) :
    (Sys.runSection cfg (.descriptor (.lookup k op)) : M Sys.Ret).run o s =
      .ret [] (.ok (.done (.error ⟨OS.Linux.X86_64.ErrorNumber.EBADF⟩)), s) := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq ‹Who› r : M β) = osReqPlain r :=
    fun _ => rfl
  have hos : s.setOs s.os = s := by cases s; rfl
  have hslot : s.os.wordValue (.slot k) = 0 := by simp [OS.State.wordValue, hk]
  simp [Sys.runSection, OS.OSOps.run, Sys.osOps, hreq, osReqPlain, OS.Linux.Table.spec,
    OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Descriptor.sectionOf,
    OS.Linux.Descriptor.lookup, OS.Spec.mapResult, OS.OSOps.lockAll, OS.OSOps.peekAll,
    OS.OSOps.putAll, OS.OSOps.unlockAll, OS.OSOps.emitAll, Sys.answer, SemM.run_bind, hslot,
    OS.slotDescription, OS.give, OS.Spec.writes, OS.Linux.Next.fail, OS.Linux.Next.map,
    OS.State.bumpAll, OS.Outcome.mapResult]
  rw [map_eq_pure_bind, SemM.run_bind, run_modify]
  simp [hos]

end Lookup

/-! ## Calls in sequence

A contract's post gives the next call's facts at the state it returns in: the static ones and those
of the activations it keeps (`PosixKept`), the right to store `errno`, and the argument checks when
they read no memory. -/

/-- **`PosixKept` composes**: what two calls in sequence keep of the first one's caller state. -/
theorem PosixKept.trans {s₀ s₁ s₂ : St} (h₁ : PosixKept s₀ s₁) (h₂ : PosixKept s₁ s₂) :
    PosixKept s₀ s₂ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2⟩

/-- **A call's facts hold in a state its caller's activations reach**: from `PosixCall` at `s₀`,
at a state `s` that keeps `s₀`'s activations and started OS state (`PosixKept`), when the
arguments' checks pass in every state with `s₀`'s activations, whatever the memory (`hchk`). -/
theorem PosixCall.kept [Who] {m : Module} {d : DeclId} {dc : Decl} {op : Libc.PosixFn}
    {args : List Val} {tys : List Ty} {site : FnAttrs} {s₀ s : St}
    (h : PosixCall m d dc op args tys site s₀)
    (hchk : ∀ o (t : St), t.acts = s₀.acts →
      (checkArgs "library call argument" Libc.builtinChecks dc.paramAttrs args :
        M (List Val)).run o t = .ret [] (.ok args, t))
    (hk : PosixKept s₀ s) : PosixCall m d dc op args tys site s :=
  ⟨h.decl, h.builtin, h.replaces, h.prelude, h.result,
    fun o t _ ha => hchk o t (ha.trans hk.1), h.poison, by rw [hk.1]; exact h.kinds,
    by rw [hk.1]; exact h.pending, h.main, hk.2.2.2⟩

/-- **The right to store `errno` depends on the activations only**: a call's `memory(...)` and the
live activations' leave `errno` writable at `s` when they do at `s₀`, `s₀`'s activations kept. -/
theorem errnoW_pushEnv {e : EnvFrame} {s₀ s : St} (ha : s.acts = s₀.acts)
    (h : (e.attrs.mem.errnomem.excludes .write ||
      (pushEnv e s₀).acts.any (·.errnomem.excludes .write)) = false) :
    (e.attrs.mem.errnomem.excludes .write ||
      (pushEnv e s).acts.any (·.errnomem.excludes .write)) = false := by
  have h0 : (e.attrs.envAct s.mem.blocks.size).errnomem =
      (e.attrs.envAct s₀.mem.blocks.size).errnomem := rfl
  have h' : (e.attrs.mem.errnomem.excludes .write || List.any
      (e.attrs.envAct s₀.mem.blocks.size :: s₀.acts) (·.errnomem.excludes .write)) = false := h
  show (_ || List.any (e.attrs.envAct s.mem.blocks.size :: s.acts) _) = false
  rw [ha, List.any_cons, h0]
  rwa [List.any_cons] at h'

/-- **No live `noalias` parameter sees `errno`'s block** when no activation has one on block `b`,
whatever the tagging flag: the condition a call's `errno` store reads (`Libc.errnoUnaliased`), at
the state with the call's activation pushed. -/
theorem errnoUnaliased_of_acts {e : EnvFrame} {s : St} {b : BlockId}
    (h : s.acts.all (fun a => a.params.all fun pr => !(pr.noalias && pr.blk == b)) = true) :
    Libc.errnoUnaliased (pushEnv e s) b = true := by
  have hp : (e.attrs.envAct s.mem.blocks.size).params = [] := rfl
  show (!s.tagged || List.all (e.attrs.envAct s.mem.blocks.size :: s.acts) _) = true
  simp only [List.all_cons, hp, List.all_nil, h, Bool.and_self, Bool.or_true]

end LLVM2Lean.IR.Own
