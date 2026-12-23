import LLVM2Lean.IR.Concurrency.Safety
import LLVM2Lean.IR.Concurrency.Bind.LogShape
import FVM.Libraries.Concurrency.Pool.Automaton

/-!
# What a move appends, as the automata of `NoLocUnsup` and `NoXViol` read it

(docs: memory model and atomic orderings, "The heaps the semantics runs over")

The automata of `Bind/ThreadWalk/Auto.lean` read a thread's labels, and every one of them stays
on a label that marks nothing and names no content byte (`LView.misc`: a liveness or record byte,
an observation, a fence that is no window's or parameter's or root's mark). So what a move must be
known to emit is its **signature**: the views of its labels with the `misc` ones dropped
(`movSig`). This module states, for every control a thread of the guessing heap can be at in the
fragment of the case studies, which signatures its moves have (`MoveSig`): a move that ends
without a fault has one of them, a faulting one a prefix of one of them (a throw stops the step's
operations). The statements hold over every run, failed ones included, with no hypothesis on a
value or on the memory's contents: the views of an access are its bytes, its mode and its group,
which the operand's pointer and the thread's count of groups fix, not the bytes read.

What a move emits, from a control:

* a frame at `load`, `store` or `atomicrmw` through a pointer `q` (a global's or a register's):
  the bytes of the access at its mode, all in the group after the liveness read's
  (`grpOf (Tid.enc i) (grp + 1)`, the liveness read taking `grp`); a faulting `atomicrmw` may have
  read them at its failure mode instead;
* a frame at `alloca`, `bin`, `icmp`, `br`, `condBr`, or a call: nothing;
* a machine about to enter a defined function `f`: its window's entry `winIn (nwin + 1) f`;
* a frame at `ret`: its window's exit `winOut w`, `w` the top of the thread part's `fwins`, when
  it is not `0` (a declaration's activation pushes `0`);
* a returning machine (`.ret`), a thread's end: nothing;
* `pthread_create` at its environment frame: nothing (the call fails), or the spawn of the child
  `th.next`; the answer after it: the store of the child's id (`created`), or nothing or that
  store of an unspecified value (`failed`);
* `pthread_join`: nothing at the call (it blocks), the join at the wake-up, at the answer nothing
  or the store of the result through a non-null second argument;
* `printf`: nothing (over the guessing heap it is `unsupported`, `Libc/Stdio.lean`);
* the set-up (`TCtlG.init`): plain stores only;
* every control, when no activation and no window is rooted: no parameter mark and no rooted
  window's exit (`moves_noParMark`, `Bind/ThreadWalk/ViewsAll.lean`; that no move roots one is
  `noRoot_keep`, `Bind/ThreadWalk/Mark.lean`). Root marks (`rootOfLoc`) view as `misc`: a loaded
  pointer may carry roots, and no automaton reads them.

The step's end is read beside the views through `StepSigQ` and `moveSigQ_of_step` (the control
facts are `Bind/ThreadWalk/Ctl.lean`'s). In a module of the fragment (`Module.SumFrag`, decided),
every well-formed control is one the per-kind lemmas cover (`ctlKind_of_wf`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR

/-- **A parameter or argument the fragment covers**: no `byval` copy, no `writable` store-back
(the other attributes are checks that read records or liveness bytes, or a poison check such as
`noundef`: a failing one faults, its views a prefix). -/
def ParamAttrs.inFrag (a : ParamAttrs) : Bool := a.byval.isNone && !a.writable

/-- **A call the fragment covers**: a direct call of a defined function or of a declaration, not a
tail call, whose arguments are in the fragment (`ParamAttrs.inFrag`; clang's `noundef` included). -/
def Call.inFrag (c : Call) : Bool :=
  (match c.callee with
    | .defined _ | .external _ => true
    | _ => false) && c.args.all (fun a => a.attrs.inFrag) && c.tail == .none

/-- **An instruction the fragment covers**: a non-volatile `load`, `store` or `atomicrmw` of at most
`2 ^ 64` bytes, an `alloca`, an integer `bin` or `icmp`, a call `Call.inFrag` admits. -/
def Inst.inFrag : Inst → Bool
  | .load t _ _ vol _ _ _ => !vol && decide (t.storeSize ≤ 2 ^ 64)
  | .store t _ _ _ vol _ _ => !vol && decide (t.storeSize ≤ 2 ^ 64)
  | .atomicrmw _ t _ _ _ vol _ _ => !vol && decide (t.storeSize ≤ 2 ^ 64)
  | .alloca .. | .bin .. | .icmp .. => true
  | .call c => c.inFrag
  | _ => false

/-- **A terminator the fragment covers**: `br`, a conditional `br`, `ret`. -/
def Term.inFrag : Term → Bool
  | .br _ | .condBr .. | .ret _ => true
  | _ => false

/-- **A declaration the fragment covers**: `pthread_create`, `pthread_join`, `pthread_exit`, or
`printf` (which is `unsupported` over the guessing heap). -/
def Decl.inFrag (dc : Decl) : Bool :=
  match dc.threadFn? with
  | some .create | some .join | some .exit => true
  | some _ => false
  | none => dc.builtin? == some .printf

/-- **The fragment the per-move views cover** (the case studies' instruction kinds): every defined
function takes no variadic arguments, its parameters are in the fragment (`ParamAttrs.inFrag`) and
so are its instructions and terminators (`Inst.inFrag`, `Term.inFrag`); every declaration is
(`Decl.inFrag`), with its parameters. Written over lists so that `decide` evaluates it. -/
def Module.SumFrag (m : Module) : Bool :=
  m.funcs.toList.all (fun fn => !fn.ty.varargs && fn.paramAttrs.all ParamAttrs.inFrag &&
    fn.blocks.toList.all fun b => b.insts.all Inst.inFrag && b.term.inFrag) &&
  m.decls.toList.all (fun dc => dc.inFrag && dc.paramAttrs.all ParamAttrs.inFrag)

/-- **No `errno` object of the start link's**: no global is named `Start.errnoName`, so module
initialisation records no `errno` block (`Start.errnoAddr`, `Addrs.errno`), and no thread's
`addrs.errno` is ever set: a spawned thread starts at its start routine's call, with no set-up of
its own (`threadCall`, `initStep`), and its end releases nothing (`errnoEnd`). A module the start
link has not seen meets it. Written over lists so that `decide` evaluates it. -/
def Module.noErrnoObj (m : Module) : Bool :=
  m.globals.toList.all (·.name != Start.errnoName)

/-- **No C library single-thread flag**: no global is named `__libc_single_threaded`
(`Start.singleThreadedName`), so that `pthread_create` never clears it (`singleFirst?`) and a
create step fails or spawns. Written over lists so that `decide` evaluates it. -/
def Module.noSingleFlag (m : Module) : Bool :=
  m.globals.toList.all (·.name != Start.singleThreadedName)

/-- Without the link's `errno` object, module initialisation records no `errno` block. -/
theorem Module.errnoAddr_none {m : Module} (h : m.noErrnoObj = true) (g : Array Ptr) :
    Start.errnoAddr m g = none := by
  have hn : m.globals.findIdx? (·.name == Start.errnoName) = none := by
    rw [Array.findIdx?_eq_none_iff]
    intro x hx
    simpa using List.all_eq_true.mp h x (by simpa using hx)
  simp [Start.errnoAddr, hn]

/-- Without the single-thread flag, `pthread_create` finds no flag to clear. -/
theorem Module.singleThreadedAt_none {m : Module} (h : m.noSingleFlag = true) (a : Addrs) :
    singleThreadedAt? m a = none := by
  have hn : m.globals.findIdx? (·.name == Start.singleThreadedName) = none := by
    rw [Array.findIdx?_eq_none_iff]
    intro x hx
    simpa using List.all_eq_true.mp h x (by simpa using hx)
  simp [singleThreadedAt?, hn]

/-- **Without the single-thread flag, `pthread_create` clears nothing**: its look at the flag
(`singleFirst?`) finds none and leaves the state as it was. -/
theorem Module.singleFirst_bind {H α : Type} [LShared H] [Who] {m : Module}
    (h : m.noSingleFlag = true) (f : Option Ptr → MG H α) :
    (singleFirst? (H := H) m >>= f) = f none :=
  SemM.ext fun o s => by
    rcases s.spawned <;>
      simp [singleFirst?, SemM.run_bind, SemM.run_get, Module.singleThreadedAt_none h]

/-- Without the single-thread flag, `pthread_create`'s look at it answers no flag. -/
theorem Module.singleFirst_ret {H : Type} [LShared H] [Who] {m : Module}
    (h : m.noSingleFlag = true) {o : Orc} {s s' : StG H} {l : List Event} {r : Option Ptr}
    (hr : (singleFirst? (H := H) m).run o s = .ret l (.ok r, s')) : r = none := by
  rw [← bind_pure (singleFirst? (H := H) m), Module.singleFirst_bind h] at hr
  cases hr; rfl

end LLVM2Lean.IR

namespace LLVM2Lean.IR.ThreadWalk

/-! ## The program, the start, the judge -/

abbrev Pg (pick : Pick) (m : Module) := tprogG (H := GMem pick) {} m
abbrev K0 (pick : Pick) (m : Module) (f : FnId) (args : List Val) :=
  gThreadsInit pick (entrySetup m f args) m.spawns
abbrev JU (pick : Pick) (m : Module) (po : POrc) :=
  Judge.ubAlways Binding.notWrite Binding.notAccess (Pg pick m) po
abbrev ThrG (pick : Pick) := Thr (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-! ## Views -/

/-- **A label as the four automata read it.** -/
inductive LView where
  /-- a liveness or record byte (`≥ recBase`), an observation, a fence that marks nothing or
  marks a root (`rootOfLoc`: no automaton reads root marks; a loaded pointer may carry roots) -/
  | misc
  /-- a content byte (`< recBase`): its byte, whether it writes, an update, the mode, the group -/
  | content (c : ByteLoc) (wr upd : Bool) (md : AccMode) (g : Nat)
  /-- a defined function's window entry or exit -/
  | winIn (w : Nat) (f : FnId)
  | winOut (w : Nat)
  /-- a rooted window's entry or exit, a parameter mark (the marks `NoXViol` judges) -/
  | xmark
  /-- a spawn, a join -/
  | spawn (u : Nat)
  | join (u : Nat)

/-- Whether a view is `misc`. -/
def LView.isMisc : LView → Bool
  | .misc => true
  | _ => false

/-- **The view of a label.** -/
def LView.of : BLab O → LView
  | .rd md c _ => if c.2 < recBase then .content c false false md.md md.grp else .misc
  | .wr md c _ => if c.2 < recBase then .content c true false md.md md.grp else .misc
  | .upd md c _ _ => if c.2 < recBase then .content c true true md.md md.grp else .misc
  | .fence md => match fnWinEntryOfLoc md.md md.acc, fnWinExitOfLoc md.md md.acc with
    | some (w, f), _ => .winIn w f
    | none, some w => .winOut w
    | none, none =>
      if (parOfLoc md.md md.acc).isSome || (winEntryOfLoc md.md md.acc).isSome ||
          (winExitOfLoc md.md md.acc).isSome
      then .xmark else .misc
  | .spawn u _ => .spawn u
  | .join u => .join u
  | _ => .misc

/-- The labels of a move's events. -/
def movLabs (l : List (Ev Event BAcc)) : List (BLab O) :=
  (l.map Prod.snd).filterMap (llvmBinding sm race obs).plab

/-- **A move's signature**: the views of its labels, the `misc` ones dropped. -/
def movSig (l : List (Ev Event BAcc)) : List LView :=
  ((movLabs sm race obs l).map LView.of).filter fun v => !v.isMisc

/-- **The per-move contract, total and value-free**: every move of thread `i` from entry `th` that
ends without a fault has a signature `P` admits; a faulting one, a prefix of one (a throw stops the
step's operations). -/
def MoveSigP (pick : Pick) (m : Module) (i : Tid) (th : ThrG pick) (P : List LView → Prop) : Prop :=
  (∀ po k k' l, k.get i = some th → MoveOk (Pg pick m) po k i l k' → P (movSig sm race obs l)) ∧
  (∀ po k k' l f, k.get i = some th → MoveFault (Pg pick m) po k i l f k' →
    ∃ vs, P vs ∧ movSig sm race obs l <+: vs)

/-- **`MoveSigP` with the signatures listed**: one of `vss`. -/
def MoveSig (pick : Pick) (m : Module) (i : Tid) (th : ThrG pick) (vss : List (List LView)) : Prop :=
  MoveSigP sm race obs pick m i th (· ∈ vss)

/-- **The content views of an access** to `n` bytes at `q`, at mode `md`, in group `g`. -/
def accViews (q : Ptr) (n : Nat) (wr upd : Bool) (md : AccMode) (g : Nat) : List LView :=
  (List.range n).map fun j => .content (q.blk, q.off.toNat + j) wr upd md g

/-! ## Where a thread is -/

/-- **Instruction `ins` is the next of frame `fr`**. -/
def InstAt (m : Module) (fr : FnFrame) (ins : Inst) : Prop :=
  ∃ fn bk, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some bk ∧ bk.insts[fr.pc]? = some ins

/-- **Terminator `tm` is the next of frame `fr`**. -/
def TermAt (m : Module) (fr : FnFrame) (tm : Term) : Prop :=
  ∃ fn bk, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some bk ∧ bk.insts[fr.pc]? = none ∧
    bk.term = tm

/-- **Thread entry `th` runs frame `fr` above the stack `st`**. -/
def AtFrame {pick : Pick} (th : ThrG pick) (fr : FnFrame) (st : List CallFrame) : Prop :=
  th.status = .run (.mach (.exec (.fn fr) st))

/-- **Operand `op` of frame `fr` is the pointer `q`**: a global the address table places at `q`,
or a register holding `q`. -/
def OpdPtr {pick : Pick} (th : ThrG pick) (fr : FnFrame) (op : Opd) (q : Ptr) : Prop :=
  (∃ g as, op = .const (.global g as) ∧ th.st.addrs.globals[g]? = some q) ∨
    (∃ l, op = .loc l ∧ fr.env[l]? = some (.ptr (.val q)))

/-- **A scalar access type**: an integer or a pointer, one request of its store size. -/
def ScalarTy (t : Ty) : Prop := (∃ w, t = .int w) ∨ t = .ptr

/-- The thread part's group count. -/
abbrev grp₀ {pick : Pick} (th : ThrG pick) : Nat := th.st.mem.mem.grp

/-- **The group of the `k`-th request** of thread `i`'s move from `th`. -/
abbrev grpAt {pick : Pick} (i : Tid) (th : ThrG pick) (k : Nat) : Nat :=
  grpOf (Tid.enc i) (grp₀ th + k)

/-! ## The views of the log's operations -/

/-- **The view of an access**, as its label's (`LView.of`, the label `BAcc.lab`, which is the
binding's `alab`). -/
def accView (a : BAcc) : LView := LView.of (O := Unit) (BAcc.lab a)

/-- The binding labels an access as `accView` views it, whatever the model. -/
theorem of_alab (a : BAcc) : LView.of ((llvmBinding sm race obs).alab a) = accView a := by
  rcases a with ⟨x, v, md⟩ | ⟨x, v, md⟩ | ⟨x, v, v', md⟩ | md <;> rfl

/-- **The signature of operations**: their accesses' views, `misc` dropped. -/
def opsSig (ops : List BOp) : List LView :=
  ((ops.flatMap BOp.accs).map accView).filter fun v => !v.isMisc

@[simp] theorem opsSig_nil : opsSig [] = [] := rfl

theorem opsSig_append (a b : List BOp) : opsSig (a ++ b) = opsSig a ++ opsSig b := by
  simp only [opsSig, List.flatMap_append, List.map_append, List.filter_append]

theorem opsSig_cons (o : BOp) (b : List BOp) : opsSig (o :: b) = opsSig [o] ++ opsSig b :=
  opsSig_append [o] b

/-! ## Summaries of computations by their signature -/

section Summ
variable {pick : Pick} {α β : Type}

/-- The thread part's counters the views read: groups, windows of defined functions, rooted
windows. -/
abbrev Ctr (s : StG (GMem pick)) : Nat × Nat × List Nat × List Nat :=
  (s.mem.mem.grp, s.mem.mem.nwin, s.mem.mem.fwins, s.mem.mem.wins)

/-- **From `s`, `x` appends a signature within `V`**: every run of `x` that terminates appends
operations whose signature is a prefix of `V`, and is `V` when `x` returns a value `v`, its end
state `s₁` then meeting `Q v s₁`. -/
def SigAt (V : List LView) (Q : α → StG (GMem pick) → Prop) (x : MG (GMem pick) α)
    (s : StG (GMem pick)) : Prop :=
  ∀ o l r s₁, x.run o s = .ret l (r, s₁) → ∃ ops, s₁.mem.log = s.mem.log ++ ops ∧
    opsSig ops <+: V ∧ ∀ v, r = .ok v → opsSig ops = V ∧ Q v s₁

/-- **`x` appends only `misc` views from `s`, and its end state is related to `s` by `R`**, on
error too (the summary the walk closes: `R` is `True` (`Quiet`) or keeps the counters (`Keeps`)). -/
def OpsAt (R : StG (GMem pick) → StG (GMem pick) → Prop) (x : MG (GMem pick) α)
    (s : StG (GMem pick)) : Prop :=
  ∀ o l r s₁, x.run o s = .ret l (r, s₁) → ∃ ops, s₁.mem.log = s.mem.log ++ ops ∧
    opsSig ops = [] ∧ R s s₁

/-- **`x` appends only `misc` views** from every state. -/
abbrev QuietAt (x : MG (GMem pick) α) (s : StG (GMem pick)) : Prop := OpsAt (fun _ _ => True) x s
abbrev Quiet (x : MG (GMem pick) α) : Prop := ∀ s, QuietAt x s

/-- **`x` appends only `misc` views and keeps the counters** (`Ctr`). -/
abbrev KeepsAt (x : MG (GMem pick) α) (s : StG (GMem pick)) : Prop :=
  OpsAt (fun s s₁ => Ctr s₁ = Ctr s) x s
abbrev Keeps (x : MG (GMem pick) α) : Prop := ∀ s, KeepsAt x s

namespace OpsAt
variable {R : StG (GMem pick) → StG (GMem pick) → Prop} {s : StG (GMem pick)}

/-- Both branches of an `if` pass, whatever its condition: a walk takes the `if` whole, without
a `split` that rewrites the whole goal (`gep`'s walks). -/
theorem ite_of {c : Prop} [Decidable c] {a b : MG (GMem pick) α} (ha : OpsAt R a s)
    (hb : OpsAt R b s) : OpsAt R (if c then a else b) s := by
  split <;> assumption

/-- A relation the summaries compose under: reflexive and transitive. -/
class Pre (R : StG (GMem pick) → StG (GMem pick) → Prop) : Prop where
  refl : ∀ s, R s s
  trans : ∀ {a b c}, R a b → R b c → R a c
  bump : ∀ s k, R s (HasTicks.bump s k)

instance : Pre (pick := pick) (fun _ _ => True) :=
  ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
instance : Pre (pick := pick) (fun s s₁ => Ctr s₁ = Ctr s) :=
  ⟨fun _ => rfl, fun h₁ h₂ => h₂.trans h₁, fun _ _ => rfl⟩

theorem of_keep [Pre R] {x : MG (GMem pick) α}
    (h : ∀ o l r s₁, x.run o s = .ret l (r, s₁) → s₁ = s) : OpsAt R x s :=
  fun o l r s₁ hr => by
    cases h o l r s₁ hr
    exact ⟨[], by rw [List.append_nil], rfl, Pre.refl _⟩

theorem pure [Pre R] (v : α) : OpsAt R (Pure.pure v : MG (GMem pick) α) s :=
  of_keep fun _ _ _ _ h => by cases h; rfl

theorem throw [Pre R] (e : Outcome) : OpsAt R (MonadExcept.throw e : MG (GMem pick) α) s :=
  of_keep fun _ _ _ _ h => by cases h; rfl

theorem throwThe [Pre R] (e : Outcome) : OpsAt R (throwThe Outcome e : MG (GMem pick) α) s :=
  of_keep fun _ _ _ _ h => by cases h; rfl

theorem get [Pre R] : OpsAt R (MonadState.get : MG (GMem pick) (StG (GMem pick))) s :=
  of_keep fun _ _ _ _ h => by cases h; rfl

theorem getThe [Pre R] : OpsAt R (getThe (StG (GMem pick)) : MG (GMem pick) _) s :=
  of_keep fun _ _ _ _ h => by cases h; rfl

theorem getOf [Pre R] : OpsAt R (MonadStateOf.get : MG (GMem pick) (StG (GMem pick))) s :=
  of_keep fun _ _ _ _ h => by cases h; rfl

theorem emit [Pre R] (e : Event) : OpsAt R (SemM.emit e : MG (GMem pick) Unit) s :=
  of_keep fun _ _ _ _ h => by cases h; rfl

theorem set {s' : StG (GMem pick)} (hl : s'.mem.log = s.mem.log) (hr : R s s') :
    OpsAt R (MonadState.set s' : MG (GMem pick) PUnit) s :=
  fun _ _ _ _ h => by cases h; exact ⟨[], by rw [hl, List.append_nil], rfl, hr⟩

theorem setOf {s' : StG (GMem pick)} (hl : s'.mem.log = s.mem.log) (hr : R s s') :
    OpsAt R (MonadStateOf.set s' : MG (GMem pick) PUnit) s :=
  fun _ _ _ _ h => by cases h; exact ⟨[], by rw [hl, List.append_nil], rfl, hr⟩

theorem modify {f : StG (GMem pick) → StG (GMem pick)} (hl : (f s).mem.log = s.mem.log)
    (hr : R s (f s)) : OpsAt R (modify f : MG (GMem pick) PUnit) s :=
  fun _ _ _ _ h => by cases h; exact ⟨[], by rw [hl, List.append_nil], rfl, hr⟩

theorem modifyThe {f : StG (GMem pick) → StG (GMem pick)} (hl : (f s).mem.log = s.mem.log)
    (hr : R s (f s)) : OpsAt R (modifyThe (StG (GMem pick)) f : MG (GMem pick) PUnit) s :=
  fun _ _ _ _ h => by cases h; exact ⟨[], by rw [hl, List.append_nil], rfl, hr⟩

theorem choose [Pre R] (k : ChoiceKind) : OpsAt R (FVM.choose k : MG (GMem pick) Nat) s := by
  intro o l r s₁ h
  cases h
  exact ⟨[], by rw [List.append_nil]; rfl, rfl, Pre.bump s k⟩

theorem bind [Pre R] {x : MG (GMem pick) α} {f : α → MG (GMem pick) β} (hx : OpsAt R x s)
    (hf : ∀ o l a s₁, x.run o s = .ret l (.ok a, s₁) → OpsAt R (f a) s₁) :
    OpsAt R (x >>= f) s := by
  intro o l r s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ops₁, hl₁, hs₁, hr₁⟩ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      cases h
      exact ⟨ops₁, hl₁, hs₁, hr₁⟩
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      obtain ⟨ops₂, hl₂, hs₂, hr₂⟩ := hf o l₁ a s₁ hxr o l₂ r s₂ h₂
      exact ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, List.append_assoc],
        by rw [opsSig_append, hs₁, hs₂]; rfl, Pre.trans hr₁ hr₂⟩

theorem tryCatch [Pre R] {x : MG (GMem pick) α} {h : Outcome → MG (GMem pick) α}
    (hx : OpsAt R x s) (hh : ∀ o l e s₁, x.run o s = .ret l (.error e, s₁) → OpsAt R (h e) s₁) :
    OpsAt R (tryCatch x h) s := by
  intro o l r s₂ hr
  rw [SemM.run_tryCatch] at hr
  cases hxr : x.run o s with
  | div d => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at hr
    obtain ⟨ops₁, hl₁, hs₁, hr₁⟩ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | ok a =>
      simp only [T.ret_bind, T.prepend_ret] at hr
      cases hr
      exact ⟨ops₁, hl₁, hs₁, hr₁⟩
    | error e =>
      simp only [T.ret_bind] at hr
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret hr
      obtain ⟨ops₂, hl₂, hs₂, hr₂⟩ := hh o l₁ e s₁ hxr o l₂ r s₂ h₂
      exact ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, List.append_assoc],
        by rw [opsSig_append, hs₁, hs₂]; rfl, Pre.trans hr₁ hr₂⟩

theorem map [Pre R] {x : MG (GMem pick) α} {f : α → β} (hx : OpsAt R x s) :
    OpsAt R (f <$> x) s := by
  rw [map_eq_pure_bind]
  exact hx.bind fun _ _ _ _ _ => pure _

theorem get_bind [Pre R] {f : StG (GMem pick) → MG (GMem pick) β} (hf : OpsAt R (f s) s) :
    OpsAt R (MonadState.get >>= f) s :=
  get.bind fun _ _ _ _ h => by cases h; exact hf

/-- A summary from every state is one from `s`. -/
theorem of_all {x : MG (GMem pick) α} (h : ∀ s, OpsAt R x s) : OpsAt R x s := h s

/-- **Keeping the counters is quiet.** -/
theorem quiet {x : MG (GMem pick) α} (h : KeepsAt x s) : QuietAt x s :=
  fun o l r s₁ hr => let ⟨ops, h1, h2, _⟩ := h o l r s₁ hr; ⟨ops, h1, h2, trivial⟩

end OpsAt

/-- **The summaries from every state are closed**: they hold of `pure`, and are closed under
`bind`, so the loops' rules follow (`SemM.Closed`). -/
instance OpsAt.closed (R : StG (GMem pick) → StG (GMem pick) → Prop) [OpsAt.Pre R] :
    SemM.Closed (ε := Outcome) (σ := StG (GMem pick)) (E := Event)
      (fun _ x => ∀ s, OpsAt R x s) where
  pure a := fun _ => OpsAt.pure a
  bind hx hf := fun s => (hx s).bind fun _ _ a s₁ _ => hf a s₁

namespace OpsAt
variable {R : StG (GMem pick) → StG (GMem pick) → Prop} [Pre R] {γ : Type} {s : StG (GMem pick)}

theorem forIn {l : List α} {f : α → γ → MG (GMem pick) (ForInStep γ)}
    (hf : ∀ a b s, OpsAt R (f a b) s) (b : γ) (s : StG (GMem pick)) :
    OpsAt R (ForIn.forIn l b f) s :=
  SemM.Closed.forIn (Φ := fun _ x => ∀ s, OpsAt R x s) hf l b s

theorem forIn_array {xs : Array α} {f : α → γ → MG (GMem pick) (ForInStep γ)}
    (hf : ∀ a b s, OpsAt R (f a b) s) (b : γ) (s : StG (GMem pick)) :
    OpsAt R (ForIn.forIn xs b f) s :=
  SemM.Closed.forIn_array (Φ := fun _ x => ∀ s, OpsAt R x s) hf xs b s

theorem mapM {f : α → MG (GMem pick) β} (hf : ∀ a s, OpsAt R (f a) s) (l : List α)
    (s : StG (GMem pick)) : OpsAt R (l.mapM f) s :=
  SemM.Closed.mapM (Φ := fun _ x => ∀ s, OpsAt R x s) hf l s

theorem foldlM {f : β → α → MG (GMem pick) β} (hf : ∀ b a s, OpsAt R (f b a) s) (l : List α)
    (b : β) (s : StG (GMem pick)) : OpsAt R (l.foldlM f b) s :=
  SemM.Closed.foldlM (Φ := fun _ x => ∀ s, OpsAt R x s) hf l b s

theorem liftExcept (x : Except Outcome α) : OpsAt R (liftExcept x : MG (GMem pick) α) s := by
  cases x
  · exact OpsAt.throw _
  · exact OpsAt.pure _

end OpsAt

attribute [semwalk] OpsAt.pure OpsAt.throw OpsAt.throwThe OpsAt.get OpsAt.getThe OpsAt.getOf
  OpsAt.set OpsAt.setOf OpsAt.modify OpsAt.modifyThe OpsAt.choose OpsAt.bind OpsAt.map
  OpsAt.get_bind OpsAt.tryCatch OpsAt.forIn OpsAt.forIn_array OpsAt.mapM OpsAt.foldlM
  OpsAt.liftExcept OpsAt.emit


/-! ## Signatures admitted by a predicate -/

/-- **From `s`, every run of `x` appends a signature `P` admits**: a prefix of one it admits, and
one it admits when `x` returns a value. -/
def SigP (P : List LView → Prop) (x : MG (GMem pick) α) (s : StG (GMem pick)) : Prop :=
  ∀ o l r s₁, x.run o s = .ret l (r, s₁) → ∃ ops, s₁.mem.log = s.mem.log ++ ops ∧
    (∃ vs, P vs ∧ opsSig ops <+: vs) ∧ ∀ v, r = .ok v → P (opsSig ops)

namespace SigP
variable {P : List LView → Prop} {s : StG (GMem pick)}

/-- An exact summary is one by the predicate of being its signature. -/
theorem of_sigAt {V : List LView} {Q : α → StG (GMem pick) → Prop} {x : MG (GMem pick) α}
    (h : SigAt V Q x s) : SigP (· = V) x s := fun o l r s₁ hr =>
  let ⟨ops, h1, h2, h3⟩ := h o l r s₁ hr
  ⟨ops, h1, ⟨V, rfl, h2⟩, fun v hv => (h3 v hv).1⟩

theorem mono {P' : List LView → Prop} {x : MG (GMem pick) α} (h : SigP P x s)
    (hP : ∀ vs, P vs → P' vs) : SigP P' x s := fun o l r s₁ hr =>
  let ⟨ops, h1, ⟨vs, hv, hpre⟩, h3⟩ := h o l r s₁ hr
  ⟨ops, h1, ⟨vs, hP vs hv, hpre⟩, fun v e => hP _ (h3 v e)⟩

/-- A part that appends only `misc` views after one with a signature `P` admits. -/
theorem bind_quiet {x : MG (GMem pick) α} {f : α → MG (GMem pick) β} (hx : SigP P x s)
    (hf : ∀ o l v s₁, x.run o s = .ret l (.ok v, s₁) → QuietAt (f v) s₁) :
    SigP P (x >>= f) s := by
  intro o l r s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ops₁, hl₁, hpre₁, hok₁⟩ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      cases h
      exact ⟨ops₁, hl₁, hpre₁, fun _ h => by cases h⟩
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      obtain ⟨ops₂, hl₂, hs₂, -⟩ := hf o l₁ a s₁ hxr o l₂ r s₂ h₂
      have hP := hok₁ a rfl
      refine ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, List.append_assoc], ?_, fun _ _ => ?_⟩
      · exact ⟨opsSig ops₁, hP, by rw [opsSig_append, hs₂, List.append_nil]; exact List.prefix_refl _⟩
      · rw [opsSig_append, hs₂, List.append_nil]; exact hP

/-- A part that appends only `misc` views before one with a signature `P` admits (`P` admits
some signature, of which the empty one is a prefix). -/
theorem quiet_bind (hP : ∃ vs, P vs) {x : MG (GMem pick) α} {f : α → MG (GMem pick) β}
    (hx : QuietAt x s) (hf : ∀ o l v s₁, x.run o s = .ret l (.ok v, s₁) → SigP P (f v) s₁) :
    SigP P (x >>= f) s := by
  intro o l r s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ops₁, hl₁, hs₁, -⟩ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      cases h
      obtain ⟨vs, hv⟩ := hP
      exact ⟨ops₁, hl₁, ⟨vs, hv, by rw [hs₁]; exact List.nil_prefix⟩, fun _ h => by cases h⟩
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      obtain ⟨ops₂, hl₂, hpre₂, hok₂⟩ := hf o l₁ a s₁ hxr o l₂ r s₂ h₂
      refine ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, List.append_assoc], ?_, fun v hv => ?_⟩
      · rw [opsSig_append, hs₁, List.nil_append]; exact hpre₂
      · rw [opsSig_append, hs₁, List.nil_append]; exact hok₂ v hv

/-- A quiet computation has the empty signature. -/
theorem of_quiet {x : MG (GMem pick) α} (h : QuietAt x s) : SigP (· = []) x s := fun o l r s₁ hr =>
  let ⟨ops, h1, h2, _⟩ := h o l r s₁ hr
  ⟨ops, h1, ⟨[], rfl, by rw [h2]; exact List.prefix_refl _⟩, fun _ _ => h2⟩

end SigP

end Summ

/-! ## From a thread step to a move -/

section Move
variable {pick : Pick} {m : Module} {i : Tid}

/-- **The signature of a step's end**: a spawn's event, the child being `n`. -/
def nxSig {σ μ C R : Type} (n : Tid) : Next σ μ C R → List LView
  | .spawn _ _ _ _ => [.spawn ((llvmBinding sm race obs).thr n)]
  | _ => []

/-- **Every run of thread `i`'s step at `c`, from its state `st` with any shared part**, appends a
signature within one `P` admits, and one `P` admits followed by its end's when it ends without a
fault (the child of a spawn being `n`). -/
def StepSigP (pick : Pick) (m : Module) (i : Tid) (c : TCtlG (GMem pick)) (st : StG (GMem pick))
    (n : Tid) (P : List LView → Prop) : Prop :=
  ∀ o (x : GSh) l r s₁, ((Pg pick m).step i c).run o ((Pg pick m).L.set x st) = .ret l (r, s₁) →
    ∃ ops, ((Pg pick m).L.get s₁).log = x.log ++ ops ∧ (∃ vs, P vs ∧ opsSig ops <+: vs) ∧
      ∀ nx, r = .ok nx → nx.fault (ε := Outcome) i = none → P (opsSig ops ++ nxSig sm race obs n nx)

theorem movSig_append (a b : List (Ev Event BAcc)) :
    movSig sm race obs (a ++ b) = movSig sm race obs a ++ movSig sm race obs b := by
  simp only [movSig, movLabs, List.map_append, List.filterMap_append, List.filter_append]

/-- A thread's own events are observations, `misc`. -/
theorem movSig_tagEv (l : List Event) : movSig sm race obs (tagEv (M := BAcc) i l) = [] := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [show tagEv (M := BAcc) i (e :: l) = (i, .ev e) :: tagEv i l from rfl,
      show (i, PoolEv.ev (M := BAcc) e) :: tagEv i l = [(i, .ev e)] ++ tagEv i l from rfl,
      movSig_append, ih, List.append_nil]
    simp only [movSig, movLabs, List.map_cons, List.map_nil, List.filterMap_cons,
      List.filterMap_nil, Binding.plab, PoolEv.labVia]
    cases obs e <;> rfl

/-- **The memory events of a step are its operations' accesses**, viewed as `opsSig`. -/
theorem movSig_tagMem {x x' : GSh} {ops : List BOp} (h : x'.log = x.log ++ ops) :
    movSig sm race obs (tagMem (Pg pick m) i x x') = opsSig ops := by
  have hl : movLabs sm race obs (tagMem (Pg pick m) i x x') =
      (ops.flatMap BOp.accs).map (llvmBinding sm race obs).alab := by
    rw [movLabs, List.filterMap_map]
    have := filterMap_lab_tagAccs (sm := sm) (race := race) (obs := obs) i
      ((gNewOps x x').flatMap BOp.accs)
    rw [gNewOps_eq h] at this
    have e1 : tagMem (Pg pick m) i x x' = tagAccs i ((gNewOps x x').flatMap BOp.accs) := rfl
    rw [e1, gNewOps_eq h]
    exact this
  rw [movSig, hl, List.map_map, opsSig]
  congr 1
  apply List.map_congr_left
  intro a _
  exact of_alab sm race obs a

/-- A fault's own events have no label but a bad join's, which is not a self-join's. -/
theorem movSig_fault (f : Fault Outcome) : movSig sm race obs (f.evs (E := Event) (M := BAcc) i) = [] := by
  cases f <;> rfl

theorem movSig_nx {σ μ C R : Type} (n : Tid) (nx : Next σ μ C R) :
    movSig sm race obs (nx.evs (E := Event) (M := BAcc) i n) = nxSig sm race obs n nx := by
  cases nx <;> rfl

/-- **A running thread's moves, from its step's runs** (`StepSigP`). -/
theorem moveSigP_of_step {th : ThrG pick} {c : TCtlG (GMem pick)} {P : List LView → Prop}
    (hat : th.status = .run c) (h : StepSigP sm race obs pick m i c th.st th.next P) :
    MoveSigP sm race obs pick m i th P := by
  have key : ∀ po (k : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret) l res k',
      k.get i = some th → FVM.Concurrency.move (Pg pick m) po k i = some (.ret l (res, k')) →
      (∃ vs, P vs ∧ movSig sm race obs l <+: vs) ∧ (res = .ok () → P (movSig sm race obs l)) := by
    intro po k l res k' hk hmv
    unfold FVM.Concurrency.move at hmv
    rw [hk] at hmv
    dsimp only at hmv
    rw [hat] at hmv
    simp only [Option.some.injEq] at hmv
    cases hr : ((Pg pick m).step i c).run (po.thr i) (k.stateOf (Pg pick m) th) with
    | div d => rw [hr] at hmv; cases hmv
    | ret l₀ x =>
      rw [hr] at hmv
      obtain ⟨r, s₁⟩ := x
      obtain ⟨ops, hl, ⟨vs, hv, hpre⟩, hok⟩ := h (po.thr i) k.mem l₀ r s₁ hr
      have hM := movSig_tagMem sm race obs (pick := pick) (m := m) (i := i) hl
      cases r with
      | error e =>
        simp only [Cfg.answerT, Cfg.answer, T.ret.injEq, Prod.mk.injEq] at hmv
        obtain ⟨rfl, rfl, -⟩ := hmv
        rw [movSig_append, movSig_tagEv, hM, List.nil_append]
        exact ⟨⟨vs, hv, hpre⟩, fun h => by cases h⟩
      | ok nx =>
        simp only [Cfg.answerT, Cfg.answer] at hmv
        split at hmv
        · rename_i f _
          simp only [T.ret.injEq, Prod.mk.injEq] at hmv
          obtain ⟨rfl, rfl, -⟩ := hmv
          rw [movSig_append, movSig_append, movSig_tagEv, hM, movSig_fault, List.nil_append,
            List.append_nil]
          exact ⟨⟨vs, hv, hpre⟩, fun h => by cases h⟩
        · rename_i hf
          simp only [T.ret.injEq, Prod.mk.injEq] at hmv
          obtain ⟨rfl, rfl, -⟩ := hmv
          rw [movSig_append, movSig_append, movSig_tagEv, hM, movSig_nx, List.nil_append]
          have hP := hok nx rfl hf
          exact ⟨⟨_, hP, List.prefix_refl _⟩, fun _ => hP⟩
  refine ⟨fun po k k' l hk hmv => (key po k l (.ok ()) k' hk hmv).2 rfl,
    fun po k k' l f hk hmv => (key po k l (.error f) k' hk hmv).1⟩

end Move

/-! ## The thread step around its body -/

section Wrap
variable {pick : Pick} {m : Module} {i : Tid} {α : Type} {R : StG (GMem pick) → StG (GMem pick) → Prop}
  [OpsAt.Pre R] {s : StG (GMem pick)}

/-- The ends of a thread step. -/
abbrev NxG (pick : Pick) := Next (StG (GMem pick)) (LShared.Sh (GMem pick)) (TCtlG (GMem pick)) Ret

/-- **`SigP` for a computation that ends a thread step**: its end's signature (a spawn's) follows
its operations' when it ends without a fault. -/
def NxSigP (n : Tid) (P : List LView → Prop) (x : MG (GMem pick) (NxG pick))
    (s : StG (GMem pick)) : Prop :=
  ∀ o l r s₁, x.run o s = .ret l (r, s₁) → ∃ ops, s₁.mem.log = s.mem.log ++ ops ∧
    (∃ vs, P vs ∧ opsSig ops <+: vs) ∧
    ∀ nx, r = .ok nx → nx.fault (ε := Outcome) i = none → P (opsSig ops ++ nxSig sm race obs n nx)

@[semwalk] theorem ub_ops (w : String) : OpsAt R (ub (H := GMem pick) (α := α) w) s := OpsAt.throw _
@[semwalk] theorem unsupported_ops (w : String) : OpsAt R (unsupported (H := GMem pick) (α := α) w) s :=
  OpsAt.throw _
@[semwalk] theorem throwIllFormed_ops (w : String) :
    OpsAt R (throwIllFormed (m := MG (GMem pick)) (α := α) w) s := OpsAt.throwThe _

@[semwalk] theorem fnNofreeAfter_ops (why : Option String) (v : α) :
    OpsAt R (fnNofreeAfter (H := GMem pick) why v) s := by
  unfold fnNofreeAfter; split <;> semwalk

@[semwalk] theorem raiseDeferred_ops (v : α) : OpsAt R (raiseDeferred (H := GMem pick) v) s := by
  unfold raiseDeferred; semwalk

@[semwalk] theorem mainStatus_ops (v : Val) : OpsAt R (mainStatus (H := GMem pick) v) s := by
  unfold mainStatus; split <;> semwalk

/-- **The release of the thread's own `errno` block** (`errnoEnd`) meets `OpsAt R` wherever a
`freeStack` request does: it reads the state, then makes that request or nothing. -/
theorem errnoEnd_ops_of {w : Who}
    (hf : ∀ s' bs, OpsAt R (LHeap.access (H := GMem pick) w (.freeStack bs)) s') :
    OpsAt R (errnoEnd (H := GMem pick)) s := by
  unfold errnoEnd; semwalk (disch := exact hf _ _)

/-- **The end of a thread's machine, given the release of its `errno` block**: `threadEnd` meets
`OpsAt R` wherever `errnoEnd` does. Not every `R` that `OpsAt.Pre` allows keeps a `freeStack`
request, so `threadEnd_ops` (`ThreadWalk/ViewsCtl.lean`) asks `WinR` of it. -/
theorem threadEnd_ops_of {_w : Who} (t : Tid) (r : Ret)
    (he : ∀ s', OpsAt R (errnoEnd (H := GMem pick)) s') :
    OpsAt R (threadEnd (H := GMem pick) t r) s := by
  unfold threadEnd; split
  · semwalk
  · split
    · semwalk
    · exact OpsAt.bind (he s) fun _ _ _ _ _ => OpsAt.pure _

@[semwalk] theorem threadActNext_ops (j n₀ n₁ : Nat) :
    OpsAt R (threadActNext (H := GMem pick) j n₀ n₁) s := by
  unfold threadActNext; split
  · semwalk
  · split <;> semwalk

/-- `machStep`'s checks after the machine step write back the state with the log it has. -/
theorem machStep_sigP {P : List LView → Prop} (hP : ∃ vs, P vs) [Who] {cfg : SemCfg}
    {ms : MState CallTarget CallFrame Ret}
    (h : SigP P (mstep (sem (H := GMem pick) cfg m) ms) s) :
    SigP P (machStep (H := GMem pick) cfg m i ms) s := by
  unfold machStep
  refine SigP.quiet_bind hP (OpsAt.get) fun o l s₀ s₁ hr => ?_
  cases hr
  refine SigP.bind_quiet h fun o l x s₂ _ => ?_
  have hk : QuietAt (threadActNext (H := GMem pick) i.enc s.nextAct s₂.nextAct >>= fun n =>
      (set { s₂ with nextAct := n,
                     deferWhy := tailDeclNote m (LHeap.wholeMem (GMem pick)).isNone i s₂.spawned
                       s₂.stack x s₂.deferWhy } : MG (GMem pick) PUnit) >>= fun _ => pure x) s₂ := by
    refine OpsAt.bind (threadActNext_ops _ _ _) fun o l n s₃ h => ?_
    rw [threadActNext_run_state h]
    exact OpsAt.bind (OpsAt.set rfl trivial) fun _ _ _ _ _ => OpsAt.pure _
  refine OpsAt.get_bind ?_
  split
  · split
    · simpa using hk
    · exact OpsAt.bind (OpsAt.throw _) (fun _ _ _ _ h => by cases h)
  · simpa using hk

/-- `raiseDeferred` returns its value or throws. -/
theorem raiseDeferred_ok {β : Type} {v v' : β} {o : Orc} {s s' : StG (GMem pick)} {l : List Event}
    (h : (raiseDeferred (H := GMem pick) v).run o s = .ret l (.ok v', s')) : v' = v := by
  unfold raiseDeferred at h
  rw [SemM.run_bind, get_run] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  unfold fnNofreeAfter at h
  split at h
  · cases h
  · cases h; rfl

/-- **The thread step from a step of its body** (`tstepT`, then `raiseDeferred`). -/
theorem stepSigP_of_tstepT {c : TCtlG (GMem pick)} {st : StG (GMem pick)} {n : Tid}
    {P : List LView → Prop} (hsp : m.spawns = true)
    (h : ∀ x : GSh, NxSigP sm race obs (i := i) n P
      (haveI : Who := Who.ofTid i; tstepT (H := GMem pick) {} m i c) ((Pg pick m).L.set x st)) :
    StepSigP sm race obs pick m i c st n P := by
  intro o x l r s₂ hr
  have hstep : (Pg pick m).step i c = (haveI : Who := Who.ofTid i;
      tstepT (H := GMem pick) {} m i c >>= raiseDeferred) := by
    show tstep {} m i c = _
    simp only [tstep, hsp, ↓reduceIte]
  rw [hstep, SemM.run_bind] at hr
  cases hxr : (haveI : Who := Who.ofTid i; tstepT (H := GMem pick) {} m i c).run o
      ((Pg pick m).L.set x st) with
  | div d => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at hr
    obtain ⟨ops, hl, hpre, hok⟩ := h x o l₁ r₁ s₁ hxr
    have hx : ((Pg pick m).L.set x st).mem.log = x.log := rfl
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at hr
      cases hr
      exact ⟨ops, by rw [← hx]; exact hl, hpre, fun _ h => by cases h⟩
    | ok nx =>
      simp only [T.ret_bind] at hr
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret hr
      have hq : OpsAt (fun _ _ => True) (haveI : Who := Who.ofTid i;
          raiseDeferred (H := GMem pick) nx) s₁ := raiseDeferred_ops nx
      obtain ⟨ops₂, hl₂, hs₂, -⟩ := hq o l₂ r s₂ h₂
      have hr2 : ∀ nx', r = .ok nx' → nx' = nx := by
        intro nx' hr'
        subst hr'
        exact raiseDeferred_ok h₂
      refine ⟨ops ++ ops₂, ?_, ?_, fun nx' hr' hf => ?_⟩
      · show s₂.mem.log = _
        rw [hl₂, hl, hx, List.append_assoc]
      · rw [opsSig_append, hs₂, List.append_nil]; exact hpre
      · rw [opsSig_append, hs₂, List.append_nil, hr2 nx' hr']
        exact hok nx rfl (hr2 nx' hr' ▸ hf)

/-- **Entering the thread** (`StG.enterThread`) keeps the log. -/
theorem nxSigP_enter {n : Tid} {P : List LView → Prop} {body : MG (GMem pick) (NxG pick)}
    (h : NxSigP sm race obs (i := i) n P body (s.enterThread i.enc)) :
    NxSigP sm race obs (i := i) n P (modify (StG.enterThread i.enc) >>= fun _ => body) s := by
  intro o l r s₁ hr
  rw [SemM.run_bind, SemM.run_modify] at hr
  simp only [T.ret_bind, T.prepend_nil] at hr
  exact h o l r s₁ hr

/-- **The body at a thread-library call** (`threadCall`). -/
theorem nxSigP_threadCall {ms : MState CallTarget CallFrame Ret} {f : ThreadFn} {dc : Decl}
    {e : EnvFrame} {st' : List CallFrame} {n : Tid} {P : List LView → Prop}
    (hc : threadCallAt? m ms = some (f, dc, e, st'))
    (h : NxSigP sm race obs (i := i) n P
      (haveI : Who := Who.ofTid i; threadCall (H := GMem pick) m i f dc e st') (s.enterThread i.enc)) :
    NxSigP sm race obs (i := i) n P
      (haveI : Who := Who.ofTid i; tstepT (H := GMem pick) {} m i (.mach ms)) s := by
  unfold tstepT
  simp only [hc]
  exact nxSigP_enter sm race obs h

/-- **The body at an answered thread-library call** (`answerStep`). -/
theorem nxSigP_answer {a : ThreadAnswer} {e : EnvFrame} {st' : List CallFrame} {n : Tid}
    {P : List LView → Prop}
    (h : NxSigP sm race obs (i := i) n P
      (haveI : Who := Who.ofTid i; answerStep (H := GMem pick) m a e st') (s.enterThread i.enc)) :
    NxSigP sm race obs (i := i) n P
      (haveI : Who := Who.ofTid i; tstepT (H := GMem pick) {} m i (.answer a e st')) s := by
  unfold tstepT
  exact nxSigP_enter sm race obs h

/-- **The body at the set-up** (`initStep`): its end is no spawn. -/
theorem nxSigP_init {setup : MG (GMem pick) CallTarget} {n : Tid} {P : List LView → Prop}
    (h : SigP P (haveI : Who := Who.ofTid i; initStep (H := GMem pick) setup) (s.enterThread i.enc)) :
    NxSigP sm race obs (i := i) n P
      (haveI : Who := Who.ofTid i; tstepT (H := GMem pick) {} m i (.init setup)) s := by
  letI : Who := Who.ofTid i
  unfold tstepT
  refine nxSigP_enter sm race obs fun o l r s₁ hr => ?_
  dsimp only at hr
  rw [map_eq_pure_bind, SemM.run_bind] at hr
  cases hxr : (initStep (H := GMem pick) setup).run o (s.enterThread i.enc) with
  | div d => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r₁, s₂⟩ := p
    rw [hxr] at hr
    obtain ⟨ops, hl, hpre, hok⟩ := h o l₁ r₁ s₂ hxr
    cases r₁ with
    | error e => simp only [T.ret_bind] at hr; cases hr; exact ⟨ops, hl, hpre, fun _ h => by cases h⟩
    | ok c =>
      simp only [T.ret_bind] at hr
      cases hr
      exact ⟨ops, hl, hpre, fun nx hnx _ => by
        cases hnx; rw [show nxSig sm race obs n (Next.cont c : NxG pick) = [] from rfl,
          List.append_nil]; exact hok c rfl⟩

end Wrap

/-! ## The step's end beside its views -/

section Ends
variable {pick : Pick} {m : Module} {i : Tid}

/-- **`StepSigP` with the step's end**: the predicate reads the end `nx` too (its next control, a
spawned child's control), so the control facts of a kind (`Bind/ThreadWalk/Ctl.lean`) and its views
are combined here. -/
def StepSigQ (pick : Pick) (m : Module) (i : Tid) (c : TCtlG (GMem pick)) (st : StG (GMem pick))
    (n : Tid) (P : NxG pick → List LView → Prop) : Prop :=
  ∀ o (x : GSh) l r s₁, ((Pg pick m).step i c).run o ((Pg pick m).L.set x st) = .ret l (r, s₁) →
    ∃ ops, ((Pg pick m).L.get s₁).log = x.log ++ ops ∧ (∃ nx vs, P nx vs ∧ opsSig ops <+: vs) ∧
      ∀ nx, r = .ok nx → nx.fault (ε := Outcome) i = none →
        P nx (opsSig ops ++ nxSig sm race obs n nx)

/-- A summary of the views alone is one with the end. -/
theorem StepSigP.toQ {c : TCtlG (GMem pick)} {st : StG (GMem pick)} {n : Tid}
    {P : List LView → Prop} (h : StepSigP sm race obs pick m i c st n P) :
    StepSigQ sm race obs pick m i c st n fun _ vs => P vs := fun o x l r s₁ hr =>
  let ⟨ops, hl, ⟨vs, hv, hp⟩, hok⟩ := h o x l r s₁ hr
  ⟨ops, hl, ⟨.done (.ret .unit), vs, hv, hp⟩, hok⟩

/-- **The views with the control facts of the step's ends** (`Q`, which some end meets: a
faulting run has no end, and its views are those of some admitted end's). -/
theorem StepSigP.and_ctl {c : TCtlG (GMem pick)} {st : StG (GMem pick)} {n : Tid}
    {P : List LView → Prop} {Q : NxG pick → Prop} (h : StepSigP sm race obs pick m i c st n P)
    (hc : ∀ o (x : GSh) l nx s₁,
      ((Pg pick m).step i c).run o ((Pg pick m).L.set x st) = .ret l (.ok nx, s₁) → Q nx)
    (hQ : ∃ nx, Q nx) :
    StepSigQ sm race obs pick m i c st n fun nx vs => Q nx ∧ P vs := fun o x l r s₁ hr =>
  let ⟨ops, hl, ⟨vs, hv, hp⟩, hok⟩ := h o x l r s₁ hr
  ⟨ops, hl, ⟨hQ.choose, vs, ⟨hQ.choose_spec, hv⟩, hp⟩, fun nx hnx hf => by
    subst hnx; exact ⟨hc o x l nx s₁ hr, hok nx rfl hf⟩⟩

/-- **A running thread's moves, with the step's run they come from** (`StepSigQ`): a move that
ends without a fault is the answer to a run of the step whose end `nx` the predicate admits with
the move's signature, and leaves the configuration `Cfg.after` gives (the thread's entry at
`nx`'s status, a spawned child appended at `th.next`); a faulting one's signature is a prefix of
an admitted one. -/
theorem moveSigQ_of_step {th : ThrG pick} {c : TCtlG (GMem pick)} {P : NxG pick → List LView → Prop}
    (hat : th.status = .run c) (h : StepSigQ sm race obs pick m i c th.st th.next P) :
    (∀ po k k' l, k.get i = some th → MoveOk (Pg pick m) po k i l k' →
      ∃ l₀ nx s₁, ((Pg pick m).step i c).run (po.thr i) (k.stateOf (Pg pick m) th) =
          .ret l₀ (.ok nx, s₁) ∧ nx.fault (ε := Outcome) i = none ∧ P nx (movSig sm race obs l) ∧
        k' = k.after (Pg pick m) i th l₀ s₁ nx) ∧
    (∀ po k k' l f, k.get i = some th → MoveFault (Pg pick m) po k i l f k' →
      ∃ nx vs, P nx vs ∧ movSig sm race obs l <+: vs) := by
  have key : ∀ po (k : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret) l res k',
      k.get i = some th → FVM.Concurrency.move (Pg pick m) po k i = some (.ret l (res, k')) →
      (∃ nx vs, P nx vs ∧ movSig sm race obs l <+: vs) ∧
      (res = .ok () → ∃ l₀ nx s₁, ((Pg pick m).step i c).run (po.thr i) (k.stateOf (Pg pick m) th) =
          .ret l₀ (.ok nx, s₁) ∧ nx.fault (ε := Outcome) i = none ∧ P nx (movSig sm race obs l) ∧
        k' = k.after (Pg pick m) i th l₀ s₁ nx) := by
    intro po k l res k' hk hmv
    unfold FVM.Concurrency.move at hmv
    rw [hk] at hmv
    dsimp only at hmv
    rw [hat] at hmv
    simp only [Option.some.injEq] at hmv
    cases hr : ((Pg pick m).step i c).run (po.thr i) (k.stateOf (Pg pick m) th) with
    | div d => rw [hr] at hmv; cases hmv
    | ret l₀ x =>
      rw [hr] at hmv
      obtain ⟨r, s₁⟩ := x
      obtain ⟨ops, hl, ⟨nx₀, vs, hv, hpre⟩, hok⟩ := h (po.thr i) k.mem l₀ r s₁ hr
      have hM := movSig_tagMem sm race obs (pick := pick) (m := m) (i := i) hl
      cases r with
      | error e =>
        simp only [Cfg.answerT, Cfg.answer, T.ret.injEq, Prod.mk.injEq] at hmv
        obtain ⟨rfl, rfl, -⟩ := hmv
        rw [movSig_append, movSig_tagEv, hM, List.nil_append]
        exact ⟨⟨nx₀, vs, hv, hpre⟩, fun h => by cases h⟩
      | ok nx =>
        simp only [Cfg.answerT, Cfg.answer] at hmv
        split at hmv
        · simp only [T.ret.injEq, Prod.mk.injEq] at hmv
          obtain ⟨rfl, rfl, -⟩ := hmv
          rw [movSig_append, movSig_append, movSig_tagEv, hM, movSig_fault, List.nil_append,
            List.append_nil]
          exact ⟨⟨nx₀, vs, hv, hpre⟩, fun h => by cases h⟩
        · rename_i hf
          simp only [T.ret.injEq, Prod.mk.injEq] at hmv
          obtain ⟨rfl, rfl, rfl⟩ := hmv
          rw [movSig_append, movSig_append, movSig_tagEv, hM, movSig_nx, List.nil_append]
          have hP := hok nx rfl hf
          exact ⟨⟨nx, _, hP, List.prefix_refl _⟩, fun _ => ⟨l₀, nx, s₁, rfl, hf, hP, rfl⟩⟩
  exact ⟨fun po k k' l hk hmv => (key po k l (.ok ()) k' hk hmv).2 rfl,
    fun po k k' l f hk hmv => (key po k l (.error f) k' hk hmv).1⟩

/-- **A move's views and its step's control facts together** (`StepCtl`, `Bind/ThreadWalk/Ctl.lean`,
is `hc`'s form): a move that ends without a fault is the answer to a run whose end `nx` and state
`s₁` meet `Q`, with its signature admitted by `P` beside `nx`. -/
theorem moveOk_and_ctl {th : ThrG pick} {c : TCtlG (GMem pick)} {P : NxG pick → List LView → Prop}
    {Q : NxG pick → StG (GMem pick) → Prop}
    (hat : th.status = .run c) (h : StepSigQ sm race obs pick m i c th.st th.next P)
    (hc : ∀ o (x : GSh) l nx s₁,
      ((Pg pick m).step i c).run o ((Pg pick m).L.set x th.st) = .ret l (.ok nx, s₁) → Q nx s₁)
    {po : POrc} {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret}
    {l : List (Ev Event BAcc)} (hk : k.get i = some th) (hmv : MoveOk (Pg pick m) po k i l k') :
    ∃ l₀ nx s₁, nx.fault (ε := Outcome) i = none ∧ P nx (movSig sm race obs l) ∧ Q nx s₁ ∧
      k' = k.after (Pg pick m) i th l₀ s₁ nx := by
  obtain ⟨l₀, nx, s₁, hr, hf, hP, hk'⟩ := (moveSigQ_of_step sm race obs hat h).1 po k k' l hk hmv
  exact ⟨l₀, nx, s₁, hf, hP, hc (po.thr i) k.mem l₀ nx s₁ hr, hk'⟩

end Ends

/-! ## Marks -/

section Marks
variable {pick : Pick} {m : Module} {i : Tid} {th : ThrG pick}

/-- **A weaker predicate on the signatures.** -/
theorem MoveSigP.mono {P Q : List LView → Prop} (h : MoveSigP sm race obs pick m i th P)
    (hPQ : ∀ vs, P vs → Q vs) : MoveSigP sm race obs pick m i th Q :=
  ⟨fun po k k' l hk hmv => hPQ _ (h.1 po k k' l hk hmv),
    fun po k k' l f hk hmv =>
      let ⟨vs, hv, hp⟩ := h.2 po k k' l f hk hmv
      ⟨vs, hPQ vs hv, hp⟩⟩

/-- **No judged mark** in a move whose listed signatures have none. -/
theorem MoveSig.noXmark {vss : List (List LView)} (h : MoveSig sm race obs pick m i th vss)
    (hx : ∀ vs ∈ vss, LView.xmark ∉ vs) :
    MoveSigP sm race obs pick m i th fun vs => LView.xmark ∉ vs :=
  MoveSigP.mono sm race obs h fun vs hv => hx vs hv

/-- **No judged mark in a move**, from its signature (a faulting move's is a prefix). -/
theorem MoveSigP.noXmark_move {po : POrc}
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret}
    {l : List (Ev Event BAcc)} (h : MoveSigP sm race obs pick m i th fun vs => LView.xmark ∉ vs)
    (hk : k.get i = some th) :
    (MoveOk (Pg pick m) po k i l k' → LView.xmark ∉ movSig sm race obs l) ∧
    (∀ f, MoveFault (Pg pick m) po k i l f k' → LView.xmark ∉ movSig sm race obs l) :=
  ⟨fun hmv => h.1 po k k' l hk hmv, fun f hmv => by
    obtain ⟨vs, hv, hp⟩ := h.2 po k k' l f hk hmv
    exact fun hm => hv (hp.subset hm)⟩

end Marks

/-! ## Totality: the kinds cover every control of the fragment -/

section Total
variable {pick : Pick}

/-- **A control one of the per-kind lemmas covers**: the set-up, a call target, a return, a frame
at an instruction or terminator of the fragment, the environment frame of a declaration of the
fragment, a thread-library answer (`Bind/ThreadWalk/Views{Acc,Ctl,Lib}.lean`). -/
def CtlKind (m : Module) : TCtlG (GMem pick) → Prop
  | .init _ => True
  | .mach (.call _ _) => True
  | .mach (.ret _ _) => True
  | .mach (.exec (.fn fr) _) =>
    (∃ ins, InstAt m fr ins ∧ ins.inFrag = true) ∨ (∃ tm, TermAt m fr tm ∧ tm.inFrag = true)
  | .mach (.exec (.env e) _) => ∃ dc, m.decls[e.decl]? = some dc ∧ dc.inFrag = true
  | .answer .. => True
  | _ => False

/-- **A spawned thread's start call** (`threadCall`): a call of a function `g` of the module with
one argument, of pointer type, from the default call site. Where the spawning thread has an `errno`
object, the spawned thread's set-up yields it (`.init (pure ct)`, `childCtl`); else the thread
starts at it. -/
def ChildCall (m : Module) (ct : CallTarget) : Prop :=
  ∃ g fn arg, m.funcs[g]? = some fn ∧ ct = { code := .fn g, args := [arg], argTys := [.ptr] }

/-- **The control a spawned thread starts at** (`threadCall`), from the state `s` of the step that
spawns it: where `s` has an `errno` object, the set-up of the thread's own (`initStep`), then its
start call `ct`; else `ct` on the empty stack. -/
def childCtl (s : StG (GMem pick)) (ct : CallTarget) : TCtlG (GMem pick) :=
  if s.addrs.errno.isSome then .init (pure ct) else .mach (.call ct [])

/-- **A well-formed control**: the set-up is the module's entry set-up or a spawned thread's start
call (`ChildCall`); a call target is a
function or a declaration of the module, from a call site whose memory effects do not split
`argmem` (as `Module.rootsNoParam` asks of every call site; so the callee's activation is not
rooted, `needsRoot`); a return carries a value (no unwinding: the fragment has
no `resume` or `invoke`); each running frame is at a point of a function of the module (a block of
it, at most its instruction count); each environment frame is of a declaration of the module, not
started and with no exit pending; an answer is a thread-library one; no wait of another primitive
(`.sync`, `.wait`). The thread invariants (`ThrWfS`, `Bind/ThreadWalk/CtlRest.lean`) imply it. -/
def CtlWf (m : Module) : TCtlG (GMem pick) → Prop
  | .init setup => (∃ f args, setup = entrySetup m f args) ∨
      ∃ ct : CallTarget, setup = pure ct ∧ ChildCall m ct
  | .mach (.call ct _) => ((∃ f fn, ct.code = .fn f ∧ m.funcs[f]? = some fn) ∨
      (∃ d dc, ct.code = .decl d ∧ m.decls[d]? = some dc)) ∧
      ct.site.mem.splitsArgmem = false
  | .mach (.ret r _) => ∃ v, r = .ret v
  | .answer .. => True
  | .mach (.exec (.fn fr) _) => ∃ fn bk, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some bk ∧
      fr.pc ≤ bk.insts.length
  | .mach (.exec (.env e) _) => (∃ dc, m.decls[e.decl]? = some dc) ∧ e.started = false ∧
      e.exit = none
  | _ => False

/-- **A well-formed thread entry**: running at a well-formed control, blocked on a join, or done
(the fragment's only wait is a join's). -/
def ThrWf (m : Module) (th : ThrG pick) : Prop :=
  match th.status with
  | .run c => CtlWf m c
  | .blocked (.join _ _) => True
  | .done _ => True
  | _ => False

/-- **Totality**: in a module of the fragment, a well-formed control is one the per-kind lemmas
cover. -/
theorem ctlKind_of_wf {m : Module} (hfr : m.SumFrag = true) {c : TCtlG (GMem pick)}
    (hc : CtlWf m c) : CtlKind m c := by
  unfold Module.SumFrag at hfr
  rw [Bool.and_eq_true_iff, List.all_eq_true, List.all_eq_true] at hfr
  obtain ⟨hf, hd⟩ := hfr
  cases c with
  | init _ => trivial
  | answer _ _ _ => trivial
  | sync _ _ _ => exact hc.elim
  | wait _ _ => exact hc.elim
  | mach ms =>
    cases ms with
    | call _ _ => trivial
    | ret _ _ => trivial
    | exec cf _ =>
      cases cf with
      | fn fr =>
        obtain ⟨fn, bk, hfn, hbk, hpc⟩ := hc
        have h1 := hf fn (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfn))
        simp only [Bool.and_eq_true, List.all_eq_true] at h1
        have h2 := h1.2 bk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hbk))
        rcases Nat.lt_or_ge fr.pc bk.insts.length with hlt | hge
        · exact .inl ⟨bk.insts[fr.pc], ⟨fn, bk, hfn, hbk, List.getElem?_eq_getElem hlt⟩,
            h2.1 _ (List.getElem_mem hlt)⟩
        · exact .inr ⟨bk.term, ⟨fn, bk, hfn, hbk, List.getElem?_eq_none (by omega), rfl⟩, h2.2⟩
      | env e =>
        obtain ⟨⟨dc, hdc⟩, -⟩ := hc
        exact ⟨dc, hdc,
          (Bool.and_eq_true_iff.mp (hd dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hdc)))).1⟩

end Total

/-! ## No judged mark, in the fragment (`Bind/ThreadWalk/Mark.lean`) -/

section FragMarks
variable {pick : Pick} {m : Module} {i : Tid} {th : ThrG pick}

/-- **A fence of a move without `xmark` marks no parameter and exits no rooted window**: such a
fence views as `xmark` (a parameter mark's offset is `≡ 0 mod 4`, a rooted exit's `5`, so neither
is a defined function's window entry, `≡ 2 mod 4`, or exit, `7`). -/
theorem fence_ok_of_noXmark {l : List (Ev Event BAcc)} (hx : LView.xmark ∉ movSig sm race obs l)
    {md : ByteMode} (hm : (.fence md : BLab O) ∈ movLabs sm race obs l) :
    parOfLoc md.md md.acc = none ∧ winExitOfLoc md.md md.acc = none := by
  have hv : LView.of (.fence md : BLab O) ≠ .xmark := by
    intro h
    apply hx
    simp only [movSig, List.mem_filter, List.mem_map]
    exact ⟨⟨_, hm, h⟩, rfl⟩
  have hfe : fnWinEntryOfLoc md.md md.acc = none ∨ (parOfLoc md.md md.acc = none ∧
      winExitOfLoc md.md md.acc = none) := by
    unfold fnWinEntryOfLoc parOfLoc winExitOfLoc
    by_cases h1 : md.md = .na ∧ md.acc.size = 0 ∧ 6 ≤ md.acc.off ∧ md.acc.off % 4 = 2
    · right; refine ⟨?_, ?_⟩ <;> (split <;> first | rfl | omega)
    · left; split <;> first | rfl | contradiction
  have hfx : fnWinExitOfLoc md.md md.acc = none ∨ (parOfLoc md.md md.acc = none ∧
      winExitOfLoc md.md md.acc = none) := by
    unfold fnWinExitOfLoc parOfLoc winExitOfLoc
    by_cases h1 : md.md = .na ∧ md.acc.size = 0 ∧ md.acc.off = 7
    · right; refine ⟨?_, ?_⟩ <;> (split <;> first | rfl | omega)
    · left; split <;> first | rfl | contradiction
  rcases hfe with hfe | hfe
  · rcases hfx with hfx | hfx
    · simp only [LView.of, hfe, hfx] at hv
      cases hp : parOfLoc md.md md.acc <;> cases hx' : winExitOfLoc md.md md.acc <;>
        simp_all
    · exact hfx
  · exact hfe

end FragMarks

end LLVM2Lean.IR.ThreadWalk
