import Equiv.Ops.MemIntrCopy

/-!
# F4's call sites keep the effect-check fast path

The call-site lemmas of `MemIntrStep`/`MemIntrCopy` (and the load/store lemmas)
assume `StG.accessFree`: no pointer carries a root (`tagged = false`) and every live activation
is `memory(readwrite)`, so `checkEffect` answers nothing and keeps the state. This file shows
that F4's calls keep it, stated over `St.accessFree` directly:

* `memsetExec_accessFree`, `copyExec_accessFree`: `llvm.memset`/`memcpy`/`memmove` at F4's
  call shape (through `memsetExec_run'`/`copyExec_run`: the run is `setMem` or nothing);
* `keepsFree_malloc`, `keepsFree_free`, `keepsFree_puts`, `keepsFree_putchar` (`Libc.exec`'s
  F4 builtins, `keepsFree_exec_F4`): their steps write only the heap and the oracle counters
  (`Fixes StG.nonHeap`, `HeapClass.lean`), `checkFree` only `deferWhy`, and `checkEffect` the
  activations only off the fast path (`keepsFree_checkEffect`);
* `keepsFree_withLimits`, `accessFree_builtin_F4`: under the builtin's own limits, as `envStep`
  runs it, when its attributes' uniform `memory(...)` is `readwrite` (F4's declarations have
  none). The pushed activation is then `readwrite`, and its pop (`exitLimits`) drops it.

Scope: these lemmas cover the `withLimits` segment of `envStep`'s builtin arm. `Libc.prelude`,
`builtinResult` (`exitParams`, a no-op at F4's `{}` parameter attributes) and `Libc.pending` run
outside it; their part is left to the call-site composition (`mallocSite_run`/`freeSite_run`).
Open obligation: the premise `he` reads `e.attrs`, the declaration's attributes met with the call
site's; deriving `e.attrs.mem.uniform? ∈ {none, some .readwrite}` from InF4/CorrP for both is not
yet a lemma.

`KeepsFree x` is the Core's `FixesFrom accessFree true x`. `afProj` (`tagged` and the
activations) is what `accessFree` reads at `Mem`. Instances and mutations (a `memory(read)`
builtin, a tagged state) are in `AccessFreeF4Examples`.
-/

namespace Equiv.Ops
open LLVM2Lean LLVM2Lean.IR FVM

/-- `accessFree` at `Mem`, field by field. In LLVM2Lean (`IR/Sem/State.lean`), it also asks that no activation restrict the `errno` object (each `errnomem` is `readwrite`), when
the state has one (`Addrs.errno`, the start link's global: `Start.errnoAddr`). -/
theorem accessFree_iff (s : St) :
    s.accessFree = true ↔ s.tagged = false ∧ (∀ a ∈ s.acts, a.mem = .readwrite) ∧
      (s.addrs.errno = none ∨ ∀ a ∈ s.acts, a.errnomem = .readwrite) := by
  simp [StG.accessFree, HeapReg.quiet_mem, Option.isNone_iff_eq_none, and_assoc]

/-- **The errno disjunct of `accessFree`** (`IR/Sem/State.lean:1367`): no `errno`
object, or every activation's `errnomem` is `readwrite`. -/
theorem accessFree_errno {s : St} (h : s.accessFree = true) :
    s.addrs.errno = none ∨ ∀ a ∈ s.acts, a.errnomem = .readwrite :=
  ((accessFree_iff s).1 h).2.2

/-- **`accessFree` from its fields**, with every activation `readwrite` on both rights. -/
theorem accessFree_of_rw {s : St} (ht : s.tagged = false)
    (h : ∀ a ∈ s.acts, a.mem = .readwrite ∧ a.errnomem = .readwrite) : s.accessFree = true :=
  (accessFree_iff s).2 ⟨ht, fun a ha => (h a ha).1, .inr fun a ha => (h a ha).2⟩

/-- **`accessFree` carries over to a state with the same `tagged` and `errno` object** whose
activations are each one of the old state's or a fresh one `readwrite` on both rights (a push of
`FnAttrs.act` at an inert attribute record, a pop, any sub-list): the shared step for the
errno conjunct (`IR/Sem/State.lean:1365-1367`). -/
theorem accessFree_of_acts {s s' : St} (h : s.accessFree = true) (ht : s'.tagged = s.tagged)
    (hE : s'.addrs.errno = s.addrs.errno)
    (ha : ∀ a ∈ s'.acts, a ∈ s.acts ∨ (a.mem = .readwrite ∧ a.errnomem = .readwrite)) :
    s'.accessFree = true := by
  obtain ⟨h1, h2, h3⟩ := (accessFree_iff s).1 h
  refine (accessFree_iff s').2 ⟨ht.trans h1, fun a hm => ?_, ?_⟩
  · rcases ha a hm with hm | hm
    · exact h2 a hm
    · exact hm.1
  · rw [hE]
    rcases h3 with h3 | h3
    · exact .inl h3
    · refine .inr fun a hm => ?_
      rcases ha a hm with hm | hm
      · exact h3 a hm
      · exact hm.2

/-- **`x` keeps `accessFree`**: every run from a state on the fast path that ends, with a value
or an outcome, ends on it. -/
abbrev KeepsFree {α : Type} (x : M α) : Prop := FixesFrom (fun s : St => s.accessFree) true x

/-- What `accessFree` reads of a state at `Mem`: `tagged`, the activations and the `errno` object (`Addrs.errno`). -/
def afProj (s : St) : Bool × List Act × Option Ptr := (s.tagged, s.acts, s.addrs.errno)

theorem accessFree_of_afProj {s s' : St} (h : afProj s' = afProj s) :
    s'.accessFree = s.accessFree := by
  simp only [afProj, Prod.mk.injEq] at h
  simp only [StG.accessFree, HeapReg.quiet_mem, h.1, h.2.1, h.2.2]

theorem Fixes.afProj_of_nonHeap {α : Type} {x : M α} (h : Fixes StG.nonHeap x) : Fixes afProj x :=
  h.comp (fun t => (t.tagged, t.acts, t.addrs.errno))

theorem KeepsFree.of_afProj {α : Type} {x : M α} (h : Fixes afProj x) : KeepsFree x :=
  fun _ _ _ _ _ hv hr => (accessFree_of_afProj (h.run hr)).trans hv

/-- `afProj` from the frame of an OS request (`StG.nonHeapOs`: everything but the heap, the
counters and the OS state), which `Libc.outTarget` reads (`Libc/Base.lean:232`). -/
theorem Fixes.afProj_of_nonHeapOs {α : Type} {x : M α} (h : Fixes StG.nonHeapOs x) :
    Fixes afProj x :=
  h.comp (fun t => (t.tagged, t.acts, t.addrs.errno))

/-! ## The builtins' steps

`Fixes StG.nonHeap` (the builtins' leaves, `HeapClass.lean`) gives `Fixes afProj`; `checkEffect`,
the only step that writes the activations, writes them only off the fast path. -/

theorem KeepsFree.map {α β : Type} {x : M α} {g : α → β} (h : KeepsFree x) :
    KeepsFree (g <$> x) := by
  rw [map_eq_pure_bind]
  exact FixesFrom.bind h fun _ => FixesFrom.of_fixes (Fixes.pure' _)

theorem KeepsFree.discard {α : Type} {x : M α} (h : KeepsFree x) :
    KeepsFree (Functor.discard x) := by
  unfold Functor.discard; rw [map_const]; exact h.map

theorem KeepsFree.seq_right {α β : Type} {x : M α} {y : M β} (hx : KeepsFree x)
    (hy : KeepsFree y) : KeepsFree (x *> y) := by
  rw [seqRight_eq_bind]; exact FixesFrom.bind hx fun _ => hy

theorem keepsFree_checkEffect {p : PPtr} {n : Nat} {write defer : Bool} :
    KeepsFree (checkEffect p n write defer : M (List Nat)) := by
  intro o s l r s' hv hr
  rw [run_checkEffect_free hv] at hr
  cases hr; exact hv

/-- The leaves of `Fixes afProj`: those of `Fixes StG.nonHeap`. -/
syntax "af_leaf" : tactic
macro_rules | `(tactic| af_leaf) => `(tactic| (refine Fixes.afProj_of_nonHeap ?_; fixes_leaf))
macro_rules | `(tactic| af_leaf) => `(tactic| exact Fixes.afProj_of_nonHeap (fixes_ub _))
macro_rules | `(tactic| af_leaf) => `(tactic| exact Fixes.afProj_of_nonHeap (fixes_unsupported _))
-- `Libc.outTarget` reads the OS state (`Libc/Base.lean:232-234`)
macro_rules | `(tactic| af_leaf) => `(tactic| exact Fixes.afProj_of_nonHeapOs (LHeapFrame.osReq _ _))

/-- The definitions `af_fixes` unfolds, besides `fixes_unfold`'s. -/
syntax "af_unfold" : tactic
macro_rules | `(tactic| af_unfold) => `(tactic| unfold PPtr.resolveP)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold PPtr.resolveR)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold Libc.natArg)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold Libc.allocOk)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold Libc.allocSucceeds)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold Libc.heapFits)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold Libc.heapAlloc)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold Libc.errnoSet)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold Libc.outEnd?)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold Libc.writeOrFail)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold Libc.freeChecked)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold Libc.freeGuard)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold checkFree)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold Val.asInt)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold Val.asPtr)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold throwIllFormed)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold Libc.write)
-- since v0.2.0: `freeChecked` and `execAlloc`'s free/realloc arms read `PPtr.fixedR`
-- (`Libc.deallocArg`)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold PPtr.fixedR)
-- output goes through `outTarget`/`emitTo` (`Libc/Base.lean:232-269`)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold Libc.outTarget)
macro_rules | `(tactic| af_unfold) => `(tactic| unfold Libc.emitTo)

/-- `fixes_steps` at `afProj`. -/
syntax "af_fixes" : tactic
macro_rules
  | `(tactic| af_fixes) => `(tactic| repeat' (first
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.map ?_
    | with_reducible refine Fixes.seq_right ?_ ?_
    | with_reducible refine Fixes.discard ?_
    | ((with_reducible refine Fixes.modify' ?_); intro _; rfl)
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.dite' (fun _ => ?_) (fun _ => ?_)
    | fixes_leaf
    | af_leaf
    | split
    | fixes_unfold
    | af_unfold))

/-- **A proof of `KeepsFree` that follows the code**: binds, `checkEffect`, and `Fixes afProj`
for the rest. -/
syntax "kf_steps" : tactic
macro_rules
  | `(tactic| kf_steps) => `(tactic| repeat' (first
    | with_reducible exact keepsFree_checkEffect
    | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
    | with_reducible refine KeepsFree.map ?_
    | with_reducible refine KeepsFree.seq_right ?_ ?_
    | with_reducible refine KeepsFree.discard ?_
    | (dsimp only; done)
    | (dsimp only)
    | split
    | (refine KeepsFree.of_afProj ?_; af_fixes; done)))

variable [Who]

theorem keepsFree_cStr {p : PPtr} {max : Option Nat} {defer : Bool} :
    KeepsFree (Libc.cStr p max defer : M (List UInt8)) := by
  unfold Libc.cStr; kf_steps

omit [Who] in
theorem fixes_natArg {w : Nat} {v : Val} : Fixes afProj (Libc.natArg w v : M Nat) := by
  unfold Libc.natArg; af_fixes

theorem fixes_writeOrFail {out : Array Char} :
    Fixes afProj (Libc.writeOrFail out : M (Except Nat Nat)) := by
  unfold Libc.writeOrFail; af_fixes

/-- **The store into the `errno` object keeps the fast path** (`Libc/Base.lean:366-377`):
on it no pointer has a root (`tagged = false`), so the store updates no `noalias` shadow
(`errnoUnaliased`), and the rest is a heap request. -/
theorem keepsFree_errnoStore (code : Option Nat) : KeepsFree (Libc.errnoStore code : M Unit) := by
  unfold Libc.errnoStore
  refine FixesFrom.get_bind fun s hs => ?_
  have ht : s.tagged = false := ((accessFree_iff s).1 hs).1
  simp only [Libc.errnoUnaliased, ht, Bool.not_false, Bool.true_or, Bool.not_true,
    checkForeign_mem]
  split
  · refine KeepsFree.of_afProj ?_
    af_fixes
    all_goals exact absurd ‹false = true› Bool.false_ne_true
  · exact FixesFrom.of_fixes (Fixes.pure' _)

/-- **`errno` set on a failure path keeps the fast path** (`Libc/Base.lean:394-402`):
its check writes nothing, its store is `keepsFree_errnoStore`. -/
theorem keepsFree_errnoSet (e : EnvFrame) (dc : Decl) (failed : Bool) (code : Option Nat) :
    KeepsFree (Libc.errnoSet e dc failed code : M Unit) := by
  unfold Libc.errnoSet
  refine FixesFrom.get_bind fun s _ => ?_
  have hk : KeepsFree (if failed = true then Libc.errnoStore code else pure () : M Unit) := by
    split
    · exact keepsFree_errnoStore code
    · exact FixesFrom.of_fixes (Fixes.pure' _)
  dsimp only
  split
  · exact FixesFrom.bind (KeepsFree.of_afProj (Fixes.afProj_of_nonHeap (fixes_ub _))) fun _ => hk
  · exact hk

theorem keepsFree_freeChecked {dc : Decl} {fam : Fam} {p : PPtr} {nr : Bool} :
    KeepsFree (Libc.freeChecked dc fam p nr : M Unit) := by
  refine KeepsFree.of_afProj ?_
  unfold Libc.freeChecked; af_fixes

theorem keepsFree_malloc (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    KeepsFree (Libc.execAlloc cfg .malloc e dc args : M Libc.Res) := by
  unfold Libc.execAlloc
  split <;> (try simp_all) <;> (repeat' (first | exact keepsFree_errnoSet _ _ _ _ | kf_steps))

theorem keepsFree_free (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    KeepsFree (Libc.execAlloc cfg .free e dc args : M Libc.Res) := by
  unfold Libc.execAlloc
  split <;> (try simp_all) <;> (repeat' (first | exact keepsFree_errnoSet _ _ _ _ | kf_steps))

theorem keepsFree_puts (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    KeepsFree (Libc.execStdio cfg .puts e dc args : M Libc.Res) := by
  unfold Libc.execStdio
  split <;> (try simp_all) <;> (repeat' (first | exact keepsFree_errnoSet _ _ _ _ | exact keepsFree_cStr | kf_steps))

theorem keepsFree_putchar (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    KeepsFree (Libc.execStdio cfg .putchar e dc args : M Libc.Res) := by
  unfold Libc.execStdio
  split <;> (try simp_all) <;> (repeat' (first | exact keepsFree_errnoSet _ _ _ _ | kf_steps))

/-! ## Under the builtin's own limits (`withLimits`) -/

omit [Who] in
theorem keepsFree_modify {g : St → St} (hg : ∀ s, s.accessFree = true → (g s).accessFree = true) :
    KeepsFree (modify g : M Unit) := by
  intro o s l r s' hv hr
  have : (modify g : M Unit).run o s = .ret [] (.ok (), g s) := rfl
  rw [this] at hr
  simp only [T.ret.injEq, Prod.mk.injEq] at hr
  rw [← hr.2.2]; exact hg s hv

omit [Who] in
theorem accessFree_setActs_cons {s : St} {a : Act} (ha : a.mem = .readwrite)
    (he : a.errnomem = .readwrite) (h : s.accessFree = true) :
    (s.setActs (a :: s.acts)).accessFree = true := by
  refine accessFree_of_acts h rfl rfl fun b hb => ?_
  simp only [StG.setActs, List.mem_cons] at hb
  rcases hb with rfl | hb
  · exact .inr ⟨ha, he⟩
  · exact .inl hb

omit [Who] in
theorem accessFree_setActs_tail {s : St} (h : s.accessFree = true) :
    (s.setActs s.acts.tail).accessFree = true :=
  accessFree_of_acts h rfl rfl fun _ hb => .inl (List.mem_of_mem_tail hb)

omit [Who] in
/-- **An activation of a function whose `memory(...)` is the default** (`{}`: no `memory`
attribute, as every inert attribute record) is `readwrite` on both rights. -/
theorem FnAttrs.act_rw {a : FnAttrs} (h : a.mem = {}) (k : Nat) :
    (a.act k).mem = .readwrite ∧ (a.act k).errnomem = .readwrite := by
  simp [FnAttrs.act, h, MemEffects.uniform?]

omit [Who] in
/-- **A function entry (`enterSt`) keeps `accessFree`** when the pushed activation is `readwrite`
on both rights (`FnAttrs.act_rw`: no `memory(...)` attribute). -/
theorem accessFree_enterSt {cfg : SemCfg} {g : FnId} {a : FnAttrs} {s : St}
    (hm : (a.act s.mem.blocks.size).mem = .readwrite)
    (he : (a.act s.mem.blocks.size).errnomem = .readwrite) (h : s.accessFree = true) :
    (enterSt cfg g a s).accessFree = true := by
  refine accessFree_of_acts h rfl rfl fun b hb => ?_
  simp only [enterSt, StG.setMem, StG.setActs, StG.setActive, List.mem_cons] at hb
  rcases hb with rfl | hb
  · exact .inr ⟨hm, he⟩
  · exact .inl hb

omit [Who] in
/-- **The builtin's activation under limits whose uniform `memory(...)` is `readwrite`**
(`withLimits`'s `FnAttrs.envAct`): `readwrite` on both rights. -/
theorem FnAttrs.envAct_rw {a : FnAttrs} (h : a.mem.uniform?.getD .readwrite = .readwrite)
    (k : Nat) : (a.envAct k).mem = .readwrite ∧ (a.envAct k).errnomem = .readwrite :=
  ⟨h, h⟩

theorem keepsFree_exitLimits {stays : Bool} : KeepsFree (exitLimits stays : M Unit) := by
  unfold exitLimits
  split
  · exact FixesFrom.of_fixes (Fixes.pure' _)
  · refine FixesFrom.bind (KeepsFree.of_afProj (Fixes.afProj_of_nonHeap
      (LHeapFrame.access _ _))) fun _ => keepsFree_modify fun _ h => accessFree_setActs_tail h

/-- **A builtin run under its own limits keeps `accessFree`**, when its attributes' uniform
`memory(...)` is `readwrite` (no `memory(...)` attribute: F4's declarations), whether or not its
result keeps the activation open. -/
theorem keepsFree_withLimits {α : Type} (e : EnvFrame) {x : M α} {stays : α → Bool}
    (he : e.attrs.mem.uniform?.getD .readwrite = .readwrite) (hx : KeepsFree x) :
    KeepsFree (withLimits e x stays) := by
  unfold withLimits
  refine FixesFrom.bind (KeepsFree.of_afProj (Fixes.afProj_of_nonHeap
    (LHeapFrame.access _ _))) fun mark => ?_
  refine FixesFrom.bind (keepsFree_modify fun _ h =>
    accessFree_setActs_cons (FnAttrs.envAct_rw he _).1 (FnAttrs.envAct_rw he _).2 h) fun _ => ?_
  refine FixesFrom.bind hx fun r => ?_
  exact FixesFrom.bind keepsFree_exitLimits fun _ => FixesFrom.of_fixes (Fixes.pure' _)

/-- F4's builtins: `malloc`, `free`, `puts`, `putchar` (`FragmentX`'s `libDecls`, besides the
`llvm.mem*` intrinsics). -/
def F4Builtin (f : Libc.Fn) : Prop := f = .malloc ∨ f = .free ∨ f = .puts ∨ f = .putchar

theorem keepsFree_exec_F4 (cfg : SemCfg) (m : Module) {f : Libc.Fn} (hf : F4Builtin f)
    (e : EnvFrame) (dc : Decl) (args : List Val) :
    KeepsFree (Libc.exec cfg m f e dc args : M Libc.Res) := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact keepsFree_malloc cfg e dc args
  · exact keepsFree_free cfg e dc args
  · exact keepsFree_puts cfg e dc args
  · exact keepsFree_putchar cfg e dc args

/-- **The builtin step of `envStep` keeps `accessFree`** for F4's builtins, under attributes whose
`memory(...)` is uniformly `readwrite` (F4's declarations carry none: `{}`). -/
theorem accessFree_builtin_F4 (cfg : SemCfg) (m : Module) {f : Libc.Fn} (hf : F4Builtin f) (e : EnvFrame)
    (dc : Decl) (args : List Val) (he : e.attrs.mem.uniform?.getD .readwrite = .readwrite)
    {o : Orc} {s s' : St} {l : List Event} {r : Except Outcome Libc.Res}
    (hfree : s.accessFree = true)
    (hr : (withLimits e (Libc.exec cfg m f e dc args) Libc.Res.endsRun : M Libc.Res).run o s =
      .ret l (r, s')) : s'.accessFree = true :=
  keepsFree_withLimits e he (keepsFree_exec_F4 cfg m hf e dc args) o s l r s' hfree hr

omit [Who] in
theorem fixes_asInt (w : Nat) (v : Val) : Fixes afProj (Val.asInt w v : M (PVal w)) := by
  unfold Val.asInt; split
  · split
    · exact Fixes.pure' _
    · exact Fixes.throwThe' _
  · exact Fixes.throwThe' _

omit [Who] in
theorem fixes_asPtr (v : Val) : Fixes afProj (Val.asPtr v : M PPtr) := by
  unfold Val.asPtr; split
  · exact Fixes.pure' _
  · exact Fixes.throwThe' _

omit [Who] in
theorem memsetOut_accessFree {s : St} {r : Except Outcome (Unit × Mem)} {es : List Event}
    {e : Except Outcome Val} {s' : St} (h : memsetOut s r = .ret es (e, s')) :
    s'.accessFree = s.accessFree := by
  cases r with
  | ok p => obtain ⟨_, m⟩ := p; cases h; simp
  | error _ => cases h; rfl

/-- **`llvm.memset` keeps `accessFree`**, at F4's call shape (`volatile = false`, no bulk tag). -/
theorem memsetExec_accessFree (fty : FnTy) (w : Nat) (a b d : Ty)
    (hp : fty.params = [a, b, .int w, d]) (q : Ptr) (v : PVal 8) (nb : BitVec w) (fp : FpCfg)
    (o : Orc) (s : St) (hfree : s.accessFree = true) {es : List Event} {e : Except Outcome Val}
    {s' : St}
    (hr : (Intrinsic.exec .memset [.ptr (.val q), .int 8 v, .int w (.val nb), .int 1 (.val 0)]
      fty { bulkLimit := none, fp := fp } : M Val).run o s = .ret es (e, s')) :
    s'.accessFree = true := by
  rw [memsetExec_run' fty w a b d hp q v nb fp o s hfree] at hr
  exact (memsetOut_accessFree hr).trans hfree

/-- **`llvm.memcpy` / `llvm.memmove` keep `accessFree`**, at F4's call shape. -/
theorem copyExec_accessFree (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove) (fty : FnTy)
    (w : Nat) (a b d : Ty) (hp : fty.params = [a, b, .int w, d]) (q r : Ptr) (nb : BitVec w)
    (fp : FpCfg) (o : Orc) (s : St) (hfree : s.accessFree = true) {es : List Event}
    {e : Except Outcome Val} {s' : St}
    (hr : (Intrinsic.exec i [.ptr (.val q), .ptr (.val r), .int w (.val nb), .int 1 (.val 0)]
      fty { bulkLimit := none, fp := fp } : M Val).run o s = .ret es (e, s')) :
    s'.accessFree = true := by
  rw [copyExec_run i hi fty w a b d hp q r nb fp o s hfree] at hr
  exact (memsetOut_accessFree hr).trans hfree

end Equiv.Ops
