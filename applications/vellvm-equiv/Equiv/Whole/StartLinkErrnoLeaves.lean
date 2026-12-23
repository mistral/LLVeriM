import Equiv.Whole.StartLinkErrno
import Equiv.Whole.StateMapComm
import Equiv.Ops.AccessFreeF4
import Equiv.Ops.HeapCallExec

/-!
# (d3) leaves: `withErrno (some q)` commutes with the built-ins' errno-free parts

Part of `errno_step_stmt` (StartLinkErrno.lean, obligation (d3)); the assembly is in
(StartLinkErrnoStep.lean, which imports this file). The leaves here are the parts of `envStep`'s
built-in arm (malloc/free/puts/putchar) that do not read `addrs.errno`, or read it only through
`accessFree`. The kit is `StateMapComm` (`CommAt`, `WOk`), at `W := withErrno (some q)`
(`withErrno_wok`). The route follows the `withOpt` walker (StartLinkOptnoneStepProof.lean).

* `CW q o x` (no guard): the closure rules `cw_*` and the errno-free helpers: `natArg`,
  `allocSucceeds`, `heapFits`, `allocOk`, `heapAlloc`, `emitTo`, `outTarget`, `write`, `writeOrFail`,
  `outEnd?`, `checkFree`, `freeGuard`, `checkDerefBytes`, `exitParams`, `builtinResult`,
  `exitLimits`, `withLimits` (given its body), `beginExit`, `resolveP`, `checkAttrs`, `checkArgs`,
  `prelude`, `fixedR`, `freeChecked` and `free`'s whole exec path (`cw_execFree`; it has no
  `errnoSet`). Pointer resolution reads the exposure tables, not `addrs.errno`.
* `CE q o P x := CommAt (withErrno (some q)) o P x`, any guard `P`, with `ce_*` closure rules.
* `GA t := t.accessFree ∧ every activation errnomem = readwrite`: the guard of the leaves that read
  `accessFree`. Under `GA`, `withErrno (some q)` keeps the fast path (`accessFree_withErrno`), so
  `checkEffect` answers `[]` on both sides (`ce_checkEffect`), and `cStr` follows (`ce_cStr`). The
  `postAt_GA_*` lemmas say each of these keeps `GA` (they keep `afProj`).

Also here: `GA` across `withLimits`/`exitLimits` (`postAt_GA_withLimits`, `ce_withLimits`,
`postAt_GA_exitLimits`, `GA_pushed`), under the attributes' uniform `memory(...)` being `readwrite`
(the declarations carry none), and `malloc`'s exec (`ce_execMalloc`, both runs `mallocExec_run`'s).

Not here: puts/putchar past `outEnd?`/ `writeOrFail`, the prelude, the oracle patch
and the assembly (StartLinkErrnoStep.lean).

`attribute [local semwalk]` does not cross files. To walk with these leaves elsewhere, re-register:
`cw_pure cw_throw cw_throwThe cw_bind cw_get_bind cw_modify cw_map cw_emit cw_liftExcept cw_ub
cw_unsupported cw_throwIllFormed cw_chooseInt cw_chooseEnv cw_getMem cw_memRead cw_access cw_mapM
cw_forIn cw_asInt cw_asPtr cw_natArg cw_allocSucceeds cw_heapFits cw_allocOk cw_heapAlloc cw_emitTo
cw_outTarget cw_write cw_writeOrFail cw_outEnd cw_checkFree cw_freeGuard cw_checkDerefBytes
cw_exitParams cw_builtinResult cw_exitLimits cw_withLimits cw_beginExit cw_resolveP cw_applyLeaf
cw_applyPoison cw_checkAttrs cw_checkArgs cw_prelude cw_fixedR cw_freeChecked cw_execFree`.
`malloc`'s exec: `ce_execMalloc` (no guard but the good answer and the size bound); the pushed
activation: `GA_pushed`.
The `cwalk` macro (semwalk with the `rfl` discharger for `GetInv`) is global.
-/
open LLVM2Lean LLVM2Lean.IR FVM


namespace Equiv.Whole.StartLinkErrno
open Equiv.Whole.StateMapComm
theorem withErrno_wok (q : Ptr) : WOk (withErrno (some q)) :=
  WOk.setAddrs fun a => { a with errno := some q }
end Equiv.Whole.StartLinkErrno

namespace Equiv.Whole.StartLinkErrno.Leaves
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Equiv.Whole.StateMapComm

variable {α β : Type} {q : Ptr} {o : Orc}

/-- `CommAt (withErrno (some q)) o` with no guard: the walker's property. -/
abbrev CW (q : Ptr) (o : Orc) {α : Type} (x : M α) : Prop := CommAt (withErrno (some q)) o (fun _ => True) x

theorem cw_pure (a : α) : CW q o (pure a : M α) := CommAt.pure a
theorem cw_throw (e : Outcome) : CW q o (throw e : M α) := CommAt.throw e
theorem cw_throwThe (e : Outcome) : CW q o (throwThe Outcome e : M α) := CommAt.throwThe e
theorem cw_bind {x : M α} {f : α → M β} (hx : CW q o x) (hf : ∀ a, CW q o (f a)) :
    CW q o (x >>= f) := CommAt.bindU hx hf
/-- The continuation of a `get` reads the state only where `withErrno (some q)` changes nothing. A plain
`def`, so that the walker does not split inside it before the discharger's `rfl`. -/
def GetInv (q : Ptr) {α : Type} (k : St → M α) : Prop := ∀ s, k (withErrno (some q) s) = k s
theorem cw_get_bind {k : St → M α} (hk : GetInv q k) (hc : ∀ s, CW q o (k s)) :
    CW q o (get >>= k) := CommAt.get_bind' (fun s _ => hk s) (fun s _ => hc s)
theorem cw_modify {f : St → St} (hf : ∀ s, f (withErrno (some q) s) = withErrno (some q) (f s)) :
    CW q o (modify f : M PUnit) := CommAt.modify fun s _ => hf s
theorem cw_map (g : α → β) {x : M α} (hx : CW q o x) : CW q o (g <$> x) := CommAt.map g hx
theorem cw_emit (e : Event) : CW q o (SemM.emit e : M Unit) := CommAt.emit e
theorem cw_liftExcept (x : Except Outcome α) : CW q o (IR.liftExcept x : M α) := CommAt.liftExcept x
theorem cw_ub (w : String) : CW q o (ub w : M α) := CommAt.ub w
theorem cw_unsupported (w : String) : CW q o (unsupported w : M α) := CommAt.unsupported w
theorem cw_throwIllFormed (w : String) : CW q o (throwIllFormed w : M α) := CommAt.throwIllFormed w
theorem cw_chooseInt : CW q o (FVM.chooseInt : M Nat) := CommAt.chooseInt (withErrno_wok q)
theorem cw_chooseEnv : CW q o (FVM.chooseEnv : M Nat) := CommAt.chooseEnv (withErrno_wok q)
theorem cw_getMem : CW q o (IR.getMem : M Mem) := CommAt.getMem (withErrno_wok q)
theorem cw_memRead (f : Mem → Except Outcome α) : CW q o (IR.memRead f : M α) :=
  CommAt.memRead (withErrno_wok q) f
theorem cw_access (w : Who) (r : CReq α) : CW q o (LHeap.access (H := Mem) w r : M α) :=
  CommAt.access (withErrno_wok q) w r
theorem cw_mapM {f : α → M β} (hf : ∀ a, CW q o (f a)) (l : List α) : CW q o (l.mapM f) :=
  CommAt.mapM hf (fun _ _ _ _ _ _ _ => trivial) l
theorem cw_forIn {γ : Type} {f : α → γ → M (ForInStep γ)} (hf : ∀ a c, CW q o (f a c)) (l : List α) (c : γ) :
    CW q o (forIn l c f) := CommAt.forIn hf (fun _ _ _ _ _ _ _ _ => trivial) l c
theorem cw_asInt (w : Nat) (v : Val) : CW q o (Val.asInt w v : M (PVal w)) := by
  unfold Val.asInt; split
  · split
    · exact cw_pure _
    · exact cw_throwIllFormed _
  · exact cw_throwIllFormed _
theorem cw_asPtr (v : Val) : CW q o (Val.asPtr v : M PPtr) := by
  unfold Val.asPtr; split
  · exact cw_pure _
  · exact cw_throwIllFormed _

attribute [local semwalk] cw_pure cw_throw cw_throwThe cw_bind cw_get_bind cw_modify cw_map cw_emit
  cw_liftExcept cw_ub cw_unsupported cw_throwIllFormed cw_chooseInt cw_chooseEnv cw_getMem cw_memRead
  cw_access cw_mapM cw_forIn cw_asInt cw_asPtr

macro "cwalk" : tactic => `(tactic| semwalk (disch := first | rfl | (intro _; rfl) | (intro _; intro _; rfl)))

section
variable [Who]

theorem cw_natArg (w : Nat) (v : Val) : CW q o (Libc.natArg w v : M Nat) := by
  unfold Libc.natArg; cwalk
theorem cw_allocSucceeds : CW q o (Libc.allocSucceeds : M Bool) := by
  unfold Libc.allocSucceeds; cwalk
theorem cw_heapFits (cfg : SemCfg) (n f : Nat) : CW q o (Libc.heapFits cfg n f : M Bool) := by
  unfold Libc.heapFits; cwalk
attribute [local semwalk] cw_natArg cw_allocSucceeds cw_heapFits
theorem cw_allocOk (cfg : SemCfg) (n f : Nat) : CW q o (Libc.allocOk cfg n f : M Bool) := by
  unfold Libc.allocOk; cwalk
attribute [local semwalk] cw_allocOk
theorem cw_heapAlloc (cfg : SemCfg) (fam : Fam) (n : Nat) : CW q o (Libc.heapAlloc cfg fam n : M Val) := by
  unfold Libc.heapAlloc; cwalk
attribute [local semwalk] cw_heapAlloc
theorem cw_emitTo (to : Libc.OutTo) (out : List UInt8) : CW q o (Libc.emitTo to out : M Unit) := by
  unfold Libc.emitTo; split <;> cwalk
theorem cw_outTarget (fd : Nat) : CW q o (Libc.outTarget fd : M Libc.OutTo) := by
  unfold Libc.outTarget
  have h : CW q o (LHeap.osReq (H := Mem) ‹Who› OSReq.get) := by
    show CW q o (osReqPlain .get : M _); unfold osReqPlain; cwalk
  cwalk
attribute [local semwalk] cw_emitTo cw_outTarget
theorem cw_write (a : Array Char) (to : Libc.OutTo) : CW q o (Libc.write a to : M Unit) := by
  unfold Libc.write; cwalk
attribute [local semwalk] cw_write
theorem cw_writeOrFail (a : Array Char) (fd : Nat) : CW q o (Libc.writeOrFail a fd : M _) := by
  unfold Libc.writeOrFail; cwalk
theorem cw_outEnd (e : EnvFrame) : CW q o (Libc.outEnd? e : M _) := by
  unfold Libc.outEnd?; cwalk
attribute [local semwalk] cw_writeOrFail cw_outEnd
theorem cw_checkFree (bk : BlockId) (v : Option Ptr) (fam : Option Fam) : CW q o (checkFree bk v fam : M Unit) := by
  unfold checkFree; simp only [HeapReg.freeNote_mem]; cwalk
attribute [local semwalk] cw_checkFree
theorem cw_freeGuard (dc : Decl) (pa : ParamAttrs) (p : PPtr) (fam : Option Fam) (sz : Option Nat) (fr nr : Bool) :
    CW q o (Libc.freeGuard dc pa p fam sz fr nr : M _) := by
  unfold Libc.freeGuard; cwalk
theorem cw_checkDerefBytes (w a : String) (p : Ptr) (n : Nat) : CW q o (checkDerefBytes w a p n : M Unit) := by
  rw [checkDerefBytes_mem]; cwalk
theorem cw_exitParams (u : Bool) (arg : Nat → Option Val) : ∀ (as : List ParamAttrs) (i : Nat),
    CW q o (exitParams false u arg as i : M Unit)
  | [], _ => by unfold exitParams; cwalk
  | a :: as, i => by
    unfold exitParams; unfold poisonParam
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    have := cw_exitParams u arg as (i+1); cwalk
attribute [local semwalk] cw_freeGuard cw_checkDerefBytes cw_exitParams
theorem cw_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val) :
    CW q o (builtinResult e dc args v : M Val) := by
  unfold builtinResult; cwalk
theorem cw_exitLimits (st : Bool) : CW q o (exitLimits st : M Unit) := by
  unfold exitLimits; cwalk
attribute [local semwalk] cw_builtinResult cw_exitLimits
theorem cw_withLimits (e : EnvFrame) {x : M α} (st : α → Bool) (hx : CW q o x) :
    CW q o (withLimits e x st) := by
  unfold withLimits; cwalk
theorem cw_beginExit (e : EnvFrame) (how : EnvExit) : CW q o (beginExit e how : M StepRes) := by
  unfold beginExit; cwalk
attribute [local semwalk] cw_withLimits cw_beginExit

/-! ## Resolution and the argument checks

`PPtr.resolveP` reads the exposure tables, not `addrs.errno`, so it commutes with no guard; so do the
argument checks (`checkAttrs`, `checkArgs`) and the prelude. -/

theorem cw_resolveP (p : PPtr) (n : Nat) (call : Bool) : CW q o (p.resolveP n call : M PPtr) := by
  unfold PPtr.resolveP PPtr.resolveR; cwalk
theorem cw_applyLeaf (md : ValMd) (v : Val) : CW q o (md.applyLeaf v : M Val) := by
  unfold ValMd.applyLeaf PPtr.fixedR; split <;> cwalk
theorem cw_applyPoison (md : ValMd) (v : Val) : CW q o (md.applyPoison v : M Val) := by
  unfold ValMd.applyPoison; split
  · exact cw_bind (cw_mapM (fun _ => cw_applyLeaf md _) _) fun _ => cw_pure _
  · exact cw_applyLeaf md _
attribute [local semwalk] cw_resolveP cw_applyLeaf cw_applyPoison

theorem cw_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    CW q o (checkAttrs what a v : M Val) := by
  unfold checkAttrs; cwalk

theorem cw_checkArgs (what : String) (f : ParamAttrs → ParamAttrs) (ps : List ParamAttrs)
    (args : List Val) : CW q o (checkArgs what f ps args : M (List Val)) := by
  unfold checkArgs
  exact cw_mapM (fun _ => cw_checkAttrs _ _ _) _
attribute [local semwalk] cw_checkAttrs cw_checkArgs

theorem cw_prelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    CW q o (Libc.prelude f e dc : M (List Val)) := by
  unfold Libc.prelude; cwalk

/-! ## The built-ins -/

theorem cw_fixedR (p : PPtr) : CW q o (p.fixedR : M (Option Fixed)) := by
  unfold PPtr.fixedR; split <;> cwalk
attribute [local semwalk] cw_fixedR

theorem cw_freeChecked (dc : Decl) (fam : Fam) (p : PPtr) (nr : Bool) :
    CW q o (Libc.freeChecked dc fam p nr : M Unit) := by
  unfold Libc.freeChecked; cwalk
attribute [local semwalk] cw_freeChecked

/-- **`free`'s whole exec path** commutes with no guard: it has no `errnoSet`. -/
theorem cw_execFree (e : EnvFrame) (dc : Decl) (args : List Val) :
    CW q o (Libc.execAlloc {} .free e dc args : M Libc.Res) := by
  unfold Libc.execAlloc; split <;> (try contradiction) <;> cwalk


/-! ## Under a guard: `CE` and `GA`

`CE q o P x` is `CommAt (withErrno (some q)) o P x` at an arbitrary guard `P`. `GA` is the guard the
errno-reading leaves need: the fast path (`accessFree`) and every activation `errnomem = readwrite`.
Under `GA`, `withErrno (some q)` keeps the fast path (`accessFree_withErrno`), so `checkEffect`
answers `[]` and keeps the state on both sides. -/

/-- `withErrno (some q)` commutes with `x` at `o` from the states with `P`. -/
abbrev CE (q : Ptr) (o : Orc) (P : St → Prop) {α : Type} (x : M α) : Prop :=
  CommAt (withErrno (some q)) o P x

/-- **The guard of the errno-reading leaves**: the fast path, and no activation restricts `errno`. -/
def GA (t : St) : Prop := t.accessFree = true ∧ t.acts.all (·.errnomem == .readwrite) = true

omit [Who] in
/-- Under `GA`, `withErrno (some q)` keeps the fast path (`St.accessFree_setAddrs`). -/
theorem accessFree_withErrno {s : St} (h : GA s) : (withErrno (some q) s).accessFree = true := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨ht, hm, -⟩ := (Equiv.Ops.accessFree_iff s).1 h1
  unfold withErrno
  rw [St.accessFree_setAddrs]
  simp only [ht, Bool.not_false, Bool.true_and, Option.isNone_some, Bool.false_or, h2,
    Bool.and_true, List.all_eq_true, beq_iff_eq]
  exact hm

omit [Who] in
/-- `GA` reads only `afProj` (`tagged`, the activations, `addrs.errno`). -/
theorem GA_of_afProj {s t : St} (h : Equiv.Ops.afProj t = Equiv.Ops.afProj s) (hs : GA s) : GA t := by
  refine ⟨(Equiv.Ops.accessFree_of_afProj h).trans hs.1, ?_⟩
  simp only [Equiv.Ops.afProj, Prod.mk.injEq] at h
  rw [h.2.1]; exact hs.2

omit [Who] in
/-- A computation that keeps `afProj` keeps `GA`. -/
theorem postAt_GA_of_fixes {x : M α} (h : Fixes Equiv.Ops.afProj x) :
    PostAt o GA x fun _ t => GA t :=
  fun _ _ _ _ hs hr => GA_of_afProj (h.run hr) hs

/-! ### Closure rules of `CE` -/

theorem ce_of_cw {P : St → Prop} {x : M α} (h : CW q o x) : CE q o P x := h.mono fun _ _ => trivial
theorem ce_pure {P : St → Prop} (a : α) : CE q o P (pure a : M α) := CommAt.pure a
theorem ce_throw {P : St → Prop} (e : Outcome) : CE q o P (throw e : M α) := CommAt.throw e
theorem ce_bind {P : St → Prop} {Q : α → St → Prop} {x : M α} {f : α → M β} (hx : CE q o P x)
    (hQ : PostAt o P x Q) (hf : ∀ a, CE q o (Q a) (f a)) : CE q o P (x >>= f) := CommAt.bind hx hQ hf
/-- `bind` under `GA`, the first part keeping `GA`. -/
theorem ce_bind_GA {x : M α} {f : α → M β} (hx : CE q o GA x) (hP : PostAt o GA x fun _ t => GA t)
    (hf : ∀ a, CE q o GA (f a)) : CE q o GA (x >>= f) := CommAt.bind hx hP hf
theorem ce_ite {P : St → Prop} {c : Prop} [Decidable c] {x y : M α} (hx : c → CE q o P x)
    (hy : ¬ c → CE q o P y) : CE q o P (if c then x else y) := CommAt.ite hx hy
theorem ce_map {P : St → Prop} (g : α → β) {x : M α} (hx : CE q o P x) : CE q o P (g <$> x) :=
  CommAt.map g hx
theorem ce_mono {P P' : St → Prop} {x : M α} (h : CE q o P x) (hP : ∀ s, P' s → P s) :
    CE q o P' x := CommAt.mono h hP

/-! ### The leaves under `GA` -/

/-- **`checkEffect` under `GA`**: the fast path on both sides, `[]` and the state kept. -/
theorem ce_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    CE q o GA (checkEffect p n w d : M (List Nat)) := by
  intro s hs
  rw [Equiv.Ops.run_checkEffect_free (accessFree_withErrno hs),
    Equiv.Ops.run_checkEffect_free hs.1, mapRes_ret]

theorem postAt_GA_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    PostAt o GA (checkEffect p n w d : M (List Nat)) fun _ t => GA t := by
  intro s l a t hs hr
  rw [Equiv.Ops.run_checkEffect_free hs.1] at hr
  cases hr; exact hs

theorem postAt_GA_access (w : Who) (r : CReq β) :
    PostAt o GA (LHeap.access (H := Mem) w r : M β) fun _ t => GA t :=
  postAt_GA_of_fixes (Equiv.Ops.Fixes.afProj_of_nonHeap (LHeapFrame.access w r))

/-- **`Libc.cStr` under `GA`**: its reads are heap requests, its check is `ce_checkEffect`. -/
theorem ce_cStr (p : PPtr) (mx : Option Nat) (d : Bool) :
    CE q o GA (Libc.cStr p mx d : M (List UInt8)) := by
  unfold Libc.cStr
  refine ce_bind_GA (ce_of_cw (cw_access _ _)) (postAt_GA_access _ _) fun bs => ?_
  dsimp only
  split
  · exact ce_bind_GA (ce_checkEffect _ _ _ _) (postAt_GA_checkEffect _ _ _ _)
      fun _ => ce_of_cw (cw_access _ _)
  · rw [pure_bind]; exact ce_of_cw (cw_access _ _)

theorem postAt_GA_cStr (p : PPtr) (mx : Option Nat) (d : Bool) :
    PostAt o GA (Libc.cStr p mx d : M (List UInt8)) fun _ t => GA t := by
  unfold Libc.cStr
  refine PostAt.bind (postAt_GA_access _ _) fun bs => ?_
  dsimp only
  split
  · exact PostAt.bind (postAt_GA_checkEffect _ _ _ _) fun _ => postAt_GA_access _ _
  · rw [pure_bind]; exact postAt_GA_access _ _

/-- The free path keeps `GA` (it keeps `afProj`, `AccessFreeF4`'s walk). -/
theorem fixes_freeChecked (dc : Decl) (fam : Fam) (p : PPtr) (nr : Bool) :
    Fixes Equiv.Ops.afProj (Libc.freeChecked dc fam p nr : M Unit) := by
  unfold Libc.freeChecked; af_fixes

theorem ce_freeChecked (dc : Decl) (fam : Fam) (p : PPtr) (nr : Bool) :
    CE q o GA (Libc.freeChecked dc fam p nr : M Unit) := ce_of_cw (cw_freeChecked _ _ _ _)
theorem ce_execFree (e : EnvFrame) (dc : Decl) (args : List Val) :
    CE q o GA (Libc.execAlloc {} .free e dc args : M Libc.Res) := ce_of_cw (cw_execFree _ _ _)

theorem postAt_GA_freeChecked (dc : Decl) (fam : Fam) (p : PPtr) (nr : Bool) :
    PostAt o GA (Libc.freeChecked dc fam p nr : M Unit) fun _ t => GA t :=
  postAt_GA_of_fixes (fixes_freeChecked _ _ _ _)

theorem fixes_execFree (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes Equiv.Ops.afProj (Libc.execAlloc {} .free e dc args : M Libc.Res) := by
  unfold Libc.execAlloc; split <;> (try contradiction) <;> af_fixes

theorem postAt_GA_execFree (e : EnvFrame) (dc : Decl) (args : List Val) :
    PostAt o GA (Libc.execAlloc {} .free e dc args : M Libc.Res) fun _ t => GA t :=
  postAt_GA_of_fixes (fixes_execFree _ _ _)

/-! ### `GA` across the built-in's own limits (`withLimits`, `exitLimits`)

The pushed activation `FnAttrs.envAct` is `readwrite` on both rights when the attributes' uniform
`memory(...)` is (`he`; F4's declarations carry none), and the pop drops the head, so `GA` holds
inside and after. -/

omit [Who] in
theorem GA_setActs_cons {s : St} {a : Act} (ha : a.mem = .readwrite) (he : a.errnomem = .readwrite)
    (h : GA s) : GA (s.setActs (a :: s.acts)) := by
  refine ⟨Equiv.Ops.accessFree_setActs_cons ha he h.1, ?_⟩
  have h2 := h.2
  simp only [StG.setActs, List.all_cons, he, beq_self_eq_true, Bool.true_and] at h2 ⊢
  exact h2

omit [Who] in
theorem GA_setActs_tail {s : St} (h : GA s) : GA (s.setActs s.acts.tail) := by
  refine ⟨Equiv.Ops.accessFree_setActs_tail h.1, ?_⟩
  have h2 := h.2
  simp only [StG.setActs, List.all_eq_true] at h2 ⊢
  exact fun a ha => h2 a (List.mem_of_mem_tail ha)

theorem postAt_GA_exitLimits (st : Bool) :
    PostAt o GA (exitLimits st : M Unit) fun _ t => GA t := by
  unfold exitLimits
  split
  · exact PostAt.pure _ fun _ h => h
  · exact PostAt.bind (postAt_GA_access _ _) fun _ => PostAt.modify fun _ h => GA_setActs_tail h

theorem ce_exitLimits (st : Bool) : CE q o GA (exitLimits st : M Unit) := ce_of_cw (cw_exitLimits st)

/-- **`GA` across `withLimits`**: the body keeps `GA`, and the attributes' uniform `memory(...)` is
`readwrite`. -/
theorem postAt_GA_withLimits (e : EnvFrame) {x : M α} (st : α → Bool)
    (he : e.attrs.mem.uniform?.getD .readwrite = .readwrite) (hx : PostAt o GA x fun _ t => GA t) :
    PostAt o GA (withLimits e x st) fun _ t => GA t := by
  unfold withLimits
  refine PostAt.bind (postAt_GA_access _ _) fun mark => ?_
  refine PostAt.bind (PostAt.modify (Q := fun _ t => GA t) fun _ h =>
    GA_setActs_cons (Equiv.Ops.FnAttrs.envAct_rw he mark).1 (Equiv.Ops.FnAttrs.envAct_rw he mark).2 h)
    fun _ => ?_
  refine PostAt.bind hx fun r => ?_
  exact PostAt.bind (postAt_GA_exitLimits _) fun _ => PostAt.pure _ fun _ h => h

/-- **`withLimits` under `GA`**: the body commutes under `GA` and keeps it, and the attributes'
uniform `memory(...)` is `readwrite`. -/
theorem ce_withLimits (e : EnvFrame) {x : M α} (st : α → Bool)
    (he : e.attrs.mem.uniform?.getD .readwrite = .readwrite) (hx : CE q o GA x)
    (hxP : PostAt o GA x fun _ t => GA t) : CE q o GA (withLimits e x st) := by
  unfold withLimits
  refine ce_bind_GA (ce_of_cw (cw_access _ _)) (postAt_GA_access _ _) fun mark => ?_
  refine ce_bind_GA (ce_of_cw (cw_modify fun _ => rfl)) (PostAt.modify (Q := fun _ t => GA t) fun _ h =>
    GA_setActs_cons (Equiv.Ops.FnAttrs.envAct_rw he mark).1 (Equiv.Ops.FnAttrs.envAct_rw he mark).2 h)
    fun _ => ?_
  refine ce_bind_GA hx hxP fun r => ?_
  exact ce_bind_GA (ce_exitLimits _) (postAt_GA_exitLimits _) fun _ => ce_pure _

end

/-! ## `malloc`'s exec and the pushed activation (cuts (A), (B)) -/

/-- `throwThe` runs to its error, the state kept. -/
theorem run_throwThe' {α : Type} (e : Outcome) (o : Orc) (s : St) :
    (throwThe Outcome e : M α).run o s = .ret [] (.error e, s) := rfl

/-- `natArg 64` of anything but a defined `i64` has no ok result. -/
theorem postAt_natArg_bad [Who] {o : Orc} {P : St → Prop} (n : Val)
    (hn : ¬ ∃ nb, n = .int 64 (.val nb)) :
    PostAt o P (Libc.natArg 64 n : M Nat) fun _ _ => False := by
  intro s l a t _ hr
  unfold Libc.natArg Val.asInt at hr
  rcases n with ⟨w, x⟩ <;> simp only [] at hr
  all_goals try (simp [throwIllFormed, SemM.run_bind, run_throwThe'] at hr; done)
  by_cases hw : w = 64
  · subst hw
    rcases x with x | _
    · exact hn ⟨x, rfl⟩
    · simp [ub] at hr
  · simp [hw, throwIllFormed, SemM.run_bind, run_throwThe'] at hr

/-- **`GA` across the pushed activation** of attributes with no `memory(...)` (`FnAttrs.envAct`,
Frame.lean:241). -/
theorem GA_pushed {s : St} (a : FnAttrs) (mark : Nat) (hm : a.mem = {}) (h : GA s) :
    GA (s.setActs (a.envAct mark :: s.acts)) := by
  have he : a.mem.uniform?.getD .readwrite = .readwrite := by rw [hm]; rfl
  exact GA_setActs_cons (Equiv.Ops.FnAttrs.envAct_rw he mark).1 (Equiv.Ops.FnAttrs.envAct_rw he mark).2 h

/-- **`malloc`'s exec** commutes with `withErrno (some q)`, at the good answer `o.int N ≠ 1` and a
size below `Mem.maxAlloc`: both runs are `mallocExec_run`'s, whose result is non-null, so `errnoSet`'s
`failed` is `false` on both sides. The other argument shapes throw before any state change. -/
theorem ce_execMalloc [Who] (q : Ptr) (o : Orc) (N : Nat) (e : EnvFrame) (dc : Decl) (args : List Val)
    (hok : o.int N ≠ 1)
    (hmax : ∀ w : BitVec 64, args.head? = some (.int 64 (.val w)) → w.toNat < Mem.maxAlloc) :
    CE q o (fun t => HasTicks.tick t .int = N ∧ 0 < t.mem.blocks.size)
      (Libc.execAlloc {} .malloc e dc args : M Libc.Res) := by
  by_cases hg : ∃ nb, args = [.int 64 (.val nb)]
  · obtain ⟨nb, rfl⟩ := hg
    intro s ⟨hN, hb⟩
    subst hN
    have hW := withErrno_wok q
    have hmx := hmax nb rfl
    rw [Equiv.Ops.mallocExec_run {} rfl e dc nb o s hok hmx hb,
      Equiv.Ops.mallocExec_run {} rfl e dc nb o (withErrno (some q) s) hok hmx
        (by rw [hW.hM]; exact hb)]
    have hM : (withErrno (some q) s).mem = s.mem := hW.hM s
    have hT : HasTicks.tick (HasTicks.bump (withErrno (some q) s) .int) .int =
        HasTicks.tick (HasTicks.bump s .int) .int := rfl
    simp only [hM, hT]
    generalize s.mem.malloc .malloc nb.toNat 16 true _ = r
    rcases r with e' | ⟨p, m'⟩ <;> simp only [Equiv.Ops.mallocOut, mapRes_ret] <;> rfl
  · match args, hg with
    | [], _ => unfold Libc.execAlloc; exact CommAt.throwThe _
    | [n], hg =>
      have hn : ¬ ∃ nb, n = .int 64 (.val nb) := by rintro ⟨nb, rfl⟩; exact hg ⟨nb, rfl⟩
      unfold Libc.execAlloc
      exact CommAt.bind (ce_of_cw (cw_natArg 64 n)) (postAt_natArg_bad n hn)
        fun _ _ h => h.elim
    | _ :: _ :: _, _ => unfold Libc.execAlloc; exact CommAt.throwThe _

end Equiv.Whole.StartLinkErrno.Leaves
