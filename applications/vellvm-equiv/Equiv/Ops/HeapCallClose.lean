import LLVM2Lean
import Equiv.Ops.HeapCallSite
import Equiv.FragmentX
import Equiv.Sim.VMainF1

/-!
# Closing `malloc`/`free` call-site premises at F4

`Ops/HeapCallSite.lean`'s `mallocSite_sim`/`freeSite_sim` take `hK`, and `free`'s also takes `hcut`, `hff` and `hnz`.
Here they come from two run invariants and from Vellvm's `malloc`:

* `PlainActs acts`: every live activation has no parameter shadows (`params = []`), no
  external limits (`ext = none`), and full rights on inaccessible and errno memory (`kindsFree`).
  At F4 every activation is a defined function's (`FnAttrs.act`, `act_plain`: the definition's
  attributes are inert, so `mem = {}`; F4 has no parameter attributes), or the built-in's
  (`envAct {}`, pushed and popped inside the call: `s'.acts = s.acts`). Gives `hK`
  (`hK_of_plain`) and `hcut` (`hcut_of_plain`).
* `NofreeYoung acts b`: every live `nofree` activation began no later than block `b` was made
  (`nofree` is inert, `Fragment.inertFnAttr`, so F4 may carry it). With `PlainActs` it gives `hff`
  (`hff_of_plain`). It holds for a block `malloc` made while every live mark was at most the block
  count (`nofreeYoung_malloc`, `malloc_blk`); at F4 `free`'s argument is a `mallocRoots` local of
  the same definition (`FragX.freeOk`), so the block was made in the innermost activation.
* `hnz`: Vellvm's `malloc` returns a positive address (`handle_malloc_addr_pos`, from
  `next_key_with_alignment`); `freeSite_close` takes `0 < addr`.
* `free(null)`: `freeSite_null_close`: both sides return with memory unchanged (`Mem.free_null`;
  Vellvm's `handle_free` is `pure ()` for address 0, C11 7.22.3.3). F4's `freeOk` makes `free`'s
  argument a `mallocRoots` local, so a literal `null` is excluded syntactically; a null there comes
  only from `malloc` returning null, on exhaustion (no-claim, OOM/D-0048) or by the oracle's failure
  choice (D-0047, both-allowed, outside `LibOk`). So `freeSite_null_close` is a completeness lemma
  that `equiv_F4` at `Orc.zero` does not use; the step composition takes the `null`/`0` link from
  `PtrRel.null`/`wildNull`, not from the two independent premises.
* `hpos` (`malloc(0)`, D-0004/D-0005): F4's `libArgsOk` admits a literal size whose `i64` value,
  the literal mod `2^64`, is positive (`FragX.libArgsOk_malloc`). Both front ends wrap a wide literal
  to that value (LLVM2Lean's elaborator as LLVM's `APSInt::extOrTrunc`, `Frontend/Raw.lean`; Vellvm's
  `coerce_integer_to_int`), so `nb = BitVec.ofInt 64 (litInt x)` and `0 < nb.toNat`
  (`FragX.malloc_lit_pos`; mutation `libArgs_malloc_wrap`: `malloc(i64 2^64)` wraps to 0 and is
  rejected; instance `libArgs_malloc_wide`: `malloc(i64 2^64 + 16)` is accepted).

`mallocSite_close`/`freeSite_close` restate the site lemmas with these premises. They also return
`PlainActs` of the final state, and for `malloc` the facts the caller's step needs: a positive
address and the new block id.

Both invariants are also given per frame in `RelF3.FramesF3`'s shape (`PlainFrame`, `YoungFrame`).

Run-level: `LiveMarks` (every live mark ≤ blocks.size) with its preservation
lemmas per kind of activation update and over a whole call (`liveMarks_enter`, `_push`, `_tail`,
`_map`, `_call`), per frame as `LiveFrame`, and `nofreeYoung_malloc_live`.
The local-to-block link for `mallocRoots` locals is in `HeapRoots.lean`
(`RootVal`, `RootsInv`, `freeSite_root`); a double free stays with `GlueF4.FreeOk`, a `RunHypF4`
conjunct.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Ops.HeapSite
variable [Who]

/-- The live activations are plain: no parameter shadows, no external limits, full rights on
inaccessible and errno memory. -/
def PlainActs (acts : List Act) : Prop :=
  ∀ a ∈ acts, a.params = [] ∧ a.ext = none ∧ a.kindsFree = true

/-- Every live activation whose function is `nofree` began no later than block `b` was made. -/
def NofreeYoung (acts : List Act) (b : BlockId) : Prop :=
  ∀ a ∈ acts, a.nofree = true → a.mark ≤ b

theorem hK_of_plain {s : St} (h : PlainActs s.acts) : s.acts.all (·.kindsFree) = true :=
  List.all_eq_true.2 fun a ha => (h a ha).2.2

theorem envAct_ext (a : FnAttrs) (mark : Nat) : (a.envAct mark).ext = none := rfl
theorem envAct_params (a : FnAttrs) (mark : Nat) : (a.envAct mark).params = [] := rfl
theorem envAct_nofree (a : FnAttrs) (mark : Nat) : (a.envAct mark).nofree = a.nofree := rfl
theorem envAct_empty_ext (mark : Nat) : (({} : FnAttrs).envAct mark).ext = none := rfl
theorem envAct_empty_params (mark : Nat) : (({} : FnAttrs).envAct mark).params = [] := rfl
theorem envAct_empty_nofree (mark : Nat) : (({} : FnAttrs).envAct mark).nofree = false := rfl

theorem hcut_of_plain {s : St} (h : PlainActs s.acts) (a : FnAttrs) (b : BlockId) :
    ∀ m : Mem, ((pushed a s).setMem m).extFreeCut? b = none := by
  intro m
  have : ((pushed a s).setMem m).extLimits = [] := by
    simp only [StG.extLimits, pushed]
    show List.filterMap _ (a.envAct s.mem.blocks.size :: s.acts) = []
    rw [List.filterMap_cons, envAct_ext]
    simp only [Option.map_none]
    exact List.filterMap_eq_nil_iff.2 fun a ha => by simp [(h a ha).2.1]
  simp [StG.extFreeCut?, this]

/-- `free`'s own activation must not be `nofree` (`hnf`): a `nofree` `free` breaks its own
attribute on a block older than the call (D-0023). -/
theorem hff_of_plain {s : St} (h : PlainActs s.acts) {a : FnAttrs} (hnf : a.nofree = false)
    {b : BlockId} (hy : NofreeYoung s.acts b)
    (via : Option Ptr) : (pushed a s).freeForbiddenVia b via = false := by
  have key : ∀ vias : List (Option Ptr), (pushed a s).freeForbidden b vias = false := by
    intro vias
    simp only [StG.freeForbidden, HeapReg.foreignFree_mem, HeapReg.newer_mem, Bool.false_or]
    show List.any (a.envAct s.mem.blocks.size :: s.acts) _ = false
    simp only [List.any_cons, Bool.or_eq_false_iff, List.any_eq_false]
    have hb : ∀ a ∈ s.acts, ∀ v, a.forbidsFree Mem.since b v = false := by
      intro a ha v
      simp only [Act.forbidsFree, Act.paramForbidsFree, (h a ha).1, List.any_nil, Bool.or_false]
      cases hn : a.nofree
      · simp
      · simp [Mem.since, hy a ha hn]
    refine ⟨?_, fun a ha => ?_⟩
    · simp [Act.forbidsFree, Act.paramForbidsFree, envAct_nofree, envAct_params, hnf]
    · simp [hb a ha]
  cases via <;> simp [StG.freeForbiddenVia, key]

/-- Marks are block counts at entry: a block made in the innermost activation (id ≥ its mark) is
young for every older activation whose mark is no larger. -/
theorem nofreeYoung_of_marks {acts : List Act} {M b : BlockId} (hm : ∀ a ∈ acts, a.mark ≤ M)
    (hb : M ≤ b) : NofreeYoung acts b := fun a ha _ => Nat.le_trans (hm a ha) hb

/-- The activation of an F4 definition (inert function attributes, no parameter attributes). -/
theorem act_plain (a : FnAttrs) (mark : Nat) (hm : a.mem = {}) :
    (a.act mark).params = [] ∧ (a.act mark).ext = none ∧ (a.act mark).kindsFree = true := by
  refine ⟨rfl, rfl, ?_⟩
  simp [FnAttrs.act, Act.kindsFree, hm]

/-! ## In `RelF3.FramesF3`'s shape

`FramesF3` has `∃ x, s.acts = x :: s0.acts`: inside a definition's body the
activations are the caller's `s0.acts` with the definition's own on top. The two invariants are
stated per frame in that shape, so the step composition adds one conjunct per frame. -/

/-- The frame's own activation is plain, on top of the caller's. -/
def PlainFrame (s0 s : St) : Prop :=
  ∃ x, s.acts = x :: s0.acts ∧ x.params = [] ∧ x.ext = none ∧ x.kindsFree = true

/-- The frame's own activation, if `nofree`, began no later than block `b`, on top of the
caller's. -/
def YoungFrame (s0 s : St) (b : BlockId) : Prop :=
  ∃ x, s.acts = x :: s0.acts ∧ (x.nofree = true → x.mark ≤ b)

theorem plainActs_of_frame {s0 s : St} (hf : PlainFrame s0 s) (h0 : PlainActs s0.acts) :
    PlainActs s.acts := by
  obtain ⟨x, hx, hp, he, hk⟩ := hf
  rw [hx]; intro a ha
  rcases List.mem_cons.1 ha with rfl | ha
  · exact ⟨hp, he, hk⟩
  · exact h0 a ha

theorem nofreeYoung_of_frame {s0 s : St} {b : BlockId} (hf : YoungFrame s0 s b)
    (h0 : NofreeYoung s0.acts b) : NofreeYoung s.acts b := by
  obtain ⟨x, hx, hy⟩ := hf
  rw [hx]; intro a ha
  rcases List.mem_cons.1 ha with rfl | ha
  · exact hy
  · exact h0 a ha

/-- An F4 definition's frame is plain (`act_plain`). -/
theorem plainFrame_act {s0 s : St} (a : FnAttrs) (mark : Nat) (hm : a.mem = {})
    (hx : s.acts = a.act mark :: s0.acts) : PlainFrame s0 s :=
  ⟨_, hx, act_plain a mark hm⟩

/-- The block `Mem.malloc` makes is the next one. -/
theorem malloc_blk {m m' : Mem} {n c : Nat} {q : Ptr} (hmax : n < Mem.maxAlloc)
    (hr : m.malloc .malloc n 16 true c = .ok (q, m')) : q.blk = m.blocks.size := by
  unfold Mem.malloc at hr
  simp only [Bool.not_true, Bool.false_or, show ¬ Mem.maxAlloc ≤ n by omega, decide_false] at hr
  obtain ⟨x, -, hp, -⟩ := Mem.alloc_eq_ok hr
  rw [hp]

/-- When every live activation's mark is at most the block count (marks are block counts at entry,
and blocks are only added), the block `malloc` makes is young for all of them. -/
theorem nofreeYoung_malloc {acts : List Act} {m m' : Mem} {n c : Nat} {q : Ptr}
    (hm : ∀ a ∈ acts, a.mark ≤ m.blocks.size) (hmax : n < Mem.maxAlloc)
    (hr : m.malloc .malloc n 16 true c = .ok (q, m')) : NofreeYoung acts q.blk :=
  nofreeYoung_of_marks hm (by rw [malloc_blk hmax hr]; exact Nat.le_refl _)

/-! ## The run invariant `LiveMarks`

Every live activation's mark is at most the block count. A mark is the block count when the
activation is pushed (`enterSt`: `a.act s.mem.blocks.size`, the memory `pushMem`'s, which keeps the
blocks; `pushAct`: `actMark`), a pop drops the top activation (`setActs s.acts.tail`), the other
activation updates (`bindRoots`, `Act.noteWrite`, `relaxNone`) keep the mark, and the block count
only grows: per operation by `MemInst.GRel.count`, over a whole call by `Module.call_kept_run`
(`CallKept.grel`) read through `count_glob`. So it holds along an F4 run; in `RelF3.FramesF3`'s
shape it is `LiveFrame` per frame on top of the caller's `LiveMarks`. It gives `NofreeYoung` for the
block `malloc` makes (`nofreeYoung_malloc_live`), `hff`'s input. -/

/-- Every live activation's mark is at most the block count. -/
def LiveMarks (s : St) : Prop := ∀ a ∈ s.acts, a.mark ≤ s.mem.blocks.size

/-- The same activations over at least as many blocks. -/
theorem liveMarks_mono {s s' : St} (h : LiveMarks s) (ha : s'.acts = s.acts)
    (hb : s.mem.blocks.size ≤ s'.mem.blocks.size) : LiveMarks s' := by
  intro a hm; rw [ha] at hm; exact Nat.le_trans (h a hm) hb

/-- A state with no activations (the run's start, before `@main` is entered). -/
theorem liveMarks_nil {s : St} (h : s.acts = []) : LiveMarks s := by
  intro a ha; rw [h] at ha; cases ha

/-- Entering a function: its activation's mark is the block count, and `pushMem` keeps the
blocks. -/
theorem liveMarks_enter (cfg : SemCfg) (f : FnId) (a : FnAttrs) {s : St} (h : LiveMarks s) :
    LiveMarks (enterSt cfg f a s) := by
  intro x hx
  simp only [enterSt_acts, List.mem_cons] at hx
  show x.mark ≤ (pushMem cfg f s.mem).blocks.size
  show x.mark ≤ s.mem.blocks.size
  rcases hx with rfl | hx
  · exact Nat.le_refl _
  · exact h x hx

/-- Pushing an activation whose mark is at most the block count (`pushAct`'s `actMark`). -/
theorem liveMarks_push {s s' : St} (x : Act) (h : LiveMarks s) (ha : s'.acts = x :: s.acts)
    (hx : x.mark ≤ s'.mem.blocks.size) (hb : s.mem.blocks.size ≤ s'.mem.blocks.size) :
    LiveMarks s' := by
  intro y hy; rw [ha] at hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hx
  · exact Nat.le_trans (h y hy) hb

/-- Popping the top activation (`setActs s.acts.tail`). -/
theorem liveMarks_tail {s s' : St} (h : LiveMarks s) (ha : s'.acts = s.acts.tail)
    (hb : s.mem.blocks.size ≤ s'.mem.blocks.size) : LiveMarks s' := by
  intro y hy; rw [ha] at hy
  exact Nat.le_trans (h y (List.mem_of_mem_tail hy)) hb

/-- An update of the activations that keeps every mark (`bindRoots`, `noteWrite`, `relaxNone`). -/
theorem liveMarks_map {s s' : St} (g : Act → Act) (hg : ∀ a, (g a).mark = a.mark)
    (h : LiveMarks s) (ha : s'.acts = s.acts.map g) (hb : s.mem.blocks.size ≤ s'.mem.blocks.size) :
    LiveMarks s' := by
  intro y hy; rw [ha] at hy
  obtain ⟨a, ha', rfl⟩ := List.mem_map.1 hy
  rw [hg]; exact Nat.le_trans (h a ha') hb

/-- A whole call that returns adds blocks only (`Module.call_kept_run`, `count_glob`). -/
theorem blocks_call {cfg : SemCfg} {m : Module} (c : CallTarget) {o : Orc} {s s' : St}
    {l : List Event} {r : Ret} (hr : (Module.call cfg m c).run o s = .ret l (.ok r, s')) :
    s.mem.blocks.size ≤ s'.mem.blocks.size := by
  rw [MemInst.count_glob s.mem, MemInst.count_glob s'.mem]
  exact (Module.call_kept_run c hr).grel.count

/-- A whole call that returns to the caller's activations keeps `LiveMarks`. -/
theorem liveMarks_call {cfg : SemCfg} {m : Module} (c : CallTarget) {o : Orc} {s s' : St}
    {l : List Event} {r : Ret} (hr : (Module.call cfg m c).run o s = .ret l (.ok r, s'))
    (h : LiveMarks s) (ha : s'.acts = s.acts) : LiveMarks s' :=
  liveMarks_mono h ha (blocks_call c hr)

/-- `LiveMarks` per frame, in `RelF3.FramesF3`'s shape: the frame's own activation, on top of the
caller's, has its mark at most the block count. -/
def LiveFrame (s0 s : St) : Prop := ∃ x, s.acts = x :: s0.acts ∧ x.mark ≤ s.mem.blocks.size

theorem liveMarks_of_frame {s0 s : St} (hf : LiveFrame s0 s) (h0 : LiveMarks s0)
    (hb : s0.mem.blocks.size ≤ s.mem.blocks.size) : LiveMarks s := by
  obtain ⟨x, hx, hm⟩ := hf
  exact liveMarks_push x h0 hx hm hb

/-- The frame entered by `enterSt`. -/
theorem liveFrame_enter (cfg : SemCfg) (f : FnId) (a : FnAttrs) (s : St) :
    LiveFrame s (enterSt cfg f a s) :=
  ⟨_, enterSt_acts cfg f a s, Nat.le_refl _⟩

/-- A frame stays live as blocks are added under the same activations (a step of the body, or a
whole call the body makes, `blocks_call`). -/
theorem liveFrame_mono {s0 s s' : St} (hf : LiveFrame s0 s) (ha : s'.acts = s.acts)
    (hb : s.mem.blocks.size ≤ s'.mem.blocks.size) : LiveFrame s0 s' := by
  obtain ⟨x, hx, hm⟩ := hf
  exact ⟨x, ha.trans hx, Nat.le_trans hm hb⟩

/-- `hff`'s `NofreeYoung` for the block `malloc` makes, from `LiveMarks` of the state it runs in. -/
theorem nofreeYoung_malloc_live {s : St} {m' : Mem} {n c : Nat} {q : Ptr} (h : LiveMarks s)
    (hmax : n < Mem.maxAlloc) (hr : s.mem.malloc .malloc n 16 true c = .ok (q, m')) :
    NofreeYoung s.acts q.blk :=
  nofreeYoung_malloc h hmax hr

/-! ## `free(null)` -/

theorem freeGuard_null (dc : Decl) (pa : ParamAttrs) (nr : Bool) (o : Orc) (s : St) :
    (Libc.freeGuard dc pa (.val Ptr.null) (some .malloc) none true nr : M (Option String)).run o s =
      .ret [] (.ok none, s) := by
  unfold Libc.freeGuard
  simp

theorem freeExec_null (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (o : Orc) (s : St) :
    (Libc.execAlloc cfg .free e dc [.ptr (.val Ptr.null)] : M Libc.Res).run o s =
      freeOut s (.ok s.mem) := by
  unfold Libc.execAlloc Libc.freeChecked
  simp only [Val.asPtr, PPtr.resolveP, PPtr.resolveR, pure_bind, bind_assoc]
  -- since v0.2.0: `freeChecked` first reads the block's fixed fields for `Libc.deallocArg`, which
  -- leaves null as it is
  unfold PPtr.fixedR
  simp only [access_mem, memAccess, Libc.deallocArg_val, ite_self]
  rw [SemM.run_bind, run_memRead]; simp only [T.ret_bind, T.prepend_nil]
  rw [SemM.run_bind, freeGuard_null dc _ _ o s]
  simp only [T.ret_bind, T.prepend_nil, access_mem, memAccess_free]
  rw [SemM.run_bind, run_memWrite]
  simp only [Mem.free_null, T.ret_bind, T.prepend_nil, ne_eq, not_true_eq_false, ↓reduceIte]
  rfl


theorem free_env_null (m : Module) (e : EnvFrame) (dc : Decl) (a : BitVec 64) (o : Orc) (s : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hst : e.started = false) (hex : e.exit = none)
    (ha : EnvPlain e.attrs) (hargs : e.args = [.ptr (.val Ptr.null)])
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val Ptr.null).addr? s.mem = some a) :
    ∃ s', (envStep {} m e : M StepRes).run o s =
      .ret [] (.ok (.inr (.inl (.ret .unit))), s') ∧ s'.mem = s.mem ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged := by
  have hx := freeExec_null {} e dc o (pushed e.attrs s)
  rw [show (pushed e.attrs s).mem = s.mem from rfl] at hx
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
    free_prelude e dc Ptr.null a o s ha hargs hpa hK hp, withLimits, exitLimits, Libc.Res.endsRun,
    Libc.exec, run_memRead_size]
  rw [show s.setActs _ = pushed e.attrs s from rfl, hx]
  have hnr : e.attrs.noreturn = false := ha.noreturn
  simp [freeOut, builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa,
    pending_none _ _ dc m _ ha.mem hK ht, pushed]

theorem freeSite_null_run (m : Module) (d : DeclId) (dc : Decl) (a : BitVec 64)
    (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val Ptr.null).addr? s.mem = some a) :
    ∃ s', (Module.call {} m ⟨.decl d, [.ptr (.val Ptr.null)], tys, site⟩ : M Ret).run o s =
      .ret [] (.ok (.ret .unit), s') ∧ s'.mem = s.mem ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged := by
  obtain ⟨s', hs, hm, hac, hk1, hk2, hk3⟩ := free_env_null m
    { decl := d, args := [.ptr (.val Ptr.null)], argTys := tys, attrs := dc.attrs.meet site }
    dc a o s hd hb hrep rfl rfl hat rfl hpa hK ht hp
  exact ⟨s', call_env_ret m d dc _ tys site o s s' _ _ hd hs, hm, hac, hk1, hk2, hk3⟩

section Agree
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- Vellvm's `malloc` returns a positive address. -/
theorem handle_malloc_addr_pos (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (al : N)
    (vs vs' : VState) (v : VPtr)
    (hr : runMemE (handle_malloc [.DVALUE_I sz x] al) vs = .raise_ret (vs', v)) : 0 < v.1.toInt := by
  rw [handle_malloc_I, runMemE_malloc_bytes] at hr
  cases hr
  exact Equiv.Sim.VMainF1.next_key_pos _ _

/-- **`malloc` at an F4 call site**: `mallocSite_sim` with `hK` from `PlainActs`. -/
theorem mallocSite_close (μ : MemMap) (gs) (vs : VState) (m : Module) (d : DeclId) (dc : Decl)
    (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (nb : BitVec 64) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s : St) (q : Ptr) (m' : Mem)
    (h : MemInv μ vs s.mem) (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat) (hpos : 0 < nb.toNat)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hok : o.int (HasTicks.tick s .int) ≠ 1) (hmax : nb.toNat < Mem.maxAlloc)
    (hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (HasTicks.tick (HasTicks.bump s .int) .int)) = .ok (q, m')) :
    ∃ s' vs' v μ',
      (Module.call {} m ⟨.decl d, [.int 64 (.val nb)], tys, site⟩ : M Ret).run o s =
        .ret [] (.ok (.ret (.ptr (.val q))), s') ∧ s'.mem = m' ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged ∧
      runMemE (handle_malloc [.DVALUE_I sz x] 8) vs = .raise_ret (vs', v) ∧
      μ.Le μ' ∧ MemInv μ' vs' m' ∧ ValRel μ'.ι ptrT (vptr v) (.ptr (.val q)) ∧
      0 < v.1.toInt ∧ q.blk = s.mem.blocks.size ∧ PlainActs s'.acts := by
  obtain ⟨s', vs', v, μ', hc, hm, hac, hk1, hk2, hk3, hv, hle, hinv, hval⟩ := mallocSite_sim μ gs vs m d dc sz x nb
    tys site o s q m' h hpad hn hpos hd hb hrep hat hpa (hK_of_plain hplain) ht hok hmax hr
  exact ⟨s', vs', v, μ', hc, hm, hac, hk1, hk2, hk3, hv, hle, hinv, hval, handle_malloc_addr_pos sz x 8 vs vs' v hv,
    malloc_blk hmax hr, hac ▸ hplain⟩

/-- **`free` at an F4 call site**: `freeSite_sim` with `hK`, `hcut` from `PlainActs`, `hff` from
`NofreeYoung` (the block was made after every live `nofree` activation began) and `hnf` (the call
itself is not `nofree`), and `hnz` from a positive address (a `malloc` result,
`handle_malloc_addr_pos`). -/
theorem freeSite_close (μ : MemMap) (gs) (vs : VState) (m : Module) (d : DeclId) (dc : Decl)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (a : BitVec 64)
    (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St) (m' : Mem)
    (h : MemInv μ vs s.mem) (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hyoung : NofreeYoung s.acts b)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : -2 ^ 64 < addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hapos : 0 < addr.toInt)
    (hD4 : ∀ k fam, s.mem.meta? b = some k → k.kind = .heap fam → k.live = .alive → 0 < k.size)
    (hroot : ∀ ps, Vellvm.Utils.IntMaps.lookup addr (heapV vs) = some ps →
      ∀ p ∈ ps, VPtr.aid? p = some aid)
    (hfam : ∀ k fam, s.mem.meta? b = some k → k.kind = .heap fam → fam = .malloc)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat : EnvPlain (dc.attrs.meet site))
    (hnf : (dc.attrs.meet site).nofree = false)
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hp : (PPtr.val (blockPtr b addr base)).addr? s.mem = some a)
    (hr : s.mem.free .malloc (.val (blockPtr b addr base)) = .ok m') :
    ∃ s' vs',
      (Module.call {} m ⟨.decl d, [.ptr (.val (blockPtr b addr base))], tys, site⟩ : M Ret).run
          o s = .ret [] (.ok (.ret .unit), s') ∧ s'.mem = m' ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged ∧
      runMemE (handle_free [.DVALUE_Pointer (addr, some [aid])]) vs = .raise_ret (vs', ()) ∧
      MemInv μ vs' m' ∧ PlainActs s'.acts := by
  obtain ⟨s', vs', hc, hm, hac, hk1, hk2, hk3, hv, hinv⟩ := freeSite_sim μ gs vs m d dc addr aid b base a tys site
    o s m' h hpad hι hoff (by omega) hD4 hroot hfam hd hb hrep hat hpa (hK_of_plain hplain) ht hp
    (hff_of_plain hplain hnf hyoung _) (hcut_of_plain hplain _ b) hr
  exact ⟨s', vs', hc, hm, hac, hk1, hk2, hk3, hv, hinv, hac ▸ hplain⟩
omit [Who] in
theorem handle_free_zero (vs : VState) (addr : Z) (pr) (h0 : addr.toInt = 0) :
    runMemE (handle_free [.DVALUE_Pointer (addr, pr)]) vs = .raise_ret (vs, ()) := by
  have : Z.eqb addr (0 : Z) = true := by
    rw [Equiv.Bridge.Num.Z_eqb_toInt]; simpa using h0
  simp only [handle_free]
  split
  · rfl
  · exact absurd (by simpa [Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.Pointer.null, Vellvm.Semantics.Interfaces.IPtr.to_Z, Vellvm.Semantics.Interfaces.IPtr.zero_iptr] using this) ‹_›

/-- **`free(null)` at an F4 call site**: LLVM2Lean's call returns with memory and activations
unchanged (`Mem.free_null`; `freeGuard` and the callback cut skip null), and Vellvm's
`handle_free` of an address-0 pointer (either provenance: `PtrRel.null`'s `(0, some [])` or
`PtrRel.wildNull`'s `(0, none)`) is `pure ()` (C11 7.22.3.3), so `MemInv` is kept as is. -/
theorem freeSite_null_close (μ : MemMap) (vs : VState) (m : Module) (d : DeclId) (dc : Decl)
    (addr : Z) (pr) (a : BitVec 64) (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St)
    (h : MemInv μ vs s.mem) (hplain : PlainActs s.acts) (h0 : addr.toInt = 0)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hp : (PPtr.val Ptr.null).addr? s.mem = some a) :
    ∃ s', (Module.call {} m ⟨.decl d, [.ptr (.val Ptr.null)], tys, site⟩ : M Ret).run o s =
        .ret [] (.ok (.ret .unit), s') ∧ s'.mem = s.mem ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged ∧
      runMemE (handle_free [.DVALUE_Pointer (addr, pr)]) vs = .raise_ret (vs, ()) ∧
      MemInv μ vs s'.mem ∧ PlainActs s'.acts := by
  obtain ⟨s', hc, hm, hac, hk1, hk2, hk3⟩ := freeSite_null_run m d dc a tys site o s hd hb hrep hat hpa
    (hK_of_plain hplain) ht hp
  exact ⟨s', hc, hm, hac, hk1, hk2, hk3, handle_free_zero vs addr pr h0, hm ▸ h, hac ▸ hplain⟩
end Agree
end Equiv.Ops.HeapSite

namespace Equiv.FragX
open Vellvm.Syntax.LLVMAst
theorem libArgsOk_malloc {libs : List function_id} {gl : List global_id} {args : List (exp typ)}
    (h : libArgsOk libs gl (nm "malloc") args = true) (hl : libs.contains (nm "malloc") = true) :
    ∃ x, args = [EXP_Integer x] ∧ litInt x % 2 ^ 64 > 0 := by
  unfold libArgsOk at h
  simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h
  split at h
  · simp only [decide_eq_true_eq] at h
    exact ⟨_, rfl, h⟩
  · cases h

/-- The `i64` value of an F4 `malloc` literal is positive: `hpos` for `nb = BitVec.ofInt 64 k`, the
literal wrapped as both front ends do. -/
theorem malloc_lit_pos {k : Int} (h : k % 2 ^ 64 > 0) : 0 < (BitVec.ofInt 64 k).toNat := by
  rw [BitVec.toNat_ofInt]; omega
end Equiv.FragX
