import LLVM2Lean.Tests.IR.Refine.Support
import LLVM2Lean.IR.Refine.Errno

/-!
# (b) malloc elision

A `malloc` whose result is only passed to `free` is removed (LLVM `InstCombine`,
`isAllocSiteRemovable`). The source allocates a block the target never has.

**How it is proved.** `malloc`'s success is an *internal* choice of the semantics (`Libc.allocOk`,
docs: library functions, "Allocations that may fail"): the source may answer "fail", so that
`malloc` returns null and changes nothing, and `free(null)` is a no-op. The source then runs the
target after two unused internal choices (the success bit and the address), and refines it by
resolving them (`refines_choose_left`).

One detail of the semantics shows up: every boundary check of a pointer (the call result, the
argument of `free`) reads its address, and a pointer whose block does not exist becomes poison
(`ValMd.applyLeaf`). The null pointer's block exists in every memory reached from `Mem.empty`,
but `RefinedBy` quantifies over all start states; where the null block is missing, the source
passes poison to `free`, which is UB (`refines_getMem_left`).

**Where it claims nothing.** `malloc` and `free` read the allocator's state, inaccessible memory.
Where a live activation lets that memory be written but not read
(`memory(inaccessiblemem: write)`), the read returns poison and the source answers `unsupported`
after its decided UB (`Libc.pending`): no claim. The refinement takes that answer, as it takes UB,
to allow any target (`Excused`), so its steps are restated for any `U`.

**Up to the `errno` object.** The failing `malloc` stores `ENOMEM` into the running thread's
`errno` object (`Libc.errnoSet`), which every thread of a linked program has but a GPU launch's.
The source then ends with that object's bytes changed, which the target leaves alone, so the
refinement is stated under `ErrEqv` (`IR/Refine/Errno.lean`), `IntEqv` up to those bytes: the
store keeps the state up to them (`refines_errnoStore_left`), and the steps the two sides share
are relocatable and blind to them (`refines_bind_reflE`, `ErrBlind`). The success path would not
do instead: it leaves a freed block the target lacks. In a GPU launch's thread `ErrEqv` is
`IntEqv` (`malloc_elision_noErrno`).

The injection-based argument (the source keeps an extra block, absent from the injection) is not
needed here and is not available in general: while the elided block is alive, the target may
place a new block over its addresses, which the source cannot follow (`MemRel.alloc` needs the
alive blocks to coincide).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM LLVM2Lean.Tests.IR.Logic LLVM2Lean.IR.Logic

namespace LLVM2Lean.Tests.IR.Refine.MallocElision
variable {w : Who}

ll_def elideSrc "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @f() {
  %p = call ptr @malloc(i64 4)
  call void @free(ptr %p)
  ret i32 0
}"

ll_def elideTgt "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @f() {
  ret i32 0
}"

def dMalloc : Decl :=
  { name := "malloc", ty := { params := [Ty.int 64], ret := Ty.ptr }, paramAttrs := [{}] }
def dFree : Decl :=
  { name := "free", ty := { params := [Ty.ptr], ret := Ty.void }, paramAttrs := [{}] }

theorem hd0 : elideSrc.decls[0]? = some dMalloc := rfl
theorem hd1 : elideSrc.decls[1]? = some dFree := rfl
theorem hb0 : dMalloc.builtin? = some .malloc := rfl
theorem hb1 : dFree.builtin? = some .free := rfl

/-- `elideSrc` runs one thread: it declares only built-ins, no thread starter and no environment
frame (`Module.mayRunThreads`). -/
theorem mayRun : elideSrc.mayRunThreads = false := by decide

/-- **The `unsupported` answer** (`Libc.pending`) of a built-in of `elideSrc` called with no
`memory(...)` of its own: it reads everything it may read, and no other thread runs, so only a live
activation that lets inaccessible memory be written but not read raises one
(`kindReadExcluded?`). -/
theorem pending_eq (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (acts : List Act)
    (he : e.attrs.mem = {}) : Libc.pending f e dc acts elideSrc =
      (kindReadExcluded? acts f.effects).map (Libc.kindReadWhy dc.name) := by
  have hr : ({} : MemEffects).readExcluded? (f.effectsOn e.args) = none := by
    generalize f.effectsOn e.args = n
    obtain ⟨a, b, c, d⟩ := n
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  cases h : kindReadExcluded? acts f.effects <;> simp [Libc.pending, he, hr, mayRun, h]

/-- **What the elision claims nothing about**: UB, ⊤ for every refinement (`Outcome.IsUB`); the
`unsupported` answer of a built-in called where a live activation lets inaccessible memory be
written but not read (`Libc.pending`, `Libc.kindReadWhy`): `malloc` and `free` read their state
there as poison, and what they then do is no standard's; and the ill-formed answer of the store of
an `int` into an `errno` object that is not a block of the memory or is smaller than an `int`
(`Mem.initGlobal`, `Libc.errnoStore`), a state no linked program reaches: the start link adds the
initial thread's object as an `int` global, and another thread's first step allocates its own. -/
def Excused : Outcome → Prop
  | .ub _ => True
  | .unsupported why => ∃ n k, why = Libc.kindReadWhy n k
  | .illFormed why =>
    ∃ (m : Mem) (b : BlockId) (v : Val), m.initGlobal b (.int 32) v = .error (.illFormed why)
  | _ => False

/-- A failing store of an `int` into a block is ill-formed, an answer `Excused` takes. -/
theorem excused_initGlobal {m : Mem} {b : BlockId} {v : Val} {e : Outcome}
    (h : m.initGlobal b (.int 32) v = .error e) : Excused e := by
  have h' := h
  unfold Mem.initGlobal at h'
  split at h'
  · rename_i hs; exact absurd (by decide) hs
  · split at h' <;> (try split at h') <;> cases h' <;> exact ⟨m, b, v, h⟩

/-! ### The refinement steps, for any `U` and up to the `errno` object

`IR/Refine/Inst.lean` states them for `Outcome.IsUB` and `IntEqv`; here the relation is `ErrEqv`
(`IR/Refine/Errno.lean`), and a common step must be blind to the object's bytes (`ErrBlind`). -/

section Steps
variable {α β : Type} {U : Outcome → Prop} {Rs : St → St → Prop}

/-- A common prefix blind to the `errno` object's bytes, then refining continuations. -/
theorem refines_bind_reflE {γ : Type} {Rv : β → γ → Prop} {x : M α} {f : α → M β}
    {g : α → M γ} (hx : Reloc x) (hb : ErrBlind x) (hf : ∀ a, Reloc (f a))
    (h : ∀ a, RefinedBy U Rv ErrEqv (f a) (g a)) : RefinedBy U Rv ErrEqv (x >>= f) (x >>= g) :=
  refines_bind hx hf (refines_refl_errno hx hb) fun a _ hab => hab ▸ h a

theorem refines_choose_leftU {Rv : α → β → Prop} {f : Nat → M α} {k : M β} (n : Nat)
    (hf : Reloc (f n)) (h : RefinedBy U Rv ErrEqv (f n) k) :
    RefinedBy U Rv ErrEqv (chooseInt >>= f) k := by
  intro env ss st hst i
  obtain ⟨i'', hi''⟩ := h env (HasTicks.bump ss .int) st (errEqv_bump_int_left.mpr hst) i
  refine ⟨fun p => if p = HasTicks.tick ss .int then n else i'' p, ?_⟩
  rw [run_bind_ok (run_choose _ _ _), T.prepend_nil]
  simp only [Orc.get, ite_true]
  rw [hf.same (i := i'') (fun j hj => by
    simp only [HasTicks.tick_bump_self] at hj
    simp only [show j ≠ HasTicks.tick ss .int by omega, ite_false])]
  exact hi''

/-- The source reads the state and goes on as `K s`. -/
theorem refines_getU {Rv : α → β → Prop} {K : St → M α} {y : M β}
    (h : ∀ s, RefinedBy U Rv Rs (K s) y) : RefinedBy U Rv Rs (get >>= K) y := by
  intro env ss st hst i
  obtain ⟨i', hi'⟩ := h ss env ss st hst i
  exact ⟨i', by rw [run_bind_ok (IR.run_get _ ss), T.prepend_nil]; exact hi'⟩

theorem refines_get_leftU {Rv : α → β → Prop} {K : St → M α} {y : M β} (P : St → Prop)
    {K' : M α} (hK : ∀ s, P s → K s = K') (h : RefinedBy U Rv Rs K' y)
    (hub : ∀ s, ¬ P s → ∀ o, isUB U ((K s).run o s)) :
    RefinedBy U Rv Rs (get >>= K) y := by
  intro env ss st hst i
  have e : ∀ o, (get >>= K).run o ss = (K ss).run o ss := fun o => by
    rw [run_bind_ok (IR.run_get o ss), T.prepend_nil]
  by_cases hP : P ss
  · obtain ⟨i', hi'⟩ := h env ss st hst i
    exact ⟨i', by rw [e, hK _ hP]; exact hi'⟩
  · exact ⟨i, .inl (by rw [e]; exact hub _ hP _)⟩

theorem refines_getMem_leftU {Rv : α → β → Prop} {K : Mem → M α} {y : M β} (P : Mem → Prop)
    {K' : M α} (hK : ∀ m, P m → K m = K') (h : RefinedBy U Rv Rs K' y)
    (hub : ∀ m, ¬ P m → ∀ o s, s.mem = m → isUB U ((K m).run o s)) :
    RefinedBy U Rv Rs (getMem >>= K) y := by
  intro env ss st hst i
  have e : ∀ o, (getMem >>= K).run o ss = (K ss.mem).run o ss := fun o => by
    rw [run_bind_ok (IR.run_getMem o ss), T.prepend_nil]
  by_cases hP : P ss.mem
  · obtain ⟨i', hi'⟩ := h env ss st hst i
    exact ⟨i', by rw [e, hK _ hP]; exact hi'⟩
  · exact ⟨i, .inl (by rw [e]; exact hub _ hP _ _ rfl)⟩

/-- A source whose every run is excused refines anything. -/
theorem refines_of_isUBU {Rv : α → β → Prop} {x : M α} {y : M β}
    (h : ∀ o s, isUB U (x.run o s)) : RefinedBy U Rv Rs x y :=
  fun _ ss _ _ i => ⟨i, .inl (h _ ss)⟩

theorem isUB_throw_bindU {e : Outcome} (he : U e) {f : α → M β} (o : Orc) (s : St) :
    isUB U ((throw e >>= f : M β).run o s) := by
  rw [run_bind_error (run_throw _ _ _)]; exact he

/-- **The failing `malloc`'s store into `errno`, on the source alone**: between its limits' push
and pop, the store of an error number into the running thread's object (`Libc.errnoStore`) keeps
the state up to the object (`forgetErrno_initGlobal`, and `forgetErrno_setActs` for the `noalias`
marks the store leaves on its block), or is UB where a live `noalias` parameter forbids it, or
fails where the object is not a block of an `int`'s size (`Excused`). -/
theorem refines_errnoStore_left {Rv : α → β → Prop} {K : M α} {y : M β} (a : St → Act)
    (c : Nat) (h : RefinedBy Excused Rv ErrEqv K y) :
    RefinedBy Excused Rv ErrEqv ((modify fun s => s.setActs (a s :: s.acts)) >>= fun _ =>
      (Libc.errnoStore (some c) : M Unit) >>= fun _ =>
      (modify fun s => s.setActs s.acts.tail) >>= fun _ => K) y := by
  intro env ss st hst i
  -- The source after the push: the store, the pop, then `K`.
  let s₁ := ss.setActs (a ss :: ss.acts)
  have e0 : ∀ o, ((modify fun s => s.setActs (a s :: s.acts)) >>= fun _ =>
      (Libc.errnoStore (some c) : M Unit) >>= fun _ =>
      (modify fun s => s.setActs s.acts.tail) >>= fun _ => K).run o ss =
      ((Libc.errnoStore (some c) : M Unit) >>= fun _ =>
        (modify fun s => s.setActs s.acts.tail) >>= fun _ => K).run o s₁ :=
    fun o => by rw [run_bind_ok (IR.run_modify _ o ss), T.prepend_nil]
  -- After the store, the pop gives back the activations of the start.
  have e1 : ∀ o (m : Mem), ((modify fun s => s.setActs s.acts.tail) >>= fun _ => K).run o
      (s₁.setMem m) = K.run o (ss.setMem m) :=
    fun o m => by rw [run_bind_ok (IR.run_modify _ o _), T.prepend_nil]; rfl
  have e1' : ∀ o,
      ((modify fun s => s.setActs s.acts.tail) >>= fun _ => K).run o s₁ = K.run o ss :=
    fun o => by rw [run_bind_ok (IR.run_modify _ o _), T.prepend_nil]; rfl
  cases hp : Libc.errnoHere? ss with
  | none =>
    have hs : ∀ o, (Libc.errnoStore (some c) : M Unit).run o s₁ = .ret [] (.ok (), s₁) :=
      fun o => by rw [run_errnoStore, show Libc.errnoHere? s₁ = none from hp]
    obtain ⟨i', hi'⟩ := h env ss st hst i
    refine ⟨i', ?_⟩
    rw [e0, run_bind_ok (hs _), T.prepend_nil, e1']
    exact hi'
  | some p =>
    have hp₁ : Libc.errnoHere? s₁ = some p := hp
    cases ha : errnoAliasSt s₁ p with
    | error why =>
      have hs : ∀ o, (Libc.errnoStore (some c) : M Unit).run o s₁ =
          .ret [] (.error (.ub why), s₁) :=
        fun o => by rw [run_errnoStore, hp₁]; simp only [ha]
      refine ⟨i, .inl ?_⟩
      rw [e0, run_bind_error (hs _)]
      trivial
    | ok s₂ =>
    obtain ⟨A, rfl, hA⟩ := errnoAliasSt_ok ha
    have hmA : (s₁.setActs A).mem = ss.mem := rfl
    cases hm : ss.mem.initGlobal p.blk (.int 32) (.int 32 (.val (BitVec.ofNat 32 c))) with
    | error e =>
      have hs : ∀ o, (Libc.errnoStore (some c) : M Unit).run o s₁ =
          .ret [] (.error e, s₁.setActs A) :=
        fun o => by rw [run_errnoStore, hp₁]; simp only [ha, hmA, hm]
      refine ⟨i, .inl ?_⟩
      rw [e0, run_bind_error (hs _)]
      exact excused_initGlobal hm
    | ok m =>
      have hs : ∀ o,
          (Libc.errnoStore (some c) : M Unit).run o s₁ = .ret [] (.ok (), (s₁.setActs A).setMem m) :=
        fun o => by rw [run_errnoStore, hp₁]; simp only [ha, hmA, hm]
      have e2 : ∀ o, ((modify fun s => s.setActs s.acts.tail) >>= fun _ => K).run o
          ((s₁.setActs A).setMem m) = K.run o ((ss.setMem m).setActs A.tail) :=
        fun o => by rw [run_bind_ok (IR.run_modify _ o _), T.prepend_nil]; rfl
      have hT : A.tail.map (Act.forgetNa (Libc.errnoHere? (ss.setMem m))) =
          (ss.setMem m).acts.map (Act.forgetNa (Libc.errnoHere? (ss.setMem m))) := by
        show A.tail.map (Act.forgetNa (Libc.errnoHere? ss)) =
          ss.acts.map (Act.forgetNa (Libc.errnoHere? ss))
        rw [hp]
        have ht : (A.map (Act.forgetNa (some p))).tail = A.tail.map (Act.forgetNa (some p)) := by
          cases A <;> rfl
        rw [← ht, hA]; rfl
      have hf : ((ss.setMem m).setActs A.tail).forgetErrno = ss.forgetErrno := by
        rw [StG.forgetErrno_setActs hT, forgetErrno_initGlobal hp hm]
      obtain ⟨i', hi'⟩ := h env ((ss.setMem m).setActs A.tail) st (by
        unfold ErrEqv; rw [hf]; exact hst) i
      refine ⟨i', ?_⟩
      rw [e0, run_bind_ok (hs _), T.prepend_nil, e2]
      exact hi'

end Steps

/-- A step of a call's entry is blind to the `errno` object's bytes (`IR/Refine/Errno.lean`). -/
macro "errblind_entry" : tactic => `(tactic| first
  | exact errBlind_enterActive _ _
  | exact errBlind_pushAct _
  | exact errBlind_pushFrameB _ _)

/-- `refine_common` for any `U` and up to the `errno` object: a common step of a call's entry,
relocatable and blind to the object's bytes. -/
macro "refine_commonE" : tactic =>
  `(tactic|
    (refine refines_bind_reflE ?_ ?_ (fun _ => ?_) (fun _ => ?_); reloc; errblind_entry; reloc))

theorem excused_ub (why : String) : Excused (.ub why) := trivial

/-- The environment frame of the source's `malloc(4)`. -/
abbrev malloc4Env : EnvFrame :=
  { decl := 0, args := [.int 64 (.val 4#64)], argTys := [Ty.int 64], attrs := ({} : FnAttrs).meet {} }

/-- `malloc(4)`: the live activations' rights on inaccessible memory (`kindExcluded?`), the
activations read again for its `unsupported` answer (`Libc.pending`), its limits pushed, the
success choice, the address choice, the allocation, `errno` on failure (`errnoSet`), the limits
popped, then the answer raised. The result's boundary check, against the declaration's and the call
site's return attributes at once, is the caller's (`Code.retAttrs`, `callResult`). -/
theorem malloc_call (cfg : SemCfg) (hcfg : cfg.heapLimit = none) :
    Module.call cfg elideSrc ⟨.decl 0, [.int 64 (.val 4#64)], [Ty.int 64], {}⟩ =
      (get >>= fun s => (match kindExcluded? s.acts Libc.Fn.malloc.effects with
        | some k => ub s!"memory(...): @malloc accesses {k}, which the calling function may not"
        | none => pure () : M Unit) >>= fun _ => get >>= fun s' =>
      (modify fun s => s.setActs ((({} : FnAttrs).meet {}).act s.mem.blocks.size :: s.acts)) >>=
        fun _ => chooseInt >>= fun a => chooseInt >>= fun c =>
        liftMem (·.malloc .malloc 4 16 (a != 1) c) >>= fun p =>
        (Libc.errnoSet malloc4Env dMalloc (Libc.isNullVal (.ptr (.val p))) : M Unit) >>= fun _ =>
        (modify fun s => s.setActs s.acts.tail) >>= fun _ =>
        (match (kindReadExcluded? s'.acts Libc.Fn.malloc.effects).map (Libc.kindReadWhy "malloc") with
          | some why => unsupported why
          | none => pure () : M Unit) >>= fun _ => pure (.ret (.ptr (.val p)))) := by
  rw [Module.call_builtin hd0 hb0]
  simp +decide only [pending_eq]
  simp +decide only [Libc.prelude, checkArgs, Libc.exec, Libc.execAlloc, builtinResult, withLimits, exitLimits, Libc.Res.endsRun, dMalloc,
    builtinChecks_empty, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil,
    paramAt, List.getElem?_cons_zero, Option.getD_some,
    checkAttrs_int_eq _ (show ParamAttrs.plain {} = true from rfl), pure_bind, bind_assoc,
    Libc.natArg, Val.asInt_int, Libc.heapAlloc, Libc.allocOk, Libc.allocSucceeds, Libc.heapFits,
    hcfg, Bool.and_true, List.forIn_cons, List.forIn_nil, ↓reduceIte, actMark_modify,
    show ((4#64).toNat != 0) = true from rfl, Bool.false_eq_true,
    access_actExit_mem, exitParams_cons_empty, exitParams_nil]
  rfl

/-- **`errno` set by the failing `malloc`** (`Libc.errnoSet` on a null result) under the limits
`malloc` runs under, pushed then popped: those limits and `malloc`'s declaration leave `errno`
free, so the step is UB exactly where a calling function's `memory(...)` excludes the write;
otherwise it stores `ENOMEM` into the current thread's `errno` object, if there is one
(`Libc.errnoStore`), between the push and the pop. -/
theorem push_errno_pop {β : Type} (dc : Decl) (K : M β) :
    ((modify fun s => s.setActs ((({} : FnAttrs).meet {}).act s.mem.blocks.size :: s.acts)) >>=
      fun _ => (Libc.errnoSet malloc4Env dc (Libc.isNullVal (.ptr (.val Ptr.null))) : M Unit) >>=
      fun _ => (modify fun s => s.setActs s.acts.tail) >>= fun _ => K) =
    (get >>= fun s => if s.acts.any (fun a => a.errnomem.excludes .write) = true then
      ((modify fun s => s.setActs ((({} : FnAttrs).meet {}).act s.mem.blocks.size :: s.acts)) >>=
        fun _ => (ub s!"memory(...): @{dc.name} sets errno on failure (POSIX), which the call or a \
      calling function may not write" : M β))
      else ((modify fun s => s.setActs ((({} : FnAttrs).meet {}).act s.mem.blocks.size :: s.acts)) >>=
        fun _ => (Libc.errnoStore (some Libc.enomem) : M Unit) >>=
        fun _ => (modify fun s => s.setActs s.acts.tail) >>= fun _ => K)) :=
  M.ext fun o s => by
    rw [run_bind_ok (IR.run_get o s), T.prepend_nil, run_bind_ok (IR.run_modify _ o s),
      T.prepend_nil]
    simp only [Libc.errnoSet, Libc.isNullVal, Libc.isNullArg, bind_assoc]
    rw [run_bind_ok (IR.run_get _ _), T.prepend_nil]
    by_cases h : s.acts.any (fun a => a.errnomem.excludes .write) = true
    · have hc : (decide (Ptr.null = Ptr.null) && (malloc4Env.attrs.mem.errnomem.excludes .write ||
          (((({} : FnAttrs).meet {}).act s.mem.blocks.size :: s.acts).any
            fun a => a.errnomem.excludes .write))) = true := by
        simp only [List.any_cons, h, Bool.or_true, decide_true, Bool.true_and]
      simp only [StG.setActs] at hc ⊢
      simp only [hc, h, ↓reduceIte, ub, bind_assoc]
      rw [run_bind_error (SemM.run_throw _ _ _), run_bind_ok (IR.run_modify _ o s), T.prepend_nil,
        SemM.run_throw]
      try rfl
    · simp only [Bool.not_eq_true] at h
      have hc : (decide (Ptr.null = Ptr.null) && (malloc4Env.attrs.mem.errnomem.excludes .write ||
          (((({} : FnAttrs).meet {}).act s.mem.blocks.size :: s.acts).any
            fun a => a.errnomem.excludes .write))) = false := by
        simp only [List.any_cons, h, Bool.or_false]; rfl
      simp only [StG.setActs] at hc ⊢
      simp only [hc, h, Bool.false_eq_true, ↓reduceIte]
      simp only [decide_true, ↓reduceIte]
      rw [run_bind_ok (IR.run_modify _ o s), T.prepend_nil]

theorem headers : elideSrc.SameHeaders elideTgt :=
  ⟨rfl, fun g hs _ => by
    have : g = 0 := by simp [elideSrc] at hs; omega
    subst this; rfl⟩

/-- **malloc elision refines** (with no heap limit, `cfg.heapLimit = none`), in every thread, up to
the running thread's `errno` object (`ErrEqv`): the failing `malloc` the proof takes stores
`ENOMEM` there, which the target does not. Except where the source makes no claim (`Excused`): its
UB, its `unsupported` answer where a live activation lets inaccessible memory be written but not
read, which `malloc` and `free` read (`Libc.pending`), and its failing store into an object that is
not an `int`'s block. -/
theorem malloc_elision (cfg : SemCfg) (hcfg : cfg.heapLimit = none) :
    RefinedBy Excused Eq ErrEqv (Module.call cfg elideSrc ⟨.fn 0, [], [], {}⟩)
      (Module.call cfg elideTgt ⟨.fn 0, [], [], {}⟩) := by
  rw [Module.call_fn_entry elideSrc.get_f0 rfl, runBM_unfold, Module.call_fn_entry elideTgt.get_f0 rfl,
    runBM_unfold]
  refine_norm
  refine_norm_calls [hd0, hd1, dMalloc, dFree, malloc_call cfg hcfg, Module.call_builtin hd1 hb1,
    pending_eq,
    Libc.prelude, Libc.Fn.effectsOn, Libc.Fn.argEffectOn, Libc.Fn.lenArg?, Option.bind_none, Libc.exec, Libc.execAlloc, checkArgs, builtinResult, withLimits, exitLimits, Libc.Res.endsRun, builtinChecks_empty, List.zipIdx_cons,
    List.zipIdx_nil, paramAt, Option.getD_some, Libc.freeChecked, PPtr.fixedR_mem, ↓reduceIte,
    actMark_modify, Code.envDecl, Code.declParams, siteDeadRefusal?, deadCovered,
    ParamAttrs.deadExtent, List.getD_cons_zero, Code.siteAttrs, Bool.false_and]
  rw [headers.enterActive_eq]
  -- The entry is common.
  refine_commonE
  refine_commonE
  refine_commonE
  -- The live activations allow `malloc`'s accesses to inaccessible memory, or the source is UB.
  refine refines_get_leftU (fun s => kindExcluded? s.acts Libc.Fn.malloc.effects = none)
    (fun s hs => by simp only [hs, pure_bind]; rfl) ?_ (fun s hs o => ?_)
  rotate_left
  · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hs
    simp only [hk]
    exact isUB_throw_bindU (excused_ub _) _ _
  -- The activations read for `malloc`'s `unsupported` answer (`Libc.pending`).
  refine refines_getU fun s' => ?_
  -- `malloc` fails (answer 1), whatever address the second answer would have chosen.
  simp only [modify_setActs_chooseInt
    (fun s => (({} : FnAttrs).meet {}).act s.mem.blocks.size :: s.acts) (fun _ => rfl)]
  refine refines_choose_leftU 1 ?_ ?_
  · reloc
  refine refines_choose_leftU 0 ?_ ?_
  · reloc
  simp only [show ((1 : Nat) != 1) = false from rfl, liftMem_malloc_fail, pure_bind, push_errno_pop]
  -- `errno` on the failure: a calling function's `memory(...)` may exclude it, then UB.
  refine refines_get_leftU (fun s => s.acts.any (fun a => a.errnomem.excludes .write) = false)
    (fun s hs => by simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact rfl) ?_ (fun s hs o => ?_)
  rotate_left
  · simp only [Bool.not_eq_false] at hs
    simp only [hs, ↓reduceIte]
    rw [run_bind_ok (IR.run_modify _ o s), T.prepend_nil, ub, SemM.run_throw]
    trivial
  -- The store of `ENOMEM` into the running thread's `errno` object, if any: equal up to its bytes.
  refine refines_errnoStore_left _ _ ?_
  -- An activation that lets inaccessible memory be written but not read: `unsupported`, excused.
  cases hk : kindReadExcluded? s'.acts Libc.Fn.malloc.effects with
  | some k =>
    refine refines_of_isUBU fun o s => ?_
    refine isUB_throw_bindU ?_ _ _
    exact ⟨"malloc", k, rfl⟩
  | none =>
  simp only [Option.map_none, pure_bind]
  -- The null block exists: `free(null)` is a no-op and the source is the target; else UB.
  -- `free` is allowed its accesses to inaccessible memory as `malloc` was, or the source is UB.
  refine refines_getMem_leftU
    (K' := get >>= fun s => (match kindExcluded? s.acts Libc.Fn.free.effects with
      | some k => ub s!"memory(...): @{"free"} accesses {k}, which the calling function may not"
      | none => pure () : M Unit) >>= fun _ => get >>= fun s'' =>
      (match (kindReadExcluded? s''.acts Libc.Fn.free.effects).map (Libc.kindReadWhy "free") with
        | some why => unsupported why
        | none => pure () : M Unit) >>= fun _ =>
      popFrame >>= fun _ => pure (Ret.ret (Val.int 32 (PVal.val 0#32))))
    (fun m => (PPtr.addr? m (PPtr.val Ptr.null)).isSome = true) (fun m hm => ?_) ?_
    (fun m hm o s _ => ?_)
  · simp only [hm, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Libc.freeGuard,
      ne_eq, not_true_eq_false, pure_bind, PPtr.resolveP_val, Libc.deallocArg_val, ite_self,
      getMem_bind_const]
    rw [access_mem, memAccess_free, memWrite_eq_pure (fun m => Mem.free_null m _)]
    simp only [pure_bind, access_actExit_mem, push_pop_acts]
    rfl
  · refine refines_get_leftU (fun s => kindExcluded? s.acts Libc.Fn.free.effects = none)
      (K' := get >>= fun s'' =>
        (match (kindReadExcluded? s''.acts Libc.Fn.free.effects).map (Libc.kindReadWhy "free") with
          | some why => unsupported why
          | none => pure () : M Unit) >>= fun _ =>
        popFrame >>= fun _ => pure (Ret.ret (Val.int 32 (PVal.val 0#32))))
      (fun s hs => by simp only [hs, pure_bind]) ?_ (fun s hs o => ?_)
    · -- The activations read for `free`'s `unsupported` answer, excused where they bar its read.
      refine refines_getU fun s'' => ?_
      cases hk' : kindReadExcluded? s''.acts Libc.Fn.free.effects with
      | some k =>
        refine refines_of_isUBU fun o s => ?_
        refine isUB_throw_bindU ?_ _ _
        exact ⟨"free", k, rfl⟩
      | none =>
        simp only [Option.map_none, pure_bind]
        exact refines_refl_errno (reloc_bind reloc_popFrame fun _ => reloc_pure _)
          (ErrBlind.bind errBlind_popFrame fun _ => ErrBlind.pure _)
    · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hs
      simp only [hk]
      exact isUB_throw_bindU (excused_ub _) _ _
  · simp only [Bool.not_eq_true] at hm
    simp only [hm, Bool.not_false, ite_true]
    exact isUB_throw_bindU (excused_ub _) _ _

/-- **In a thread without an `errno` object** (a GPU launch's), the elision refines under `IntEqv`
itself: there `ErrEqv` is `IntEqv` (`errEqv_eq_intEqv`). -/
theorem malloc_elision_noErrno (cfg : SemCfg) (hcfg : cfg.heapLimit = none)
    (hw : w.place.isNone = false) :
    RefinedBy Excused Eq IntEqv (Module.call cfg elideSrc ⟨.fn 0, [], [], {}⟩)
      (Module.call cfg elideTgt ⟨.fn 0, [], [], {}⟩) :=
  errEqv_eq_intEqv hw ▸ malloc_elision cfg hcfg

end LLVM2Lean.Tests.IR.Refine.MallocElision
