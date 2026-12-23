import LLVM2Lean.Tests.IR.Progress.Programs

/-!
# A `mustprogress` loop calling `puts` is not a `mustprogress` violation

```llvm
@s = constant [2 x i8] c"x\00"
declare i32 @puts(ptr)
define void @main() mustprogress { entry: br %h  h: call i32 @puts(ptr @s); br %h }
```

On the real machine, at every oracle, from every state of the shape `initModule` builds for this
module (a block table of six blocks with `@s` at block 1, any block metadata, contents, frames,
stack counters, oracle counters and activation limits without "based on" shadows; no active
function). Every step but one is computed by the kernel on the symbolic state; the `puts` step
reads the symbolic byte map (`Libc.cStr`: the string, then its effect check, which without shadows
is UB or changes nothing, `cStr_run`), so it is computed by rewriting (`puts_run_ok`,
`puts_run_error`): after its
boundary checks (`Libc.prelude`) it runs under its own limits (`withLimits`) and either emits (its
output, or the attempted prefix of a failed write: `Libc.writeOrFail`, one environment answer) or
ends the run with an outcome (the string's read, or the environment ending the process,
`Libc.outEnd?`, one answer before the write's). Its return value is an environment answer, so the
oracle counter moves and the loop's configurations are only recurrent up to that value. At an
oracle whose answer blocks the write (`Libc.outAct` is `spin`, `Libc.Res.hang`), `puts`'s frame
steps silently for ever (`stepB`), so the run diverges silently and the frame-blind rule would flag
it; `main` then waits for ever on a direct callee that is not `mustprogress`, which the carve-out
excuses (`llvm_callee_nonMP`, `excusedB`). (Passing `@s` reads its address from the block table,
`PPtr.addr?`; the table's shape is what makes that step compute.) Hence `main`, the only
activation that owes progress (`owes_one`), is OK at every reachable configuration (`main_frameOK`):
a run silent for ever above it reaches the `puts` step, which emits, ends the run, or blocks and is
excused. `noMPViol_of_frameOK` glues it into no `mustprogress` violation at every oracle
(`puts_loop_ok`, the modular route; docs: termination and progress, "The modular rule").
-/

namespace LLVM2Lean.Tests.IR.Progress.Puts

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Progress
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

def putsDecl : Decl := { name := "puts", ty := ⟨[.ptr], .int 32, false⟩ }

def putsCall : Call :=
  { callee := .external 0, fty := ⟨[.ptr], .int 32, false⟩,
    args := [{ ty := .ptr, val := .const (.global 0) }] }

def putsLoop : Module :=
  { globals := #[{ name := "s", ty := .arr 2 (.int 8), isConst := true,
                   init := some (.arr (.int 8) [.int 8 0x78#8, .int 8 0#8]) }],
    decls := #[putsDecl],
    funcs := #[fn "main" true #[blk none [] (br 1), blk (some 0) [.call putsCall] (br 1)]] }

/-- A memory whose block table has six blocks, as `initModule` builds for `putsLoop`: the null
block, `@s`, `@main`, `@puts` and `main`'s two block addresses. -/
def memAt (b : Fin 6 → BlockMeta) (C : Mem.Contents) (F : List Frame)
    (u pk : Nat) : Mem :=
  { blocks := #[b 0, b 1, b 2, b 3, b 4, b 5], contents := C, frames := F, used := u, peak := pk }

/-- `@s`, at offset `off` of block 1. -/
abbrev sPtr (off : BitVec 64) : Ptr := ⟨1, off, []⟩

/-- A state of that shape, whose address table places `@s` at `sPtr off`, with active functions
`L` and their limits `A`. -/
def stAt (b : Fin 6 → BlockMeta) (C : Mem.Contents) (tk : Ticks)
    (off : BitVec 64) (F : List Frame) (u pk : Nat) (L : List FnId) (A : List Act) : St :=
  { mem := memAt b C F u pk, ticks := tk, addrs := { globals := #[sPtr off] }, active := L,
    acts := A }

abbrev arg (p : Ptr) : Val := .ptr (.val p)
/-- `main` suspended in its call of `puts(p)` (the call's checked argument recorded). -/
abbrev susp (p : Ptr) : CallFrame := .fn { frame 0 1 0 putsCall with callArgs := [arg p] }

/-! ## The machine steps -/

abbrev S0 : MState CallTarget CallFrame Ret := .call (callOf 0) []
abbrev S1 : MState CallTarget CallFrame Ret := .exec (.fn (frame 0 0 0)) []
abbrev S2 : MState CallTarget CallFrame Ret := .exec (.fn (frame 0 1 0)) []
abbrev S3 (p : Ptr) : MState CallTarget CallFrame Ret :=
  .call { code := .decl 0, args := [arg p], argTys := [.ptr] } [susp p]
/-- The environment frame of `puts(p)`. -/
abbrev putsFr (p : Ptr) : EnvFrame := { decl := 0, args := [arg p], argTys := [.ptr] }
abbrev S4 (p : Ptr) : MState CallTarget CallFrame Ret := .exec (.env (putsFr p)) [susp p]
/-- `puts(p)` blocked by the environment (`Libc.Res.hang`): its frame, marked started. -/
abbrev S4b (p : Ptr) : MState CallTarget CallFrame Ret :=
  .exec (.env { putsFr p with started := true }) [susp p]
abbrev S5 (r : BitVec 32) (p : Ptr) : MState CallTarget CallFrame Ret :=
  .ret (.ret (.int 32 (.val r))) [susp p]
abbrev S6 (r : BitVec 32) : MState CallTarget CallFrame Ret :=
  .exec (.fn { frame 0 1 1 with env := #[.int 32 (.val r)] }) []
abbrev S7 : MState CallTarget CallFrame Ret := .exec (.fn (frame 0 1 0)) []

/-- The configurations of the run (any state): entering `main`, then the loop; `puts`'s result
`r` is an environment answer. -/
def Shape (p : Ptr) (s : MState CallTarget CallFrame Ret) : Prop :=
  s = S0 ∨ s = S1 ∨ s = S2 ∨ s = S3 p ∨ s = S4 p ∨ (∃ r, s = S5 r p) ∨ (∃ r, s = S6 r) ∨ s = S7

theorem puts_builtin : putsDecl.builtin? = some .puts := by decide

/-- `puts`'s default form calls no replaceable function, so no module replaces it. -/
theorem puts_unreplaced (m : Module) : m.replaces? .puts = none := rfl

theorem run_get_bind {α : Type} (o : Orc) (f : St → M α) (σ : St) :
    (get >>= f).run o σ = (f σ).run o σ := by
  rw [SemM.run_bind]; show (T.ret [] (Except.ok σ, σ) >>= _) = _; simp

/-- Reading the state: the state, no event. -/
theorem run_get' (o : Orc) (σ : St) : SemM.run (get : M St) o σ = .ret [] (.ok σ, σ) := rfl

/-- The effect check of an access when no activation has a "based on" shadow: UB, or nothing
changes and no byte is masked (`accessVerdict_noShadow`). -/
theorem checkEffect_run_noShadow (o : Orc) (p : PPtr) (n : Nat) (w : Bool) (σ : St)
    (hA : σ.acts.all (·.quiet) = true) :
    (∃ e, (checkEffect p n w).run o σ = .ret [] (.error e, σ)) ∨
      (checkEffect p n w).run o σ = .ret [] (.ok [], σ) := by
  unfold checkEffect
  rw [run_get_bind]
  by_cases hf : σ.accessFree = true
  · right; simp only [hf, ↓reduceIte]; rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    cases p with
    | val q =>
      simp only
      cases hv : accessVerdict σ q n w true with
      | error why => left; exact ⟨_, rfl⟩
      | ok r => right; rw [accessVerdict_noShadow hA hv]; rfl
    | _ => right; rfl

theorem run_getMem' (o : Orc) (σ : St) : (getMem : M Mem).run o σ = .ret [] (.ok σ.mem, σ) := rfl

/-- **A C string read by a built-in** (`Libc.cStr`) when no activation has a shadow: the string,
the state unchanged, or the effect check's UB. -/
theorem cStr_run (o : Orc) (σ : St) (hA : σ.acts.all (·.quiet) = true) (p : PPtr)
    {bs : List UInt8} (h : Mem.readCStr σ.mem p none = .ok bs) :
    (∃ e, (Libc.cStr p).run o σ = .ret [] (.error e, σ)) ∨
      (Libc.cStr p).run o σ = .ret [] (.ok bs, σ) := by
  rcases checkEffect_run_noShadow o p (bs.length + 1) false σ hA with ⟨e, he⟩ | he
  · left; refine ⟨e, ?_⟩
    simp [Libc.cStr, memRead, SemM.run_bind, run_getMem', h, Libc.cStrBytes, he]
  · right
    simp [Libc.cStr, memRead, SemM.run_bind, run_getMem', h, Libc.cStrBytes, he]

section Runs
variable (b : Fin 6 → BlockMeta) (C : Mem.Contents) (tk : Ticks)
  (off : BitVec 64) (F : List Frame) (u pk : Nat) (L : List FnId) (A : List Act) (o : Orc)

theorem stAt_mem : (stAt b C tk off F u pk L A).mem = memAt b C F u pk := rfl

/-- The checks before `puts` runs pass, the live activations leaving inaccessible memory to it
(`kindExcluded?`). -/
theorem prelude_run (hK : A.all (·.kindsFree) = true) :
    (Libc.prelude .puts (putsFr (sPtr off)) putsDecl).run o (stAt b C tk off F u pk L A) =
      .ret [] (.ok [arg (sPtr off)], stAt b C tk off F u pk L A) := by
  have h : kindExcluded? (stAt b C tk off F u pk L A).acts Libc.Fn.puts.effects = none :=
    kindExcluded?_of_kindsFree hK _
  have hc : (checkArgs "library call argument" Libc.builtinChecks putsDecl.paramAttrs
      [arg (sPtr off)] : M (List Val)).run o (stAt b C tk off F u pk L A) =
        .ret [] (.ok [arg (sPtr off)], stAt b C tk off F u pk L A) := rfl
  unfold Libc.prelude
  rw [SemM.run_bind, hc]
  simp only [T.ret_bind, T.prepend_nil, show Val.hasPoisonList [arg (sPtr off)] = false from rfl,
    Bool.false_eq_true, ↓reduceIte,
    show (({} : FnAttrs).mem.coversWrites (Libc.Fn.puts.effectsOn [arg (sPtr off)]) &&
      (({} : FnAttrs).mem.readNoneExcluded? (Libc.Fn.puts.effectsOn [arg (sPtr off)])).isNone) = true from rfl]
  rw [run_get_bind]
  simp only [h, pure_bind]
  rfl

theorem run_choose (σ : St) :
    SemM.run (choose .env : M Nat) o σ =
      .ret [] (.ok (o.get .env (HasTicks.tick σ .env)), HasTicks.bump σ .env) := rfl
theorem run_modify (f : St → St) (σ : St) : (modify f : M PUnit).run o σ = .ret [] (.ok ⟨⟩, f σ) :=
  rfl
theorem run_getMem (σ : St) : (getMem : M Mem).run o σ = .ret [] (.ok σ.mem, σ) := rfl
theorem stAt_tick (k : ChoiceKind) :
    HasTicks.tick (stAt b C tk off F u pk L A) k = tk.get k := rfl
theorem stAt_bump (k : ChoiceKind) :
    HasTicks.bump (stAt b C tk off F u pk L A) k = stAt b C (tk.bump k) off F u pk L A := rfl
theorem stAt_setActs (A' : List Act) :
    (stAt b C tk off F u pk L A).setActs A' = stAt b C tk off F u pk L A' := rfl
theorem stAt_acts : (stAt b C tk off F u pk L A).acts = A := rfl
/-- No system call has run in a state of that shape: the OS state is not started. -/
theorem stAt_os_started : (stAt b C tk off F u pk L A).os.started = false := rfl
theorem stAt_ticks : (stAt b C tk off F u pk L A).ticks = tk := rfl
theorem stAt_setTicks (tk' : Ticks) :
    (stAt b C tk off F u pk L A).setTicks tk' = stAt b C tk' off F u pk L A := rfl

/-- **No `unsupported` answer for this `puts`** (`Libc.pending`), in a module that declares
`puts` alone on the x86-64 target (`putsLoop`, unfolded): its declaration lets it read everything,
so do the live activations (`kindsFree`), and no other thread runs (`Module.mayRunThreads`: no
thread starter, no environment frame). -/
theorem puts_pending (p : Ptr) (acts : List Act) (m : Module) (hd : m.decls = #[putsDecl])
    (ht : m.target = .x86) (hK : acts.all (·.kindsFree) = true) :
    Libc.pending .puts (putsFr p) putsDecl acts m = none := by
  have hr : (putsFr p).attrs.mem.readExcluded? (Libc.Fn.puts.effectsOn (putsFr p).args) = none := rfl
  have hm : m.mayRunThreads = false := by
    simp only [Module.mayRunThreads, hd, ht]
    decide
  simp [Libc.pending, hr, kindReadExcluded?_of_kindsFree hK, hm]

/-- The limits `puts` runs under (`withLimits`): its declaration's, which have no shadow. -/
abbrev putsAct : Act := (putsFr (sPtr off)).attrs.envAct (memAt b C F u pk).blocks.size

/-- `errno` set on a write error (`Libc.errnoSet`): neither `puts`'s declaration nor a live
activation excludes the write (`kindsFree`), and the module has no `errno` object (it is not
linked), so it does nothing. -/
theorem errnoSet_run (hK : A.all (·.kindsFree) = true) (tk' : Ticks) :
    (Libc.errnoSet (putsFr (sPtr off)) putsDecl (code := none) : M Unit).run o
        (stAt b C tk' off F u pk L (putsAct b C off F u pk :: A)) =
      .ret [] (.ok (), stAt b C tk' off F u pk L (putsAct b C off F u pk :: A)) := by
  have hE : A.any (fun a => a.errnomem.excludes .write) = false :=
    List.any_eq_false.mpr fun a ha => by
      have h := List.all_eq_true.mp hK a ha
      simp only [Act.kindsFree, Bool.and_eq_true, beq_iff_eq] at h
      simp [Access.excludes, h.2]
  unfold Libc.errnoSet Libc.errnoStore
  rw [run_get_bind]
  simp only [List.any_cons, hE, Bool.or_false, Libc.errnoHere?, stAt]
  rfl

/-- **Output before any system call** (`Libc.outTarget`) goes to the descriptor's own outside
stream, and reads the OS state only. -/
theorem outTarget_run (fd : Nat) (s : St) (hs : s.os.started = false) :
    (Libc.outTarget fd : M Libc.OutTo).run o s = .ret [] (.ok (.stream fd), s) := by
  have hm : Sys.mainOnly (inferInstance : Who) = true := rfl
  simp only [Libc.outTarget, LHeap.osReq, osReqPlain, hm, ↓reduceIte]
  rw [← Libc.OutTo.ofState_unstarted hs fd]
  rfl

/-- **The `puts` step, string read**: unless the environment ends the process (a trap), it emits
(its output, or the attempted prefix of a failed write) and returns an environment answer. -/
theorem puts_run_ok {bs : List UInt8} (hK : A.all (·.kindsFree) = true)
    (ho : Libc.outAct {} (o.env tk.env) ≠ .spin)
    (h : (Libc.cStr (.val (sPtr off))).run o (stAt b C tk off F u pk L (putsAct b C off F u pk :: A))
      = .ret [] (.ok bs, stAt b C tk off F u pk L (putsAct b C off F u pk :: A))) :
    (∃ es r, es ≠ [] ∧ (envStep {} putsLoop (putsFr (sPtr off))).run o (stAt b C tk off F u pk L A) =
      .ret es (.ok (.inr (.inl (.ret (.int 32 (.val r))))),
        stAt b C ((tk.bump .env).bump .env) off F u pk L A)) ∨
    ∃ σ', (envStep {} putsLoop (putsFr (sPtr off))).run o (stAt b C tk off F u pk L A) =
      .ret [] (.error .trap, σ') := by
  simp [envStep, putsLoop, Module.decl?, puts_builtin, puts_unreplaced, SemM.run_bind,
    prelude_run _ _ _ _ _ _ _ _ _ _ hK, puts_pending, hK, run_get', withLimits, exitLimits, Libc.Res.endsRun, run_memRead_at,
    Libc.exec, Libc.execStdio, run_modify, stAt_setActs, stAt_mem, stAt_acts, Libc.ptrVal, IR.liftExcept, h,
    Libc.outEnd?, Libc.writeOrFail, chooseEnv, run_choose, stAt_tick, stAt_bump, Libc.write,
    Libc.eof, Libc.emitTo]
  cases hact : Libc.outAct {} (o.env tk.env) with
  | spin => exact absurd hact ho
  | abort => right; simp
  | _ =>
    left
    simp [SemM.run_bind, run_choose, stAt_tick, stAt_bump]
    split
    · exact ⟨_, List.cons_ne_nil _ _, _, rfl⟩
    · -- A write error: `errno` set (`Libc.errnoSet`), which no right excludes (`hK`).
      rw [outTarget_run _ _ _ (stAt_os_started ..)]
      simp only [← bind_pure_comp, SemM.run_bind, SemM.run_emit, T.ret_bind,
        T.prepend_ret, List.append_nil, SemM.run_pure, errnoSet_run _ _ _ _ _ _ _ _ _ hK]
      exact ⟨_, List.cons_ne_nil _ _, _, rfl⟩

/-- **The `puts` step, blocked**: at an answer that blocks the write (`Libc.outAct` is `spin`), the
call never returns: its frame, marked started, goes on, with no event (`Libc.Res.hang`). -/
theorem puts_run_hang {bs : List UInt8} (hK : A.all (·.kindsFree) = true)
    (ho : Libc.outAct {} (o.env tk.env) = .spin)
    (h : (Libc.cStr (.val (sPtr off))).run o (stAt b C tk off F u pk L (putsAct b C off F u pk :: A))
      = .ret [] (.ok bs, stAt b C tk off F u pk L (putsAct b C off F u pk :: A))) :
    ∃ σ', (envStep {} putsLoop (putsFr (sPtr off))).run o (stAt b C tk off F u pk L A) =
      .ret [] (.ok (.inl (.env { putsFr (sPtr off) with started := true })), σ') := by
  simp [envStep, putsLoop, Module.decl?, puts_builtin, puts_unreplaced, SemM.run_bind,
    prelude_run _ _ _ _ _ _ _ _ _ _ hK, puts_pending, hK, run_get', withLimits, exitLimits, Libc.Res.endsRun, run_memRead_at,
    Libc.exec, Libc.execStdio, run_modify, stAt_setActs, stAt_mem, stAt_acts, Libc.ptrVal, IR.liftExcept, h,
    Libc.outEnd?, chooseEnv, run_choose, stAt_tick, stAt_bump, ho]

/-- **The `puts` step, failed read**: the read's outcome ends the run. -/
theorem puts_run_error {e : Outcome} (hK : A.all (·.kindsFree) = true)
    (h : (Libc.cStr (.val (sPtr off))).run o (stAt b C tk off F u pk L (putsAct b C off F u pk :: A))
      = .ret [] (.error e, stAt b C tk off F u pk L (putsAct b C off F u pk :: A))) :
    ∃ σ', (envStep {} putsLoop (putsFr (sPtr off))).run o (stAt b C tk off F u pk L A) =
      .ret [] (.error e, σ') := by
  simp [envStep, putsLoop, Module.decl?, puts_builtin, puts_unreplaced, SemM.run_bind,
    prelude_run _ _ _ _ _ _ _ _ _ _ hK, puts_pending, hK, run_get', withLimits, exitLimits, Libc.Res.endsRun, run_memRead_at,
    Libc.exec, Libc.execStdio, run_modify, stAt_setActs, stAt_mem, stAt_acts, Libc.ptrVal, IR.liftExcept, h]

/-- Entering `main`: pushes its memory frame and its limits (frames, stack counters and limits
change); `main` has no parameter, so no shadow. -/
theorem step0 (hL : L = []) (hA : A.all (fun a => a.quiet && a.kindsFree) = true) :
    ∃ F' u' pk' A', A'.all (fun a => a.quiet && a.kindsFree) = true ∧
      stepOf putsLoop o (S0, stAt b C tk off F u pk L A) =
        ([], .inl (S1, stAt b C tk off F' u' pk' [0] A')) := by
  subst hL
  refine ⟨_, _, _, _, ?_, rfl⟩
  simp only [St.acts_setActs, St.acts_setActive, stAt, List.all_cons, hA, Bool.and_true]
  rfl
theorem step1 : stepOf putsLoop o (S1, stAt b C tk off F u pk L A) =
    ([], .inl (S2, stAt b C tk off F u pk L A)) := rfl
/-- The call of `puts(@s)`: `@s`'s address is in the block table. -/
theorem step2 : stepOf putsLoop o (S2, stAt b C tk off F u pk L A) =
    ([], .inl (S3 (sPtr off), stAt b C tk off F u pk L A)) := rfl
theorem step3 (p : Ptr) (σ : St) : stepOf putsLoop o (S3 p, σ) = ([], .inl (S4 p, σ)) := rfl
/-- **The `puts` step**: it emits and returns, or it ends the run (the string's read, or its effect
check against the activations, which have no shadow, raises an outcome, or the environment ends
the process), or the environment blocks it (`S4b`). -/
theorem step4 (hA : A.all (fun a => a.quiet && a.kindsFree) = true) : (∃ es r tk', es ≠ [] ∧
      stepOf putsLoop o (S4 (sPtr off), stAt b C tk off F u pk L A) =
        (es, .inl (S5 r (sPtr off), stAt b C tk' off F u pk L A))) ∨
    (∃ es y, stepOf putsLoop o (S4 (sPtr off), stAt b C tk off F u pk L A) = (es, .inr y)) ∨
    ∃ σ', stepOf putsLoop o (S4 (sPtr off), stAt b C tk off F u pk L A) =
      ([], .inl (S4b (sPtr off), σ')) := by
  have hQ : A.all (·.quiet) = true := List.all_eq_true.mpr fun a ha => by
    have := List.all_eq_true.mp hA a ha; simp only [Bool.and_eq_true] at this; exact this.1
  have hK : A.all (·.kindsFree) = true := List.all_eq_true.mpr fun a ha => by
    have := List.all_eq_true.mp hA a ha; simp only [Bool.and_eq_true] at this; exact this.2
  have hA' : (stAt b C tk off F u pk L (putsAct b C off F u pk :: A)).acts.all
      (·.quiet) = true := by
    simp only [stAt, List.all_cons, hQ, Bool.and_true]
    rfl
  cases hr : Mem.readCStr (memAt b C F u pk) (.val (sPtr off)) none with
  | error e =>
    have h : (Libc.cStr (.val (sPtr off))).run o (stAt b C tk off F u pk L (putsAct b C off F u pk :: A))
        = .ret [] (.error e, stAt b C tk off F u pk L (putsAct b C off F u pk :: A)) := by
      simp [Libc.cStr, memRead, SemM.run_bind, run_getMem', stAt_mem, hr, IR.liftExcept]
    obtain ⟨σ', hr'⟩ := puts_run_error b C tk off F u pk L A o hK h
    exact .inr (.inl ⟨_, _, (SemT.machineStep_exec_eq (F := (sem {} putsLoop).at o) (fr := .env (putsFr (sPtr off))) hr').trans rfl⟩)
  | ok bs =>
    rcases cStr_run o _ hA' (.val (sPtr off)) hr with ⟨e, he⟩ | he
    · obtain ⟨σ', hr'⟩ := puts_run_error b C tk off F u pk L A o hK he
      exact .inr (.inl ⟨_, _, (SemT.machineStep_exec_eq (F := (sem {} putsLoop).at o) (fr := .env (putsFr (sPtr off))) hr').trans rfl⟩)
    · by_cases ho : Libc.outAct {} (o.env tk.env) = .spin
      · obtain ⟨σ', hr'⟩ := puts_run_hang b C tk off F u pk L A o hK ho he
        exact .inr (.inr ⟨σ', (SemT.machineStep_exec_eq (F := (sem {} putsLoop).at o) (fr := .env (putsFr (sPtr off))) hr').trans rfl⟩)
      rcases puts_run_ok b C tk off F u pk L A o hK ho he with ⟨es, r, hes, hr'⟩ | ⟨σ', hr'⟩
      · exact .inl ⟨es, r, _, hes, (SemT.machineStep_exec_eq (F := (sem {} putsLoop).at o) (fr := .env (putsFr (sPtr off))) hr').trans rfl⟩
      · exact .inr (.inl ⟨_, _, (SemT.machineStep_exec_eq (F := (sem {} putsLoop).at o) (fr := .env (putsFr (sPtr off))) hr').trans rfl⟩)
theorem step5 (r : BitVec 32) (p : Ptr) (σ : St) :
    stepOf putsLoop o (S5 r p, σ) = ([], .inl (S6 r, σ)) := rfl
theorem step6 (r : BitVec 32) (σ : St) : stepOf putsLoop o (S6 r, σ) = ([], .inl (S7, σ)) := rfl
theorem step7 : stepOf putsLoop o (S7, stAt b C tk off F u pk L A) =
    ([], .inl (S3 (sPtr off), stAt b C tk off F u pk L A)) := rfl
/-- **The blocked `puts`** goes on for ever, silently, whatever the state (`Libc.Res.hang`). -/
theorem stepB (p : Ptr) (σ : St) : stepOf putsLoop o (S4b p, σ) = ([], .inl (S4b p, σ)) := rfl

end Runs

/-! ## Reachable configurations and progress -/

section Reach
variable {b : Fin 6 → BlockMeta} {C : Mem.Contents} {off : BitVec 64}
  {o : Orc}

/-- What the run reaches from a call of `main`: one of the configurations, in a state of the same
shape (no active function before the call), or the blocked `puts` (`S4b`, in any state). -/
def Reach (b : Fin 6 → BlockMeta) (C : Mem.Contents) (off : BitVec 64)
    (x : MCfg) : Prop :=
  (∃ tk F u pk L A, x.2 = stAt b C tk off F u pk L A ∧ Shape (sPtr off) x.1 ∧ (x.1 = S0 → L = []) ∧
    A.all (fun a => a.quiet && a.kindsFree) = true) ∨ x.1 = S4b (sPtr off)

theorem reach {x y : MCfg} {t : List Event} (hs : (stepOf putsLoop o).Star x t y)
    (hx : Reach b C off x) : Reach b C off y := by
  refine TStep.Star.inv ?_ hs hx
  rintro ⟨s, σ⟩ x' es (⟨tk, F, u, pk, L, A, hσ, hsh, hL, hA⟩ | hB) h
  · simp only at hσ hsh hL; subst hσ
    rcases hsh with rfl | rfl | rfl | rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl
    · obtain ⟨F', u', pk', A', hA', h'⟩ := step0 b C tk off F u pk L A o (hL rfl) hA
      rw [h'] at h; cases h; exact .inl ⟨tk, F', u', pk', [0], A', rfl, .inr (.inl rfl), nofun, hA'⟩
    · rw [step1] at h; cases h
      exact .inl ⟨tk, F, u, pk, L, A, rfl, .inr (.inr (.inl rfl)), nofun, hA⟩
    · rw [step2] at h; cases h
      exact .inl ⟨tk, F, u, pk, L, A, rfl, .inr (.inr (.inr (.inl rfl))), nofun, hA⟩
    · rw [step3] at h; cases h
      exact .inl ⟨tk, F, u, pk, L, A, rfl, .inr (.inr (.inr (.inr (.inl rfl)))), nofun, hA⟩
    · rcases step4 b C tk off F u pk L A o hA with
        ⟨es', r, tk', -, h'⟩ | ⟨es', y, h'⟩ | ⟨σ', h'⟩ <;> rw [h'] at h
      · cases h
        exact .inl ⟨tk', F, u, pk, L, A, rfl, .inr (.inr (.inr (.inr (.inr (.inl ⟨r, rfl⟩))))),
          nofun, hA⟩
      · cases h
      · cases h; exact .inr rfl
    · rw [step5] at h; cases h
      exact .inl ⟨tk, F, u, pk, L, A, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨r, rfl⟩)))))),
        nofun, hA⟩
    · rw [step6] at h; cases h
      exact .inl ⟨tk, F, u, pk, L, A, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))),
        nofun, hA⟩
    · rw [step7] at h; cases h
      exact .inl ⟨tk, F, u, pk, L, A, rfl, .inr (.inr (.inr (.inl rfl))), nofun, hA⟩
  · simp only at hB; subst hB
    rw [stepB] at h; cases h; exact .inr rfl

/-- Only `main`, at depth 1, owes progress: `puts` does not, and `main`'s call site of it carries
nothing. -/
theorem owes_one {x : MCfg} (hx : Reach b C off x) {k : Nat} (hk : k ≤ cfgDepth x)
    (h : mpAt putsLoop k x = true) : k = 1 := by
  obtain ⟨s, σ⟩ := x
  rcases hx with ⟨tk, F, u, pk, L, A, -, hsh, -, -⟩ | hB
  · simp only at hsh
    rcases hsh with rfl | rfl | rfl | rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl <;>
      simp [cfgDepth] at hk <;> obtain _ | _ | _ | k := k <;>
      first | omega | rfl | exact (bool_ne rfl h).elim
  · simp only at hB; subst hB
    simp [cfgDepth] at hk; obtain _ | _ | _ | k := k <;>
      first | omega | rfl | exact (bool_ne rfl h).elim

/-- The blocked `puts` is silent for ever above its depth. -/
theorem silentB (p : Ptr) (σ : St) :
    (stepOf putsLoop o).SilentAbove cfgDepth 2 (S4b p, σ) :=
  TStep.SilentAbove.coinduct _ _ 2 (fun x => x = (S4b p, σ))
    (fun x hx => by subst hx; exact ⟨_, stepB o p σ, Nat.le_refl _, rfl⟩) _ rfl

/-- **`main`, waiting on the blocked `puts`, is excused** (both readings): its direct callee is
not `mustprogress` and never returns (the carve-out, `llvm_callee_nonMP`). -/
theorem excusedB (rd : Excuse) (p : Ptr) (σ : St) :
    (stepOf putsLoop o).Excused cfgDepth (mpAt putsLoop · · = false) rd 1 (S4b p, σ) :=
  llvm_callee_nonMP rfl (Nat.le_refl _) (silentB p σ)

/-- A step that emits nothing, to a state where `main` is OK: `main` is OK before it. -/
theorem frameOK_of_step {rd : Excuse} {x x' : MCfg} {es : List Event}
    (h : stepOf putsLoop o x = (es, .inl x'))
    (h' : (stepOf putsLoop o).FrameOK cfgDepth (mpAt putsLoop · · = false) rd 1 x') :
    (stepOf putsLoop o).FrameOK cfgDepth (mpAt putsLoop · · = false) rd 1 x := fun hs =>
  TStep.Excused.of_star (TStep.Star.single h) (h' (hs.of_step h).2.2)

/-- **`main` is OK at every reachable configuration** (both readings): a run silent for ever above
`main` reaches, within at most five steps, the `puts` step, which emits, ends the run, or blocks;
blocked, `main` is excused (`excusedB`). -/
theorem main_frameOK (rd : Excuse) {x : MCfg} (hx : Reach b C off x) :
    (stepOf putsLoop o).FrameOK cfgDepth (mpAt putsLoop · · = false) rd 1 x := by
  obtain ⟨s, σ⟩ := x
  rcases hx with ⟨tk, F, u, pk, L, A, hσ, hsh, hL, hA⟩ | hB
  · simp only at hσ hsh hL; subst hσ
    have h4 : ∀ tk F u pk L A, A.all (fun a => a.quiet && a.kindsFree) = true →
        (stepOf putsLoop o).FrameOK cfgDepth (mpAt putsLoop · · = false) rd 1
          (S4 (sPtr off), stAt b C tk off F u pk L A) :=
      fun tk F u pk L A hA hs => by
        rcases step4 b C tk off F u pk L A o hA with ⟨es, r, tk', hes, h'⟩ | ⟨es, y, h'⟩ | ⟨σ', h'⟩
        · exact absurd (hs.of_step h').1 hes
        · obtain ⟨x', h'', -⟩ := hs.step; rw [h'] at h''; cases h''
        · exact TStep.Excused.of_star (TStep.Star.single h') (excusedB rd _ σ')
    have h3 : ∀ tk F u pk L A, A.all (fun a => a.quiet && a.kindsFree) = true →
        (stepOf putsLoop o).FrameOK cfgDepth (mpAt putsLoop · · = false) rd 1
          (S3 (sPtr off), stAt b C tk off F u pk L A) :=
      fun tk F u pk L A hA => frameOK_of_step (step3 o _ _) (h4 tk F u pk L A hA)
    have h7 : ∀ tk F u pk L A, A.all (fun a => a.quiet && a.kindsFree) = true →
        (stepOf putsLoop o).FrameOK cfgDepth (mpAt putsLoop · · = false) rd 1
          (S7, stAt b C tk off F u pk L A) :=
      fun tk F u pk L A hA =>
        frameOK_of_step (step7 b C tk off F u pk L A o) (h3 tk F u pk L A hA)
    have h6 : ∀ r tk F u pk L A, A.all (fun a => a.quiet && a.kindsFree) = true →
        (stepOf putsLoop o).FrameOK cfgDepth (mpAt putsLoop · · = false) rd 1
          (S6 r, stAt b C tk off F u pk L A) :=
      fun r tk F u pk L A hA => frameOK_of_step (step6 o r _) (h7 tk F u pk L A hA)
    have h2 : ∀ tk F u pk L A, A.all (fun a => a.quiet && a.kindsFree) = true →
        (stepOf putsLoop o).FrameOK cfgDepth (mpAt putsLoop · · = false) rd 1
          (S2, stAt b C tk off F u pk L A) :=
      fun tk F u pk L A hA =>
        frameOK_of_step (step2 b C tk off F u pk L A o) (h3 tk F u pk L A hA)
    rcases hsh with rfl | rfl | rfl | rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl
    · obtain ⟨F', u', pk', A', hA', h'⟩ := step0 b C tk off F u pk L A o (hL rfl) hA
      exact frameOK_of_step h' (frameOK_of_step (step1 b C tk off F' u' pk' _ A' o)
        (h2 tk F' u' pk' _ A' hA'))
    · exact frameOK_of_step (step1 b C tk off F u pk L A o) (h2 tk F u pk L A hA)
    · exact h2 tk F u pk L A hA
    · exact h3 tk F u pk L A hA
    · exact h4 tk F u pk L A hA
    · exact frameOK_of_step (step5 o r _ _) (h6 r tk F u pk L A hA)
    · exact h6 r tk F u pk L A hA
    · exact h7 tk F u pk L A hA
  · simp only at hB; subst hB
    exact fun _ => excusedB rd _ σ

end Reach

/-- **A `mustprogress` loop calling `puts` is not a violation**, at every oracle, under both
readings: `main`, the only activation that owes progress, is OK at every reachable configuration
(`main_frameOK`), excused by the carve-out when the environment blocks the write. -/
theorem puts_loop_ok (o : Orc) (b : Fin 6 → BlockMeta) (C : Mem.Contents)
    (tk : Ticks) (off : BitVec 64) (F : List Frame) (u pk : Nat) (rd : Excuse) :
    ¬ MPViol {} putsLoop o rd (.call (callOf 0) [], stAt b C tk off F u pk [] []) := by
  refine noMPViol_of_frameOK fun t x k hs hk hm => ?_
  have hx := reach hs (.inl ⟨tk, F, u, pk, [], [], rfl, .inl rfl, fun _ => rfl, rfl⟩)
  obtain rfl := owes_one hx hk hm
  exact main_frameOK rd hx

/-- ... although `main` owes progress and never returns. -/
example (b : Fin 6 → BlockMeta) (C : Mem.Contents) (tk : Ticks)
    (off : BitVec 64) (F : List Frame) (u pk : Nat) :
    mpAt putsLoop 1 (S2, stAt b C tk off F u pk [0] []) = true := rfl

end LLVM2Lean.Tests.IR.Progress.Puts
