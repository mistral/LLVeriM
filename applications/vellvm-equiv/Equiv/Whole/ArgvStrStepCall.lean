import Equiv.Whole.ArgvStrStepMem
import Equiv.Whole.ArgvStrStepKitOpd
import Equiv.Whole.UBFreeOracleIndepBEnvResume

/-!
# The `.call` piece of `StepStrSimStmt`

`StepStrOn .call` (`ArgvStrStepKind`) covers the machine states of the `"todo"` run that set up,
leave or resume a frame, and the environment frames acting for `puts`/`putchar`:

| machine state | computation | what it reads or writes of memory | bundle field |
|---|---|---|---|
| `.call c st` | `init`: `initFn`/`vaInit` (`checkAttrs`, `enterActive`, `pushAct`, `bindRoots`, `pushFrame`), or an environment frame | `pushFrame` conses an empty frame (`frames`, `used`) | — |
| `.exec (.fn fr) st` at a `call` of a defined or external callee | `beginCall` (`evalCallArgs`, `vaNoteCall`), then `hideFrame true` at a `tail` call | `setFrameHidden` over the top frame's `blks` | `frames` |
| `.exec (.fn fr) st` at `ret` | `leave` (`vaExit`, `exitParams`, `popFrame`) | `endAll` over the top frame's `blks` | `frames` |
| `.exec (.env e) st`, `exit = some _` | `exitStep` (exit handlers) | none | — |
| `.exec (.env e) st`, `exit = none`, not `malloc`/`free` | `envStep`: `Libc.prelude`, `withLimits` (`Libc.exec`: `puts` reads its string through `readCStr`; `putchar` reads nothing), `builtinResult` | `readCStr` at the first argument | `envDecl`, `putsArg` |
| `.ret r (.fn fr :: st)` | `fnResume`: `releaseCopies`, `hideFrame false` at a `tail` call, `callResult` | `setFrameHidden` over the top frame's `blks` | `frames`, `noUnwind` |
| `.ret r (.env e :: st)` | `EnvFrame.resume`: at `exit = none`, `noteHeld` and `escapeVal` over `r`'s pointer blocks | the records of `v.ptrBlocks` | `retVal`, `noUnwind` |

**What the two sides can differ in** is only `sb`'s size (`MemStrEq`). So:

* A frame push (`Mem.pushFrame`) touches `frames` and `used` only, which `MemStrEq` keeps equal.
* A frame pop (`Mem.popFrame`: `endAll fr.blks`) and a `tail` call's hide or reveal
  (`Mem.setFrameHidden`: `modifyMeta` over `fr.blks`) write the records of the top frame's blocks.
  These must be off `sb` (`frames`), so that `modifyMeta` at `b ≠ sb` keeps `MemStrEq`.
* `puts` reads its string through `readCStr`: `Mem.deref`, `hiddenAt`, `Mem.check` (which reads
  `Mem.reused` at a dead block), the block's size as the scan bound, and one `i8` load per byte. A
  pointer with provenance must be off `sb`, and a dead block below it (`SbAbove`, as for `.mem`'s
  `MemStrEq.check`) (`putsArg`). A pointer without provenance, or poison, fails at `Mem.deref` with
  the same answer on both sides.
* `EnvFrame.resume` at an acting frame (`exit = none`, a callback's result) escapes the result's
  pointer blocks. These must be off `sb` (`retVal`). This case is unreachable (no callbacks:
  `StrShape.noCallback`), so the field is vacuous there.
* The acting environment frames reach only `puts` and `putchar` (`envDecl`): `strKind` sends
  `malloc`/`free` to `.alloc`, and no other library function is declared.
* No frame ends by unwinding (`noUnwind`): `fnResume`'s unwind arm (`padFor`, `unwindArgs`,
  `unwindCopies`) is not covered here.

The call site's own shape (no attributes, no `byval` copy so `copyCharge = 0`, not variadic, no
metadata) comes from `InF6`/`CorrP`, which `CallStrOfStmt` keeps as premises; it is not in the
bundle.

In the lock's vocabulary (`StrLockFacts`, `ArgvStrLock`): `frames` is
`StrStack`; `putsArg` is `StrAcc.env` together with `StrLow.below` (which gives `SbAbove`);
`retVal` is `StrRegs.ret` (or `StrShape.noCallback`, which makes it unreachable); `envDecl` and
`noUnwind` are `StrShape.envDecl` and `StrShape.noUnwind`. `ArgvStrBundles` projects them.

**What is proved** (`callStrOf_of_arms : CallArmsStmt → CallStrOfStmt`): the dispatcher
over `strKind`'s `.call` states, and these arms in full:
* `init` (`SS.init`), from `modFacts_F6` (the callee's `fn.paramAttrs` are all `{}`, not
  variadic). With `{}` attributes `checkAttrs` reads only `addr?.isSome`, which
  `MemStrEq` keeps, and `bindRoots` holds for any arguments (`SS.bindRoots`). So the proof does **not**
  need `c.args` off `sb`, and the bundle has no field for it (`StrRegs.target` is not used). The
  `beginCall` arm (`evalCallArgs`) has no call-site attributes (`InF6`/`CorrP`, `callSite_F6`), and
  the same answer holds there;
* `leave` at `ret` (`SS.fnStep_ret`, through `SS.popFrame` under `frames`);
* `exitStep` (`SS.exitStep`) and a result or unwind into an exiting environment frame
  (`SS.envResume_exit`);
* a callback's result into an acting environment frame (`SS.envResume_act`): `noteHeld` reads the
  records only through the escape flags, which `MemStrEq` keeps, and `escapeVal` writes the
  records of the result's pointer blocks, off `sb` by the bundle's `retVal`. The `.ret` into it is
  a value by `noUnwind`. The arm is discharged, not carried.

**The other arms**: `CallArmsStmt`, three `Prop`s, each proved in its own file: `beginCall`
(`BeginCallG`, `callArm_beginCall` in ArgvStrStepCallBegin), an acting environment frame's
`envStep` for `puts`/`putchar` (`EnvActG`, `callArm_envAct` in ArgvStrStepCallEnv), and
`fnResume` (`FnResumeG`, `callArm_fnResume_of` in ArgvStrStepCallResume, from
`CallResumeShapeStmt`). `callStrOf_of_resumeShape` (ArgvStrStepCallBegin) assembles them; its one
premise `CallResumeShapeStmt` is discharged by
`ArgvStrAvoidResumeShape.callResumeShape_of_shape strShape_reach`.

Rule 6: `ArgvStrStepCallExamples` (the reached start configuration of `mainargs.ll` meets
`StrHypCall`; a frame owning `sb` fails `FramesStr`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6 argvLow)

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-- **No stack frame owns `sb`** at the memory `mem`: `popFrame` (`endAll`) and `setFrameHidden`
(`modifyMeta`) write only the top frame's `blks`. -/
def FramesStr (sb : BlockId) (mem : Mem) : Prop :=
  ∀ fr ∈ mem.frames, ∀ b ∈ fr.blks, b ≠ sb

/-- **`puts`'s argument may be read** (module docstring): at an environment frame acting for a
declaration named `puts`, a pointer with provenance is off `sb`, and a dead block there ends below `sb`
(`SbAbove`, which `Mem.check`'s `reused` reads). `putchar` reads nothing, so it is not constrained
(the same binders as the lock's `StrAcc.env`). -/
def PutsArgStr (m : Module) (sb : BlockId) (x : MCfg) : Prop :=
  ∀ (e : EnvFrame) (st : List CallFrame) (dc : Decl) (q : Ptr),
    x.1 = .exec (.env e) st → e.exit = none → m.decls[e.decl]? = some dc → dc.name = "puts" →
      e.args.head? = some (.ptr (.val q)) → q.blk ≠ sb ∧ SbAbove sb x.2.mem q.blk

/-- **A callback's result does not point to `sb`**: at a result into an acting environment frame,
`EnvFrame.resume` escapes the blocks of `Val.ptrBlocks v`. -/
def RetValStr (sb : BlockId) (x : MCfg) : Prop :=
  ∀ (v : Val) (e : EnvFrame) (st : List CallFrame),
    x.1 = .ret (.ret v) (.env e :: st) → e.exit = none → sb ∉ v.ptrBlocks

/-- **The acting environment frames are `puts` or `putchar`** at a `.call` configuration (`strKind`
sends `malloc` and `free` to `.alloc`). -/
def EnvDeclStr (m : Module) (x : MCfg) : Prop :=
  ∀ (e : EnvFrame) (st : List CallFrame),
    x.1 = .exec (.env e) st → e.exit = none →
      ∃ dc, m.decls[e.decl]? = some dc ∧ dc.name ∈ ["puts", "putchar"]

/-- **No frame ends by unwinding**: a result into a suspended frame is a return. -/
def NoUnwindStr (x : MCfg) : Prop :=
  ∀ (r : Ret) (fr : CallFrame) (st : List CallFrame), x.1 = .ret r (fr :: st) → ∃ v, r = .ret v

/-- **The `.call` bundle** at the `"todo"` configuration `x` (module docstring). -/
structure StrHypCall (m : Module) (sb : BlockId) (x : MCfg) : Prop where
  frames : FramesStr sb x.2.mem
  putsArg : PutsArgStr m sb x
  retVal : RetValStr sb x
  envDecl : EnvDeclStr m x
  noUnwind : NoUnwindStr x

/-- **The `.call` piece from its bundle** (the statement `stepStrOn_call_of` proves): if every
reached `.call` configuration of the `"todo"` run satisfies `StrHypCall`, then `StepStrOn .call`. -/
def CallStrOfStmt : Prop :=
  (∀ (p : Equiv.Fragment.Prog) (m : Module) (f : FnId) (fn : Func),
    Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → RunHypF6 p →
    mainIdx m = some f → m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    ∀ (l : List Event) (s1 : St),
      (letI : Who := Who.main; (IR.initModule m : M Unit)).run (oracleOf6 p m "todo") St.init =
        .ret l (.ok (), s1) →
      ∀ x, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x → strKind m x.1 = .call →
        StrHypCall m s1.mem.blocks.size x) →
  StepStrOn .call

/-! ## Kit additions (private copies of `ArgvStrStepAlloc`'s) -/

section CallKit
variable {sb : BlockId} {o : Orc}

private theorem MemStrEq.setFU {m m' : Mem} (h : MemStrEq sb m m') (F : List Frame) (u : Nat) :
    MemStrEq sb { m with frames := F, used := u } { m' with frames := F, used := u } := by
  refine ⟨?_, h.size, h.notNewest, h.meta_ne, h.meta_sb, h.bytes_ne, h.hwm, h.mark⟩
  have := h.rest
  rw [this]

private theorem MemStrEq.setUP {m m' : Mem} (h : MemStrEq sb m m') (u p : Nat) :
    MemStrEq sb { m with used := u, peak := p } { m' with used := u, peak := p } := by
  refine ⟨?_, h.size, h.notNewest, h.meta_ne, h.meta_sb, h.bytes_ne, h.hwm, h.mark⟩
  have := h.rest
  rw [this]

private theorem MemStrEq.used' {m m' : Mem} (h : MemStrEq sb m m') : m'.used = m.used := by
  rw [h.rest]

private theorem MemStrEq.charge' {m m' : Mem} (h : MemStrEq sb m m') (hB : StrBound sb m')
    (B : Option Nat) (n : Nat) :
    (∀ m1, m.charge B n = .ok m1 → ∃ m1', m'.charge B n = .ok m1' ∧ MemStrEq sb m1 m1' ∧
      StrBound sb m1') ∧ (∀ e, m.charge B n = .error e → m'.charge B n = .error e) := by
  have hu := h.used'
  have hp : m'.peak = m.peak := by rw [h.rest]
  unfold Mem.charge
  rw [hu, hp]
  split
  · refine ⟨fun m1 e => ?_, fun e he => (by cases he)⟩
    cases e
    exact ⟨_, rfl, h.setUP _ _, hB⟩
  · exact ⟨fun m1 e => (by cases e), fun e he => he⟩

/-- **A frame push** (`Mem.pushFrameB`) keeps `MemStrEq` and `StrBound`: it conses an empty frame
and charges the frame's cost to `used`. -/
theorem MemStrEq.pushFrameB {m m' : Mem} (h : MemStrEq sb m m') (hB : StrBound sb m')
    (cfg : SemCfg) (f : Nat) :
    (∀ m1, m.pushFrameB cfg f = .ok m1 → ∃ m1', m'.pushFrameB cfg f = .ok m1' ∧
      MemStrEq sb m1 m1' ∧ StrBound sb m1') ∧
    (∀ e, m.pushFrameB cfg f = .error e → m'.pushFrameB cfg f = .error e) := by
  have hp : MemStrEq sb m.pushFrame m'.pushFrame := by
    have e : m'.pushFrame = { m' with frames := { usedAt := m.used } :: m.frames, used := m.used } := by
      unfold Mem.pushFrame; rw [h.used', h.frames]
    rw [e]
    exact h.setFU _ _
  exact hp.charge' hB _ _

private theorem meta?_modifyMeta_ne (m : Mem) {b c : Nat} (hb : b ≠ c) (f : BlockMeta → BlockMeta) :
    (m.modifyMeta b f).meta? c = m.meta? c := by
  simp only [Mem.meta?, Mem.modifyMeta, Array.getElem?_modify, hb, ite_false]

/-- **Updates of the records of blocks off `sb`** (`endAll`, `setFrameHidden`'s fold) keep
`MemStrEq` and `StrBound`. -/
theorem MemStrEq.foldl_modifyMeta (f : BlockMeta → BlockMeta)
    (hf : ∀ k, (f k).addr = k.addr ∧ (f k).size = k.size) :
    ∀ (bs : List BlockId), (∀ b ∈ bs, b ≠ sb) → ∀ {m m' : Mem}, MemStrEq sb m m' → StrBound sb m' →
      MemStrEq sb (bs.foldl (fun m b => m.modifyMeta b f) m)
          (bs.foldl (fun m b => m.modifyMeta b f) m') ∧
        StrBound sb (bs.foldl (fun m b => m.modifyMeta b f) m')
  | [], _, _, _, h, hB => ⟨h, hB⟩
  | b :: bs, hbs, m, m', h, hB => by
    have hb : b ≠ sb := hbs b List.mem_cons_self
    refine MemStrEq.foldl_modifyMeta f hf bs (fun c hc => hbs c (List.mem_cons_of_mem _ hc))
      (h.modifyMeta_ne hb f hf) ?_
    obtain ⟨k, hk, hks⟩ := hB
    exact ⟨k, by rw [meta?_modifyMeta_ne _ hb]; exact hk, hks⟩

/-- **A frame pop** (`Mem.popFrame`) keeps `MemStrEq` and `StrBound` when the top frame owns no
block `sb` (`FramesStr`). -/
theorem MemStrEq.popFrame {m m' : Mem} (h : MemStrEq sb m m') (hB : StrBound sb m')
    (hF : FramesStr sb m) :
    (∀ m1, m.popFrame = .ok m1 → ∃ m1', m'.popFrame = .ok m1' ∧ MemStrEq sb m1 m1' ∧
      StrBound sb m1') ∧ (∀ e, m.popFrame = .error e → m'.popFrame = .error e) := by
  unfold Mem.popFrame
  rw [h.frames]
  split
  · exact ⟨fun _ e => (by cases e), fun _ e => e⟩
  · rename_i fr frs hfr
    refine ⟨fun m1 e => ?_, fun _ e => (by cases e)⟩
    cases e
    have hbs : ∀ b ∈ fr.blks, b ≠ sb := hF fr (by rw [hfr]; exact List.mem_cons_self)
    obtain ⟨h1, h2⟩ := MemStrEq.foldl_modifyMeta (fun k => { k with live := .dead })
      (fun _ => ⟨rfl, rfl⟩) fr.blks hbs h hB
    exact ⟨_, rfl, h1.setFU _ _, h2⟩

private theorem MemFree.get_bind' {α : Type} {k : St → M α} (hk : ∀ s m, k (s.setMem m) = k s)
    (hk' : ∀ s, MemFree (k s)) : MemFree (get >>= k) := by
  intro o s
  obtain ⟨r, h1, h2⟩ := hk' s o s
  refine ⟨r, ?_, fun m => ?_⟩
  · rw [run_bind_ok (IR.run_get o s), T.prepend_nil, h1]
  · rw [run_bind_ok (IR.run_get o _), T.prepend_nil, hk, h2]

private theorem MemFree.forIn' {α β : Type} (f : α → β → M (ForInStep β))
    (hf : ∀ a b, MemFree (f a b)) : ∀ (l : List α) (b : β), MemFree (forIn l b f)
  | [], b => by rw [List.forIn_nil]; exact MemFree.pure b
  | a :: l, b => by
    rw [List.forIn_cons]
    refine (hf a b).bind fun r => ?_
    cases r with
    | done b' => exact MemFree.pure b'
    | yield b' => exact MemFree.forIn' f hf l b'

/-- **Reading the state, then a computation that does not depend on the memory.** -/
private theorem SS.get_bind_eq {α : Type} {P : St → Prop} {k : St → M α}
    (hk : ∀ s m, k (s.setMem m) = k s) (hk' : ∀ s, SS sb o (fun _ => True) Eq (k s) (k s)) :
    SS sb o P Eq (get >>= k) (get >>= k) := by
  refine SS.get_bind fun s s' _ hs hB => ?_
  have e : k s' = k s := by rw [hs.rest, hk]
  rw [e]
  exact hk' s s s' trivial hs hB

/-- `mapM` over a list whose members each run alike. -/
theorem SS.mapM_mem {α β : Type} {P : St → Prop} {f : α → M β} :
    ∀ l : List α, (∀ a ∈ l, SS sb o (fun _ => True) Eq (f a) (f a)) →
      SS sb o P Eq (l.mapM f) (l.mapM f)
  | [], _ => by rw [List.mapM_nil]; exact SS.pure rfl
  | a :: l, hf => by
    rw [List.mapM_cons]
    refine SS.bind' (SS.mono_pre (hf a List.mem_cons_self) fun _ _ => trivial) fun b b' hb => ?_
    subst hb
    refine SS.bind' (SS.mapM_mem l fun x hx => hf x (List.mem_cons_of_mem _ hx)) fun bs bs' hbs => ?_
    subst hbs
    exact SS.pure rfl

private theorem MemStrEq.addr?_isSome' {m m' : Mem} (h : MemStrEq sb m m') (p : PPtr) :
    (p.addr? m').isSome = (p.addr? m).isSome := by
  cases p with
  | val q =>
    simp only [PPtr.addr?_val, Mem.addrOf, Option.isSome_map]
    by_cases hq : q.blk = sb
    · obtain ⟨k, k', h1, h2, -⟩ := h.meta_sb
      rw [hq, h1, h2]; rfl
    · rw [h.meta_ne _ hq]
  | _ => rfl

/-- **A computation that keeps the state** (it may read it): its halted runs end in the state they
start from. -/
def KeepsSt {α : Type} (x : M α) : Prop :=
  ∀ o (s : St), ∃ r, x.run o s = .ret [] (r, s)

theorem KeepsSt.pure {α : Type} (a : α) : KeepsSt (Pure.pure a : M α) :=
  fun _ _ => ⟨_, rfl⟩

theorem KeepsSt.memRead {α : Type} (f : Mem → Except Outcome α) : KeepsSt (IR.memRead f : M α) :=
  fun o s => ⟨_, run_memRead f o s⟩

theorem KeepsSt.bind {α β : Type} {x : M α} {f : α → M β} (hx : KeepsSt x)
    (hf : ∀ a, KeepsSt (f a)) : KeepsSt (x >>= f) := by
  intro o s
  obtain ⟨r, h1⟩ := hx o s
  cases r with
  | error e => exact ⟨.error e, run_bind_error h1⟩
  | ok a =>
    obtain ⟨r', g1⟩ := hf a o s
    exact ⟨r', by rw [run_bind_ok h1, g1]; rfl⟩

theorem KeepsSt.mapM {α β : Type} {f : α → M β} (hf : ∀ a, KeepsSt (f a)) :
    ∀ l : List α, KeepsSt (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact KeepsSt.pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact (hf a).bind fun b => (KeepsSt.mapM hf l).bind fun bs => KeepsSt.pure _

/-- The post-state of a `KeepsSt` computation is its pre-state. -/
theorem KeepsSt.post {α : Type} {x : M α} (hx : KeepsSt x) {o : Orc} {s t : St} {l : List Event}
    {r : Except Outcome α} (h : x.run o s = .ret l (r, t)) : t = s := by
  obtain ⟨r', h'⟩ := hx o s
  rw [h'] at h; cases h; rfl

theorem MemFree.keepsSt {α : Type} {x : M α} (hx : MemFree x) : KeepsSt x :=
  fun o s => (hx o s).imp fun _ h => h.1

variable [Who]

private theorem SS.actMark' {P : St → Prop} (nf : Bool) :
    SS sb o P Eq (LHeap.access ‹Who› (.actMark nf) : M Nat) (LHeap.access ‹Who› (.actMark nf)) := by
  have e : (LHeap.access ‹Who› (.actMark nf) : M Nat) =
      IR.memRead (fun mm => .ok mm.blocks.size) := by
    apply SemM.ext; intro o s; rw [run_access_actMark, run_memRead]
  rw [e]
  exact SS.memRead_mem fun m m' h _ => by rw [h.size]

private theorem applyLeaf_empty_int' (n : Nat) (x : PVal n) :
    (ValMd.applyLeaf {} (.int n x) : M Val) = Pure.pure (.int n x) := by
  cases x <;> rfl

private theorem applyLeaf_empty_ptr' (p : PPtr) :
    (ValMd.applyLeaf {} (.ptr p) : M Val) =
      IR.memRead (fun mm => .ok (if (p.addr? mm).isSome then .ptr p else .ptr .poison)) := by
  rw [ValMd.applyLeaf_ptr_mem]
  apply SemM.ext; intro o s
  rw [run_memRead, run_bind_ok (run_getMem o s)]
  cases h : p.addr? s.mem <;> simp [run_pure]

private theorem SS.applyLeaf_empty' {P : St → Prop} (v : Val) :
    SS sb o P Eq (ValMd.applyLeaf {} v : M Val) (ValMd.applyLeaf {} v) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int']; exact SS.pure rfl
  | ptr p =>
    rw [applyLeaf_empty_ptr']
    exact SS.memRead_mem fun m m' h _ => by rw [h.addr?_isSome']
  | _ => exact SS.pure rfl

theorem keepsSt_applyLeaf_empty (v : Val) : KeepsSt (ValMd.applyLeaf {} v : M Val) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int']; exact KeepsSt.pure _
  | ptr p => rw [applyLeaf_empty_ptr']; exact KeepsSt.memRead _
  | _ => exact KeepsSt.pure _

theorem checkAttrs_empty_eq (what : String) (v : Val) :
    (checkAttrs what {} v : M Val) = ValMd.applyPoison {} v := by
  simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
  simp

/-- A check at no attribute reads only whether a pointer has an address. -/
private theorem SS.checkAttrs_empty' {P : St → Prop} (what : String) (v : Val) :
    SS sb o P Eq (checkAttrs what {} v : M Val) (checkAttrs what {} v) := by
  rw [checkAttrs_empty_eq]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    refine SS.bind' (SS.mapM_mem vs fun a _ => SS.applyLeaf_empty' a) fun _ _ h => ?_
    subst h; exact SS.pure rfl
  | _ => unfold ValMd.applyPoison; exact SS.applyLeaf_empty' _

/-- A check at no attribute keeps the state. -/
theorem keepsSt_checkAttrs_empty (what : String) (v : Val) :
    KeepsSt (checkAttrs what {} v : M Val) := by
  rw [checkAttrs_empty_eq]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    exact (KeepsSt.mapM (fun a => keepsSt_applyLeaf_empty a) vs).bind fun _ => KeepsSt.pure _
  | _ => unfold ValMd.applyPoison; exact keepsSt_applyLeaf_empty _

end CallKit

/-! ## The init arm: `init` (`.call c st`) -/

section InitArm
variable {sb : BlockId} {o : Orc}

/-- **Bind on one computation** (both sides run the same `x >>= f`). -/
theorem SS.bindS' {α γ : Type} {P : St → Prop} {x : M α} {f : α → M γ}
    (hx : SS sb o P Eq x x) (hf : ∀ a, SS sb o (fun _ => True) Eq (f a) (f a)) :
    SS sb o P Eq (x >>= f) (x >>= f) :=
  SS.bind' hx fun a _ h => h ▸ hf a

theorem memFree_throw_bind {α β : Type} (e : Outcome) (f : α → M β) :
    MemFree (MonadExcept.throw e >>= f : M β) :=
  fun o s => ⟨.error e, run_bind_error (run_throw e o s), fun _ => run_bind_error (run_throw e o _)⟩

theorem memFree_func? (m : Module) (f : FnId) : MemFree (m.func? f : M Func) := by
  unfold Module.func?
  split
  · exact MemFree.pure _
  · exact MemFree.throw _

theorem memFree_decl? (m : Module) (d : DeclId) : MemFree (m.decl? d : M Decl) := by
  unfold Module.decl?
  split
  · exact MemFree.pure _
  · exact MemFree.throw _

theorem SS.enterActive {P : St → Prop} (m : Module) (f : FnId) :
    SS sb o P Eq (IR.enterActive m f : M Unit) (IR.enterActive m f) := by
  unfold IR.enterActive
  refine SS.get_bind_eq (fun _ _ => rfl) fun s => ?_
  refine SS.bindS' (SS.of_memFree (MemFree.forIn' _ (fun g _ => ?_) _ _)) fun _ =>
    SS.modify_mem (fun _ _ => rfl) (fun _ => rfl)
  refine (memFree_func? m g).bind fun fn => ?_
  split
  · exact (MemFree.throw _).bind fun _ => MemFree.pure _
  · exact MemFree.pure _

variable [Who]

theorem SS.pushAct {P : St → Prop} (a : FnAttrs) :
    SS sb o P Eq (IR.pushAct a : M Unit) (IR.pushAct a) := by
  unfold IR.pushAct
  dsimp only
  have hk : SS sb o (fun _ => True) Eq (do
      let mark ← LHeap.access ‹Who› (CReq.actMark a.nofree)
      _root_.modify fun s => s.setActs (a.act mark :: s.acts) : M Unit) (do
      let mark ← LHeap.access ‹Who› (CReq.actMark a.nofree)
      _root_.modify fun s => s.setActs (a.act mark :: s.acts)) :=
    SS.bindS' (SS.actMark' _) fun _ => SS.modify_mem (fun _ _ => rfl) (fun _ => rfl)
  split
  · exact SS.bindS' (SS.throw _) fun _ => hk
  · exact SS.mono_pre hk fun _ _ => trivial

omit [Who] in
theorem SS.bindRoots {P : St → Prop} (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs)
    (args : List Val) :
    SS sb o P Eq (IR.bindRoots cfg eff ps args : M (List Val)) (IR.bindRoots cfg eff ps args) := by
  unfold IR.bindRoots
  dsimp only
  split
  · refine SS.get_bind_eq (fun _ _ => rfl) fun s => ?_
    -- LLVM2Lean `IR/Sem/Frame.lean`: a second check, at the `errno`-aware kinds
    -- (`eff.rootKinds (s.errnoArg args)`); each arm is a memory-free `modify` or `pure`.
    split
    · split
      · exact SS.bindS' (SS.modify_mem (fun _ _ => rfl) (fun _ => rfl)) fun _ => SS.pure rfl
      · exact SS.pure rfl
    · exact SS.pure rfl
  · exact SS.pure rfl

theorem SS.pushFrame {P : St → Prop} (cfg : SemCfg) (f : Nat) :
    SS sb o P Eq (LHeap.access ‹Who› (.pushFrame cfg f) : M Unit)
      (LHeap.access ‹Who› (.pushFrame cfg f)) := by
  rw [access_mem, memAccess_pushFrame]
  exact SS.memWrite_mem fun _ _ h hB => h.pushFrameB hB cfg f

/-- **`initFn` at a definition with no parameter attributes** runs alike on both sides: its reads
are the argument checks at `{}` (whether a pointer has an address), `enterActive`/`pushAct`/
`bindRoots` (the state's non-memory fields and the block count) and the frame push. -/
theorem SS.initFn {P : St → Prop} (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (site : FnAttrs)
    (hf : m.funcs[f]? = some fn) (hpa : ∀ x ∈ fn.paramAttrs, x = {}) (args : List Val) :
    SS sb o P Eq (IR.initFn cfg m f args site : M FnFrame) (IR.initFn cfg m f args site) := by
  unfold IR.initFn
  simp only [func?_of hf, pure_bind]
  have hk : SS sb o (fun _ => True) Eq (do
      let args ← (args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs))).mapM
        fun (v, a) => checkAttrs "parameter" a.forEntry v
      IR.enterActive m f
      IR.pushAct (fn.attrs.meet site)
      let args ← IR.bindRoots cfg (fn.attrs.meet site).mem fn.paramAttrs args
      LHeap.access ‹Who› (.pushFrame cfg f)
      return ({ fn := f, blk := 0, pc := 0, env := Env.jump #[] 0 args } : FnFrame) : M FnFrame)
      (do
      let args ← (args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs))).mapM
        fun (v, a) => checkAttrs "parameter" a.forEntry v
      IR.enterActive m f
      IR.pushAct (fn.attrs.meet site)
      let args ← IR.bindRoots cfg (fn.attrs.meet site).mem fn.paramAttrs args
      LHeap.access ‹Who› (.pushFrame cfg f)
      return ({ fn := f, blk := 0, pc := 0, env := Env.jump #[] 0 args } : FnFrame)) := by
    refine SS.bindS' (SS.mapM_mem _ fun x hx => ?_) fun _ => ?_
    · obtain ⟨v, a⟩ := x
      have ha : a = {} := by
        obtain ⟨_, h2⟩ := List.of_mem_zip hx
        rcases List.mem_append.mp h2 with h2 | h2
        · exact hpa _ h2
        · exact List.eq_of_mem_replicate h2
      subst ha
      exact SS.checkAttrs_empty' _ v
    · refine SS.bindS' (SS.enterActive m f) fun _ => ?_
      refine SS.bindS' (SS.pushAct _) fun _ => ?_
      refine SS.bindS' (SS.bindRoots cfg _ _ _) fun _ => ?_
      exact SS.bindS' (SS.pushFrame cfg f) fun _ => SS.pure rfl
  split
  · exact SS.mono_pre hk fun _ _ => trivial
  · exact SS.bindS' (SS.throw _) fun _ => hk

/-- **`init` in a module whose definitions have no parameter attributes and are not variadic**
runs alike on both sides. -/
theorem SS.init {P : St → Prop} (m : Module)
    (hpa : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn → ∀ x ∈ fn.paramAttrs, x = {})
    (hva : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn → fn.ty.varargs = false)
    (c : CallTarget) :
    SS sb o P Eq (IR.init {} m c : M CallFrame) (IR.init {} m c) := by
  obtain ⟨code, args, argTys, site⟩ := c
  cases code with
  | fn f =>
    unfold IR.init
    dsimp only
    cases hf : m.funcs[f]? with
    | none =>
      simp only [Module.func?, hf]
      exact SS.of_memFree (memFree_throw_bind _ _)
    | some fn =>
      simp only [func?_of hf, pure_bind, hva f fn hf, Bool.false_eq_true, ite_false]
      have hI : SS sb o (fun _ => True) Eq
          (do let fr ← IR.initFn {} m f args site; Pure.pure (CallFrame.fn fr) : M CallFrame)
          (do let fr ← IR.initFn {} m f args site; Pure.pure (CallFrame.fn fr)) :=
        SS.bindS' (SS.initFn {} m f fn site hf (hpa f fn hf) args) fun _ => SS.pure rfl
      split
      · exact SS.bindS' (SS.throw _) fun _ => hI
      · exact SS.mono_pre hI fun _ _ => trivial
  | decl d =>
    unfold IR.init
    dsimp only
    exact SS.bindS' (SS.of_memFree (memFree_decl? m d)) fun _ => SS.pure rfl
  | block _ _ =>
    unfold IR.init
    exact SS.throw _

end InitArm

/-! ## The leave arm: `fnStep` at `ret` -/

section LeaveArm
variable {sb : BlockId} {o : Orc}

private theorem retViol_empty' (t : FnTy) (ρ : Env) (v : Val) :
    ∀ (ps : List ParamAttrs), (∀ x ∈ ps, x = {}) → ∀ i, retViol t ρ v ps i = false
  | [], _, _ => rfl
  | a :: as, h, i => by
    have ha : a = {} := h a List.mem_cons_self
    subst ha
    simp only [retViol, Bool.false_and, Bool.false_or]
    exact retViol_empty' t ρ v as (fun x hx => h x (List.mem_cons_of_mem _ hx)) (i + 1)

private theorem outerWhy_none' {fn : Func} (hpa : ∀ x ∈ fn.paramAttrs, x = {})
    (hra : fn.retAttrs = {}) (ρ : Env) (v : Val) : fn.outerWhy? ρ v = none := by
  simp only [Func.outerWhy?, retViol_empty' fn.ty ρ v fn.paramAttrs hpa 0, hra,
    show ({} : ParamAttrs).noalias = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false]

private theorem capRestr_empty' : ∀ (ps : List ParamAttrs), (∀ x ∈ ps, x = {}) → capRestr ps = false
  | [], _ => rfl
  | a :: as, h => by
    have ha : a = {} := h a List.mem_cons_self
    subst ha
    simp only [capRestr_cons]
    exact capRestr_empty' as (fun x hx => h x (List.mem_cons_of_mem _ hx))

variable [Who]

private theorem exitParams_empty' (fin unwind : Bool) (arg : Nat → Option Val) :
    ∀ (as : List ParamAttrs) (i : Nat), (∀ a ∈ as, a = {}) →
      (exitParams fin unwind arg as i : M Unit) = Pure.pure ()
  | [], _, _ => rfl
  | a :: as, i, h => by
    have ha : a = {} := h a List.mem_cons_self
    subst ha
    simp only [exitParams]
    rw [exitParams_empty' fin unwind arg as (i + 1) (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp

/-- **A frame pop** at states whose memory's frames own no `sb` (`FramesStr`). -/
theorem SS.popFrame {P : St → Prop} (hP : ∀ s, P s → FramesStr sb s.mem) :
    SS sb o P Eq (IR.popFrame : M Unit) IR.popFrame := by
  rw [popFrame_mem]
  refine SS.bind' (SS.memWrite fun s _ hs hm hB => hm.popFrame hB (hP s hs)) fun _ _ h => ?_
  subst h
  exact SS.modify_mem (fun _ _ => rfl) (fun _ => rfl)

/-- **`leave` at a return** of a non-variadic definition with no parameter or return attributes:
the checks are vacuous, and the frame pop needs `FramesStr`. -/
theorem SS.leave_ret {P : St → Prop} (hP : ∀ s, P s → FramesStr sb s.mem) (fn : Func)
    (hpa : ∀ x ∈ fn.paramAttrs, x = {}) (hra : fn.retAttrs = {}) (hva : fn.ty.varargs = false)
    (ρ : Env) (v : Val) :
    SS sb o P Eq (IR.leave fn ρ (.ret v) : M StepRes) (IR.leave fn ρ (.ret v)) := by
  unfold IR.leave IR.vaExit
  simp only [hva, Bool.false_eq_true, ite_false, pure_bind, exitParams_empty' _ _ _ _ 0 hpa,
    capRestr_empty' _ hpa, hra, show ({} : ParamAttrs).noalias = false from rfl, Bool.false_and,
    outerWhy_none' hpa hra, Option.isSome_none]
  have hk : SS sb o P Eq (do IR.popFrame; Pure.pure (Sum.inr (Sum.inl (Ret.ret v))) : M StepRes)
      (do IR.popFrame; Pure.pure (Sum.inr (Sum.inl (Ret.ret v)))) :=
    SS.bind' (SS.popFrame hP) fun _ _ _ => SS.pure rfl
  split
  · exact SS.of_memFree (memFree_throw_bind _ _)
  · simpa using hk

/-- **`fnStep` at `ret none` or `ret (some o)`** with a plain operand, in a non-variadic definition
with no parameter or return attributes, from a state whose memory's frames own no `sb`: the operand's
evaluation and the check at `{}` keep the state, so `leave`'s frame pop runs at that state. -/
theorem SS.fnStep_ret {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {ro : Option Opd}
    (s : St) (hF : FramesStr sb s.mem)
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = none) (ht : b.term = .ret ro) (hro : ∀ a, ro = some a → OpdPlain a)
    (hpa : ∀ x ∈ fn.paramAttrs, x = {}) (hra : fn.retAttrs = {}) (hva : fn.ty.varargs = false) :
    SS sb o (· = s) Eq (fnStep {} m fr : M StepRes) (fnStep {} m fr) := by
  have hP : ∀ t : St, t = s → FramesStr sb t.mem := fun _ h => h ▸ hF
  cases ro with
  | none =>
    simp only [fnStep, Module.func?, hf, pure_bind, Func.block?, hb, hi, ht]
    exact SS.leave_ret hP fn hpa hra hva _ _
  | some a =>
    simp only [fnStep, Module.func?, hf, pure_bind, Func.block?, hb, hi, ht]
    have hm := MemFree.opdEval (o := o) fr.env (hro a rfl)
    refine SS.bind_eq (Q := fun _ t => t = s) (SS.of_memFree (MemFree.opdEval fr.env (hro a rfl)))
      (fun s0 _ _ t h0 h => (MemFree.keepsSt (MemFree.opdEval fr.env (hro a rfl))).post h ▸ h0)
      fun v => ?_
    rw [hra]
    refine SS.bind_eq (Q := fun _ t => t = s) (SS.checkAttrs_empty' _ v)
      (fun s0 _ _ t h0 h => (keepsSt_checkAttrs_empty _ v).post h ▸ h0) fun w => ?_
    exact SS.leave_ret hP fn hpa hra hva _ _

end LeaveArm

/-! ## Static facts of a related F6 module -/

section ModFacts

/-- **The definitions of a related F6 module** have no parameter or return attributes and are not
variadic (`FactsF6.hA_of_inF6` through `FuncRel`). -/
theorem modFacts_F6 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    (∀ x ∈ fn.paramAttrs, x = {}) ∧ fn.retAttrs = {} ∧ fn.ty.varargs = false := by
  obtain ⟨⟨ws, hC⟩, -⟩ := hc
  obtain ⟨d', w', hd', -, hR', -⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  obtain ⟨hpa0, hpa1, -⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d' (List.mem_of_getElem? hd')
  refine ⟨fun a ha => ?_, hR'.retAttrs_empty hpa0, hR'.va⟩
  have h := hR'.paramAttrs_empty hpa1
  rw [List.all_eq_true] at h
  simpa using h a ha

theorem constPlain_of_zero' {t : Ty} {c : Const} (h : Equiv.Corr.ZeroConst t c) :
    ConstPlain c := by
  cases h
  · exact .zero _
  · exact .int _ _
  · exact .null _

mutual
theorem constPlain_of_constRel' {m : Module} :
    ∀ {dt e} {c : Const}, Equiv.Corr.ConstRel m dt e c → ConstPlain c
  | _, _, _, .int => .int _ _
  | _, _, _, .bool => .int _ _
  | _, _, _, .undef _ => .undef _
  | _, _, _, .poison _ => .poison _
  | _, _, _, .zero _ hz => constPlain_of_zero' hz
  | _, _, _, .null => .null _
  | _, _, _, .fp _ _ => .fp _ _
  | _, _, _, .func _ _ => .func _
  | _, _, _, .global _ _ => .global _ _
  | _, _, _, .decl _ _ _ => .decl _
  | _, _, _, .struct _ hs => .struct _ _ (constsPlain_of_constsRel' hs)
  | _, _, _, .packedStruct _ hs => .struct _ _ (constsPlain_of_constsRel' hs)
  | _, _, _, .array _ _ _ _ hs => .arr _ _ (constsPlain_of_constsRel' hs)
  | _, _, _, .cstring _ _ _ hs => .arr _ _ (constsPlain_of_constsRel' hs)
  | _, _, _, .vector _ _ _ hs => .vec _ _ (constsPlain_of_constsRel' hs)
  | _, _, _, .splat _ _ _ hcs => .vec _ _ (fun c hc => constPlain_of_constRel' (hcs c hc))

theorem constsPlain_of_constsRel' {m : Module} : ∀ {es} {cs : List Const},
    Equiv.Corr.ConstsRel m es cs → ∀ c ∈ cs, ConstPlain c
  | _, _, .nil => fun _ h => absurd h List.not_mem_nil
  | _, _, .cons h hs => fun c hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact constPlain_of_constRel' h
    · exact constsPlain_of_constsRel' hs c hc
end

/-- **A returned operand of a related module is plain** (a local or a constant without
`inttoptr`/`blockaddress`): `TermRel.ret`'s `OpdRel`. -/
theorem ret_opdPlain {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m) {g : FnId}
    {fn : Func} {bk : Nat} {b : Block} (hg : m.funcs[g]? = some fn) (hb : fn.blocks[bk]? = some b)
    {ro : Option Opd} (ht : b.term = .ret ro) : ∀ a, ro = some a → OpdPlain a := by
  intro a ha
  subst ha
  obtain ⟨⟨ws, hC⟩, -⟩ := hc
  obtain ⟨d', w', -, -, hR', -⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  obtain ⟨bid, vb, -, -, sc0, -, -, -, -, -, hT⟩ := hR'.blocks bk b hb
  rw [ht] at hT
  generalize vb.blk_term.1.2 = vt at hT
  cases hT with
  | ret _ hO =>
    cases hO with
    | loc _ => exact .inl ⟨_, rfl⟩
    | const h => exact .inr ⟨_, rfl, constPlain_of_constRel' h⟩

end ModFacts

/-! ## The exit arms: `exitStep`, and a result into an exiting environment frame -/

section ExitArms
variable {sb : BlockId} {o : Orc}

theorem memFree_codeTy (m : Module) (c : Code) : MemFree (codeTy m c : M FnTy) := by
  cases c with
  | fn f => exact (memFree_func? m f).bind fun _ => MemFree.pure _
  | decl d => exact (memFree_decl? m d).bind fun _ => MemFree.pure _
  | block _ _ => exact MemFree.throw _

local macro "ss_walk" : tactic => `(tactic| (
  repeat' first
    | exact SS.pure rfl
    | exact SS.throw _
    | exact SS.emit _
    | exact SS.of_memFree (memFree_codeTy _ _)
    | exact SS.of_memFree (memFree_func? _ _)
    | exact SS.of_memFree MemFree.getAddrs
    | exact SS.of_memFree (MemFree.asPtr _)
    | exact SS.modify_mem (fun _ _ => rfl) (fun _ => rfl)
    | refine SS.get_bind_eq (fun _ _ => rfl) fun _ => ?_
    | refine SS.bindS' ?_ fun _ => ?_
    | (dsimp only; split)
    | split
    | (simp only [unsupported, throwIllFormed, ub]; exact SS.throw _)))

/-- **`exitStep`** (exit processing: the next `atexit` handler) reads the state's exit record and
its address table, and the module; no memory. -/
theorem SS.exitStep {P : St → Prop} (m : Module) (e : EnvFrame) (how : EnvExit) :
    SS sb o P Eq (IR.exitStep m e how : M StepRes) (IR.exitStep m e how) := by
  unfold IR.exitStep
  ss_walk

theorem envStep_exit_eq (m : Module) (e : EnvFrame) (how : EnvExit) (h : e.exit = some how) :
    (haveI : Who := Who.main; (envStep {} m e : M StepRes)) =
      (haveI : Who := Who.main; IR.exitStep m e how) := by
  simp only [envStep, h]

/-- **A result into an exiting environment frame** (`exit = some _`), or an unwind into any
environment frame, writes no memory. -/
theorem SS.envResume_exit {P : St → Prop} (e : EnvFrame) (r : Ret)
    (h : e.exit.isSome ∨ ∃ p, r = .unwind p) :
    SS sb o P Eq (EnvFrame.resume e r : M (CallFrame ⊕ Ret)) (EnvFrame.resume e r) := by
  cases r with
  | ret v =>
    have hx : e.exit.isSome := by simpa using h
    unfold EnvFrame.resume
    cases hE : e.exit with
    | none => rw [hE] at hx; cases hx
    | some w =>
      dsimp only
      cases w <;> ss_walk
  | unwind p =>
    unfold EnvFrame.resume
    ss_walk

/-- **The escape flags agree** at `MemStrEq` memories: off `sb` the records are equal, and at `sb` they
differ only in the size. -/
theorem MemStrEq.recEscaped {m m' : Mem} (h : MemStrEq sb m m') (b : BlockId) :
    recEscaped m'.meta? b = recEscaped m.meta? b := by
  by_cases hb : b = sb
  · subst hb
    obtain ⟨k, k', h1, h2, h3⟩ := h.meta_sb
    simp only [recEscaped, h1, h2, Option.map_some, Option.getD_some]
    exact (congrArg BlockMeta.escaped h3).trans rfl
  · show ((m'.meta? b).map (·.escaped)).getD false = ((m.meta? b).map (·.escaped)).getD false
    rw [h.meta_ne b hb]

/-- `noteHeld` at the state's own records reads them only through the escape flags
(`UBFreeOracleIndepB.noteHeld_congr`), so it commutes with a change to a memory of the same flags. -/
theorem noteHeld_setMem (s : St) (m : Mem) (h : ∀ b, recEscaped m.meta? b = recEscaped s.mem.meta? b)
    (qs : List Ptr) :
    (s.setMem m).noteHeld (HeapReg.recsOf (s.setMem m).mem) qs =
      (s.noteHeld (HeapReg.recsOf s.mem) qs).setMem m := by
  show (s.setMem m).noteHeld m.meta? qs = _
  rw [Equiv.Whole.UBFreeOracleIndepB.noteHeld_congr _ h]
  rfl

/-- **`noteHeld` over the state's own records** keeps `ArgvStrEq` (it writes `envHeld` only). -/
theorem SS.noteHeld {P : St → Prop} (qs : List Ptr) :
    SS sb o P Eq (_root_.modify fun s : St => s.noteHeld (HeapReg.recsOf s.mem) qs : M Unit)
      (_root_.modify fun s : St => s.noteHeld (HeapReg.recsOf s.mem) qs) := by
  refine SS.modify fun s s' _ hs hB => ?_
  have key : ∀ t, t = s.setMem s'.mem →
      t.noteHeld (HeapReg.recsOf t.mem) qs = (s.noteHeld (HeapReg.recsOf s.mem) qs).setMem s'.mem := by
    intro t ht
    subst ht
    exact noteHeld_setMem s s'.mem (fun b => hs.mem.recEscaped b) qs
  refine ⟨⟨?_, hs.mem⟩, hB⟩
  rw [key s' hs.rest]
  rfl

/-- **Escaping blocks off `sb`** (`Mem.escapeVal` of a value with no pointer into `sb`) keeps
`MemStrEq` and `StrBound`. -/
theorem SS.escapeVal {P : St → Prop} (v : Val) (hv : sb ∉ v.ptrBlocks) :
    SS sb o P Eq (IR.memWrite fun mm => .ok (mm.escapeVal v) : M Unit)
      (IR.memWrite fun mm => .ok (mm.escapeVal v)) := by
  refine SS.memWrite_mem fun mm mm' h hB => ⟨fun m1 e => ?_, fun _ e => by cases e⟩
  cases e
  have hbs : ∀ b ∈ v.ptrBlocks, b ≠ sb := fun b hb he => hv (he ▸ hb)
  obtain ⟨h1, h2⟩ := MemStrEq.foldl_modifyMeta (fun k => { k with escaped := true })
    (fun _ => ⟨rfl, rfl⟩) v.ptrBlocks hbs h hB
  exact ⟨_, rfl, h1, h2⟩

/-- **A callback's result into an acting environment frame** (`exit = none`): `noteHeld` and
`escapeVal` over the result's pointer blocks, which are off `sb` (the bundle's `retVal`). -/
theorem SS.envResume_act {P : St → Prop} (e : EnvFrame) (v : Val) (he : e.exit = none)
    (hv : sb ∉ v.ptrBlocks) :
    SS sb o P Eq (EnvFrame.resume e (.ret v) : M (CallFrame ⊕ Ret)) (EnvFrame.resume e (.ret v)) := by
  unfold EnvFrame.resume
  simp only [he, wholeMem_mem]
  refine SS.get_bind_eq (fun _ _ => rfl) fun _ => ?_
  refine SS.bindS' ?_ fun _ => ?_
  · split
    · simp only [unsupported]; exact SS.throw _
    · exact SS.pure rfl
  refine SS.bindS' (SS.modify_mem (fun _ _ => rfl) (fun _ => rfl)) fun _ => ?_
  refine SS.bindS' (SS.noteHeld _) fun _ => ?_
  exact SS.bindS' (SS.escapeVal v hv) fun _ => SS.pure rfl

end ExitArms

/-! ## The dispatcher: `init` and `leave` here, the other arms as statements -/

section Dispatch

/-- **One arm of `.call`**, as a statement: at a reached `"todo"` configuration `x` whose machine
state satisfies `G m`, under the `.call` bundle (`StrHypCall`), the two `mstep` runs from `x`'s state
and any `ArgvStrEq`-related one are related (`SS`). A `Prop`; nothing assumes it. -/
def CallArmStmt (G : Module → MState CallTarget CallFrame Ret → Prop) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (f : FnId) (fn : Func),
    Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → RunHypF6 p →
    mainIdx m = some f → m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    ∀ (l : List Event) (s1 : St),
      (letI : Who := Who.main; (IR.initModule m : M Unit)).run (oracleOf6 p m "todo") St.init =
        .ret l (.ok (), s1) →
      ∀ x, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
        StrHypCall m s1.mem.blocks.size x → G m x.1 →
        SS s1.mem.blocks.size (oracleOf6 p m "todo") (· = x.2) Eq
          (haveI : Who := Who.main;
            (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))
          (haveI : Who := Who.main;
            (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))

/-- The `beginCall` arm's states: a function frame at a `call` of a defined or external callee. -/
def BeginCallG (m : Module) : MState CallTarget CallFrame Ret → Prop
  | .exec (.fn fr) _ => ∃ fn b c, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
      b.insts[fr.pc]? = some (.call c) ∧ strInstKind (.call c) = .call
  | _ => False

/-- The `envStep` arm's states: an environment frame acting (`exit = none`) for a declaration of kind
`.call` (`puts` or `putchar` in F6, `EnvDeclStr`). -/
def EnvActG (m : Module) : MState CallTarget CallFrame Ret → Prop
  | .exec (.env e) st => e.exit = none ∧ strKind m (.exec (.env e) st) = .call
  | _ => False

/-- The `fnResume` arm's states: a result into a suspended function frame. -/
def FnResumeG (_ : Module) : MState CallTarget CallFrame Ret → Prop
  | .ret _ (.fn _ :: _) => True
  | _ => False

/-- **The arms of `.call` not proved here**: `beginCall`, an acting environment frame's `envStep`,
and `fnResume`. -/
def CallArmsStmt : Prop :=
  CallArmStmt BeginCallG ∧ CallArmStmt EnvActG ∧ CallArmStmt FnResumeG

/-- **`StepStrOn .call` from the remaining arms**: `init` (`SS.init`), `leave` at `ret`
(`SS.fnStep_ret`), `exitStep` (`SS.exitStep`), a result or unwind into an exiting environment
frame (`SS.envResume_exit`) and a result into an acting one (`SS.envResume_act`, from the bundle's
`retVal`) are proved; the other arms are `CallArmsStmt`. -/
theorem callStrOf_of_arms (hArms : CallArmsStmt) : CallStrOfStmt := by
  intro hH p m f fn hp hc hR hmi hf hty l s1 hi
  refine stepStrSim_of_SSAt fun x x' hx hxx => ?_
  have hA := hH p m f fn hp hc hR hmi hf hty l s1 hi x hx.1 hx.2
  have hArm : ∀ G, CallArmStmt G → G m x.1 → _ := fun G hG hg =>
    SS.toAt (hG p m f fn hp hc hR hmi hf hty l s1 hi x hx.1 hA hg) rfl hxx.2.1 hxx.2.2
  have hk := hx.2
  obtain ⟨x1, x2⟩ := x
  simp only at hk hA hArm ⊢
  match x1, hk, hArm with
  | .call c st, _, _ =>
    letI : Who := Who.main
    rw [mstep_call]
    refine SS.toAt (P := (· = x2)) ?_ rfl hxx.2.1 hxx.2.2
    refine SS.map (Rv := Eq) _ _ ?_ fun a b (h : a = b) => h ▸ rfl
    exact SS.init m (fun g fn' hg => (modFacts_F6 hp hc hg).1)
      (fun g fn' hg => (modFacts_F6 hp hc hg).2.2) c
  | .exec (.fn fr) st, hk, hArm =>
    simp only [strKind] at hk
    split at hk
    · cases hk
    · rename_i fn' hf'
      split at hk
      · cases hk
      · rename_i b hb
        split at hk
        · rename_i i hi'
          cases i with
          | call c => exact hArm _ hArms.1 ⟨fn', b, c, hf', hb, hi', hk⟩
          | _ => simp [strInstKind] at hk
        · rename_i hi'
          have hi' : b.insts[fr.pc]? = none := by simpa using hi'
          obtain ⟨hpa, hra, hva⟩ := modFacts_F6 hp hc hf'
          cases ht : b.term with
          | ret ro =>
            letI : Who := Who.main
            rw [mstep_exec]
            refine SS.toAt (P := (· = x2)) ?_ rfl hxx.2.1 hxx.2.2
            refine SS.map (Rv := Eq) _ _ ?_ fun a b (h : a = b) => h ▸ rfl
            show SS _ _ _ Eq (fnStep {} m fr : M StepRes) (fnStep {} m fr)
            exact SS.fnStep_ret x2 hA.frames hf' hb hi' ht (ret_opdPlain hc hf' hb ht) hpa hra hva
          | _ => rw [ht] at hk; simp [strTermKind] at hk
  | .exec (.env e) st, hk, hArm =>
    cases hE : e.exit with
    | none => exact hArm _ hArms.2.1 ⟨hE, hk⟩
    | some how =>
      letI : Who := Who.main
      rw [mstep_exec]
      refine SS.toAt (P := (· = x2)) ?_ rfl hxx.2.1 hxx.2.2
      refine SS.map (Rv := Eq) _ _ ?_ fun a b (h : a = b) => h ▸ rfl
      show SS _ _ _ Eq (envStep {} m e : M StepRes) (envStep {} m e)
      rw [envStep_exit_eq m e how hE]
      exact SS.exitStep m e how
  | .ret _ [], hk, _ => simp [strKind] at hk
  | .ret _ (.fn _ :: _), _, hArm => exact hArm _ hArms.2.2 trivial
  | .ret r (.env e :: st), _, hArm =>
    cases hE : e.exit with
    | none =>
      obtain ⟨v, rfl⟩ := hA.noUnwind r (.env e) st rfl
      letI : Who := Who.main
      rw [mstep_ret_cons]
      refine SS.toAt (P := (· = x2)) ?_ rfl hxx.2.1 hxx.2.2
      refine SS.map (Rv := Eq) _ _ ?_ fun a b (h : a = b) => h ▸ rfl
      show SS _ _ _ Eq (EnvFrame.resume e (.ret v) : M (CallFrame ⊕ Ret)) (EnvFrame.resume e (.ret v))
      exact SS.envResume_act e v hE (hA.retVal v e st rfl hE)
    | some how =>
      letI : Who := Who.main
      rw [mstep_ret_cons]
      refine SS.toAt (P := (· = x2)) ?_ rfl hxx.2.1 hxx.2.2
      refine SS.map (Rv := Eq) _ _ ?_ fun a b (h : a = b) => h ▸ rfl
      show SS _ _ _ Eq (EnvFrame.resume e r : M (CallFrame ⊕ Ret)) (EnvFrame.resume e r)
      exact SS.envResume_exit e r (.inl (by simp [hE]))

end Dispatch

end Equiv.Whole.ArgvStrEq
