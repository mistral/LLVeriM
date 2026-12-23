import LLVM2Lean.IR.Concurrency.Thread
import LLVM2Lean.IR.Gpu.Region
import LLVM2Lean.IR.Concurrency.Launch
import LLVM2Lean.IR.Concurrency.Bind.RuleLaunch

/-!
# A launch's uniform arrivals from its threads' machine steps

(docs: threads and GPU launches, "Barriers")

`launch_phSteps` (`IR/Concurrency/Launch.lean`) reduces a launch's uniform arrivals to a property
of each launched thread's barrier-aware step (`gstep`). Here that property is reduced in turn to
three properties of the LLVM machine's step alone (`gstep_phNext`, `launch_no_diverge_frame`), on
a predicate `P p g v ms` of a launched thread's place `p`, barrier bookkeeping `g`, slots `v` and
machine state `ms`.

**No frame is needed.** A launched thread's place and bookkeeping are in its control
(`LCtl.thr`), not in its state: the machine's step runs as the thread at its place (`Who.launched`),
which it reads and cannot write, and only the launch's own steps move the bookkeeping
(`countEdge`, `BarBook.pass`, `BarBook.unpass`, `callBook`). So the reduction holds over every
heap, the race rule's poisoning heap among them: a silent launch's first fault is no divergence
when no configuration the launch reaches diverges (`pLaunchSilWith_first_ne_diverge`).

**The machine's control.** The machine's control in a kernel that calls only intrinsics is read
through `FnCtl` (`fnStep_ctl`, `mstep_call_ctl`, `mstep_exec_ctl`).
`LLVM2Lean/Tests/IR/Concurrency/Launch/Frame.lean` applies the reduction to `swap` and to a kernel with a
barrier in a loop, over every heap, the race rule's included.
-/

namespace LLVM2Lean.IR

open FVM.GpuKit

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
variable {w : Who}

/-! ## A launched thread's slots, read from its place and bookkeeping

`launch_phSteps` reduces a launch's uniform arrivals to a property `hT` of a launched thread's
steps. When the thread's slots and control are a function of its place and bookkeeping
(`GpuSt P`: `P p g v ms`), `hT` reduces in turn to three properties of the LLVM machine's step
(`gstep_phNext`), none of which mentions the launch: the place and the bookkeeping are in the
thread's control, which the machine's step cannot reach, and the launch's own steps (`countEdge`,
`BarBook.pass`, `BarBook.unpass`, `callBook`) move the bookkeeping as `edgeBook` and `callBook`
say. -/

section LaunchFrame
variable {H : Type} [LShared H]

/-- `yields_steps` (`IR/Concurrency/Launch.lean`) here. -/
local macro "ysteps" : tactic => `(tactic| repeat' (first
  | exact Yields.throw'
  | refine Yields.bind_any fun _ => ?_
  | refine Yields.pure' ?_
  | refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
  | refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
  | (dsimp only; done)
  | split))

/-- **Thread `t`'s pool step on a machine state that calls no thread-library function** goes on
at the machine's next state, or ends. -/
theorem tstepT_yields (cfg : SemCfg) (m : Module) (t : Tid) {ms : KSt}
    (hc : threadCallAt? m ms = none) {Q : KSt ⊕ Ret → Prop}
    (h : Yields (machStep (H := H) cfg m t ms) Q) :
    Yields (tstepT (H := H) cfg m t (.mach ms)) fun n =>
      (∃ ms', n = .cont (.mach ms') ∧ Q (.inl ms')) ∨ ∃ r, n = .done r := by
  unfold tstepT
  refine Yields.bind_any fun _ => ?_
  simp only [hc]
  refine Yields.bind h fun x hx => ?_
  rcases x with ms' | r
  · exact Yields.pure' (.inl ⟨ms', rfl, hx⟩)
  · dsimp only; unfold threadEnd; ysteps; all_goals exact .inr ⟨_, rfl⟩

/-- **A thread's slots at count `n`**, with bookkeeping `g`: its group's barrier's, if the launch
made one. -/
def slotAt (g : BarBook) (n : Nat) : Slots := (g.bars.head?.map (·, n)).toList

/-- Launched thread `i`'s slots at count `0` are those the host hands it (`LaunchCfg.slotOf`). -/
theorem slotAt_book (c : LaunchCfg) (i : Nat) : slotAt (c.book i) 0 = c.slotOf i := by
  simp [slotAt, LaunchCfg.book, LaunchCfg.slotOf]

/-- **A launched thread whose slots and control are read from its place and bookkeeping**: at place
`p` with bookkeeping `g`, `P p g v ms` holds, whatever its state. -/
def GpuSt (P : GpuCtx → BarBook → Slots → KSt → Prop) :
    Slots → GpuCtx → BarBook → StG H → KSt → Prop :=
  fun v p g _ ms => P p g v ms

theorem slotAt_edgeBook (m : Module) (ms ms' : KSt) (g : BarBook) (n : Nat) :
    slotAt (edgeBook m ms ms' g) n = slotAt g n := by
  unfold edgeBook; split <;> rfl

theorem slotAt_callBook (ms' : KSt) (g : BarBook) (n : Nat) :
    slotAt (callBook ms' g) n = slotAt g n := by
  unfold callBook; split <;> rfl

theorem slotAt_unpass (g : BarBook) (n : Nat) : slotAt g.unpass n = slotAt g n := rfl
theorem slotAt_pass (g : BarBook) (n : Nat) : slotAt g.pass n = slotAt g n := rfl

/-- **A launched thread's step's end, lifted by `gafter`, keeps the slots**: a machine state in
`P` at the bookkeeping after a call's start, or the end, which drops the thread's slot. -/
theorem gafter_phNext {k : FnId} {P : GpuCtx → BarBook → Slots → KSt → Prop}
    {K : Tid → Nat → BKey} {v : Slots} {p : GpuCtx} {g : BarBook}
    {n : Next (StG H) (LShared.Sh H) (TCtlG H) Ret}
    (hn : (∃ ms', n = .cont (.mach ms') ∧ P p (callBook ms' g) v ms') ∨ ∃ r, n = .done r)
    (hv : ∃ c, v = slotAt g c) (s' : StG H) :
    PhNext (LPh k (GpuSt P)) K v s' (gafter p g n) := by
  rcases hn with ⟨ms', rfl, hP⟩ | ⟨r, rfl⟩
  · exact hP
  · simp only [gafter]
    split
    · rename_i b hb
      obtain ⟨c, rfl⟩ := hv
      exact ⟨c, [], by simp [slotAt, hb], rfl⟩
    · trivial

/-! ### The control a machine step reaches, in a kernel that calls only intrinsics -/

/-- **Where a frame step of a frame `fr` in block `b` goes**: to the next instruction of the
block, or, at its terminator, to the entry of a block the terminator jumps to; or the frame ends,
at its terminator. -/
def FnCtl (b : Block) (fr : FnFrame) : StepRes → Prop
  | .inl (.fn f') => f'.fn = fr.fn ∧
      ((∃ i, b.insts[fr.pc]? = some i ∧ f'.blk = fr.blk ∧ f'.pc = fr.pc + 1) ∨
        (b.insts[fr.pc]? = none ∧ f'.pc = 0 ∧ ∃ j ∈ b.term.jumps, f'.blk = j.target))
  | .inr (.inl _) => b.insts[fr.pc]? = none
  | _ => False

theorem takeJump_ctl (fn : Func) (fr : FnFrame) (ρ : Env) (v p : List Val) (j : Jump) :
    Yields (takeJump (H := H) fn fr ρ v p j)
      (fun r => ∃ f', r = .fn f' ∧ f'.fn = fr.fn ∧ f'.blk = j.target ∧ f'.pc = 0) := by
  unfold takeJump
  ysteps
  all_goals exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- **A frame step of a module that calls only intrinsics** goes to the next instruction or to a
successor block's entry, or ends the frame at its terminator (`FnCtl`). -/
theorem fnStep_ctl (cfg : SemCfg) {m : Module} (hl : m.leafCalls = true) {fr : FnFrame}
    {fn : Func} {b : Block} (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b) :
    Yields (fnStep (H := H) cfg m fr) (FnCtl b fr) := by
  unfold fnStep
  refine Yields.bind (func?_yields m fr.fn) fun fn' hfn' => ?_
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hfn')
  refine Yields.bind (block?_yields fn fr.blk) fun b' hb' => ?_
  obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
  split
  · rename_i c hc
    obtain ⟨x, hx⟩ := Module.leafCalls_call hl hf hb hc
    refine Yields.bind (beginCall_intrinsic cfg m fn _ hx) fun r hr => ?_
    obtain ⟨v, rfl⟩ := hr
    exact Yields.pure' ⟨rfl, .inl ⟨_, hc, rfl, rfl⟩⟩
  · rename_i hc
    exact Yields.bind_any fun _ => Yields.pure' ⟨rfl, .inl ⟨_, hc, rfl, rfl⟩⟩
  · exact Yields.bind_any fun _ => Yields.bind_any fun _ => Yields.bind_any fun _ =>
      Yields.bind_any fun _ => Yields.bind_any fun _ =>
        Yields.pure' ⟨rfl, .inl ⟨_, by assumption, rfl, rfl⟩⟩
  · rename_i hn
    have hj : ∀ j ∈ b.term.jumps, ∀ ρ v p,
        Yields (takeJump (H := H) fn fr ρ v p j >>= fun x => pure (.inl x)) (FnCtl b fr) :=
      fun j hj ρ v p => Yields.bind (takeJump_ctl fn fr ρ v p j) fun _ ⟨f', h, h1, h2, h3⟩ =>
        Yields.pure' (h ▸ ⟨h1, .inr ⟨hn, h3, j, hj, h2⟩⟩)
    split
    · rename_i j ht; exact hj j (by simp [ht, Term.jumps]) _ _ _
    · rename_i c t e ht
      refine Yields.bind_any fun _ => Yields.bind_any fun _ => ?_
      split
      · exact hj t (by simp [ht, Term.jumps]) _ _ _
      · exact hj e (by simp [ht, Term.jumps]) _ _ _
    · rename_i w c dflt cases ht
      refine Yields.bind_any fun _ => Yields.bind_any fun cv => ?_
      refine hj _ ?_ _ _ _
      rw [ht]; simp only [Term.jumps]
      cases hfd : cases.find? (·.1 == cv) with
      | none => simp
      | some p =>
        simp only [Option.map_some, Option.getD_some]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hfd, rfl⟩)
    · exact (leave_yields fn _ _).mono fun _ ⟨_, h⟩ => h ▸ hn
    · exact Yields.bind_any fun _ => Yields.bind_any fun _ =>
        (leave_yields fn _ _).mono fun _ ⟨_, h⟩ => h ▸ hn
    · exact Yields.throw'
    · exact Yields.bind_any fun _ => Yields.bind_any fun _ =>
        (leave_yields fn _ _).mono fun _ ⟨_, h⟩ => h ▸ hn
    · rename_i a targets ht
      refine Yields.bind_any fun _ => Yields.bind_any fun p => ?_
      split
      · refine Yields.bind_any fun _ => ?_
        try dsimp only
        split
        · split
          · exact Yields.throw'
          · split
            · rename_i j hfind
              exact hj j (by rw [ht]; exact List.mem_of_find?_eq_some hfind) _ _ _
            · exact Yields.throw'
        · exact Yields.throw'
      · -- A pointer without provenance: the code at its address (`StG.codePtrsAt`).
        refine Yields.bind_any fun _ => ?_
        split
        · exact Yields.throw'
        · refine Yields.bind_any fun _ => ?_
          try dsimp only
          split
          · split
            · exact Yields.throw'
            · split
              · rename_i j hfind
                exact hj j (by rw [ht]; exact List.mem_of_find?_eq_some hfind) _ _ _
              · exact Yields.throw'
          · exact Yields.throw'
        · exact Yields.throw'
        · exact Yields.throw'
      · exact Yields.throw'
    · rename_i c normal unwind ht
      obtain ⟨x, hx⟩ := Module.leafCalls_invoke hl hf hb ht
      refine Yields.bind (beginCall_intrinsic cfg m fn _ hx) fun r hr => ?_
      obtain ⟨v, rfl⟩ := hr
      exact hj normal (by simp [ht, Term.jumps]) _ _ _

theorem initFn_ctl (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    Yields (initFn (H := H) cfg m f args site) (fun fr => fr.fn = f ∧ fr.blk = 0 ∧ fr.pc = 0) := by
  unfold initFn
  ysteps
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- A variadic definition's entry (`vaInit`) starts its frame as `initFn` does. -/
theorem vaInit_ctl (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    Yields (vaInit (H := H) cfg m f args site) (fun fr => fr.fn = f ∧ fr.blk = 0 ∧ fr.pc = 0) := by
  unfold vaInit
  refine Yields.bind_any fun _ => Yields.bind_any fun _ => ?_
  dsimp only
  split <;> refine Yields.bind_any fun _ => ?_ <;>
    exact Yields.bind (initFn_ctl cfg m f _ _) fun fr hfr => Yields.bind_any fun _ => Yields.pure' hfr

/-- **A defined function's call starts its frame at its entry** (`init`, through `vaInit` for a
variadic one, else `initFn`). -/
theorem init_fn_ctl (cfg : SemCfg) (m : Module) {ct : CallTarget} {f : FnId}
    (h : ct.code = .fn f) :
    Yields (init (H := H) cfg m ct) fun c => ∃ fr, c = .fn fr ∧ fr.fn = f ∧ fr.blk = 0 ∧ fr.pc = 0 := by
  unfold init
  simp only [h]
  refine Yields.bind_any fun _ => ?_
  split
  all_goals first
    | refine Yields.bind_any fun _ => Yields.bind_any fun _ => ?_
    | refine Yields.bind_any fun _ => ?_
  all_goals split
  all_goals first
    | with_reducible exact Yields.bind (vaInit_ctl cfg m f _ _) fun fr hfr => Yields.pure' ⟨fr, rfl, hfr⟩
    | with_reducible exact Yields.bind (initFn_ctl cfg m f _ _) fun fr hfr => Yields.pure' ⟨fr, rfl, hfr⟩

/-- **A call of a defined function starts its frame at its entry.** -/
theorem mstep_call_ctl (cfg : SemCfg) (m : Module) {ct : CallTarget} {f : FnId}
    (h : ct.code = .fn f) :
    Yields (mstep (sem (H := H) cfg m) (.call ct [])) fun x =>
      ∃ fr, x = .inl (.exec (.fn fr) []) ∧ fr.fn = f ∧ fr.blk = 0 ∧ fr.pc = 0 := by
  rw [mstep_call]
  refine Yields.map (Q := fun c => ∃ fr, c = .fn fr ∧ fr.fn = f ∧ fr.blk = 0 ∧ fr.pc = 0) ?_
    fun _ ⟨fr, h, h1, h2, h3⟩ => ⟨fr, h ▸ rfl, h1, h2, h3⟩
  show Yields (init cfg m ct) _
  exact init_fn_ctl cfg m h

/-- **A frame step of a kernel that calls only intrinsics, on an empty stack**, goes on in the same
function (`FnCtl`) or returns. -/
theorem mstep_exec_ctl (cfg : SemCfg) {m : Module} (hl : m.leafCalls = true) {fr : FnFrame}
    {fn : Func} {b : Block} (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b) :
    Yields (mstep (sem (H := H) cfg m) (.exec (.fn fr) [])) fun x =>
      (∃ f', x = .inl (.exec (.fn f') []) ∧ FnCtl b fr (.inl (.fn f'))) ∨
        ∃ r, x = .inl (.ret r []) ∧ b.insts[fr.pc]? = none := by
  rw [mstep_exec]
  refine Yields.map (fnStep_ctl cfg hl hf hb) fun r hr => ?_
  rcases r with (f' | e) | (r | ⟨c, susp⟩)
  · exact .inl ⟨f', rfl, hr⟩
  · exact False.elim hr
  · exact .inr ⟨r, rfl, hr⟩
  · exact False.elim hr

/-- `machStep`'s value is the machine step's. -/
theorem machStep_of_mstep (cfg : SemCfg) (m : Module) (t : Tid) {ms : KSt} {Q : KSt ⊕ Ret → Prop}
    (h : Yields (mstep (sem (H := H) cfg m) ms) Q) : Yields (machStep (H := H) cfg m t ms) Q := by
  unfold machStep
  refine Yields.bind_any fun _ => Yields.bind h fun x hx => ?_
  ysteps
  all_goals exact hx

/-! ### The reduction -/

/-- **A launched thread's barrier-aware step keeps its slots** (`launch_phSteps`'s `hT`) when they
and its control are read from its place and bookkeeping (`GpuSt P`) and the LLVM machine's steps,
run as the thread at its place (`Who.launched`), keep `P`:

* `hctl`: no machine state in `P` is at a thread-library call;
* `hslot`: the slots are the thread's group's barrier's, at some count (`slotAt`);
* `hstep`: a step away from a barrier call reaches a state in `P` at the bookkeeping the launch
  then holds (`edgeBook`, then `callBook`);
* `hpass`: the step of an answered barrier call, under the flag `Who.passed`, reaches a state in
  `P`, the mark cleared;
* `harr`: an arrival at a barrier call hands in the slot at count `n`, with key `K b n`, and resumes
  in `P` with the call marked answered (`BarBook.pass`).

The place and the bookkeeping are in the thread's control (`LCtl.thr`), so no machine step can
change them: no frame is needed. -/
theorem gstep_phNext [HeapMem H] (cfg : SemCfg) {m : Module} (k : FnId)
    {P : GpuCtx → BarBook → Slots → KSt → Prop} {K : Tid → Nat → BKey}
    (hctl : ∀ p g v ms, P p g v ms → threadCallAt? m ms = none)
    (hslot : ∀ p g v ms, P p g v ms → ∃ c, v = slotAt g c)
    (hstep : ∀ t p g v ms, P p g v ms → barrierAt? m ms = none →
      Yields (haveI : Who := Who.launched t p; machStep (H := Regioned H) cfg m t ms) fun x =>
        ∀ ms', x = .inl ms' → P p (callBook ms' (edgeBook m ms ms' g)) v ms')
    (hpass : ∀ t p g v ms f st c, P p g v ms → barrierAt? m ms = some (f, st, c) →
      g.passed = true →
      Yields (haveI : Who := { Who.launched t p with passed := true }
        machStep (H := Regioned H) cfg m t ms) fun x =>
          ∀ ms', x = .inl ms' → P p (callBook ms' g.unpass) v ms')
    (harr : ∀ p g v ms f st c b, P p g v ms → barrierAt? m ms = some (f, st, c) →
      g.passed = false → g.bars.head? = some b →
        ∃ n v', v = (b, n) :: v' ∧ barKey m g f st = K b n ∧ P p g.pass ((b, n + 1) :: v') ms) :
    ∀ t p g v s mem ms o l nx s', GpuSt P v p g s ms →
      (gstep cfg m t p g (.mach ms)).run o ((launchProg (H := H) cfg m k).L.set mem s) =
        .ret l (.ok nx, s') → PhNext (LPh k (GpuSt P)) K v s' nx := by
  intro t p g v s mem ms o l nx s' hP hr
  have hnc := hctl p g v ms hP
  obtain ⟨c', hc'⟩ := hslot p g v ms hP
  refine Yields.run (P := fun nx => ∀ s', PhNext (LPh k (GpuSt P)) K v s' nx) ?_ hr s'
  unfold gstep
  dsimp only
  split
  · rename_i f st c hb
    refine Yields.ite' (fun hp => ?_) (fun hp => ?_)
    · refine Yields.map (tstepT_yields cfg m t hnc (hpass t p g v ms f st c hP hb hp))
        fun n hn s' => gafter_phNext ?_ ⟨c', by rw [hc', slotAt_unpass]⟩ s'
      rcases hn with ⟨ms', rfl, hq⟩ | ⟨r, rfl⟩
      · exact .inl ⟨ms', rfl, hq ms' rfl⟩
      · exact .inr ⟨r, rfl⟩
    · refine (barArrive_yields m t p g ms f st c).mono fun _ ⟨b, hb', e⟩ s' => ?_
      obtain ⟨n, v', rfl, hkey, hP'⟩ :=
        harr p g v ms f st c b hP hb (Bool.eq_false_iff.mpr hp) hb'
      subst e
      exact ⟨rfl, rfl, rfl, n, v', rfl, hkey, hP'⟩
  · rename_i hb
    refine Yields.bind (tstepT_yields cfg m t hnc (hstep t p g v ms hP hb)) fun n hn =>
      Yields.pure' fun s' => ?_
    rcases hn with ⟨ms', rfl, hq⟩ | ⟨r, rfl⟩
    · exact gafter_phNext (.inl ⟨ms', rfl, hq ms' rfl⟩)
        ⟨c', by rw [hc']; exact (slotAt_edgeBook m ms ms' g c').symm⟩ s'
    · exact gafter_phNext (.inr ⟨r, rfl⟩) ⟨c', hc'⟩ s'

/-- **No launch of a kernel whose machine steps keep `P` diverges** (`launch_no_diverge_phase`,
its `hT` discharged by `gstep_phNext`), when each launched thread starts in `P` at its place with
its group's slot at count `0`. -/
theorem launch_no_diverge_frame [HeapMem H] (cfg : SemCfg) {m : Module} (k : FnId) (po : POrc)
    (args : MG (Regioned H) (List Val)) (s : StG (Regioned H)) (hb : m.usesBarrier = true)
    {P : GpuCtx → BarBook → Slots → KSt → Prop} {K : Tid → Nat → BKey}
    (h₀ : ∀ (c : LaunchCfg) (ct : CallTarget) (i : Nat), ct.code = .fn k → i < c.threads →
      P (c.ctx i) (c.book i) (slotAt (c.book i) 0) (.call ct []))
    (hctl : ∀ p g v ms, P p g v ms → threadCallAt? m ms = none)
    (hslot : ∀ p g v ms, P p g v ms → ∃ c, v = slotAt g c)
    (hstep : ∀ t p g v ms, P p g v ms → barrierAt? m ms = none →
      Yields (haveI : Who := Who.launched t p; machStep (H := Regioned H) cfg m t ms) fun x =>
        ∀ ms', x = .inl ms' → P p (callBook ms' (edgeBook m ms ms' g)) v ms')
    (hpass : ∀ t p g v ms f st c, P p g v ms → barrierAt? m ms = some (f, st, c) →
      g.passed = true →
      Yields (haveI : Who := { Who.launched t p with passed := true }
        machStep (H := Regioned H) cfg m t ms) fun x =>
          ∀ ms', x = .inl ms' → P p (callBook ms' g.unpass) v ms')
    (harr : ∀ p g v ms f st c b, P p g v ms → barrierAt? m ms = some (f, st, c) →
      g.passed = false → g.bars.head? = some b →
        ∃ n v', v = (b, n) :: v' ∧ barKey m g f st = K b n ∧ P p g.pass ((b, n + 1) :: v') ms)
    {l l' : List (Ev Event (LShared.Ev (Regioned H)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg m k) po (launchInit args s) l k₁)
    (he : MoveFault (launchProg cfg m k) po k₁ i l' (.bar b .diverge) k₂) : False :=
  launch_no_diverge_phase cfg k po args s hb (T := GpuSt P) (K := K)
    (fun c ct _ i _ hct hi => by rw [← slotAt_book]; exact h₀ c ct i hct hi)
    (gstep_phNext cfg k hctl hslot hstep hpass harr) hr he

/-- **Under the race rule, a launch that never diverges is never found diverging**: when no
configuration a launch over the poisoning heap reaches from its start diverges (what
`launch_no_diverge_frame` gives over `PMem`), no silent launch
(`pLaunchSilWith`, what `ruleLaunchWith` runs at each round, whatever reads `P` it poisons) has a
divergence as its first fault: that fault ends a run of the launch's pool program
(`LetterFirst.FirstFault.Ok`). A divergence after the first fault is not covered: the run is UB from the first
fault on, whatever follows it. -/
theorem pLaunchSilWith_first_ne_diverge {cfg : SemCfg} {m : Module} {k : FnId}
    {args : MG (Regioned PMem) (List Val)} {po : POrc} {fuel ext : Nat} {P : List PRead}
    {out : Array (Ev Event LogEv)} {e : LetterFirst.End (StG PMem) LogSh Outcome Event PLCtl Ret}
    (h : pLaunchSilWith cfg m k args po fuel ext P = .done out e)
    (hn : ∀ {l l' : List (Ev Event LogEv)} {k₁ k₂ : Cfg (StG PMem) LogSh Event PLCtl Ret}
      {i b : Tid}, Reach (launchProg (H := PMem) cfg m k) po (pLaunchInit args P) l k₁ →
        ¬ MoveFault (launchProg (H := PMem) cfg m k) po k₁ i l' (.bar b .diverge) k₂)
    {f : LetterFirst.FirstFault (StG PMem) LogSh Outcome Event PLCtl Ret} (hf : e.st.first = some f)
    (b : Tid) : f.fault ≠ .bar b .diverge := by
  intro hb
  obtain ⟨-, hok, -⟩ := pLaunchSilWith_done cfg m k args po fuel ext P h
  rw [hf] at hok
  obtain ⟨-, -, l, k₁, l', -, hr, he, -⟩ := hok
  rw [hb] at he
  exact hn hr he

end LaunchFrame

end LLVM2Lean.IR
