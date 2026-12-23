import Equiv.Whole.ArgvStrStepKitOpd
import Equiv.Ops.HeapCallSite
import Equiv.Whole.ArgvStrErrnoReach

/-!
# The `.alloc` piece of `StepStrSimStmt`

`StepStrOn .alloc` (`ArgvStrStepKind`) covers three machine states of the `"todo"` run:

| machine state | computation | bundle field |
|---|---|---|
| `.exec (.fn fr) st` at `alloca t cw count al sd` | `fnStep` = `allocaStep`: count, `chooseInt`, stack charge, `Mem.alloca` | `AllocaStrHyp` |
| `.exec (.env e) st`, `exit = none`, declaration `malloc` | `envStep`: prelude, `withLimits`, `heapAlloc` (`allocOk`'s `chooseInt`, then the placement's), `Mem.malloc` | `MallocStrHyp` |
| `.exec (.env e) st`, `exit = none`, declaration `free` | `envStep`: prelude, `withLimits`, `freeChecked` (`resolveP`, `freeGuard`, `Mem.free`) | `FreeStrHyp` |

**What the two sides can differ in** is only `sb`'s size (`MemStrEq`). A placement reads the alive
ranges (`Mem.occupied`, through `Mem.place`'s `rivals`), and `sb`'s range is one of them, so a new
block's address could differ. The bundle therefore gives, at an alive placement, the oracle's answer
`c` **admissible** against the `"todo"` side's alive ranges (`Layout.Admissible`, as `PlaceOk`
gives it, `RelF6.admissible_of_placeOk`) and **below `sb`'s address** (`SbClear`: `c + size`
at most `sb`'s base; `sbClear_of_argvLow` gets it from the lock facts' `c + size < argvLow` when
`sb` is at `argvLow`). Then the answer is admissible on the `file` side too, `Mem.place` keeps it on
both (`place_eq_of_admissible`), and `newBlock` keeps `MemStrEq` (`MemStrEq.newBlock`). A dead
placement (`alloca` with `startsDead`) reads no ranges and needs nothing.

A `free` reads its block's record and liveness and writes its liveness, so the freed block must be
off `sb` (`FreeArgStr`: a `.val q` has `q.blk ≠ sb`). A pointer without provenance at a nonzero
address would be resolved through the block table (`PPtr.resolveR`, `StG.blocksAt`), which reads
`sb`'s size, so `FreeArgStr` asks for address `0` there (`free(NULL)` written as an integer).

In F1–F4 (`StrLockFacts`, `ArgvStrLock`): `AllocaStrHyp`/`MallocStrHyp` are F4
plus `PlaceOk`'s admissibility; `FreeStrHyp` is F3 at `free`'s argument (with F1 for a `noprov`
leaf: address `0`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6 argvLow)

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-- **A new block of `size` bytes at `c` ends at or below `sb`'s address.** -/
def SbClear (sb : BlockId) (m : Mem) (c size : Nat) : Prop :=
  ∀ k, m.meta? sb = some k → c + size ≤ k.addr.toNat

/-- **The placement premise** at the `"todo"` memory `m`: the answer `c` is admissible against
the alive ranges at alignment `max align 1` (`Mem.alloc`'s), and clear of `sb`. -/
def PlaceStr (sb : BlockId) (m : Mem) (size align c : Nat) : Prop :=
  Layout.Admissible Mem.layout m.occupied size (max align 1) c ∧ SbClear sb m c size

theorem sbClear_of_argvLow {sb : BlockId} {m : Mem} {c size : Nat} {k : BlockMeta}
    (hk : m.meta? sb = some k) (ha : k.addr.toNat = argvLow) (h : c + size < argvLow) :
    SbClear sb m c size := by
  intro k' hk'
  rw [hk] at hk'
  cases hk'
  omega

/-- **The `alloca` arm's premise** at the `"todo"` configuration `x`: an `alloca` at the running
frame's pc has a plain count (`OpdPlain`, so it evaluates alike on both sides), and at an alive
placement of `size < maxAlloc` bytes the answer `o.int x.2.ticks.int` (the `chooseInt` that
`allocaStep` reads first) satisfies `PlaceStr` against the `"todo"` memory. -/
def AllocaStrHyp (m : Module) (sb : BlockId) (o : Orc) (x : MCfg) : Prop :=
  ∀ (fr : FnFrame) (st : List CallFrame) (fn : Func) (b : Block) (t : Ty) (cw : Nat)
    (count : Opd) (al : Nat) (sd : Bool),
    x.1 = .exec (.fn fr) st → m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b →
    b.insts[fr.pc]? = some (.alloca t cw count al sd) →
    OpdPlain count ∧
      ∀ (l : List Event) (s : St) (n : BitVec cw),
        (haveI : Who := Who.main; (count.eval fr.env : M Val)).run o x.2 =
          .ret l (.ok (.int cw (.val n)), s) →
        n.toNat * t.allocSize < Mem.maxAlloc → sd = false →
        PlaceStr sb x.2.mem (n.toNat * t.allocSize) (alignOr t al) (o.int x.2.ticks.int)

/-- **The `malloc` arm's premise**: an acting environment frame for a built-in `malloc` whose
argument is the size `w`, where `allocOk`'s answer (`o.int` at the counter) succeeds and the size is
below `maxAlloc`, places at an answer (`o.int` at the next counter) satisfying `PlaceStr` at
alignment 16. -/
def MallocStrHyp (m : Module) (sb : BlockId) (o : Orc) (x : MCfg) : Prop :=
  ∀ (e : EnvFrame) (st : List CallFrame) (dc : Decl),
    x.1 = .exec (.env e) st → e.exit = none → e.started = false → m.decls[e.decl]? = some dc →
    dc.name = "malloc" →
    ∀ w : BitVec 64, e.args.head? = some (.int 64 (.val w)) → w.toNat < Mem.maxAlloc →
      o.int x.2.ticks.int ≠ 1 →
      PlaceStr sb x.2.mem w.toNat 16 (o.int (x.2.ticks.int + 1))

/-- **A pointer `free` may be handed** (module docstring): a pointer with provenance off `sb`, or a
pointer without provenance at address `0`. -/
def FreeArgStr (sb : BlockId) : PPtr → Prop
  | .val q => q.blk ≠ sb
  | .noprov a .. => a = 0
  | .poison => True

/-- **The `free` arm's premise**: an acting environment frame for `free` has a `FreeArgStr`
argument. -/
def FreeStrHyp (m : Module) (sb : BlockId) (x : MCfg) : Prop :=
  ∀ (e : EnvFrame) (st : List CallFrame) (dc : Decl),
    x.1 = .exec (.env e) st → e.exit = none → m.decls[e.decl]? = some dc → dc.name = "free" →
    ∀ p, e.args.head? = some (.ptr p) → FreeArgStr sb p

/-- **The `.alloc` bundle** at the `"todo"` configuration `x` (module docstring). -/
structure AllocStrHyp (m : Module) (sb : BlockId) (o : Orc) (x : MCfg) : Prop where
  alloca : AllocaStrHyp m sb o x
  malloc : MallocStrHyp m sb o x
  free : FreeStrHyp m sb x

/-- **The `.alloc` piece from its bundle** (the statement `stepStrOn_alloc_of` proves): if every
reached `.alloc` configuration of the `"todo"` run satisfies `AllocStrHyp`, then `StepStrOn .alloc`.
-/
def AllocStrOfStmt : Prop :=
  (∀ (p : Equiv.Fragment.Prog) (m : Module) (f : FnId) (fn : Func),
    Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → RunHypF6 p →
    mainIdx m = some f → m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    ∀ (l : List Event) (s1 : St),
      (letI : Who := Who.main; (IR.initModule m : M Unit)).run (oracleOf6 p m "todo") St.init =
        .ret l (.ok (), s1) →
      ∀ x, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x → strKind m x.1 = .alloc →
        AllocStrHyp m s1.mem.blocks.size (oracleOf6 p m "todo") x) →
  StepStrOn .alloc

/-! ### Memory-level lemmas: placement, allocation, `alloca` -/

section MemLemmas
variable {sb : BlockId} {m m' : Mem}

theorem mem_occupied_iff {m : Mem} {r : Layout.Range} :
    r ∈ m.occupied ↔ ∃ i k, m.meta? i = some k ∧ k.live = .alive ∧ k.range = r := by
  simp only [Mem.occupied, List.mem_map, List.mem_filter, Array.mem_toList_iff,
    Array.mem_iff_getElem?, decide_eq_true_eq, Mem.meta?]
  constructor
  · rintro ⟨k, ⟨⟨i, hi⟩, hl⟩, hf⟩; exact ⟨i, k, hi, hl, hf⟩
  · rintro ⟨i, k, hi, hl, hf⟩; exact ⟨k, ⟨⟨i, hi⟩, hl⟩, hf⟩

/-- **A placement admissible on the `"todo"` side and clear of `sb` is admissible on the `file`
side.** -/
theorem MemStrEq.admissible (h : MemStrEq sb m m') {size align c : Nat}
    (hp : PlaceStr sb m size align c) :
    Layout.Admissible Mem.layout m'.occupied size (max align 1) c := by
  obtain ⟨hA, hC⟩ := hp
  refine ⟨hA.toStatic, fun r hr => ?_⟩
  obtain ⟨i, k, hk, hl, rfl⟩ := mem_occupied_iff.1 hr
  by_cases hi : i = sb
  · subst hi
    obtain ⟨k0, k0', h0, h0', he⟩ := h.meta_sb
    rw [hk] at h0'; cases h0'
    have hc := hC k0 h0
    have ha : k.addr = k0.addr := by rw [he]
    right; right; left
    simp only [BlockMeta.range]
    rw [ha]; exact hc
  · rw [h.meta_ne i hi] at hk
    exact hA.disjoint _ (mem_occupied_iff.2 ⟨i, k, hk, hl, rfl⟩)

theorem MemStrEq.floor (h : MemStrEq sb m m') : m'.floor = m.floor := by
  unfold Mem.floor; rw [h.back?]

/-- **A placement agrees on both sides**: an alive one under `PlaceStr`, a dead one always. -/
theorem MemStrEq.place (h : MemStrEq sb m m') {live : Live} {size align c : Nat}
    (hp : live = .alive → PlaceStr sb m size align c) :
    m'.place live size (max align 1) c = m.place live size (max align 1) c := by
  by_cases hl : live = .alive
  · subst hl
    rw [MemF6InitArgvHigh.place_eq_of_admissible (h.admissible (hp rfl)),
      MemF6InitArgvHigh.place_eq_of_admissible (hp rfl).1]
  · unfold Mem.place Mem.rivals
    simp only [hl, ite_false, h.hwm_eq, h.floor]

theorem MemStrEq.setFrames (h : MemStrEq sb m m') (F : List Frame) :
    MemStrEq sb { m with frames := F } { m' with frames := F } := by
  refine ⟨?_, h.size, h.notNewest, h.meta_ne, h.meta_sb, h.bytes_ne, h.hwm, h.mark⟩
  have := h.rest
  rw [this]

theorem StrBound.setFrames {m : Mem} (h : StrBound sb m) (F : List Frame) :
    StrBound sb { m with frames := F } := h

theorem MemStrEq.setUsed (h : MemStrEq sb m m') (u p : Nat) :
    MemStrEq sb { m with used := u, peak := p } { m' with used := u, peak := p } := by
  refine ⟨?_, h.size, h.notNewest, h.meta_ne, h.meta_sb, h.bytes_ne, h.hwm, h.mark⟩
  have := h.rest
  rw [this]

theorem MemStrEq.used (h : MemStrEq sb m m') : m'.used = m.used := by rw [h.rest]

theorem MemStrEq.charge (h : MemStrEq sb m m') (hB : StrBound sb m') (B : Option Nat) (n : Nat) :
    (∀ m1, m.charge B n = .ok m1 → ∃ m1', m'.charge B n = .ok m1' ∧ MemStrEq sb m1 m1' ∧
      StrBound sb m1') ∧ (∀ e, m.charge B n = .error e → m'.charge B n = .error e) := by
  have hu := h.used
  have hp : m'.peak = m.peak := by rw [h.rest]
  unfold Mem.charge
  rw [hu, hp]
  split
  · refine ⟨fun m1 e => ?_, fun e he => (by cases he)⟩
    cases e
    exact ⟨_, rfl, h.setUsed _ _, hB⟩
  · exact ⟨fun m1 e => (by cases e), fun e he => he⟩


theorem StrBound.newBlock (hB : StrBound sb m') (hs : sb ≠ (m'.blocks.size : Nat)) (k : BlockMeta) :
    StrBound sb (m'.newBlock k).2 := by
  obtain ⟨k0, hk0, hs0⟩ := hB
  refine ⟨k0, ?_, hs0⟩
  simp only [Mem.newBlock, Mem.meta?, Array.getElem?_push, hs, ite_false] at hk0 ⊢
  exact hk0

/-- **`Mem.alloc`** agrees on both sides under the placement premise. -/
theorem MemStrEq.alloc (h : MemStrEq sb m m') (hB : StrBound sb m') {size align c : Nat}
    {kind : Kind} {live : Live} {u l : Bool} {sp : AddrSpace} {rg : Region} {cp : Bool}
    (hp : live = .alive → PlaceStr sb m size align c) :
    (∀ a m1, m.alloc size align kind live c u l sp rg cp = .ok (a, m1) →
      ∃ m1', m'.alloc size align kind live c u l sp rg cp = .ok (a, m1') ∧ MemStrEq sb m1 m1' ∧
        StrBound sb m1') ∧
    (∀ e, m.alloc size align kind live c u l sp rg cp = .error e →
      m'.alloc size align kind live c u l sp rg cp = .error e) := by
  unfold Mem.alloc
  rw [h.place hp]
  split
  · refine ⟨fun a m1 e => ?_, fun e he => (by cases he)⟩
    have key : ∀ k : BlockMeta, (Except.ok (m.newBlock k) : Except Outcome (Ptr × Mem)) =
        .ok (a, m1) → ∃ m1', (Except.ok (m'.newBlock k) : Except Outcome (Ptr × Mem)) =
          .ok (a, m1') ∧ MemStrEq sb m1 m1' ∧ StrBound sb m1' := by
      intro k e
      obtain ⟨e1, e2⟩ := h.newBlock k
      have e' : m.newBlock k = (a, m1) := Except.ok.inj e
      rw [e'] at e1 e2
      refine ⟨(m'.newBlock k).2, ?_, e2,
        StrBound.newBlock hB (by rw [h.size]; exact h.size_ne) _⟩
      have e3 : (m'.newBlock k).1 = a := e1
      rw [← e3]
    exact key _ e
  · exact ⟨fun a m1 e => (by cases e), fun e he => he⟩

/-- **`Mem.alloca`** agrees on both sides: a dead block always, an alive one under `PlaceStr`. -/
theorem MemStrEq.alloca (h : MemStrEq sb m m') (hB : StrBound sb m') {size align c : Nat}
    {sd : Bool} (hp : sd = false → PlaceStr sb m size align c) :
    (∀ a m1, m.alloca size align sd c = .ok (a, m1) →
      ∃ m1', m'.alloca size align sd c = .ok (a, m1') ∧ MemStrEq sb m1 m1' ∧ StrBound sb m1') ∧
    (∀ e, m.alloca size align sd c = .error e → m'.alloca size align sd c = .error e) := by
  have hp' : (if sd then Live.dead else Live.alive) = .alive → PlaceStr sb m size align c := by
    intro hl; cases sd
    · exact hp rfl
    · simp at hl
  obtain ⟨hok, herr⟩ := h.alloc (kind := .stack) (u := false) (l := false) (sp := 0) (rg := .all)
    (cp := false) hB hp'
  unfold Mem.alloca
  rw [h.frames]
  split
  · exact ⟨fun a m1 e => (by cases e), fun e he => he⟩
  · rename_i fr frs _
    split
    · exact ⟨fun a m1 e => (by cases e), fun e he => he⟩
    · constructor
      · intro a m1 e
        cases e1 : m.alloc size align .stack (if sd then .dead else .alive) c with
        | error e0 => rw [e1] at e; cases e
        | ok pm =>
          obtain ⟨p, m2⟩ := pm
          rw [e1] at e
          cases e
          obtain ⟨m2', e2, hm, hb⟩ := hok _ m2 e1
          refine ⟨_, by rw [e2]; rfl, hm.setFrames _, hb.setFrames _⟩
      · intro e0 e
        cases e1 : m.alloc size align .stack (if sd then .dead else .alive) c with
        | error e3 =>
          rw [e1] at e; cases e
          rw [herr _ e1]; rfl
        | ok pm => rw [e1] at e; cases e

end MemLemmas

/-! ### The `alloca` arm -/
section AllocaArm
variable {sb : BlockId} {o : Orc}

/-- **Bind at a fixed `"todo"` state**: the continuation runs from the state `x` ends in, with the
run of `x` in hand. -/
theorem SS.bind_run {α γ δ : Type} {Rw : γ → δ → Prop} {s : St} {x : M α} {f : α → M γ}
    {g : α → M δ} (hx : SS sb o (· = s) Eq x x)
    (hf : ∀ a l t, x.run o s = .ret l (.ok a, t) → SS sb o (· = t) Rw (f a) (g a)) :
    SS sb o (· = s) Rw (x >>= f) (x >>= g) :=
  SS.bind_eq (Q := fun a t => ∃ l, x.run o s = .ret l (.ok a, t)) hx
    (fun s0 l a t hs0 h => ⟨l, by subst hs0; exact h⟩)
    (fun a s0 s0' ⟨l, h⟩ => hf a l s0 h s0 s0' rfl)

/-- The charge changes only the counters `used` and `peak`: `PlaceStr` crosses it. -/
theorem PlaceStr.charge {m m1 : Mem} {B : Option Nat} {n size align c : Nat}
    (h : m.charge B n = .ok m1) (hp : PlaceStr sb m size align c) : PlaceStr sb m1 size align c := by
  unfold Mem.charge at h
  split at h
  · cases h; exact hp
  · cases h

theorem asInt_run_ok {cw : Nat} {v : Val} {pv : PVal cw} {l : List Event} {t t' : St}
    (h : (Val.asInt cw v : M (PVal cw)).run o t = .ret l (.ok pv, t')) : v = .int cw pv := by
  cases v with
  | int w x =>
    by_cases hw : w = cw
    · subst hw; rw [Val.asInt_int] at h; cases h; rfl
    · simp only [Val.asInt, hw, dite_false] at h; cases h
  | _ => cases h

variable [Who]

/-- **`allocaStep` on two related states** whose `"todo"` side is `s`, under `PlaceStr` at the
answer `allocaStep` reads (`o.int s.ticks.int`) for a defined count below `maxAlloc`. -/
theorem ss_allocaStep (cfg : SemCfg) (ρ : Env) (st sd : Bool) (t : Ty) (cw : Nat) (count : Opd)
    (al : Nat) (s : St) (hc : OpdPlain count)
    (hp : ∀ (l : List Event) (s1 : St) (n : BitVec cw),
      (count.eval ρ : M Val).run o s = .ret l (.ok (.int cw (.val n)), s1) →
      n.toNat * t.allocSize < Mem.maxAlloc → sd = false →
      PlaceStr sb s.mem (n.toNat * t.allocSize) (alignOr t al) (o.int s.ticks.int)) :
    SS sb o (· = s) Eq (allocaStep cfg ρ st sd t cw count al : M Val)
      (allocaStep cfg ρ st sd t cw count al) := by
  unfold allocaStep
  refine SS.bind_run (SS.opdEval hc) fun v l1 t1 h1 => ?_
  obtain ⟨r, e1, -⟩ := MemFree.opdEval ρ hc o s
  rw [e1] at h1; cases h1
  refine SS.bind_run (SS.asInt _ _) fun pv l2 t2 h2 => ?_
  have hv := asInt_run_ok h2
  obtain ⟨r2, e2, -⟩ := MemFree.asInt cw v o s
  rw [e2] at h2; cases h2
  cases pv with
  | poison =>
    exact SS.bind_run (SS.throw _) fun _ _ _ h => by cases h
  | val n =>
    refine SS.bind_run (SS.pure rfl) fun n' l3 t3 h3 => ?_
    cases h3
    dsimp only
    split
    · exact SS.bind_run (SS.throw _) fun _ _ _ h => by cases h
    · rename_i hmax
      refine SS.bind_run SS.chooseInt fun c l4 t4 h4 => ?_
      have e4 : SemM.run (chooseInt : M Nat) o s = _ := chooseInt_run s
      rw [e4] at h4; cases h4
      rw [stackWrite_charge]
      refine SS.bind_run (SS.memWrite_mem fun m m' hm hB => hm.charge hB _ _) fun _ l5 t5 h5 => ?_
      rw [run_memWrite] at h5
      cases e5 : (HasTicks.bump s ChoiceKind.int).mem.charge cfg.budget
          (cfg.cost.alloca st (n.toNat * t.allocSize)) with
      | error e => rw [e5] at h5; cases h5
      | ok m1 =>
        rw [e5] at h5; cases h5
        simp only [access_mem, memAccess_alloca]
        refine SS.bind_run ?_ fun q l6 t6 _ => SS.pure rfl
        refine SS.liftMem fun s0 s0' hs0 hm hB => ?_
        subst hs0
        refine (hm.alloca hB fun hsd => ?_)
        |>.imp (fun hok a m2 e => ?_) id
        · exact PlaceStr.charge e5 (hp _ _ n (by rw [e1, ← hv]) (by omega) hsd)
        · obtain ⟨m2', e', hm', hb'⟩ := hok a m2 e
          exact ⟨a, m2', e', rfl, hm', hb'⟩

theorem fnStep_alloca_eq {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {t : Ty} {cw : Nat}
    {count : Opd} {al : Nat} {sd : Bool}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.alloca t cw count al sd)) :
    (fnStep {} m fr : M StepRes) =
      (do
        let v ← allocaStep {} fr.env (allocaStatic fr.blk count) sd t cw count al
        return .inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }) : M StepRes) := by
  simp only [fnStep, Module.func?, hf, pure_bind, Func.block?, hb, hi]

end AllocaArm

section AllocArms
variable {sb : BlockId} {o : Orc}

/-- **The `alloca` arm** of `.alloc`: at a function frame whose instruction is an `alloca`, the
two `mstep` runs are related under `AllocaStrHyp`. -/
theorem ssAt_alloca {m : Module} {x x' : MCfg} (hA : AllocaStrHyp m sb o x)
    (hxx : MCfgStrEq sb x x') {fr : FnFrame} {st : List CallFrame} {fn : Func} {b : Block}
    {t : Ty} {cw : Nat} {count : Opd} {al : Nat} {sd : Bool} (hx : x.1 = .exec (.fn fr) st)
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.alloca t cw count al sd)) :
    SSAt sb o Eq (haveI : Who := Who.main;
        (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main;
        (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))) x.2 x'.2 := by
  letI : Who := Who.main
  obtain ⟨hc, hp⟩ := hA fr st fn b t cw count al sd hx hf hb hi
  rw [hx, mstep_exec]
  refine SS.toAt (P := (· = x.2)) ?_ rfl hxx.2.1 hxx.2.2
  refine SS.map (Rv := Eq) _ _ ?_ fun a b (h : a = b) => h ▸ rfl
  show SS sb o _ Eq (fnStep {} m fr : M StepRes) (fnStep {} m fr)
  rw [fnStep_alloca_eq hf hb hi]
  exact SS.bind_run (ss_allocaStep _ _ _ _ _ _ _ _ _ hc hp) fun _ _ _ _ => SS.pure rfl

end AllocArms

/-! ### Environment-arm kit: `withLimits`, argument checks, `actMark`/`exitLimits` -/

section EnvKit
variable {sb : BlockId} {o : Orc}

theorem MemFree.get_bind {α : Type} {k : St → M α} (hk : ∀ s m, k (s.setMem m) = k s)
    (hk' : ∀ s, MemFree (k s)) : MemFree (get >>= k) := by
  intro o s
  obtain ⟨r, h1, h2⟩ := hk' s o s
  refine ⟨r, ?_, fun m => ?_⟩
  · rw [run_bind_ok (IR.run_get o s), T.prepend_nil, h1]
  · rw [run_bind_ok (IR.run_get o _), T.prepend_nil, hk, h2]

theorem MemFree.forIn {α β : Type} (f : α → β → M (ForInStep β)) (hf : ∀ a b, MemFree (f a b)) :
    ∀ (l : List α) (b : β), MemFree (forIn l b f)
  | [], b => by rw [List.forIn_nil]; exact MemFree.pure b
  | a :: l, b => by
    rw [List.forIn_cons]
    refine (hf a b).bind fun r => ?_
    cases r with
    | done b' => exact MemFree.pure b'
    | yield b' => exact MemFree.forIn f hf l b'

theorem SS.mapM {α β : Type} {P : St → Prop} {f : α → M β}
    (hf : ∀ a, SS sb o (fun _ => True) Eq (f a) (f a)) :
    ∀ l : List α, SS sb o P Eq (l.mapM f) (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact SS.pure rfl
  | a :: l => by
    rw [List.mapM_cons]
    refine SS.bind' (SS.mono_pre (hf a) fun _ _ => trivial) fun b b' hb => ?_
    subst hb
    refine SS.bind' (SS.mapM hf l) fun bs bs' hbs => ?_
    subst hbs
    exact SS.pure rfl

/-- Whether a pointer has an address is the same on `MemStrEq` memories. -/
theorem MemStrEq.addr?_isSome {m m' : Mem} (h : MemStrEq sb m m') (p : PPtr) :
    (p.addr? m').isSome = (p.addr? m).isSome := by
  cases p with
  | val q =>
    simp only [PPtr.addr?_val, Mem.addrOf, Option.isSome_map]
    by_cases hq : q.blk = sb
    · obtain ⟨k, k', h1, h2, -⟩ := h.meta_sb
      rw [hq, h1, h2]; rfl
    · rw [h.meta_ne _ hq]
  | _ => rfl

variable [Who]

theorem SS.actMark {P : St → Prop} (nf : Bool) :
    SS sb o P Eq (LHeap.access ‹Who› (.actMark nf) : M Nat) (LHeap.access ‹Who› (.actMark nf)) := by
  have e : (LHeap.access ‹Who› (.actMark nf) : M Nat) = IR.memRead (fun mm => .ok mm.blocks.size) := by
    apply SemM.ext; intro o s; rw [run_access_actMark, run_memRead]
  rw [e]
  exact SS.memRead_mem fun m m' h _ => by rw [h.size]

theorem SS.exitLimits {P : St → Prop} (b : Bool) :
    SS sb o P Eq (LLVM2Lean.IR.exitLimits b : M Unit) (LLVM2Lean.IR.exitLimits b) := by
  unfold LLVM2Lean.IR.exitLimits
  split
  · exact SS.pure rfl
  · simp only [access_actExit_mem]
    exact SS.bind' (SS.pure rfl) fun _ _ _ => SS.modify_mem (fun _ _ => rfl) (fun _ => rfl)


/-- `withLimits` pushes the activation `e.attrs.envAct` at the block count, which `MemStrEq`
keeps. The body runs from the pushed state. -/
theorem SS.withLimits {α : Type} {P : St → Prop} (e : EnvFrame) {x : M α} (stays : α → Bool)
    (hx : SS sb o (fun t => ∃ s, P s ∧ t = s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts))
      Eq x x) :
    SS sb o P Eq (LLVM2Lean.IR.withLimits e x stays : M α) (LLVM2Lean.IR.withLimits e x stays) := by
  unfold LLVM2Lean.IR.withLimits
  refine SS.bind_eq (Q := fun a t => P t ∧ a = t.mem.blocks.size) (SS.actMark _)
    (fun s l a t hP h => by rw [run_access_actMark] at h; cases h; exact ⟨hP, rfl⟩)
    fun a => ?_
  refine SS.bind_eq (Q := fun _ t => ∃ s, P s ∧ t = s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts))
    (SS.modify_mem (fun _ _ => rfl) (fun _ => rfl))
    (fun s l u t hP h => by
      rw [IR.run_modify] at h; cases h; obtain ⟨hP, rfl⟩ := hP; exact ⟨s, hP, rfl⟩)
    fun _ => ?_
  refine SS.bind' hx fun r r' hr => ?_
  subst hr
  exact SS.bind' (SS.exitLimits _) fun _ _ _ => SS.pure rfl

theorem applyLeaf_empty_int (n : Nat) (x : PVal n) :
    (ValMd.applyLeaf {} (.int n x) : M Val) = pure (.int n x) := by
  cases x <;> rfl

/-- `ValMd.applyLeaf {}` of a pointer: the pointer if it has an address, else poison. -/
theorem applyLeaf_empty_ptr (p : PPtr) :
    (ValMd.applyLeaf {} (.ptr p) : M Val) =
      IR.memRead (fun mm => .ok (if (p.addr? mm).isSome then .ptr p else .ptr .poison)) := by
  rw [ValMd.applyLeaf_ptr_mem]
  apply SemM.ext; intro o s
  rw [run_memRead, run_bind_ok (run_getMem o s)]
  cases h : p.addr? s.mem <;> simp [run_pure]

theorem SS.applyLeaf_empty {P : St → Prop} (v : Val) :
    SS sb o P Eq (ValMd.applyLeaf {} v : M Val) (ValMd.applyLeaf {} v) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int]; exact SS.pure rfl
  | ptr p =>
    rw [applyLeaf_empty_ptr]
    exact SS.memRead_mem fun m m' h _ => by rw [h.addr?_isSome]
  | _ => exact SS.pure rfl

/-- A built-in's argument check at no attribute reads only whether a pointer has an address. -/
theorem SS.checkAttrs_empty {P : St → Prop} (what : String) (v : Val) :
    SS sb o P Eq (checkAttrs what {} v : M Val) (checkAttrs what {} v) := by
  have e : (checkAttrs what {} v : M Val) = ValMd.applyPoison {} v := by
    simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
    simp
  rw [e]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    refine SS.bind' (SS.mapM (fun a => SS.applyLeaf_empty a) vs) fun _ _ h => ?_
    subst h; exact SS.pure rfl
  | _ => unfold ValMd.applyPoison; exact SS.applyLeaf_empty _

end EnvKit

/-! ### Environment-arm kit: `prelude`, `builtinResult`, `pending`, `errnoSet` -/

section EnvKit2
variable {sb : BlockId} {o : Orc} [Who]

theorem MemFree.builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) : MemFree (LLVM2Lean.IR.builtinResult e dc args v : M Val) := by
  unfold LLVM2Lean.IR.builtinResult
  rw [Equiv.Ops.HeapSite.exitParams_empty _ _ _ _ _ hp]
  split
  · exact MemFree.bind (MemFree.throw _) fun _ => MemFree.bind (MemFree.pure _) fun _ => MemFree.pure _
  · simp only [pure_bind]; exact MemFree.pure _

theorem SS.builtinResult {P : St → Prop} (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) :
    SS sb o P Eq (LLVM2Lean.IR.builtinResult e dc args v : M Val) (LLVM2Lean.IR.builtinResult e dc args v) :=
  SS.of_memFree (MemFree.builtinResult e dc args v hp)

omit [Who] in
theorem SS.pending {P : St → Prop} (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (acts : List Act)
    (m : Module) :
    SS sb o P Eq ((match Libc.pending f e dc acts m with
        | some why => unsupported why
        | none => Pure.pure () : M Unit)) ((match Libc.pending f e dc acts m with
        | some why => unsupported why
        | none => Pure.pure () : M Unit)) := by
  split
  · exact SS.throw _
  · exact SS.pure rfl

/-- **`Libc.prelude` with no parameter attributes**: the argument checks read only whether a
pointer has an address (`SS.checkAttrs_empty`); the rest reads the activations. -/
theorem SS.prelude {P : St → Prop} (f : Libc.Fn) (e : EnvFrame) (dc : Decl)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) :
    SS sb o P Eq (Libc.prelude f e dc : M (List Val)) (Libc.prelude f e dc) := by
  unfold Libc.prelude
  rw [Equiv.Ops.HeapSite.checkArgs_empty _ _ hp]
  refine SS.bind' (Rv := Eq) ?_ fun args b h => ?_
  · unfold checkArgs
    refine SS.mapM (fun x => ?_) _
    obtain ⟨v, i⟩ := x
    exact SS.checkAttrs_empty _ v
  · subst h
    refine SS.of_memFree ?_
    dsimp only
    repeat' (first
      | exact MemFree.pure _
      | exact MemFree.throw _
      | (refine MemFree.get_bind (fun _ _ => rfl) fun _ => ?_)
      | (refine MemFree.forIn _ (fun _ _ => ?_) _ _)
      | (refine MemFree.bind ?_ fun _ => ?_)
      | split)

end EnvKit2

/-! ### The `malloc` arm: `Mem.malloc`, `heapAlloc` -/

section MallocArm
variable {sb : BlockId} {o : Orc}

/-- **`Mem.malloc`** agrees on both sides under the placement premise for a successful,
below-`maxAlloc` request. -/
theorem MemStrEq.malloc {m m' : Mem} (h : MemStrEq sb m m') (hB : StrBound sb m') {fam : Fam}
    {size align c : Nat} {ok : Bool}
    (hp : ok = true → size < Mem.maxAlloc → PlaceStr sb m size align c) :
    (∀ a m1, m.malloc fam size align ok c = .ok (a, m1) →
      ∃ m1', m'.malloc fam size align ok c = .ok (a, m1') ∧ MemStrEq sb m1 m1' ∧
        StrBound sb m1') ∧
    (∀ e, m.malloc fam size align ok c = .error e → m'.malloc fam size align ok c = .error e) := by
  unfold Mem.malloc
  split
  · exact ⟨fun a m1 e => by cases e; exact ⟨m', rfl, h, hB⟩, fun e he => by cases he⟩
  · rename_i hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false,
      Nat.not_le] at hc
    exact h.alloc hB fun _ => hp hc.1 hc.2

variable [Who]

theorem heapAlloc_eq (fam : Fam) (size : Nat) : (Libc.heapAlloc {} fam size : M Val) = (do
    let x ← (chooseInt : M Nat)
    let c ← (chooseInt : M Nat)
    let p ← LHeap.access ‹Who› (.malloc fam size 16 (x != 1 && true) c)
    return .ptr (.val p)) := by
  simp only [Libc.heapAlloc, Libc.allocOk, Libc.allocSucceeds, Libc.heapFits, bind_assoc, pure_bind]

/-- **`heapAlloc` on two related states** whose `"todo"` side is `s`, under `PlaceStr` at the
answer the placement reads (`o.int` at the next counter) when `allocOk`'s answer succeeds. -/
theorem ss_heapAlloc (fam : Fam) (size : Nat) (s : St)
    (hp : o.int s.ticks.int ≠ 1 → size < Mem.maxAlloc →
      PlaceStr sb s.mem size 16 (o.int (s.ticks.int + 1))) :
    SS sb o (· = s) Eq (Libc.heapAlloc {} fam size : M Val) (Libc.heapAlloc {} fam size) := by
  rw [heapAlloc_eq]
  refine SS.bind_run SS.chooseInt fun x l1 t1 h1 => ?_
  have e1 : SemM.run (chooseInt : M Nat) o s = _ := chooseInt_run s
  rw [e1] at h1; cases h1
  refine SS.bind_run SS.chooseInt fun c l2 t2 h2 => ?_
  have e2 : SemM.run (chooseInt : M Nat) o (HasTicks.bump s .int) = _ := chooseInt_run _
  rw [e2] at h2; cases h2
  simp only [access_mem, memAccess_malloc]
  refine SS.bind_run ?_ fun q l3 t3 _ => SS.pure rfl
  refine SS.liftMem fun s0 s0' hs0 hm hB => ?_
  subst hs0
  refine (hm.malloc hB fun hok hmax => ?_).imp (fun hok' a m2 e => ?_) id
  · simp only [Bool.and_true, bne_iff_ne, ne_eq] at hok
    exact hp hok hmax
  · obtain ⟨m2', e', hm', hb'⟩ := hok' a m2 e
    exact ⟨a, m2', e', rfl, hm', hb'⟩

end MallocArm

/-! ### The `malloc` arm: `prelude`'s arguments, `natArg`, `beginExit`, `execAlloc` -/

section MallocArm2
variable {sb : BlockId} {o : Orc}

theorem retsSame_of_memFree {α : Type} {x : M α} (h : MemFree x) : RetsSame (fun _ => True) x := by
  intro o s l a s1 hr
  obtain ⟨r, h1, -⟩ := h o s
  rw [h1] at hr; cases hr; exact ⟨trivial, rfl⟩

theorem retsSame_mapM_head {α β : Type} {f : α → M β} {R : α → β → Prop}
    (hf : ∀ a, RetsSame (R a) (f a)) : ∀ l : List α,
    RetsSame (fun bs => ∀ b, bs.head? = some b → ∃ a, l.head? = some a ∧ R a b) (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact RetsSame.pure fun b h => by cases h
  | a :: l => by
    rw [List.mapM_cons]
    refine RetsSame.bind (hf a) fun b hb => ?_
    refine RetsSame.bind (RetsSame.mono (retsSame_mapM_head hf l) fun _ _ => trivial) fun bs _ => ?_
    exact RetsSame.pure fun b' h => by cases h; exact ⟨a, rfl, hb⟩

theorem retsSame_get : RetsSame (fun _ => True) (get : M St) := by
  intro o s l a s1 hr
  rw [IR.run_get] at hr; cases hr; exact ⟨trivial, rfl⟩

/-- An argument value that comes out an integer went in as that integer. -/
def IntKeep (v a : Val) : Prop := ∀ n x, a = .int n x → v = .int n x

variable [Who]

theorem retsSame_applyLeaf_empty (v : Val) : RetsSame (IntKeep v) (ValMd.applyLeaf {} v : M Val) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int]; exact RetsSame.pure fun _ _ h => h
  | ptr p =>
    rw [applyLeaf_empty_ptr]
    intro o s l a s1 hr
    rw [run_memRead] at hr; cases hr
    refine ⟨fun n x h => ?_, rfl⟩
    split at h <;> cases h
  | _ => exact RetsSame.pure fun _ _ h => h

theorem retsSame_checkAttrs_empty (what : String) (v : Val) :
    RetsSame (IntKeep v) (checkAttrs what {} v : M Val) := by
  have e : (checkAttrs what {} v : M Val) = ValMd.applyPoison {} v := by
    simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
    simp
  rw [e]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    refine RetsSame.bind (Q := fun _ => True)
      (RetsSame.mono (retsSame_mapM_head (fun a => retsSame_applyLeaf_empty a) vs) fun _ _ => trivial)
      fun _ _ => RetsSame.pure fun _ _ h => by cases h
  | _ => unfold ValMd.applyPoison; exact retsSame_applyLeaf_empty _

/-- **A run of `Libc.prelude` that returns** (no parameter attributes) keeps the state, and an
integer it returns first is `e.args`'s first argument. -/
theorem prelude_run_ok (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (hp : ∀ a ∈ dc.paramAttrs, a = {})
    {s t : St} {l : List Event} {args : List Val}
    (h : (Libc.prelude f e dc : M (List Val)).run o s = .ret l (.ok args, t)) :
    t = s ∧ ∀ b, args.head? = some b → ∃ v, e.args.head? = some v ∧ IntKeep v b := by
  have H : RetsSame (fun r => ∀ b, r.head? = some b → ∃ v, e.args.head? = some v ∧ IntKeep v b)
      (Libc.prelude f e dc : M (List Val)) := by
    unfold Libc.prelude
    rw [Equiv.Ops.HeapSite.checkArgs_empty _ _ hp]
    refine RetsSame.bind (retsSame_mapM_head (R := fun x b => IntKeep x.1 b)
      (fun x => retsSame_checkAttrs_empty _ x.1) _) fun args hargs => ?_
    have hh : ∀ b, args.head? = some b → ∃ v, e.args.head? = some v ∧ IntKeep v b := by
      intro b hb
      obtain ⟨⟨v, i⟩, h1, h2⟩ := hargs b hb
      refine ⟨v, ?_, h2⟩
      cases ha : e.args with
      | nil => rw [ha] at h1; cases h1
      | cons w ws => rw [ha, List.zipIdx_cons] at h1; cases h1; rfl
    dsimp only
    repeat' (first
      | exact RetsSame.pure hh
      | exact RetsSame.throw _
      | exact MemFree.pure _
      | exact MemFree.throw _
      | (refine MemFree.get_bind (fun _ _ => rfl) fun _ => ?_)
      | (refine MemFree.forIn _ (fun _ _ => ?_) _ _)
      | (refine MemFree.bind ?_ fun _ => ?_)
      | (refine RetsSame.bind (Q := fun _ => True) retsSame_get fun _ _ => ?_)
      | (refine RetsSame.bind (Q := fun _ => True) (retsSame_of_memFree ?_) fun _ _ => ?_)
      | split)
  obtain ⟨h1, h2⟩ := H o s l args t h
  exact ⟨h2, h1⟩

end MallocArm2
section MallocArm2
variable {sb : BlockId} {o : Orc}

theorem SS.get_bind_eq {α : Type} {P : St → Prop} {k : St → M α}
    (hk : ∀ s m, k (s.setMem m) = k s) (h : ∀ s0, P s0 → SS sb o (· = s0) Eq (k s0) (k s0)) :
    SS sb o P Eq (get >>= k) (get >>= k) := by
  refine SS.get_bind fun s s' hP hs hB => ?_
  have e : k s' = k s := by rw [hs.rest, hk]
  rw [e]
  exact h s hP s s' rfl hs hB

/-- `chooseEnv` reads the same answer on both sides (the counters are equal). -/
theorem SS.chooseEnv {P : St → Prop} : SS sb o P Eq (chooseEnv : M Nat) chooseEnv := by
  intro s s' _ hs hB
  have ht : HasTicks.tick s' ChoiceKind.env = HasTicks.tick s ChoiceKind.env := by
    unfold HasTicks.tick; rw [show HasTicks.ticks s' = HasTicks.ticks s from hs.ticks]
  refine ⟨fun l r t h => ?_, fun d h => ?_⟩
  · rw [run_choose] at h; cases h
    refine ⟨_, _, run_choose _ _ _, ?_, hs.bump _, hB⟩
    show _ = _
    rw [ht]
  · rw [run_choose] at h; cases h

variable [Who]

/-- **The store into the `errno` object** (`Libc.errnoStore`, llvm2lean
IR/Sem/Libc/Base.lean:366-377), when that object is off `sb` (`hE`): the address, the activations
and `tagged` are not the memory, the error number is `code` or the environment's answer
(`SS.chooseEnv`), and the store is an `initGlobal` of a block other than `sb`. -/
theorem SS.errnoStore {P : St → Prop} (code : Option Nat)
    (hE : ∀ s, P s → ∀ p, s.addrs.errno = some p → p.blk ≠ sb) :
    SS sb o P Eq (Libc.errnoStore code : M Unit) (Libc.errnoStore code) := by
  unfold Libc.errnoStore
  refine SS.get_bind_eq (fun _ _ => rfl) fun s0 hP0 => ?_
  split
  · rename_i p hp
    have hpb : p.blk ≠ sb := by
      refine hE s0 hP0 p ?_
      unfold Libc.errnoHere? at hp
      split at hp
      · exact hp
      · cases hp
    have hw : ∀ v : Nat, SS sb o (fun _ => True) Eq
        (LHeap.access ‹Who› (.initGlobal p.blk (.int 32) (.int 32 (.val (BitVec.ofNat 32 v)))) :
          M Unit)
        (LHeap.access ‹Who› (.initGlobal p.blk (.int 32) (.int 32 (.val (BitVec.ofNat 32 v))))) := by
      intro v
      simp only [access_mem, memAccess_initGlobal]
      refine SS.memWrite_mem fun m m' hm hB => ?_
      have hmk := hm.meta_ne _ hpb
      refine ⟨fun m1 h1 => ?_, fun er h1 => ?_⟩
      · unfold Mem.initGlobal at h1 ⊢
        rw [hmk]
        split at h1
        · cases h1
        · rename_i hs
          simp only [hs]
          cases hk : m.meta? p.blk with
          | none => rw [hk] at h1; cases h1
          | some k =>
            rw [hk] at h1
            dsimp only at h1 ⊢
            split at h1
            · rename_i hc
              cases h1
              simp only [hc]
              exact ⟨_, rfl, hm.writeBytes _ _ _, hB⟩
            · cases h1
      · unfold Mem.initGlobal at h1 ⊢
        rw [hmk]
        split at h1
        · rename_i hs
          simp only [hs]
          exact h1
        · rename_i hs
          simp only [hs]
          cases hk : m.meta? p.blk with
          | none => rw [hk] at h1; exact h1
          | some k =>
            rw [hk] at h1
            dsimp only at h1 ⊢
            split at h1
            · cases h1
            · rename_i hc
              simp only [hc]
              exact h1
    refine SS.bind' (Rv := Eq) ?_ fun v _ hv => hv ▸ ?_
    · split
      · exact SS.pure rfl
      · exact SS.bind' SS.chooseEnv fun _ _ h => h ▸ SS.pure rfl
    simp only [checkForeign_mem, pure_bind]
    split
    · split
      · exact SS.bind' (Rv := Eq) (SS.throw _) fun _ _ _ => hw _
      · exact SS.bind' (SS.modify_mem (fun _ _ => rfl) (fun _ => rfl)) fun _ _ _ => hw _
    · exact hw _
  · exact SS.pure rfl

/-- **`errno` set on a failure path** (`Libc.errnoSet`, llvm2lean IR/Sem/Libc/Base.lean:395-401),
when the `errno` object is off `sb` (`hE`): the rights check reads no memory, then
`SS.errnoStore`. -/
theorem SS.errnoSet {P : St → Prop} (e : EnvFrame) (dc : Decl) (b : Bool) (code : Option Nat)
    (hE : ∀ s, P s → ∀ p, s.addrs.errno = some p → p.blk ≠ sb) :
    SS sb o P Eq (Libc.errnoSet e dc b code : M Unit) (Libc.errnoSet e dc b code) := by
  unfold Libc.errnoSet
  refine SS.get_bind_eq (fun _ _ => rfl) fun s0 hP0 => ?_
  have hjp : SS sb o (· = s0) Eq (if b = true then Libc.errnoStore code else Pure.pure () : M Unit)
      (if b = true then Libc.errnoStore code else Pure.pure ()) := by
    split
    · exact SS.errnoStore code fun s hs => hs ▸ hE s0 hP0
    · exact SS.pure rfl
  dsimp only
  split
  · exact SS.bind (Q := fun _ _ => False) (Rv := Eq) (SS.throw _)
      (fun _ _ _ _ _ h => by unfold ub at h; rw [run_throw] at h; cases h)
      fun _ _ _ => fun _ _ h => h.elim
  · simpa only [pure_bind] using hjp

theorem SS.beginExit {P : St → Prop} (e : EnvFrame) (how : EnvExit) :
    SS sb o P Eq (LLVM2Lean.IR.beginExit e how : M StepRes) (LLVM2Lean.IR.beginExit e how) := by
  unfold LLVM2Lean.IR.beginExit
  refine SS.get_bind_eq (fun _ _ => rfl) fun s0 _ => ?_
  dsimp only
  repeat' (first
    | exact SS.pure rfl
    | exact SS.throw _
    | exact SS.actMark _
    | exact SS.modify_mem (fun _ _ => rfl) (fun _ => rfl)
    | (refine SS.bind' ?_ fun a b (h : a = b) => ?_; try subst h)
    | split)
end MallocArm2
section MallocArm2
variable {sb : BlockId} {o : Orc} [Who]

omit [Who] in
theorem MemFree.natArg (w : Nat) (v : Val) : MemFree (Libc.natArg w v : M Nat) := by
  unfold Libc.natArg
  refine MemFree.bind (MemFree.asInt w v) fun pv => ?_
  split
  · exact MemFree.pure _
  · exact MemFree.throw _

omit [Who] in
theorem natArg_run_ok {v : Val} {k : Nat} {l : List Event} {t t' : St}
    (h : (Libc.natArg 64 v : M Nat).run o t = .ret l (.ok k, t')) :
    t' = t ∧ ∃ x : BitVec 64, v = .int 64 (.val x) ∧ k = x.toNat := by
  unfold Libc.natArg at h
  obtain ⟨l1, a, s1, l2, h1, h2⟩ := run_bind_ok_inv h
  have hv := asInt_run_ok h1
  obtain ⟨r, hr, -⟩ := MemFree.asInt 64 v o t
  rw [hr] at h1; cases h1
  split at h2
  · rename_i x
    cases h2; exact ⟨rfl, x, hv, rfl⟩
  · cases h2

/-- `heapAlloc` keeps the address table: it moves the counters and the memory only. -/
theorem heapAlloc_run_addrs {n : Nat} {s s' : St} {l : List Event} {v : Val}
    (h : (Libc.heapAlloc {} .malloc n : M Val).run o s = .ret l (.ok v, s')) :
    s'.addrs = s.addrs := by
  simp only [Libc.heapAlloc, Libc.allocOk, Libc.allocSucceeds, Libc.heapFits, SemM.run_bind,
    bind_assoc, pure_bind] at h
  simp only [FVM.chooseInt, FVM.SemM.run_choose, FVM.T.ret_bind, FVM.T.prepend_nil,
    access_mem, memAccess_malloc, run_liftMem, Bool.and_true, SemM.run_pure] at h
  generalize (HasTicks.bump (HasTicks.bump s ChoiceKind.int) ChoiceKind.int).mem.malloc _ _ _ _ _
    = r at h
  rcases r with e | ⟨q, mm⟩
  · simp [T.ret_bind] at h
  · simp only [T.ret_bind, T.prepend_nil] at h
    cases h
    rfl

/-- **The `malloc` built-in's body** (`Libc.exec`, i.e. `execAlloc`) from the pushed state `t`, with
`prelude`'s arguments `args`: under the placement premise for `e`'s size argument, and with the
`errno` object (when there is one) off `sb` (`hE`), where a failing `malloc` stores. -/
theorem ss_execMalloc {m : Module} (e : EnvFrame) (dc : Decl) (args : List Val) (t : St)
    (hargs : ∀ b, args.head? = some b → ∃ v, e.args.head? = some v ∧ IntKeep v b)
    (hpl : ∀ w : BitVec 64, e.args.head? = some (.int 64 (.val w)) → w.toNat < Mem.maxAlloc →
      o.int t.ticks.int ≠ 1 → PlaceStr sb t.mem w.toNat 16 (o.int (t.ticks.int + 1)))
    (hE : ∀ p, t.addrs.errno = some p → p.blk ≠ sb) :
    SS sb o (· = t) Eq (Libc.exec {} m .malloc e dc args : M Libc.Res) (Libc.exec {} m .malloc e dc args) := by
  show SS sb o (· = t) Eq (Libc.execAlloc {} .malloc e dc args : M Libc.Res) (Libc.execAlloc {} .malloc e dc args)
  unfold Libc.execAlloc
  split
  · rename_i n _
    refine SS.bind_run (SS.of_memFree (MemFree.natArg 64 n)) fun k l1 t1 h1 => ?_
    obtain ⟨ht, x, rfl, rfl⟩ := natArg_run_ok h1
    subst t1
    obtain ⟨v, hv, hk⟩ := hargs _ rfl
    have hv' := hk _ _ rfl
    subst hv'
    refine SS.bind_run (ss_heapAlloc .malloc x.toNat t fun h1 h2 => hpl x hv h2 h1) fun r l2 t2 h2 => ?_
    have ha := heapAlloc_run_addrs h2
    exact SS.bind' (SS.errnoSet e dc _ _ fun s hs => by subst hs; rw [ha]; exact hE)
      fun _ _ _ => SS.pure rfl
  all_goals first | exact SS.throw _ | (exfalso; simp_all; done)
end MallocArm2

/-! ### The `malloc` environment arm -/

section MallocEnv
variable {sb : BlockId} {o : Orc}

theorem SS.of_eq {α β : Type} {Q : St → Prop} {Rv : α → β → Prop} {x : M α} {y : M β}
    (h : ∀ t, Q t → SS sb o (· = t) Rv x y) : SS sb o Q Rv x y :=
  fun s s' hQ hs hB => h s hQ s s' rfl hs hB

variable [Who]

/-- **`envStep` at an acting `malloc` frame** from the `"todo"` state `s`, under the placement
premise for its size argument (`MallocStrHyp`'s, at `s`). -/
theorem ss_envStep_malloc (m : Module) (e : EnvFrame) (dc : Decl) (s : St) (hx : e.exit = none)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .malloc)
    (hp : ∀ a ∈ dc.paramAttrs, a = {})
    (hpl : e.started = false → ∀ w : BitVec 64, e.args.head? = some (.int 64 (.val w)) →
      w.toNat < Mem.maxAlloc → o.int s.ticks.int ≠ 1 →
      PlaceStr sb s.mem w.toNat 16 (o.int (s.ticks.int + 1)))
    (hE : ∀ p, s.addrs.errno = some p → p.blk ≠ sb) :
    SS sb o (· = s) Eq (envStep {} m e : M StepRes) (envStep {} m e) := by
  have hD : m.decl? e.decl = (pure dc : M Decl) := by unfold Module.decl?; rw [hd]
  have hr : m.replaces? .malloc = none := rfl
  unfold envStep
  simp only [hx, hD, hb, hr, pure_bind]
  split
  · exact SS.pure rfl
  rename_i hst
  have hst : e.started = false := by simpa using hst
  refine SS.bind_run (SS.prelude .malloc e dc hp) fun args l1 t1 h1 => ?_
  obtain ⟨rfl, hargs⟩ := prelude_run_ok _ _ _ hp h1
  refine SS.get_bind_eq (fun _ _ => rfl) fun s0 hs0 => ?_
  subst hs0
  refine SS.bind' (SS.withLimits e _ (SS.of_eq fun t ⟨s1, hs1, ht⟩ => ?_)) fun r r' h => ?_
  · subst hs1; subst ht
    exact ss_execMalloc e dc args _ hargs (fun w h1 h2 h3 => hpl hst w h1 h2 h3) hE
  · subst h
    cases r with
    | ret v =>
      refine SS.bind' (SS.builtinResult e dc args v hp) fun a b (h : a = b) => ?_
      subst h
      exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.pure rfl
    | exit c => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.beginExit e _
    | trap => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.throw _
    | hang => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.pure rfl
    | next c => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.pure rfl

end MallocEnv

/-! ### `malloc` declarations of an F6 module -/

/-- `OtherIntrStepF6.declOkD_of_inF6`, restated here to keep this file's imports light. -/
theorem declOkD_of_inF6' {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    ∀ vd ∈ (Equiv.Corr.lower p).m_declarations, Equiv.Corr.declOkD vd = true := by
  have h := hp
  unfold Equiv.Fragment.InF6 Equiv.FragX.f6? Equiv.FragX.f6fr? Equiv.FragX.fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  intro vd hdm
  rw [Equiv.Corr.LowerF4.lower_decls', List.mem_map] at hdm
  obtain ⟨d, hd', rfl⟩ := hdm
  have := htle _ (Equiv.Corr.LowerF4.mem_decls hd')
  exact Equiv.Corr.LowerF4.decl_ok4 _ p _ (Equiv.Corr.Lower.groups_inert p)
    (Equiv.Corr.LowerF4.groups_noNofree p) d (by simpa [Equiv.FragX.tleX, Equiv.Fragment.tleOk] using this)

/-- **A declaration of an F6 module named after a built-in** (`InF6`, `CorrP`): LLVM2Lean binds it
to that built-in (`hf : Libc.Fn.ofName? nm = some fn`), with no parameter attributes. One body for
`mallocDecl_of_inF6`/`freeDecl_of_inF6`. -/
theorem builtinDecl_of_inF6 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {d : DeclId} {dc : Decl} (hd : m.decls[d]? = some dc)
    {nm : String} {fn : Libc.Fn} (hf : Libc.Fn.ofName? nm = some fn) (hn : dc.name = nm) :
    dc.builtin? = some fn ∧ ∀ a ∈ dc.paramAttrs, a = {} := by
  have hdo := declOkD_of_inF6' hp
  obtain ⟨ws, hC⟩ := hc.1
  have hm : dc ∈ m.decls.toList := by
    rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hd
  obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
  have hok := hdo vd (List.mem_filter.1 hvd).1
  refine ⟨?_, Equiv.Sim.HeapDeclF4.paramAttrs_empty hr hok⟩
  obtain ⟨f, hb, -⟩ := Equiv.Corr.declsBuiltin_of_corr5 hc.1 (List.all_eq_true.2 hdo) _ _ hd
  have h1 := Equiv.Sim.HeapDeclF4.name_of_builtin hb
  rw [hn, hf] at h1
  rw [hb, (Option.some.inj h1).symm]

/-- **A `malloc` declaration of an F6 module** (`InF6`, `CorrP`): LLVM2Lean binds it to the
built-in `malloc`, with no parameter attributes. -/
theorem mallocDecl_of_inF6 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {d : DeclId} {dc : Decl} (hd : m.decls[d]? = some dc)
    (hn : dc.name = "malloc") : dc.builtin? = some .malloc ∧ ∀ a ∈ dc.paramAttrs, a = {} :=
  builtinDecl_of_inF6 hp hc hd rfl hn

/-- **A `free` declaration of an F6 module** (`InF6`, `CorrP`): LLVM2Lean binds it to the
built-in `free`, with no parameter attributes. -/
theorem freeDecl_of_inF6 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {d : DeclId} {dc : Decl} (hd : m.decls[d]? = some dc)
    (hn : dc.name = "free") : dc.builtin? = some .free ∧ ∀ a ∈ dc.paramAttrs, a = {} :=
  builtinDecl_of_inF6 hp hc hd rfl hn

/-! ### The dispatcher: `alloca` here, the environment arms as `EnvAllocStrStmt` -/

/-- **One environment arm of `.alloc`** (declaration name `nm`, `"malloc"` or `"free"`), as a
statement: at a reached `"todo"` configuration `x` with an acting (`exit = none`) environment frame
for a declaration named `nm`, under `AllocStrHyp`, the two `envStep` runs from `x`'s state and any
`ArgvStrEq`-related one are related (`SS`). A `Prop`; nothing assumes it. -/
def EnvArmStrStmt (nm : String) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (f : FnId) (fn : Func),
    Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → RunHypF6 p →
    mainIdx m = some f → m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    ∀ (l : List Event) (s1 : St),
      (letI : Who := Who.main; (IR.initModule m : M Unit)).run (oracleOf6 p m "todo") St.init =
        .ret l (.ok (), s1) →
      ∀ x, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
        AllocStrHyp m s1.mem.blocks.size (oracleOf6 p m "todo") x →
        ∀ (e : EnvFrame) (st : List CallFrame) (dc : Decl), x.1 = .exec (.env e) st →
          e.exit = none → m.decls[e.decl]? = some dc → dc.name = nm →
          SS s1.mem.blocks.size (oracleOf6 p m "todo") (· = x.2) Eq
            (haveI : Who := Who.main; (envStep {} m e : M StepRes))
            (haveI : Who := Who.main; (envStep {} m e : M StepRes))

/-- **The environment arms of `.alloc`** (`malloc`, `free`): `EnvArmStrStmt` at both names. -/
def EnvAllocStrStmt : Prop := EnvArmStrStmt "malloc" ∧ EnvArmStrStmt "free"

/-- An instruction of kind `.alloc` is an `alloca`. -/
theorem alloca_of_strInstKind (i : Inst) (h : strInstKind i = .alloc) :
    ∃ t cw count al sd, i = .alloca t cw count al sd := by
  cases i <;> simp only [strInstKind, reduceCtorEq] at h
  · exact ⟨_, _, _, _, _, rfl⟩
  · rename_i c; split at h <;> cases h

/-- **`StepStrOn .alloc` from the environment arms**: the `alloca` arm is proved
(`ssAt_alloca`); the `malloc`/`free` arms are `EnvAllocStrStmt`. -/
theorem allocStrOf_of_env (hE : EnvAllocStrStmt) : AllocStrOfStmt := by
  intro hH p m f fn hp hc hR hmi hf hty l s1 hi
  refine stepStrSim_of_SSAt fun x x' hx hxx => ?_
  have hA := hH p m f fn hp hc hR hmi hf hty l s1 hi x hx.1 hx.2
  have hk := hx.2
  obtain ⟨x1, x2⟩ := x
  simp only at hk ⊢
  match x1, hk with
  | .exec (.fn fr) st, hk =>
    simp only [strKind] at hk
    split at hk
    · cases hk
    · rename_i fn' hf'
      split at hk
      · cases hk
      · rename_i b hb
        split at hk
        · rename_i i hi'
          obtain ⟨t, cw, count, al, sd, rfl⟩ := alloca_of_strInstKind i hk
          exact ssAt_alloca (x := (_, x2)) hA.alloca hxx rfl hf' hb hi'
        · revert hk; cases b.term <;> simp [strTermKind]
  | .exec (.env e) st, hk =>
    simp only [strKind] at hk
    split at hk
    · cases hk
    · rename_i hx0
      have hx0 : e.exit = none := by simpa using hx0
      split at hk
      · rename_i dc hd
        split at hk
        · rename_i hn
          have h : SS s1.mem.blocks.size (oracleOf6 p m "todo") (· = x2) Eq
              (haveI : Who := Who.main; (envStep {} m e : M StepRes))
              (haveI : Who := Who.main; (envStep {} m e : M StepRes)) := by
            rcases hn with hn | hn
            · exact hE.1 p m f fn hp hc hR hmi hf hty l s1 hi (_, x2) hx.1 hA e st dc rfl hx0 hd hn
            · exact hE.2 p m f fn hp hc hR hmi hf hty l s1 hi (_, x2) hx.1 hA e st dc rfl hx0 hd hn
          letI : Who := Who.main
          rw [mstep_exec]
          refine SS.toAt (P := (· = x2)) ?_ rfl hxx.2.1 hxx.2.2
          refine SS.map (Rv := Eq) _ _ ?_ fun a b (h : a = b) => h ▸ rfl
          exact h
        · cases hk
      · cases hk
  | .call _ _, hk => simp [strKind] at hk
  | .ret _ [], hk => simp [strKind] at hk
  | .ret _ (_ :: _), hk => simp [strKind] at hk


/-- **The `malloc` arm of `.alloc`**: `EnvArmStrStmt "malloc"`, from `MallocStrHyp`'s placement
(`ss_envStep_malloc`); the declaration is the built-in `malloc` with no parameter attributes
(`mallocDecl_of_inF6`). -/
theorem envArmStr_malloc : EnvArmStrStmt "malloc" := by
  intro p m f fn hp hc _ _ _ _ l s1 hi x hR hA e st dc hx1 hx hd hn
  obtain ⟨hb, hpa⟩ := mallocDecl_of_inF6 hp hc hd hn
  letI : Who := Who.main
  exact ss_envStep_malloc m e dc x.2 hx hd hb hpa (fun hst w hw hmax hok =>
    hA.malloc e st dc hx1 hx hst hd hn w hw hmax hok) (errno_offSb_reach hp hc hi hR)

/-- **`StepStrOn .alloc` from the `free` arm**: the `alloca` and `malloc` arms are proved. -/
theorem allocStrOf_of_free (hF : EnvArmStrStmt "free") : AllocStrOfStmt :=
  allocStrOf_of_env ⟨envArmStr_malloc, hF⟩

end Equiv.Whole.ArgvStrEq
