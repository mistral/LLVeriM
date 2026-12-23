import FVM.Libraries.Concurrency.Pool.Project

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Project`

A two-thread program over a memory that keeps a log of its writes beside the values (`q`), and the
same program over the values alone (`p`). The memory has two cells; main spawns a child, writes
cell `0`, and joins the child; the child writes cell `1` and finishes. Each step of `q` does what
`p`'s does and appends the write it makes to the log, and `q`'s hook reports what the log gained
(`extLog`), so `q`'s runs log memory events and `p`'s log none.

* `proj`: the projections, the first component of the memory and of the language state (the
  memory itself), agree with the programs (`Prog.Proj`);
* `stepProj`: every step of `q`, projected, is `p`'s step (`Prog.StepProj`);
* `write_evs_q`, `write_evs_p`, `write_skel`: main's write, from the start after the spawn, logs the
  write in `q` and nothing in `p`; the events other than memory events agree (`skel`);
* `toy_transport`: every judged run of `q` from its start, under the judgement with every reading
  whose filters keep every event that is not a memory event, is a judged run of `p` from the
  projected start (`start_proj`, `Cfg.Proj.init`), at the same oracle, with the same faults and the
  same events other than memory events (`RunJ.proj`).
-/

namespace FVM.Tests.Concurrency.Pool.Project

open FVM FVM.Memory FVM.Concurrency

/-- the values: two cells -/
abbrev Mem := Nat × Nat

/-- a write: the cell and the value -/
abbrev W := Nat × Nat

/-- the values with the log of the writes made so far -/
abbrev LMem := Mem × List W

/-- **The controls**: main before its spawn, before its write (knowing its child), before its join,
after it; the child before its write. -/
inductive Ctl where
  /-- main, about to spawn -/
  | main0
  /-- main, about to write cell `0`, its child `t` -/
  | main1 (t : Tid)
  /-- main, about to join its child `t` -/
  | main2 (t : Tid)
  /-- main, joined -/
  | main3
  /-- the child, about to write cell `1` -/
  | child

/-- cell `x` of the values set to `v` -/
def setCell (m : Mem) (x v : Nat) : Mem := if x = 0 then (v, m.2) else (m.1, v)

/-- a step that ends at `nx` of the state before it, the state changed by `f`, with no event -/
def stepOf {σ μ : Type} (f : σ → σ) (nx : σ → Next σ μ Ctl Nat) :
    SemM Empty σ Empty (Next σ μ Ctl Nat) :=
  fun _ s => .ret [] (.ok (nx s), f s)

/-- **`p`'s step**: main spawns the child, writes `1` to cell `0`, joins the child, finishes; the
child writes `2` to cell `1` and finishes. -/
def stepP (_ : Tid) : Ctl → SemM Empty Mem Empty (Next Mem Mem Ctl Nat)
  | .main0 => stepOf id fun s => .spawn .child s .main1
  | .main1 t => stepOf (setCell · 0 1) fun _ => .cont (.main2 t)
  | .main2 t => stepOf id fun _ => .block (.join t fun _ => .main3)
  | .main3 => stepOf id fun _ => .done 0
  | .child => stepOf (setCell · 1 2) fun _ => .done 0

/-- the write a step logs: `x := v`, appended to the log -/
def logW (s : LMem) (x v : Nat) : LMem := (setCell s.1 x v, s.2 ++ [(x, v)])

/-- **`q`'s step**: `p`'s, on the first component, the write appended to the log. -/
def stepQ (_ : Tid) : Ctl → SemM Empty LMem Empty (Next LMem LMem Ctl Nat)
  | .main0 => stepOf id fun s => .spawn .child s .main1
  | .main1 t => stepOf (logW · 0 1) fun _ => .cont (.main2 t)
  | .main2 t => stepOf id fun _ => .block (.join t fun _ => .main3)
  | .main3 => stepOf id fun _ => .done 0
  | .child => stepOf (logW · 1 2) fun _ => .done 0

/-- **What the log gained**: the writes appended over a step. -/
def extLog (m m' : LMem) : List W := m'.2.drop m.2.length

/-- **The program over the values.** -/
def p : Prog Mem Mem Empty Empty Ctl Nat W where
  L := Lens.self Mem
  step := stepP

/-- **The program over the values with the log**, its hook reading the log. -/
def q : Prog LMem LMem Empty Empty Ctl Nat W where
  L := Lens.self LMem
  step := stepQ
  ext := extLog

/-- the projection of the language state and of the memory: the values -/
abbrev π : LMem → Mem := Prod.fst

/-- **The projections agree with the programs.** -/
theorem proj : q.Proj p π π where
  get _ := rfl
  set _ _ := rfl
  kind := rfl
  poolKinds := rfl

/-- **Every step of `q`, projected, is `p`'s step.** -/
theorem stepProj (i : Tid) (c : Ctl) (o : Orc) (s : LMem) : q.StepProj p π π i c o s := by
  intro l r s' h
  cases c <;>
    simp only [q, p, stepQ, stepP, SemM.run] at h ⊢ <;>
    obtain ⟨rfl, rfl, rfl⟩ := h
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, _, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

/-! ## One run, both ways -/

/-- the events a move logs, if it ends -/
def evsOf {σ μ : Type} : Option (MoveT σ μ Empty Empty Ctl Nat W) → List (Ev Empty W)
  | some (.ret l _) => l
  | _ => []

/-- the configuration a move reaches, the given one if it does not end -/
def cfgOf {σ μ : Type} (k : Cfg σ μ Empty Ctl Nat) :
    Option (MoveT σ μ Empty Empty Ctl Nat W) → Cfg σ μ Empty Ctl Nat
  | some (.ret _ (_, k')) => k'
  | _ => k

/-- a pool oracle; the steps read none -/
def po : POrc := POrc.ofList (fun _ => ([], [])) []

/-- `q`'s start: both cells `0`, an empty log -/
def k0q : Cfg LMem LMem Empty Ctl Nat := Cfg.init ((0, 0), []) ((0, 0), []) .main0

/-- `p`'s start: both cells `0` -/
def k0p : Cfg Mem Mem Empty Ctl Nat := Cfg.init (0, 0) (0, 0) .main0

/-- `q` after main's spawn -/
def k1q : Cfg LMem LMem Empty Ctl Nat := cfgOf k0q (move q po k0q .root)

/-- `p` after main's spawn -/
def k1p : Cfg Mem Mem Empty Ctl Nat := cfgOf k0p (move p po k0p .root)

/-- **The spawn logs the same event in both.** -/
theorem spawn_evs : evsOf (move q po k0q .root) = evsOf (move p po k0p .root) := rfl

/-- **Main's write logs the write in `q`** -/
theorem write_evs_q : evsOf (move q po k1q .root) = [(.root, .mem (0, 1))] := rfl

/-- **and nothing in `p`** -/
theorem write_evs_p : evsOf (move p po k1p .root) = [] := rfl

/-- **The events other than memory events agree.** -/
theorem write_skel :
    skel (N := Empty) (evsOf (move q po k1q .root)) = skel (evsOf (move p po k1p .root)) := rfl

/-! ## Every run, transported -/

/-- **The starts correspond** (`Cfg.Proj.init`). -/
theorem start_proj : Cfg.Proj π π k0q k0p := Cfg.Proj.init _ _ _

/-- **Every judged run of `q` from its start is a judged run of `p` from the projected start**,
at the same oracle, with the same faults and the same events other than memory events
(`RunJ.proj`): every step of `q` projects (`stepProj`). -/
theorem toy_transport {keep drop : Ev Empty W → Bool} {keep' drop' : Ev Empty W → Bool}
    (hkeep : ∀ e, e.2.isMem = false → keep e = true)
    (hdrop : ∀ e, e.2.isMem = false → drop e = true) {o : POrc} {L : List (Ev Empty W)}
    {A : List (Tid × Fault Empty)} (h : RunJ (Judge.ubAlways keep drop q o) q o k0q L A) :
    ∃ L₀, RunJ (Judge.ubAlways keep' drop' p o) p o k0p L₀ A ∧ skel (N := Empty) L₀ = skel L :=
  RunJ.proj proj hkeep hdrop start_proj h fun _ _ _ i _ c _ _ _ _ _ _ _ _ _ _ _ =>
    stepProj i c _ _

end FVM.Tests.Concurrency.Pool.Project
