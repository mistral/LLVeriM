import FVM.Libraries.Concurrency.Pool.Keyed
import FVM.Tests.Concurrency.Pool.Replay

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Keyed`: memory read at keys, re-labelled oracles

`progK` reads its memory at the keys its events name, and its check fails on the memory without an
event (`Prog.KeyBlind`); `progD` draws a choice from a part no event names, again at another oracle
(`Prog.KeyRelabel`, not `Prog.KeyBlind`). `progT` (`FVM.Tests.Concurrency.Pool.Replay`) draws
such a choice at its thread's own counter (`Prog.TickLocal`), so it assembles, and it faults: its
re-ordered run is reported at a re-labelled oracle (`reports_relabel_T`, through
`PostUB.Reports.of_relabelOn`) and at no run of its own oracle (`not_reports_poT`). `progB` blocks on a
predicate that is not constant from one control, which its runs never reach: it draws its choices
again on the others only (`Prog.KeyRelabelOn`, `keyRelabelOn_B`, `reports_relabelOn_B`).
-/

namespace FVM.Tests.Concurrency.Pool.Keyed

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Concurrency.Pool.Replay

/-! ## A program that reads the memory at the keys its events name

`progK`: the memory is a counter per key; `bump κ` emits the key and the counter's value it reads
and increments it; `chk κ` emits the key when its counter is `0` and fails otherwise, emitting
nothing: **a fault that depends on the memory**. It reads the memory, so it is not blind
(`not_blind_K`), but a step that succeeds only at the key its event names, and a step that fails
reads it through the counters (`keyBlind_K`, `Prog.KeyBlind`). Its moves that bump different keys
in different threads commute: the moves before the main thread's fault re-ordered, keeping each
thread's and each key's order, then the fault, are a run that ends at that fault (`keyClosed`).
The fault stays last: with the child's bump of key `1` after it, the main thread's check of key `1`
succeeds (`chk_passes_U`), though the fault names no key. Two bumps of one key do not commute (each
reads the other's count), and the keyed re-ordering keeps their order (`not_swap_sameKey`).
`progD`'s step draws a bit from its oracle and the counter of key `99`, which no event names: not
`KeyBlind`, but `KeyRelabel` (the bit is drawn again at another oracle). -/

/-- Instructions: bump a key's counter, check that it is zero, spawn, fail (undefined
behaviour). -/
inductive KIns where
  /-- emit `κ` with its counter, and increment it -/
  | bump (κ : Nat)
  /-- emit `κ` if its counter is `0`; otherwise fail (undefined behaviour), emitting nothing -/
  | chk (κ : Nat)
  /-- spawn a thread running `code` -/
  | spawn (code : List KIns)
  /-- fail: undefined behaviour -/
  | fail

/-- One instruction's events, end and memory. -/
def kres (m : KMem) :
    List KIns → List (Nat × Nat) × Except Bool (Next KMem KMem (List KIns) Nat) × KMem
  | [] => ([], .ok (.done 0), m)
  | .bump κ :: c => ([(κ, m κ)], .ok (.cont c), fun x => if x = κ then m κ + 1 else m x)
  | .chk κ :: c => if m κ = 0 then ([(κ, 0)], .ok (.cont c), m) else ([], .error true, m)
  | .spawn code :: c => ([], .ok (.spawn code m fun _ => c), m)
  | .fail :: _ => ([], .error true, m)

/-- The program: the thread's state is the memory. -/
def progK : Prog KMem KMem Bool (Nat × Nat) (List KIns) Nat Empty where
  L := Lens.self KMem
  step _ c := fun _ => ExceptT.mk fun s => T.ret (kres s c).1 ((kres s c).2.1, (kres s c).2.2)
  kind e := if e then .ub else .trap

theorem run_stepK (i : Tid) (c : List KIns) (o : Orc) (s : KMem) :
    (progK.step i c).run o s = T.ret (kres s c).1 ((kres s c).2.1, (kres s c).2.2) := rfl

theorem run_stepK' (i : Tid) (c : List KIns) (o : Orc) (m s : KMem) :
    (progK.step i c).run o (progK.L.set m s) =
      T.ret (kres m c).1 ((kres m c).2.1, (kres m c).2.2) :=
  rfl

theorem getK (m : KMem) : progK.L.get m = m := rfl

/-- The keys an event names: the key it emits. -/
def ekeyK (e : Nat × Nat) (κ : Nat) : Bool := e.1 == κ

/-- A bump names its key. -/
theorem named_bump {m : KMem} {κ : Nat} {c : List KIns} :
    Named ekeyK (fun (a : Empty) _ => a.elim) (kres m (.bump κ :: c)).1 [] κ :=
  .inl ⟨(κ, m κ), by simp [kres], by simp [ekeyK]⟩

/-- A check that passes names its key. -/
theorem named_chk {m : KMem} {κ : Nat} {c : List KIns} (h0 : m κ = 0) :
    Named ekeyK (fun (a : Empty) _ => a.elim) (kres m (.chk κ :: c)).1 [] κ :=
  .inl ⟨(κ, 0), by simp [kres, h0], by simp [ekeyK]⟩

/-- A bump names only its key, so does a check that passes; the other instructions name none. -/
theorem named_kres {m : KMem} {c : List KIns} {κ : Nat}
    (h : Named ekeyK (fun (a : Empty) _ => a.elim) (kres m c).1 [] κ) :
    ∃ c', c = .bump κ :: c' ∨ (c = .chk κ :: c' ∧ m κ = 0) := by
  rcases h with ⟨e, he, hek⟩ | ⟨a, _, _⟩
  · rcases c with _ | ⟨_ | _ | _ | _, c⟩
    · simp [kres] at he
    · rename_i κ'
      simp only [kres, List.mem_singleton] at he
      subst he
      simp only [ekeyK, beq_iff_eq] at hek
      exact ⟨c, .inl (by rw [hek])⟩
    · rename_i κ'
      by_cases h0 : m κ' = 0
      · simp only [kres, h0, ↓reduceIte, List.mem_singleton] at he
        subst he
        simp only [ekeyK, beq_iff_eq] at hek
        subst hek
        exact ⟨c, .inr ⟨rfl, h0⟩⟩
      · simp [kres, h0] at he
    · simp [kres] at he
    · simp [kres] at he
  · exact a.elim

/-- **`progK` reads the memory only at the key its event names when a step succeeds, and through
the counters when it fails.** -/
theorem keyBlind_K : progK.KeyBlind ekeyK (fun a _ => a.elim) (fun m κ => m κ) where
  step i c o s m m' l nx s₁ h hv := by
    rw [run_stepK'] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, hnx, rfl⟩ := h
    change ∀ κ, Named ekeyK _ (kres m c).1 [] κ → m κ = m' κ at hv
    refine ⟨(kres m' c).2.1, (kres m' c).2.2, ?_, ?_, fun _ => rfl, rfl, ?_⟩
    · rw [run_stepK']
      rcases c with _ | ⟨_ | _ | _ | _, c⟩
      · rfl
      · rename_i κ
        simp [kres, hv κ named_bump]
      · rename_i κ
        by_cases h0 : m κ = 0
        · have h0' : m' κ = 0 := (hv κ (named_chk h0)).symm.trans h0
          simp [kres, h0, h0']
        · simp [kres, h0] at hnx
      · rfl
      · simp [kres] at hnx
    · rcases c with _ | ⟨_ | _ | _ | _, c⟩
      · rw [← hnx]; exact .ok (.done 0)
      · rw [← hnx]; exact .ok (.cont c)
      · rename_i κ
        by_cases h0 : m κ = 0
        · have h0' : m' κ = 0 := (hv κ (named_chk h0)).symm.trans h0
          simp only [kres, h0, h0', ↓reduceIte] at hnx ⊢
          rw [← hnx]; exact .ok (.cont c)
        · simp [kres, h0] at hnx
      · rename_i code; rw [← hnx]; exact .ok (.spawn code _ (fun m₀ => rfl))
      · simp [kres] at hnx
    · intro κ hκ
      change Named ekeyK _ (kres m c).1 [] κ at hκ
      obtain ⟨c', rfl | ⟨rfl, h0⟩⟩ := named_kres hκ
      · simp only [getK, kres, ↓reduceIte, hv κ named_bump]
      · have h0' : m' κ = 0 := (hv κ (named_chk h0)).symm.trans h0
        simp [getK, kres, h0, h0']
  fail i c o s m m' l e s₁ h hv := by
    have hm : m = m' := funext hv
    subst hm
    exact ⟨s₁, h, fun _ => rfl, rfl⟩
  frame i c o s m l nx s₁ h κ hκ := by
    rw [run_stepK'] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    change ¬ Named ekeyK _ (kres m c).1 [] κ at hκ
    rw [getK]
    rcases c with _ | ⟨_ | _ | _ | _, c⟩
    · rfl
    · rename_i κ'
      have hne : κ ≠ κ' := fun he => hκ (he ▸ named_bump)
      simp [kres, hne]
    · rename_i κ'
      by_cases h0 : m κ' = 0 <;> simp [kres, h0]
    · rfl
    · rfl
  cond i c o s l q c' s₁ h := by
    rw [run_stepK] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, h, -⟩ := h
    rcases c with _ | ⟨_ | κ | _ | _, c⟩
    · simp [kres] at h
    · simp [kres] at h
    · by_cases h0 : s κ = 0 <;> simp [kres, h0] at h
    · simp [kres] at h
    · simp [kres] at h

/-- **`progK` is not blind**: a bump emits the count it reads. -/
theorem not_blind_K : ¬ progK.Blind := fun hB => by
  obtain ⟨r', s₁', h, -⟩ := hB.step .root [.bump 0] Orc.zero (fun _ => 0) (fun _ => 0)
    (fun _ => 1) [(0, 0)] (.ok (.cont [])) (fun x => if x = 0 then 1 else 0) (by
      rw [run_stepK']; simp only [kres])
  rw [run_stepK'] at h
  simp [kres] at h

/-- Thread `i`'s move from `k` at `po`: its events, how it ends, the configuration after it. -/
def mvK (po : POrc) (k : Cfg KMem KMem (Nat × Nat) (List KIns) Nat) (i : Tid) :
    Option (List (Ev (Nat × Nat) Empty) × Option (Fault Bool)) :=
  match move progK po k i with
  | some (.ret l (.ok (), _)) => some (l, none)
  | some (.ret l (.error f, _)) => some (l, some f)
  | _ => none

/-- The configuration after thread `i`'s move from `k`. -/
def nxtK (po : POrc) (k : Cfg KMem KMem (Nat × Nat) (List KIns) Nat) (i : Tid) :
    Cfg KMem KMem (Nat × Nat) (List KIns) Nat :=
  match move progK po k i with
  | some (.ret _ (_, k')) => k'
  | _ => k

theorem moveOkK {po : POrc} {k : Cfg KMem KMem (Nat × Nat) (List KIns) Nat} {i : Tid}
    {l : List (Ev (Nat × Nat) Empty)} (h : mvK po k i = some (l, none)) :
    MoveOk progK po k i l (nxtK po k i) := by
  unfold mvK at h
  unfold MoveOk nxtK
  split at h
  · rename_i l' k' hm; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    rw [hm]
  · simp at h
  · cases h

theorem moveFaultK {po : POrc} {k : Cfg KMem KMem (Nat × Nat) (List KIns) Nat} {i : Tid}
    {l : List (Ev (Nat × Nat) Empty)} {f : Fault Bool} (h : mvK po k i = some (l, some f)) :
    MoveFault progK po k i l f (nxtK po k i) := by
  unfold mvK at h
  unfold MoveFault nxtK
  split at h
  · simp at h
  · rename_i l' f' k' hm; simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h; cases h; rw [hm]
  · cases h

/-- The oracle: zeros; the scheduler is not read by a move. -/
def poK : POrc := ⟨fun _ => Orc.zero, fun _ => 0⟩

/-- The main thread spawns `[0]` (which bumps key `1`), bumps key `0`, and fails. -/
def kK₀ : Cfg KMem KMem (Nat × Nat) (List KIns) Nat :=
  Cfg.init (fun _ => 0) (fun _ => 0) [.spawn [.bump 1], .bump 0, .fail]

def g1 := nxtK poK kK₀ .root
def g2 := nxtK poK g1 .root
def g3 := nxtK poK g2 [0]

/-- The moves before the fault: the spawn, the main thread's bump of key `0`, the child's bump of
key `1`. -/
def msK : List (Tid × List (Ev (Nat × Nat) Empty)) :=
  [(.root, [([], .spawn [0])]), (.root, [([], .ev (0, 0))]), ([0], [([0], .ev (1, 0))])]

theorem runK : ReachMoves progK poK kK₀ msK g3 := by
  have h1 :=
    moveOkK (po := poK) (k := kK₀) (i := .root) (l := [([], .spawn [0])]) (by decide +kernel)
  have h2 := moveOkK (po := poK) (k := g1) (i := .root) (l := [([], .ev (0, 0))])
    (by decide +kernel)
  have h3 := moveOkK (po := poK) (k := g2) (i := [0]) (l := [([0], .ev (1, 0))]) (by decide +kernel)
  exact ((ReachMoves.refl _ |>.tail h1).tail h2).tail h3

/-- The main thread's fault, emitting nothing. -/
theorem faultK : MoveFault progK poK g3 .root [] (.err true) (nxtK poK g3 .root) :=
  moveFaultK (by decide +kernel)

/-- The child's bump first. -/
def msK' : List (Tid × List (Ev (Nat × Nat) Empty)) :=
  [(.root, [([], .spawn [0])]), ([0], [([0], .ev (1, 0))]), (.root, [([], .ev (0, 0))])]

/-- The two bumps touch no common thread and no common key. -/
theorem sameKey_K : SameProj (keyTouch ekeyK (fun a _ => a.elim)) msK msK' := by
  refine SameProj.swap_apart
    [((Tid.root : Tid), [(([] : Tid), (.spawn [0] : PoolEv (Nat × Nat) Empty))])] [] fun x hx => ?_
  cases x with
  | inl t =>
    cases t with
    | nil => decide
    | cons a t => simp [keyTouch, blockAbout, about, PoolEv.names, Tid.root] at hx
  | inr κ =>
    simp only [keyTouch, keysOf, PoolEv.keys, ekeyK, List.any_cons, List.any_nil, Bool.or_false,
      beq_iff_eq] at hx ⊢
    subst hx; decide

/-- **The re-ordered moves, then the fault, are a run that ends at the main thread's fault.** -/
example : PostUB.FaultRun .stop progK poK kK₀ [([], .spawn [0]), ([0], .ev (1, 0)), ([], .ev (0, 0))]
    .root (.err true) := by
  exact keyClosed keyBlind_K (Cfg.init_waitsOk _ _ _ []) runK faultK msK' sameKey_K

/-- **Two bumps of one key keep their order**: the keyed re-ordering does not swap them. -/
theorem not_swap_sameKey : ¬ SameProj (keyTouch ekeyK (fun (a : Empty) (_ : Nat) => a.elim))
    [((Tid.root : Tid), [(([] : Tid), (.ev (0, 0) : PoolEv (Nat × Nat) Empty))]),
      ([0], [([0], .ev (0, 1))])]
    [([0], [([0], .ev (0, 1))]), (.root, [([], .ev (0, 0))])] := fun h => by
  have := h (.inr 0)
  revert this
  decide

/-- **The closure for `progK`**: every run that ends at its fault, its moves before the fault
re-ordered keeping each thread's and each key's order, then the fault. -/
example {ms : List (Tid × List (Ev (Nat × Nat) Empty))}
    {k k₁ : Cfg KMem KMem (Nat × Nat) (List KIns) Nat} {i : Tid} {l : List (Ev (Nat × Nat) Empty)}
    {f : Fault Bool} (hr : ReachMoves progK poK kK₀ ms k)
    (he : MoveFault progK poK k i l f k₁) (ms' : List (Tid × List (Ev (Nat × Nat) Empty)))
    (hs : SameProj (keyTouch ekeyK (fun a _ => a.elim)) ms ms') :
    PostUB.FaultRun .stop progK poK kK₀ (logOf ms' ++ l) i f :=
  keyClosed keyBlind_K (Cfg.init_waitsOk _ _ _ []) hr he ms' hs

/-- **At re-labelled oracles**: `progK` keeps its oracle, from every control
(`Prog.KeyBlind.keyRelabelOn`). -/
example {ms : List (Tid × List (Ev (Nat × Nat) Empty))}
    {k k₁ : Cfg KMem KMem (Nat × Nat) (List KIns) Nat} {i : Tid} {l : List (Ev (Nat × Nat) Empty)}
    {f : Fault Bool} (hr : ReachMoves progK poK kK₀ ms k)
    (he : MoveFault progK poK k i l f k₁) (ms' : List (Tid × List (Ev (Nat × Nat) Empty)))
    (hs : SameProj (keyTouch ekeyK (fun a _ => a.elim)) ms ms') :
    ∃ (t t₁ : Cfg KMem KMem (Nat × Nat) (List KIns) Nat) (po' : POrc),
      MultiRuns progK kK₀ ms' t ∧ MoveFault progK po' t i l f t₁ :=
  relClosedOn keyBlind_K.keyRelabelOn (Cfg.ctlOk_true _) (Cfg.init_waitsOk _ _ _ []) hr he ms' hs

/-! ### A fault that depends on the memory -/

/-- The main thread spawns `[0]` (which bumps key `1`), bumps key `2`, and checks key `1`. -/
def kU₀ : Cfg KMem KMem (Nat × Nat) (List KIns) Nat :=
  Cfg.init (fun _ => 0) (fun _ => 0) [.spawn [.bump 1], .bump 2, .chk 1]

def u1 := nxtK poK kU₀ .root
def u2 := nxtK poK u1 .root
def u3 := nxtK poK u2 [0]

/-- The moves before the fault: the spawn, the main thread's bump of key `2`, the child's bump of
key `1`. -/
def msU : List (Tid × List (Ev (Nat × Nat) Empty)) :=
  [(.root, [([], .spawn [0])]), (.root, [([], .ev (2, 0))]), ([0], [([0], .ev (1, 0))])]

theorem runU : ReachMoves progK poK kU₀ msU u3 := by
  have h1 :=
    moveOkK (po := poK) (k := kU₀) (i := .root) (l := [([], .spawn [0])]) (by decide +kernel)
  have h2 := moveOkK (po := poK) (k := u1) (i := .root) (l := [([], .ev (2, 0))])
    (by decide +kernel)
  have h3 := moveOkK (po := poK) (k := u2) (i := [0]) (l := [([0], .ev (1, 0))]) (by decide +kernel)
  exact ((ReachMoves.refl _ |>.tail h1).tail h2).tail h3

/-- **The check of key `1` fails after the child's bump**, emitting nothing: its fault names no
key. -/
theorem faultU : MoveFault progK poK u3 .root [] (.err true) (nxtK poK u3 .root) :=
  moveFaultK (by decide +kernel)

/-- **Without the child's bump before it, the check passes**: from the configuration after the
main thread's spawn and bump, the check emits key `1`. The fault depends on the memory at a key it
does not name, so it is replayed last, after every move before it. -/
theorem chk_passes_U : mvK poK u2 .root = some ([([], .ev (1, 0))], none) := by decide +kernel

/-- The child's bump first. -/
def msU' : List (Tid × List (Ev (Nat × Nat) Empty)) :=
  [(.root, [([], .spawn [0])]), ([0], [([0], .ev (1, 0))]), (.root, [([], .ev (2, 0))])]

theorem sameKey_U : SameProj (keyTouch ekeyK (fun a _ => a.elim)) msU msU' := by
  refine SameProj.swap_apart
    [((Tid.root : Tid), [(([] : Tid), (.spawn [0] : PoolEv (Nat × Nat) Empty))])] [] fun x hx => ?_
  cases x with
  | inl t =>
    cases t with
    | nil => decide
    | cons a t => simp [keyTouch, blockAbout, about, PoolEv.names, Tid.root] at hx
  | inr κ =>
    simp only [keyTouch, keysOf, PoolEv.keys, ekeyK, List.any_cons, List.any_nil, Bool.or_false,
      beq_iff_eq] at hx ⊢
    subst hx; decide

/-- **The re-ordered moves, then the check, are a run that ends at the check's fault.** -/
theorem faultRun_U' : PostUB.FaultRun .stop progK poK kU₀
    [([], .spawn [0]), ([0], .ev (1, 0)), ([], .ev (2, 0))] .root (.err true) := by
  exact keyClosed keyBlind_K (Cfg.init_waitsOk _ _ _ []) runU faultU msU' sameKey_U

/-- **A report by truncation carries over** (`PostUB.Reports.of_keyBlocks`, with each run's own order):
the check's fault is reported on every model that accepts its log. -/
example : PostUB.Reports (ε := Bool) .stop (fun _ => True) progK poK kU₀ :=
  PostUB.Reports.of_keyBlocks (Mdl := fun _ => True) keyBlind_K (Cfg.init_waitsOk _ _ _ [])
    (fun ms _ _ hm => ⟨ms, fun _ => rfl, hm⟩)
    ⟨_, .root, .err true, rfl, faultRun_U', trivial⟩

/-! ### A choice drawn from a part no event names -/

/-- `progD`: a step emits key `0` with a bit drawn from its oracle's first answer plus the counter
of key `99`, then finishes. -/
def progD : Prog KMem KMem Bool (Nat × Nat) Unit Nat Empty where
  L := Lens.self KMem
  step _ _ := fun o => ExceptT.mk fun s => T.ret [(0, (o.int 0 + s 99) % 2)] (.ok (.done 0), s)

theorem run_stepD (i : Tid) (c : Unit) (o : Orc) (m s : KMem) :
    (progD.step i c).run o (progD.L.set m s) =
      T.ret [(0, (o.int 0 + m 99) % 2)] (.ok (.done 0), m) :=
  rfl

/-- **`progD` draws its bit again at another oracle**: from any memory, the answer shifted by the
two counters of key `99`. -/
theorem keyRelabel_D : progD.KeyRelabel ekeyK (fun a _ => a.elim) (fun m κ => m κ) where
  step i c o s m m' l nx s₁ h hv := by
    rw [run_stepD] at h
    simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨⟨fun _ => o.int 0 + m 99 + m' 99, o.env⟩, .ok (.done 0), m', ?_,
      Prog.REqv.refl _ _, fun _ => rfl, rfl, fun κ hκ => hv κ hκ⟩
    rw [run_stepD]
    congr 3
    show (o.int 0 + m 99 + m' 99 + m' 99) % 2 = (o.int 0 + m 99) % 2
    omega
  fail i c o s m m' l e s₁ h _ := by
    rw [run_stepD] at h
    simp at h
  frame _ _ _ _ m _ _ _ h _ _ := by
    rw [run_stepD] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    rfl
  cond i c o s l q c' s₁ h := by
    have : (progD.step i c).run o s = T.ret [(0, (o.int 0 + s 99) % 2)] (.ok (.done 0), s) := rfl
    rw [this] at h
    simp at h

/-- **But it does not draw it again at the same oracle**: the counter of key `99`, which its event
does not name, changes the bit. -/
theorem not_keyBlind_D : ¬ progD.KeyBlind ekeyK (fun a _ => a.elim) (fun m κ => m κ) := fun hK => by
  obtain ⟨r', s₁', h, -⟩ := hK.step .root () Orc.zero (fun _ => 0)
    (fun x => if x = 99 then 1 else 0) (fun _ => 0) [(0, 1)] (.done 0)
    (fun x => if x = 99 then 1 else 0) (by rw [run_stepD]; rfl) (by
      rintro κ (⟨e, he, hek⟩ | ⟨a, _, _⟩)
      · simp only [List.mem_singleton] at he; subst he
        simp only [ekeyK, beq_iff_eq] at hek; subst hek; rfl
      · exact a.elim)
  rw [run_stepD] at h
  simp [Orc.zero] at h

/-! ### A choice drawn at the thread's own counter, reported at a re-labelled oracle

`progT` (`FVM.Tests.Concurrency.Pool.Replay`) reads its oracle at its own counter
(`tickLocal_T`), so it assembles (`Prog.TickLocal.assembles`), and it draws its bit again at
another oracle (`keyRelabelOn_T`). At `poT` (zeros), the run that draws before the child's bump
draws `0` (`faultRun_T`). Its re-ordering with the bump first keeps each thread's and each key's
order (`sameKey_T`), but at `poT` the draw then reads the bumped count and draws `1`
(`draw_after_bump`). `PostUB.Reports.of_relabelOn` reports the re-ordered log at another oracle
(`reports_relabel_T`); at `poT` no run has it (`not_reports_poT`). -/

/-- **`progT` draws its bit again at another oracle**, from every control: from any memory, the
answer at the counter shifted by the two counts of key `99`. -/
theorem keyRelabelOn_T :
    progT.KeyRelabelOn ekeyK (fun a _ => a.elim) (fun m κ => m κ) fun _ => True where
  step i c o s m m' l nx s₁ _ h hv := by
    rw [run_stepT'] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, hnx, rfl⟩ := h
    rcases c with _ | ⟨κ | κ | code | _, c⟩
    · refine ⟨o, .ok (.done 0), (m', s.2), rfl, ?_, fun _ => rfl, rfl, fun κ hκ => hv κ hκ⟩
      rw [← hnx]; exact Prog.REqv.refl _ _
    · have e : (o.int s.2 + m 99 + m' 99 + m' 99) % 2 = (o.int s.2 + m 99) % 2 := by omega
      refine ⟨⟨fun _ => o.int s.2 + m 99 + m' 99, o.env⟩, .ok (.cont c), (m', s.2 + 1), ?_, ?_,
        fun _ => rfl, rfl, fun κ hκ => hv κ hκ⟩
      · show T.ret [(κ, (o.int s.2 + m 99 + m' 99 + m' 99) % 2)]
            (Except.ok (Next.cont c), (m', s.2 + 1)) =
          T.ret [(κ, (o.int s.2 + m 99) % 2)] (Except.ok (Next.cont c), (m', s.2 + 1))
        rw [e]
      · rw [← hnx]; exact Prog.REqv.refl _ _
    · have hκ : m κ = m' κ := hv κ (.inl ⟨(κ, m κ), by simp [tres], by simp [ekeyK]⟩)
      refine ⟨o, .ok (.cont c), (fun x => if x = κ then m' κ + 1 else m' x, s.2), ?_, ?_,
        fun _ => rfl, rfl, fun κ' hκ' => ?_⟩
      · show T.ret [(κ, m' κ)]
            (Except.ok (Next.cont c), (fun x => if x = κ then m' κ + 1 else m' x, s.2)) =
          T.ret [(κ, m κ)]
            (Except.ok (Next.cont c), (fun x => if x = κ then m' κ + 1 else m' x, s.2))
        rw [hκ]
      · rw [← hnx]; exact Prog.REqv.refl _ _
      · show (if κ' = κ then m κ + 1 else m κ') = (if κ' = κ then m' κ + 1 else m' κ')
        rw [hκ, hv κ' hκ']
    · refine ⟨o, .ok (.spawn code (m', 0) fun _ => c), (m', s.2), rfl, ?_, fun _ => rfl, rfl,
        fun κ hκ => hv κ hκ⟩
      rw [← hnx]; exact .ok (.spawn code _ fun _ => rfl)
    · simp [tres] at hnx
  fail i c o s m m' l e s₁ _ h hv := by
    have hm : m = m' := funext hv
    subst hm
    exact ⟨o, s₁, h, fun _ => rfl, rfl⟩
  frame i c o s m l nx s₁ _ h κ hκ := by
    rw [run_stepT'] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, hnx, rfl⟩ := h
    rcases c with _ | ⟨κ' | κ' | code | _, c⟩
    · rfl
    · rfl
    · have hne : κ ≠ κ' := fun he => hκ (.inl ⟨(κ', m κ'), by simp [tres], by simp [ekeyK, he]⟩)
      show (if κ = κ' then m κ' + 1 else m κ) = m κ
      rw [ite_eq_right hne]
    · rfl
    · simp [tres] at hnx
  cond i c o s l q c' s₁ _ h := by
    rw [run_stepT] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, h, -⟩ := h
    rcases c with _ | ⟨_ | _ | _ | _, c⟩ <;> simp [tres] at h
  close _ _ _ _ _ nx _ _ _ := Next.ctlOk_true nx

/-- The re-ordering: the child's bump before the main thread's draw. -/
def msT' : List (Tid × List (Ev (Nat × Nat) Empty)) :=
  [(.root, [([], .spawn [0])]), ([0], [([0], .ev (99, 0))]), (.root, [([], .ev (1, 0))])]

/-- The draw and the bump touch no common thread and no common key: the draw does not name key
`99`, which it reads. -/
theorem sameKey_T : SameProj (keyTouch ekeyK (fun a _ => a.elim)) msT msT' := by
  refine SameProj.swap_apart
    [((Tid.root : Tid), [(([] : Tid), (.spawn [0] : PoolEv (Nat × Nat) Empty))])] [] fun x hx => ?_
  cases x with
  | inl t =>
    cases t with
    | nil => decide
    | cons a t => simp [keyTouch, blockAbout, about, PoolEv.names, Tid.root] at hx
  | inr κ =>
    simp only [keyTouch, keysOf, PoolEv.keys, ekeyK, List.any_cons, List.any_nil, Bool.or_false,
      beq_iff_eq] at hx ⊢
    subst hx; decide

/-- **At `poT`, the draw after the bump draws `1`**: the re-ordered moves are not a run at `poT`
with the same events. -/
theorem draw_after_bump : mvT poT (nxtT poT v1 [0]) .root = some ([([], .ev (1, 1))], none) := by
  decide +kernel

/-- The model that accepts the run's log only. -/
def mdlT : RunModel (Ev (Nat × Nat) Empty) := fun r => r = .fin (logOf (msT ++ [mvF]))

/-- The model that accepts the re-ordered log only. -/
def mdlT' : RunModel (Ev (Nat × Nat) Empty) := fun r => r = .fin (logOf (msT' ++ [mvF]))

/-- **Every run that ends at its first fault with the run's log has the run's moves**, one event
each, so the re-ordering `msT'` of its moves before the fault is accepted by `mdlT'`. -/
theorem hM_T : ∀ ms mv, StopMoves progT poT kT₀ (ms ++ [mv]) → mdlT (.fin (logOf (ms ++ [mv]))) →
    ∃ ms', SameProj (keyTouch ekeyK (fun a _ => a.elim)) ms ms' ∧
      mdlT' (.fin (logOf (ms' ++ [mv]))) := by
  rintro ms mv ⟨ms₀, k, k', i, l, f, hr, -, he, heq⟩ hm
  obtain ⟨hk, hone⟩ := reachT_one hr
  obtain ⟨x, hx⟩ := moveFaultT_one hk he
  have hall : ∀ mv' ∈ ms ++ [mv], ∃ x, mv'.2 = [(mv'.1, x)] := by
    rw [heq]
    intro mv' hm'
    rcases List.mem_append.mp hm' with hm' | hm'
    · exact hone mv' hm'
    · rw [List.mem_singleton.mp hm']; exact ⟨x, hx⟩
  have e := eq_single hall
  simp only [mdlT, Run.fin.injEq] at hm
  rw [hm] at e
  obtain ⟨rfl, hmv⟩ := List.append_inj' (s₂ := msT) (t₂ := [mvF]) e rfl
  obtain rfl := List.singleton_inj.mp hmv
  exact ⟨msT', sameKey_T, rfl⟩

/-- **The re-ordered log is reported at a re-labelled oracle** (`PostUB.Reports.of_relabelOn`): `progT`
draws its bit again (`keyRelabelOn_T`) and assembles (`tickLocal_T`, `Prog.TickLocal.assembles`). -/
theorem reports_relabel_T : ∃ po', PostUB.Reports (ε := Bool) .stop mdlT' progT po' kT₀ :=
  PostUB.Reports.of_relabelOn keyRelabelOn_T (Cfg.ctlOk_true kT₀) (Cfg.init_waitsOk _ _ _ [])
    (tickLocal_T.assembles kT₀) hM_T ⟨_, .root, .err true, rfl, faultRun_T, rfl⟩

/-- A run's last move. -/
private theorem reachMoves_snoc {σ μ ε E C R M : Type} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {L ms : List (Tid × List (Ev E M))} {mv : Tid × List (Ev E M)}
    (h : ReachMoves p po k₀ L k) (hL : L = ms ++ [mv]) :
    ∃ k₁, ReachMoves p po k₀ ms k₁ ∧ MoveOk p po k₁ mv.1 mv.2 k := by
  cases h with
  | refl => simp at hL
  | tail h hs =>
    obtain ⟨rfl, hmv⟩ := List.append_inj' hL rfl
    obtain rfl := List.singleton_inj.mp hmv
    exact ⟨_, h, hs⟩

/-- A run without moves stays where it starts. -/
private theorem reachMoves_nil {σ μ ε E C R M : Type} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {L : List (Tid × List (Ev E M))} (h : ReachMoves p po k₀ L k)
    (hL : L = []) : k = k₀ := by
  cases h with
  | refl => rfl
  | tail => simp at hL

/-- A move is the one `mvT` and `nxtT` compute. -/
theorem moveOkT_det {po : POrc} {k k' : CfgT} {i : Tid} {l : List (Ev (Nat × Nat) Empty)}
    (h : MoveOk progT po k i l k') : mvT po k i = some (l, none) ∧ nxtT po k i = k' := by
  unfold mvT nxtT
  rw [show move progT po k i = _ from h]
  exact ⟨rfl, rfl⟩

/-- **At `poT` no run has the re-ordered log**: its moves would be `msT'`, one event each, and at
`poT` the draw after the bump draws `1` (`draw_after_bump`). The re-labelled oracle of
`reports_relabel_T` is needed. -/
theorem not_reports_poT : ¬ PostUB.Reports (ε := Bool) .stop mdlT' progT poT kT₀ := by
  rintro ⟨L, i, f, -, ⟨l, k, l', k', hr, he, rfl⟩, hm⟩
  obtain ⟨ms, hms, rfl⟩ := hr.moves
  obtain ⟨hk, hone⟩ := reachT_one hms
  obtain ⟨x, hx⟩ := moveFaultT_one hk he
  have hall : ∀ mv' ∈ ms ++ [(i, l')], ∃ x, mv'.2 = [(mv'.1, x)] := by
    intro mv' hm'
    rcases List.mem_append.mp hm' with hm' | hm'
    · exact hone mv' hm'
    · rw [List.mem_singleton.mp hm']; exact ⟨x, hx⟩
  have e := eq_single hall
  simp only [mdlT', Run.fin.injEq] at hm
  have e2 : logOf (ms ++ [(i, l')]) = logOf (msT' ++ [mvF]) := by simpa using hm
  rw [e2] at e
  obtain ⟨rfl, -⟩ := List.append_inj' (s₂ := msT') (t₂ := [mvF]) e rfl
  obtain ⟨k₂, h₂, hs₃⟩ := reachMoves_snoc hms
    (ms := [(.root, [([], .spawn [0])]), ([0], [([0], .ev (99, 0))])])
    (mv := (.root, [([], .ev (1, 0))])) rfl
  obtain ⟨k₁, h₁, hs₂⟩ := reachMoves_snoc h₂ (ms := [(.root, [([], .spawn [0])])])
    (mv := ([0], [([0], .ev (99, 0))])) rfl
  obtain ⟨k₀, h₀, hs₁⟩ := reachMoves_snoc h₁ (ms := []) (mv := (.root, [([], .spawn [0])])) rfl
  obtain rfl := reachMoves_nil h₀ rfl
  obtain ⟨-, rfl⟩ := moveOkT_det hs₁
  obtain ⟨-, rfl⟩ := moveOkT_det hs₂
  have h3 := (moveOkT_det hs₃).1
  rw [show nxtT poT kT₀ .root = v1 from rfl, draw_after_bump] at h3
  simp at h3

/-! ### Choices drawn again on the controls a predicate admits

`progB`: two controls. `false` emits key `5` and fails (undefined behaviour); `true` blocks until
the count at key `99` is `0`, a predicate that is not constant, so the program does not draw its
choices again from every control (`Prog.KeyRelabel` is false of it, `not_keyRelabel_B`). From the
controls other than `true`, which no step reaches, it draws its choices again (`keyRelabelOn_B`):
its run from `kB₀` ends at the main thread's fault (`reports_B`), and the report is one at a
re-labelled oracle (`reports_relabelOn_B`, through `PostUB.Reports.of_relabelOn`). `progT`'s re-labelled
report goes through `PostUB.Reports.of_relabel_ticksOn` too, every control admitted. -/

/-- One control's events, end and state: `true` blocks until the count at key `99` is `0`;
`false` emits key `5` and fails. -/
def bres (m : KMem) : Bool → List (Nat × Nat) × Except Bool (Next KMem KMem Bool Nat) × KMem
  | true => ([], .ok (.block (.cond (fun m => m 99 == 0) true)), m)
  | false => ([(5, 0)], .error true, m)

/-- The program: the thread's state is the memory. -/
def progB : Prog KMem KMem Bool (Nat × Nat) Bool Nat Empty where
  L := Lens.self KMem
  step _ c := fun _ => ExceptT.mk fun s => T.ret (bres s c).1 ((bres s c).2.1, (bres s c).2.2)
  kind e := if e then .ub else .trap

theorem run_stepB (i : Tid) (c : Bool) (o : Orc) (s : KMem) :
    (progB.step i c).run o s = T.ret (bres s c).1 ((bres s c).2.1, (bres s c).2.2) := rfl

/-- **`progB` does not draw its choices again from every control**: `true` blocks on a predicate
that is not constant. -/
theorem not_keyRelabel_B : ¬ progB.KeyRelabel ekeyK (fun a _ => a.elim) (fun m κ => m κ) := by
  intro hR
  have h := hR.cond .root true Orc.zero (fun _ => 0) [] (fun m : KMem => m 99 == 0) true
    (fun _ => 0) rfl (fun _ => 0) (fun _ => 1)
  simp at h

/-- **On the controls other than `true`, `progB` draws its choices again**: `false` fails alike
from every memory agreeing with its own, and no step ends at `true`. -/
theorem keyRelabelOn_B :
    progB.KeyRelabelOn ekeyK (fun a _ => a.elim) (fun m κ => m κ) (· = false) where
  step i c o s m m' l nx s₁ hc h := by subst hc; simp [run_stepB, bres] at h
  fail i c o s m m' l e s₁ hc h hv := by
    have hm : m = m' := funext hv
    subst hm
    exact ⟨o, s₁, h, fun _ => rfl, rfl⟩
  frame i c o s m l nx s₁ hc h := by subst hc; simp [run_stepB, bres] at h
  cond i c o s l q c' s₁ hc h := by subst hc; simp [run_stepB, bres] at h
  close i c o s l nx s₁ hc h := by subst hc; simp [run_stepB, bres] at h

/-- `progB` reads no oracle. -/
theorem tickLocal_B : progB.TickLocal fun _ => ⟨0, 0⟩ where
  set _ _ := rfl
  mono _ _ _ _ _ _ _ _ _ := Nat.le_refl _
  window _ _ _ _ _ _ _ _ h _ := h

/-- The start: the main thread at `false`. -/
def kB₀ : Cfg KMem KMem (Nat × Nat) Bool Nat := Cfg.init (fun _ => 0) (fun _ => 0) false

/-- **The start's controls are admitted.** -/
theorem kB₀_ok : kB₀.CtlOk (· = false) := Cfg.init_ctlOk _ _ rfl

/-- **The run from `kB₀` ends at the main thread's fault**, emitting key `5`. -/
theorem reports_B : PostUB.Reports (ε := Bool) .stop (fun _ => True) progB poK kB₀ :=
  ⟨_, .root, .err true, rfl, ⟨[], kB₀, [([], .ev (5, 0))], _, .refl _, rfl, rfl⟩, trivial⟩

/-- **`progB`'s reports from its start are reports at a re-labelled oracle**, under the other model
when the re-ordering hypothesis holds (`PostUB.Reports.of_relabelOn`; not with every control admitted,
`not_keyRelabel_B`). -/
theorem reports_relabelOn_B {Mdl Mdl' : RunModel (Ev (Nat × Nat) Empty)} {po : POrc}
    (hM : ∀ ms mv, StopMoves progB po kB₀ (ms ++ [mv]) → Mdl (.fin (logOf (ms ++ [mv]))) →
      ∃ ms', SameProj (keyTouch ekeyK (fun a _ => a.elim)) ms ms' ∧
        Mdl' (.fin (logOf (ms' ++ [mv]))))
    (h : PostUB.Reports (ε := Bool) .stop Mdl progB po kB₀) :
    ∃ po', PostUB.Reports (ε := Bool) .stop Mdl' progB po' kB₀ :=
  PostUB.Reports.of_relabelOn keyRelabelOn_B kB₀_ok (Cfg.init_waitsOk _ _ _ []) (tickLocal_B.assembles kB₀)
    hM h

/-- The instance: every log accepted, the re-ordering the identity. -/
example : ∃ po', PostUB.Reports (ε := Bool) .stop (fun _ => True) progB po' kB₀ :=
  reports_relabelOn_B (fun ms _ _ _ => ⟨ms, SameProj.refl ms, trivial⟩) reports_B

/-- **`progT`'s re-ordered log through `PostUB.Reports.of_relabel_ticksOn`**: every control admitted
(`keyRelabelOn_T`, `Prog.TickLocal.tickLocalOn`). -/
example : ∃ po', PostUB.Reports (ε := Bool) .stop mdlT' progT po' kT₀ :=
  PostUB.Reports.of_relabel_ticksOn keyRelabelOn_T tickLocal_T.tickLocalOn (Cfg.ctlOk_true kT₀)
    (Cfg.ctlOk_true kT₀) (Cfg.init_waitsOk _ _ _ []) hM_T
    ⟨_, .root, .err true, rfl, faultRun_T, rfl⟩

end FVM.Tests.Concurrency.Pool.Keyed
