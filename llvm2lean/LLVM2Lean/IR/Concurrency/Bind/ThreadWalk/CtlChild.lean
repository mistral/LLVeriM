import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ThrKeep
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlKeepAll

/-!
# A created thread's state is its parent's child state (`ctl_child`, `child_state`)

`pthread_create` starts the child at `StG.child` of its parent's state after the step
(`threadCall`: the parent's state with a fresh memory part, no activation, no frame stack), so the
child has its parent's address table and exit handlers, and no open window (`fwins = []`). No other
step of a thread outside a synchronisation primitive creates a thread.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

local macro "chs" : tactic => `(tactic| repeat' (first
  | exact HT.throw'
  | (refine HT.pure' fun _ _ _ _ _ _ h => ?hp; case hp => cases h)
  | (refine HT.pure' fun s' hs' _ _ _ _ h => ?hr
     case hr => first
       | (cases h; exact congrArg StG.child hs'.2.symm)
       | (injection h with h1 h2 h3 h4; subst h2; exact congrArg StG.child hs'.2.symm))
  | (refine HT.get_bind fun _ _ => HT.pure' fun s' hs' _ _ _ _ h => ?hq
     case hq => (cases h; obtain ⟨-, rfl⟩ := hs'; rfl))
  | refine HT.get_bind fun _ _ => ?_
  | refine HT.bind HT.any fun _ => ?_
  | split))

set_option maxHeartbeats 1000000 in
/-- **Every spawn's state is the spawning state's child**, from a control that is no
synchronisation primitive's. -/
theorem ctl_child {pick : Pick} {m : Module} {i : Tid} {c : TCtlG (GMem pick)}
    {st₀ : StG (GMem pick)} (hsp : m.spawns = true) (hc : ∀ s e st, c ≠ .sync s e st)
    (hf : ∀ ms f dc e st, c = .mach ms → threadCallAt? m ms = some (f, dc, e, st) →
      f = .create ∨ f = .join ∨ f = .exit) :
    StepCtl pick m i c st₀ fun nx s₁ => ∀ c₀ s₀ k kd, nx = .spawn c₀ s₀ k kd → s₀ = s₁.child := by
  refine stepCtl_of hsp ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine HT.bind HT.any fun _ => ?_
  cases c with
  | init su =>
    dsimp only
    rw [map_eq_pure_bind]
    exact HT.bind HT.any fun _ => HT.pure' fun _ _ _ _ _ _ h => by cases h
  | mach ms =>
    dsimp only
    split
    · rename_i f dc e st heq
      rcases hf ms f dc e st rfl heq with rfl | rfl | rfl
      · exact ht_threadCall_create (S := fun _ _ _ => True) (C := fun _ _ => True) HT.any
            (fun _ => HT.any) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ => HT.any)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h; rfl
      all_goals
        unfold threadCall
        refine HT.bind HT.any fun args => ?_
        dsimp only
        chs
    · refine HT.bind HT.any fun x => ?_
      rcases x with s' | r
      · exact HT.pure' fun _ _ _ _ _ _ h => by cases h
      · unfold threadEnd; chs
  | answer a e st => unfold answerStep; chs
  | sync s e st => exact absurd rfl (hc s e st)
  | wait p k => exact HT.pure' fun _ _ _ _ _ _ h => by cases h

end LLVM2Lean.IR.ThreadWalk

namespace LLVM2Lean.IR.ThreadWalk

/-! ## The address table a set-up leaves -/

/-- **The `errno` object is a global's address**, or none. -/
def ErrnoG (A : Addrs) : Prop := ∀ p, A.errno = some p → ∃ g : Nat, A.globals[g]? = some p

section InitErrno
variable {pick : Pick}

/-- **The module's initialisation records a global's address as the `errno` object**, or none
(`Start.errnoAddr`: the start link's global `__llvm2lean.errno`, at its index in the globals' table). -/
theorem ht_initModule_errno [Who] (m : Module) :
    HT (fun _ => True) (initModule (H := GMem pick) m) (fun _ s => ErrnoG s.addrs) := by
  have hc : ∀ c : Const, HT (fun s : StG (GMem pick) => ErrnoG s.addrs)
      (Const.eval (H := GMem pick) c) (fun _ s => ErrnoG s.addrs) :=
    fun c o s l a s₁ hp hr => by
      show ErrnoG s₁.addrs; rw [constEval_addrs c s.addrs o s l a s₁ rfl hr]; exact hp
  have hx : ∀ {α : Type} {x : MG (GMem pick) α}, Fixes StG.nonHeap x →
      HT (fun s : StG (GMem pick) => ErrnoG s.addrs) x (fun _ s => ErrnoG s.addrs) :=
    fun hf o s l a s₁ hp hr => by
      show ErrnoG s₁.addrs; rw [ht_fix hf s.addrs o s l a s₁ rfl hr]; exact hp
  unfold initModule
  split
  · exact HT.throw'
  · refine HT.bind HT.any fun globals => ?_
    refine HT.bind HT.any fun funcs => ?_
    refine HT.bind HT.any fun decls => ?_
    refine HT.bind HT.any fun blocks => ?_
    refine HT.bind HT.modify' fun _ => ?_
    refine HT.pre (P' := fun s : StG (GMem pick) => ErrnoG s.addrs) ?_ fun s ⟨s0, _, hs⟩ => by
      subst hs
      intro p hp
      change Start.errnoAddr m globals = some p at hp
      unfold Start.errnoAddr at hp
      cases hf : m.globals.findIdx? (·.name == Start.errnoName) with
      | none => rw [hf] at hp; cases hp
      | some g =>
        rw [hf] at hp
        simp only [Option.bind_eq_bind, Option.bind_some] at hp
        split at hp
        · exact ⟨g, hp⟩
        · cases hp
    refine HT.bind (ht_forIn_list (fun _ (s : StG (GMem pick)) => ErrnoG s.addrs)
      (fun a b => ?_) _ _) fun _ => HT.pure' fun _ h => h
    obtain ⟨g, p⟩ := a
    dsimp only
    split
    · exact HT.bind (hc _) fun _ => HT.bind (hx (LHeapFrame.access _ _)) fun _ =>
        HT.pure' fun _ h => h
    · exact HT.bind (hx (fixes_chooseEnvs _)) fun _ => HT.bind (hx (LHeapFrame.access _ _))
        fun _ => HT.pure' fun _ h => h

private theorem pos_ofFixed (p : Nat) {k : Fixed} (h : k.Fits) : (BlockId.ofFixed p k).pos = p := by
  simp only [BlockId.pos, BlockId.ofFixed, Nat.add_sub_cancel]
  have := Fixed.enc_lt h
  rw [Nat.add_mul_div_left _ _ (by unfold fixedRadix at *; omega), Nat.div_eq_of_lt this,
    Nat.zero_add]

/-- **`GThread.malloc` gives `null` or a block of the running thread.** -/
theorem GThread.malloc_thread [Who] {g g' : GThread pick} {p : Ptr} {fam : Fam}
    {size align : Nat} {ok : Bool} {c : Nat} (h : g.malloc fam size align ok c = .ok (p, g')) :
    p.blk = 0 ∨ p.blk.thread = Concurrency.Tid.enc Who.tid := by
  unfold GThread.malloc at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact .inl rfl
  · revert h
    simp only [GThread.alloc]
    split
    · intro h; cases h
    · split
      · rename_i hk
        split
        · rename_i hn
          intro h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          refine .inr ?_
          simp only [BlockId.thread, pos_ofFixed _ hk, blockPos]
          rw [Nat.add_mul_div_left _ _ (by unfold blockRadix; omega),
            Nat.div_eq_of_lt (Nat.lt_of_succ_lt hn), Nat.zero_add]
        · intro h; cases h
      · intro h; cases h

/-- **`GThread.malloc` that may succeed, of a size below `Mem.maxAlloc`, gives a heap block** of
the family asked, not `null`: it is `GThread.alloc` at kind `.heap fam`, whose block id encodes
the kind (`BlockId.fixed_ofFixed`). -/
theorem GThread.malloc_heap [Who] {g g' : GThread pick} {p : Ptr} {fam : Fam}
    {size align : Nat} {c : Nat} (hs : size < Mem.maxAlloc)
    (h : g.malloc fam size align true c = .ok (p, g')) :
    p.blk ≠ 0 ∧ p.blk.fixed.kind = .heap fam := by
  unfold GThread.malloc at h
  split at h
  · rename_i hc
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
    exact absurd hc (Nat.not_le.mpr hs)
  · revert h
    simp only [GThread.alloc]
    split
    · intro h; cases h
    · split
      · rename_i hk
        split
        · intro h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact ⟨BlockId.ofFixed_ne_null _ _, by simp only [BlockId.fixed_ofFixed _ hk]⟩
        · intro h; cases h
      · intro h; cases h

/-- **`malloc`'s request over the guessing heap** gives a pointer that every successful
`GThread.malloc` of the request gives: the thread part serves it (`gOwn`). -/
theorem ht_access_malloc_of [Who] {fam : Fam} {size al : Nat} {ok : Bool} {c : Nat}
    (Q : Ptr → Prop)
    (hQ : ∀ (g g' : GThread pick) (p : Ptr), g.malloc fam size al ok c = .ok (p, g') → Q p) :
    HT (fun _ : StG (GMem pick) => True) (LHeap.access ‹Who› (.malloc fam size al ok c))
      (fun p _ => Q p) := by
  have hk : ∀ {α : Type} (c : Prop) {x : MG (GMem pick) α}, HT (fun _ => c) x (fun _ _ => c) :=
    fun _ _ _ _ _ _ _ h _ => h
  rw [access_gmem]
  have hacc : gAccess pick (CReq.malloc fam size al ok c) =
      gHeapAlloc pick (CReq.malloc fam size al ok c) := rfl
  unfold gOrdered gRoots
  rw [hacc]
  refine HT.bind (Q := fun p _ => Q p) ?_ fun v => ?_
  · refine HT.bind (ht_gGrp (pick := pick) _) fun g₀ => ?_
    refine HT.bind (Q := fun p _ => Q p) ?_ fun p => ?_
    · unfold gHeapAlloc kAccess
      refine HT.bind (Q := fun p _ => Q p) ?_ fun q => ?_
      · unfold liftG
        refine HT.get_bind fun s _ => ?_
        cases hg : (gOwn (pick := pick) (CReq.malloc fam size al ok c) s.mem.mem) with
        | error e =>
          simp only [IR.liftExcept]
          exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
        | ok pg =>
          obtain ⟨p, g⟩ := pg
          have hb := hQ _ _ _ (show s.mem.mem.malloc fam size al ok c = .ok (p, g) from hg)
          simp only [IR.liftExcept, pure_bind]
          exact HT.bind HT.modify' fun _ => HT.pure' fun _ _ => hb
      · exact HT.bind (hk _) fun _ => HT.pure' fun _ h => h
    · exact HT.bind (hk _) fun _ => HT.bind (hk _) fun _ => HT.pure' fun _ h => h
  · exact HT.bind (hk _) fun _ => HT.pure' fun _ h => h

/-- **`malloc`'s request over the guessing heap** gives `null` or a block of the running
thread. -/
theorem ht_access_malloc_thread [Who] (fam : Fam) (size al : Nat) (ok : Bool) (c : Nat) :
    HT (fun _ : StG (GMem pick) => True) (LHeap.access ‹Who› (.malloc fam size al ok c))
      (fun p _ => p.blk = 0 ∨ p.blk.thread = Concurrency.Tid.enc Who.tid) :=
  ht_access_malloc_of _ fun _ _ _ h => GThread.malloc_thread h

/-- **`malloc`'s request that may succeed, of a size below `Mem.maxAlloc`, over the guessing
heap** gives a heap block of the family asked, not `null`, that the running thread made. -/
theorem ht_access_malloc_heap [Who] (fam : Fam) (size al c : Nat) (hs : size < Mem.maxAlloc) :
    HT (fun _ : StG (GMem pick) => True) (LHeap.access ‹Who› (.malloc fam size al true c))
      (fun p _ => p.blk ≠ 0 ∧ p.blk.thread = Concurrency.Tid.enc Who.tid ∧
        p.blk.fixed.kind = .heap fam) :=
  ht_access_malloc_of _ fun _ _ _ h =>
    have hh := GThread.malloc_heap hs h
    ⟨hh.1, (GThread.malloc_thread h).resolve_left hh.1, hh.2⟩

variable {m : Module} {i : Tid} {st₀ : StG (GMem pick)}

/-- **The root's entry set-up records a global's address as its `errno` object**, or none. -/
theorem ctl_init_errno {f : FnId} {args : List Val} (hsp : m.spawns = true) (hi : i = .root) :
    StepCtl pick m i (.init (entrySetup m f args)) st₀ fun _ s₁ => ErrnoG s₁.addrs := by
  refine stepCtl_of hsp ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine HT.bind HT.any fun _ => ?_
  dsimp only
  rw [map_eq_pure_bind]
  refine HT.bind (Q := fun _ s => ErrnoG s.addrs) ?_ fun _ => HT.pure' fun _ h => h
  rw [initStep_eq _ hi]; unfold entrySetup
  refine HT.bind (Q := fun _ s => ErrnoG s.addrs) ?_ fun _ => HT.pure' fun _ h => h
  exact HT.bind (@ht_initModule_errno pick Who.main m) fun _ => HT.pure' fun _ h => h

/-- **The root's set-up at a given call keeps the address table.** -/
theorem ctl_init_pure_root {ct : CallTarget} (hsp : m.spawns = true) (hi : i = .root) :
    StepCtl pick m i (.init (pure ct)) st₀ fun _ s₁ => s₁.addrs = st₀.addrs := by
  refine stepCtl_of_inv hsp (fun s => s.addrs = st₀.addrs) (fun _ => rfl) ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine HT.bind HT.modify' fun _ => ?_
  refine HT.pre (P' := fun s => s.addrs = st₀.addrs) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
  dsimp only
  rw [map_eq_pure_bind]
  refine HT.bind (Q := fun _ s => s.addrs = st₀.addrs) ?_ fun _ => HT.pure' fun _ h => h
  rw [initStep_eq _ hi]
  exact HT.bind (Q := fun _ s => s.addrs = st₀.addrs) (HT.pure' fun _ h => h) fun _ =>
    HT.pure' fun _ h => h

/-- **A spawned thread's `errno` block**: not `null`, made by the thread `i`, of the C library's
family (`Kind.heap .lib`). `errnoNew` makes it, by a `malloc` of 4 bytes that may not fail. -/
def ErrnoBlk (i : Tid) (p : Ptr) : Prop :=
  p.blk ≠ 0 ∧ p.blk.thread = Concurrency.Tid.enc i ∧ p.blk.fixed.kind = .heap .lib

/-- **A spawned thread's set-up records its own `errno` block** (`errnoNew`, `errnoInit`): a block
of the C library's family the thread made, not `null` (`ErrnoBlk`), the rest of the address table
kept. -/
theorem ctl_init_child {ct : CallTarget} (hsp : m.spawns = true) (hi : i ≠ .root) :
    StepCtl pick m i (.init (pure ct)) st₀ fun _ s₁ => ∃ p : Ptr,
      s₁.addrs = { st₀.addrs with errno := some p } ∧ ErrnoBlk i p := by
  refine stepCtl_of_inv hsp (fun s => s.addrs = st₀.addrs) (fun _ => rfl) ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine HT.bind HT.modify' fun _ => ?_
  refine HT.pre (P' := fun s => s.addrs = st₀.addrs) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
  dsimp only
  rw [map_eq_pure_bind]
  refine HT.bind (Q := fun _ s => ∃ p : Ptr, s.addrs = { st₀.addrs with errno := some p } ∧
    ErrnoBlk i p) ?_ fun _ => HT.pure' fun _ h => h
  rw [initStep_eq_child _ hi]
  refine HT.bind (Q := fun p s => s.addrs = st₀.addrs ∧ ErrnoBlk i p)
    (HT.and' (ht_fix ?_ _) ?_) fun p => ?_
  · unfold errnoNew; fixes_steps; all_goals first | exact fixes_chooseInt | exact LHeapFrame.access _ _
  · unfold errnoNew
    exact HT.bind HT.any fun _ =>
      HT.pre (ht_access_malloc_heap _ _ _ _ (by unfold Mem.maxAlloc; decide)) fun _ _ => trivial
  · refine HT.bind (Q := fun _ s => s.addrs = st₀.addrs ∧ ErrnoBlk i p) (HT.pure' fun _ h => h) fun _ => ?_
    refine HT.bind (Q := fun _ s => ∃ p : Ptr, s.addrs = { st₀.addrs with errno := some p } ∧
      ErrnoBlk i p) ?_ fun _ => HT.pure' fun _ h => h
    unfold errnoInit
    refine HT.bind (Q := fun _ s => s.addrs = st₀.addrs ∧ ErrnoBlk i p) ?_ fun _ => ?_
    · exact fun o s l a s₁ hp hr =>
        ⟨(ht_fix (fixes_choose _) s.addrs o s l a s₁ rfl hr).trans hp.1, hp.2⟩
    refine HT.bind (Q := fun _ s => s.addrs = st₀.addrs ∧ ErrnoBlk i p)
      (fun o s l a s₁ hp hr => ⟨(ht_fix (LHeapFrame.access _ _) s.addrs o s l a s₁ rfl hr).trans hp.1,
        hp.2⟩) fun _ => ?_
    exact HT.mono' HT.modify' fun _ s ⟨s0, h, hs⟩ =>
      ⟨p, by subst hs; show { s0.addrs with errno := some p } = _; rw [h.1], h.2⟩

end InitErrno

/-- **A block of a thread other than the root, or `null`, is no global's**: the globals' blocks are
the root's and not `null` (`GlobalsBelow`). -/
theorem ne_global_of_thread {A : Array Ptr} {N : Nat} {t : Tid} {b : BlockId}
    (hA : GlobalsBelow A N) (hb : b = 0 ∨ b.thread = Concurrency.Tid.enc t) (ht : t ≠ Tid.root) :
    ∀ (g : Nat) (q : Ptr), A[g]? = some q → q.blk ≠ b := by
  intro g q hq he
  obtain ⟨h0, hth, -⟩ := hA g q hq
  rcases hb with rfl | hbt
  · exact h0 he
  · subst he
    exact ht (Concurrency.Tid.enc_inj (hbt.symm.trans hth))


section Move
variable {pick : Pick} {m : Module} {po : POrc}
  {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {i : Tid} {th : ThrG pick}
  {l : List (Ev Event BAcc)}

/-- **A blocked join's wake-up creates no thread.** -/
theorem wake_no_new {u : Tid} {kr : Ret → TCtlG (GMem pick)} (hk : k.get i = some th)
    (hat : th.status = .blocked (.join u kr)) (hmv : MoveOk (Pg pick m) po k i l k') {t : Tid}
    (hn : k.get t = none) : k'.get t = none := by
  unfold MoveOk move at hmv
  rw [hk] at hmv
  simp only [hat] at hmv
  dsimp only [Cfg.resume] at hmv
  split at hmv
  next uu hu =>
    split at hmv
    next r hr =>
      split at hmv
      · simp at hmv
      · split at hmv
        · simp at hmv
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq, true_and] at hmv
          obtain ⟨-, rfl⟩ := hmv
          have hid : th.id = i := Cfg.get_id hk
          have hu' : uu.id = u := Cfg.get_id hu
          have hti : t ≠ i := fun h => by rw [h, hk] at hn; cases hn
          have htu : t ≠ u := fun h => by rw [h, hu] at hn; cases hn
          unfold Cfg.wake
          rw [Cfg.get_upd_ne _ (show ({ th with status := .run (kr r) } : ThrG pick).id = i from hid) hti,
            Cfg.get_upd_ne _ (show ({ uu with joined := true } : ThrG pick).id = u from hu') htu, hn]
    next => split at hmv <;> simp at hmv
  next => simp at hmv

/-- **A thread a move creates starts at its parent's state's child**: the parent's state after the
move, `th'.st`, so the child has its parent's address table and exit handlers and no open window. -/
theorem child_state (hfr : m.SumFrag = true) (hsp : m.spawns = true) (hwf : ThrWfS m th)
    (hk : k.get i = some th) (hm : MoveOk (Pg pick m) po k i l k') {t : Tid} {u : ThrG pick}
    (hn : k.get t = none) (hu : k'.get t = some u) :
    ∃ th', k'.get i = some th' ∧ u.st = th'.st.child := by
  unfold ThrWfS at hwf
  cases hst : th.status with
  | run c =>
    rw [hst] at hwf
    obtain ⟨⟨hcw, -⟩, -⟩ := hwf
    obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hst hm
    obtain ⟨c₀, s₀, kk, kd, rfl, -, hus, -⟩ := after_get_new hk hn hu
    have hc : ∀ s e st, c ≠ .sync s e st := by
      intro s e st h; subst h; exact hcw
    have hf : ∀ ms f dc e st, c = .mach ms → threadCallAt? m ms = some (f, dc, e, st) →
        f = .create ∨ f = .join ∨ f = .exit := by
      intro ms f dc e st _ h
      cases ms with
      | exec cf st' =>
        cases cf with
        | env e' =>
          simp only [threadCallAt?] at h
          split at h
          · split at h
            · rename_i dc' hdc
              obtain ⟨f', hf', hff⟩ := Option.map_eq_some_iff.mp h
              have hff1 : f' = f := (Prod.mk.inj hff).1
              subst hff1
              have hin := decl_inFrag hfr hdc
              unfold Decl.inFrag at hin
              rw [hf'] at hin
              revert hin; cases f' <;> simp
            · cases h
          · cases h
        | fn _ => simp [threadCallAt?] at h
      | call _ _ => simp [threadCallAt?] at h
      | ret _ _ => simp [threadCallAt?] at h
    have h0 := ctl_child (i := i) (st₀ := th.st) hsp hc hf (po.thr i) k.mem l₀ _ s₁ hr c₀ s₀ kk kd rfl
    refine ⟨_, after_get_self hk l₀ s₁ _, ?_⟩
    rw [hus, h0]
  | blocked w =>
    rw [hst] at hwf
    cases w with
    | join u' kr => rw [wake_no_new hk hst hm hn] at hu; cases hu
    | _ => exact hwf.elim
  | done r =>
    unfold MoveOk move at hm
    rw [hk] at hm
    simp [hst] at hm

/-- **A child's start**: a move from `pthread_create`'s frame that creates a thread appends it at
the start routine's call, with the (checked) argument, on an empty stack, or at that call's set-up
where the parent has an `errno` object (`childCtl`, `ctl_create`). -/
theorem create_child {pick : Pick} {m : Module} {i : Tid} {th : ThrG pick} {st : List CallFrame}
    {e : EnvFrame} {dc : Decl} (hsp : m.spawns = true)
    (hat : th.status = .run (.mach (.exec (.env e) st)))
    (hf : threadCallAt? m (.exec (.env e) st) = some (.create, dc, e, st))
    {po : POrc} {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret}
    {l : List (Ev Event BAcc)} (hk : k.get i = some th) (hmv : MoveOk (Pg pick m) po k i l k')
    {u : Tid} {thu : ThrG pick} (hu : k'.get u = some thu) (hnew : k.get u = none) :
    u = th.next ∧ ∃ code arg,
      thu.status = .run (childCtl th.st { code, args := [arg], argTys := [.ptr] }) := by
  obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hat hmv
  obtain ⟨c₀, s₀, kk, kd, rfl, rfl, -, hst⟩ := after_get_new hk hnew hu
  refine ⟨rfl, ?_⟩
  rcases ctl_create (i := i) (st₀ := th.st) hsp hf (po.thr i) k.mem l₀ _ s₁ hr with
    h | ⟨args, h | ⟨code, arg, s₀', q, -, -, -, h⟩⟩
  · cases h
  · cases h
  · cases h; exact ⟨code, arg, hst⟩

/-- **A created thread has its parent's address table and no open window** (`fwins = []`). -/
theorem child_addrs (hfr : m.SumFrag = true) (hsp : m.spawns = true)
 (hwf : ThrWfS m th)
    (hk : k.get i = some th) (hm : MoveOk (Pg pick m) po k i l k') {t : Tid} {u : ThrG pick}
    (hn : k.get t = none) (hu : k'.get t = some u) :
    ∃ th', k'.get i = some th' ∧ u.st.addrs = { th'.st.addrs with errno := none } ∧ u.st.mem.mem.fwins = [] ∧
      u.st.atexit = th'.st.atexit := by
  obtain ⟨th', h1, h2⟩ := child_state hfr hsp hwf hk hm hn hu
  exact ⟨th', h1, by rw [h2]; rfl, by rw [h2]; rfl, by rw [h2]; rfl⟩

/-- **A created thread starts with no exit handler**, its parent having none. -/
theorem child_atexit (hfr : m.SumFrag = true) (hsp : m.spawns = true) (hwf : ThrWfS m th)
    (hat : th.st.atexit.handlers = []) (hk : k.get i = some th)
    (hm : MoveOk (Pg pick m) po k i l k') {t : Tid} {u : ThrG pick}
    (hn : k.get t = none) (hu : k'.get t = some u) : u.st.atexit.handlers = [] := by
  have hwf' := hwf
  unfold ThrWfS at hwf'
  cases hst : th.status with
  | run c =>
    rw [hst] at hwf'
    obtain ⟨⟨hcw, -⟩, hen⟩ := hwf'
    obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hst hm
    obtain ⟨c₀, s₀, kk, kd, rfl, -, -, -⟩ := after_get_new hk hn hu
    by_cases hp : ∃ ct, c = .init (pure ct)
    · obtain ⟨ct, rfl⟩ := hp
      cases ctl_init_pure (i := i) (st₀ := th.st) hsp (po.thr i) k.mem l₀ _ s₁ hr
    have hkind := ctlKind_of_wf hfr hcw
    have hsu : ∀ su, c = .init su → ∃ f args, su = entrySetup m f args := by
      intro su h; subst h
      rcases hen with ⟨f, args, -, h, -⟩ | ⟨ct, h, -⟩
      · exact ⟨f, args, h⟩
      · exact absurd ⟨ct, by rw [h]⟩ hp
    have hs₁ := ctl_atexit_keep (i := i) (st₀ := th.st) hsp hfr hkind hsu hat (po.thr i) k.mem l₀ _
      s₁ hr
    obtain ⟨th', h1, h2⟩ := child_state hfr hsp hwf hk hm hn hu
    rw [after_get_self hk] at h1
    cases h1
    rw [h2]
    exact hs₁
  | blocked w =>
    rw [hst] at hwf'
    cases w with
    | join u' kr => rw [wake_no_new hk hst hm hn] at hu; cases hu
    | _ => exact hwf'.elim
  | done r =>
    unfold MoveOk move at hm
    rw [hk] at hm
    simp [hst] at hm

/-- **A blocked join resumes at no set-up** (`MixJ`: `ThrWfS`'s blocked case gives
`CtlWfS ∧ EntryOk` of each resumption, which admits an entry set-up; `ctlWfS_keep`'s `NxWf` gives
`kr r ≠ .init su` where the join blocks, so `MixJ`, kept by `mixJ_keep`, can carry it). -/
def WakeNoInit (th : ThrG pick) : Prop :=
  ∀ (u : Tid) (kr : Ret → TCtlG (GMem pick)), th.status = .blocked (.join u kr) →
    ∀ r su, kr r ≠ .init su

/-- **After a move of a running thread whose step's ends are well-formed** (`NxWf`), the mover and
a spawned child are at no set-up, and a join they block on resumes at none. -/
theorem thr_after_noInit
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret}
    {i : Tid} {th : ThrG pick} {l : List (Ev Event BAcc)} {c : TCtlG (GMem pick)}
    (hk : k.get i = some th) (hat : th.status = .run c) (hmv : MoveOk (Pg pick m) po k i l k')
    (hQ : StepCtlN pick m i c th.st (NxWf m)) {t : Tid} {th' : ThrG pick}
    (ht : k'.get t = some th') (hnew : t = i ∨ k.get t = none) :
    (∀ su, th'.status ≠ .run (.init su) ∨ (t ≠ i ∧ ∃ ct, su = pure ct ∧ ChildCall m ct)) ∧
      WakeNoInit th' := by
  obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hat hmv
  have hnx : NxWf m nx := hQ (po.thr i) k.mem l₀ nx s₁ hr
  rcases hnew with rfl | hnone
  · have hst' : th'.status = nx.status th.next := by rw [cfgAfter_self hk] at ht; cases ht; rfl
    cases nx with
    | cont c' =>
      refine ⟨fun su => .inl fun h => hnx.2 su ?_, fun u kr h => ?_⟩
      · rw [hst'] at h; injection h
      · rw [hst'] at h; cases h
    | done r =>
      exact ⟨fun su => .inl fun h => (by rw [hst'] at h; cases h),
        fun u kr h => (by rw [hst'] at h; cases h)⟩
    | spawn c₀ s₀ kk kd =>
      refine ⟨fun su => .inl fun h => (hnx.2 th.next).2 su ?_, fun u kr h => ?_⟩
      · rw [hst'] at h; injection h
      · rw [hst'] at h; cases h
    | block w =>
      cases w with
      | join u kr =>
        refine ⟨fun su => .inl fun h => (by rw [hst'] at h; cases h), fun u' kr' h => ?_⟩
        rw [hst'] at h; cases h
        exact fun r su => (hnx r).2 su
      | cond _ _ => exact hnx.elim
      | bar _ => exact hnx.elim
      | detach _ _ => exact hnx.elim
  · obtain ⟨c₀, s₀, kk, kd, rfl, hst'⟩ := cfgAfter_new hk hnone ht
    have hti : t ≠ i := fun h => by rw [h, hk] at hnone; cases hnone
    refine ⟨fun su => ?_, fun u kr h => ?_⟩
    · rcases hnx.1 with ⟨-, h0⟩ | ⟨ct, rfl, hct⟩
      · exact .inl fun h => h0 su (by rw [hst'] at h; injection h)
      · by_cases h : th'.status = .run (.init su)
        · rw [hst'] at h
          injection h with h
          injection h with h
          exact .inr ⟨hti, ct, h.symm, hct⟩
        · exact .inl h
    · rw [hst'] at h; cases h

/-- **The thread's `errno` object** (`Addrs.errno`): the initial thread's is the start link's
global (`Start.errnoAddr`, a global's address in the table), or none; another thread's is none
until its set-up, then a block of its own (`errnoNew`, `initStep`). That block is not a global's:
the globals' blocks are the root's (`GlobalsBelow`), which a block another thread makes is not
(`ne_global_of_thread`). It is of the C library's family (`Kind.heap .lib`, `ErrnoBlk`), so it is
not `null` and not a stack block: no register's pointer, `null` or a stack block (`RegPtrsK`), is
in it. -/
def ErrnoObjOk (i : Tid) (th : ThrG pick) : Prop :=
  (∃ N, GlobalsBelow th.st.addrs.globals N) ∧
  ∀ p, th.st.addrs.errno = some p →
    (i = Tid.root → ∃ g : Nat, th.st.addrs.globals[g]? = some p) ∧
    (i ≠ Tid.root → (∀ (g : Nat) (q : Ptr), th.st.addrs.globals[g]? = some q → q.blk ≠ p.blk) ∧
      p.blk ≠ 0 ∧ p.blk.fixed.kind ≠ .stack)

/-- `ErrnoObjOk` reads the address table alone. -/
theorem errnoObjOk_of_addrs {i : Tid} {th th' : ThrG pick} (h : ErrnoObjOk i th)
    (he : th'.st.addrs = th.st.addrs) : ErrnoObjOk i th' := by
  unfold ErrnoObjOk at *; rw [he]; exact h

/-- **Which set-up a thread is at**: the root at its entry set-up; another thread, spawned where
its parent had an `errno` object, at its start call's set-up (`childCtl`), with no `errno`
object yet. -/
def InitOk (m : Module) (i : Tid) (th : ThrG pick) : Prop :=
  ∀ su, th.status = .run (.init su) →
    i = Tid.root ∨ th.st.addrs.errno = none ∧ ∃ ct : CallTarget, su = pure ct ∧ ChildCall m ct

/-- **The thread's `errno` object and set-up**: `ErrnoObjOk`, `InitOk`, and no join the thread
blocks on resumes at a set-up (`WakeNoInit`). Every thread of a module of the fragment meets it at
every move (`errnoOk_keep`), with or without the start link's `errno` object and
`__libc_single_threaded`. -/
def ErrnoOk (m : Module) (i : Tid) (th : ThrG pick) : Prop :=
  ErrnoObjOk i th ∧ InitOk m i th ∧ WakeNoInit th

/-- **A move keeps `ErrnoOk`**, for the mover and a thread it creates, from a well-formed thread:
the root's set-up records the link's global or none (`Start.errnoAddr`), a child's its own new
block of the C library's family (`errnoInit`, `ctl_init_child`), every other running step keeps
the address table (`ctl_addrs`), a join's wake-up keeps the state (`ctl_wake`), and a created
thread starts at `StG.child`, which has none (`child_state`), at its start call or that call's
set-up (`childCtl`); no step ends at another set-up (`thr_after_noInit`, from `ctlWfS_keep`'s
`NxWf`). -/
theorem errnoOk_keep (hfr : m.SumFrag = true) (hsp : m.spawns = true)
    (hrt : m.rootsNoParam = true) (hen : m.entryBlocks = true)
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {i : Tid} {th : ThrG pick}
    {l : List (Ev Event BAcc)} (hwf : ThrWfS m th) (hJ : ErrnoOk m i th)
    (hk : k.get i = some th) (hmv : MoveOk (Pg pick m) po k i l k') {t : Tid} {th' : ThrG pick}
    (ht : k'.get t = some th') (hnew : t = i ∨ k.get t = none) : ErrnoOk m t th' := by
  obtain ⟨hobj, hinit, hwake⟩ := hJ
  have hwf' := hwf
  unfold ThrWfS at hwf'
  have hni : (∀ su, th'.status ≠ .run (.init su) ∨
      (t ≠ i ∧ ∃ ct, su = pure ct ∧ ChildCall m ct)) ∧ WakeNoInit th' := by
    cases hst : th.status with
    | run c =>
      rw [hst] at hwf'
      exact thr_after_noInit hk hst hmv (ctlWfS_keep hsp hfr hrt hen hwf'.2 hwf'.1) ht hnew
    | blocked w =>
      cases w with
      | join u kr =>
        obtain ⟨r, hr⟩ := ctl_wake_new hk hst hmv
        have h' := hr t th' ht hnew
        refine ⟨fun su => .inl fun h => hwake u kr hst r su ?_, fun u' kr' h => ?_⟩
        · rw [h'] at h; injection h
        · rw [h'] at h; cases h
      | cond _ _ => rw [hst] at hwf'; exact hwf'.elim
      | bar _ => rw [hst] at hwf'; exact hwf'.elim
      | detach _ _ => rw [hst] at hwf'; exact hwf'.elim
    | done r =>
      exfalso
      unfold MoveOk FVM.Concurrency.move at hmv
      rw [hk] at hmv
      simp [hst] at hmv
  have hobj' : ErrnoObjOk t th' ∧ (t ≠ i → th'.st.addrs.errno = none) := by
    rcases hnew with rfl | hn
    · refine ⟨?_, fun h => absurd rfl h⟩
      cases hst : th.status with
      | run c =>
        rw [hst] at hwf'
        obtain ⟨l₀, nx, s₁, hrun, rfl⟩ := moveOk_step hk hst hmv
        rw [cfgAfter_self hk] at ht
        cases ht
        by_cases hc : ∃ su, c = .init su
        · obtain ⟨su, rfl⟩ := hc
          by_cases hr : t = Tid.root
          · rcases hwf'.2 with ⟨f, args, fn, rfl, -⟩ | ⟨ct, rfl, -⟩
            · have h1 := ctl_init_errno (i := t) (st₀ := th.st) (f := f) (args := args) hsp hr _ _
                l₀ nx s₁ hrun
              have h2 := (ctl_init_globals (i := t) (st₀ := th.st) hsp hr _ _ l₀ nx s₁ hrun).1
              exact ⟨⟨_, h2⟩, fun p hp => ⟨fun _ => h1 p hp, fun h => absurd hr h⟩⟩
            · exact errnoObjOk_of_addrs hobj
                (ctl_init_pure_root (i := t) (st₀ := th.st) (ct := ct) hsp hr _ _ l₀ nx s₁ hrun)
          · obtain ⟨-, ct, rfl, -⟩ := (hinit _ hst).resolve_left hr
            obtain ⟨p, h1, h0, h2, hkd⟩ := ctl_init_child (i := t) (st₀ := th.st) (ct := ct) hsp hr
              _ _ l₀ nx s₁ hrun
            obtain ⟨⟨N, hG⟩, -⟩ := hobj
            have hG' : GlobalsBelow s₁.addrs.globals N := by rw [h1]; exact hG
            refine ⟨⟨N, hG'⟩, fun p' hp' => ⟨fun h => absurd h hr, fun _ => ?_⟩⟩
            have hp'' : s₁.addrs.errno = some p' := hp'
            rw [h1] at hp''
            cases hp''
            exact ⟨ne_global_of_thread hG' (.inr h2) hr, h0, fun h => by rw [hkd] at h; cases h⟩
        · exact errnoObjOk_of_addrs hobj (ctl_addrs (i := t) (st₀ := th.st) hfr hsp hwf'.1.1
            (fun su h => hc ⟨su, h⟩) _ _ l₀ nx s₁ hrun)
      | blocked w =>
        cases w with
        | join u kr =>
          obtain ⟨r, th'', hk'', -, hss⟩ := ctl_wake hk hst hmv
          rw [ht] at hk''
          cases hk''
          exact errnoObjOk_of_addrs hobj (by rw [hss])
        | cond _ _ => rw [hst] at hwf'; exact hwf'.elim
        | bar _ => rw [hst] at hwf'; exact hwf'.elim
        | detach _ _ => rw [hst] at hwf'; exact hwf'.elim
      | done r =>
        exfalso
        unfold MoveOk FVM.Concurrency.move at hmv
        rw [hk] at hmv
        simp [hst] at hmv
    · cases hst : th.status with
      | run c =>
        rw [hst] at hwf'
        obtain ⟨l₀, nx, s₁, hrun, rfl⟩ := moveOk_step hk hst hmv
        obtain ⟨c₀, s₀, kk, kd, rfl, -, -, -⟩ := after_get_new hk hn ht
        have hA : s₁.addrs = th.st.addrs := by
          by_cases hc : ∃ su, c = .init su
          · obtain ⟨su, rfl⟩ := hc
            exfalso
            rcases hwf'.2 with ⟨f, args, fn, rfl, -⟩ | ⟨ct, rfl, -⟩
            · cases ctl_init (i := i) (st₀ := th.st) hsp _ _ l₀ _ s₁ hrun
            · cases ctl_init_pure (i := i) (st₀ := th.st) hsp _ _ l₀ _ s₁ hrun
          · exact ctl_addrs (i := i) (st₀ := th.st) hfr hsp hwf'.1.1 (fun su h => hc ⟨su, h⟩) _ _
              l₀ _ s₁ hrun
        obtain ⟨th'', h1, hu⟩ := child_state hfr hsp hwf hk hmv hn ht
        rw [after_get_self hk] at h1
        cases h1
        obtain ⟨⟨N, hG⟩, -⟩ := hobj
        have hG' : GlobalsBelow th'.st.addrs.globals N := by
          rw [hu]; show GlobalsBelow s₁.addrs.globals N; rw [hA]; exact hG
        have he : th'.st.addrs.errno = none := by rw [hu]; rfl
        exact ⟨⟨⟨N, hG'⟩, fun p hp => by rw [he] at hp; cases hp⟩, fun _ => he⟩
      | blocked w =>
        cases w with
        | join u kr => rw [wake_no_new hk hst hmv hn] at ht; cases ht
        | _ => rw [hst] at hwf'; exact hwf'.elim
      | done r =>
        exfalso
        unfold MoveOk FVM.Concurrency.move at hmv
        rw [hk] at hmv
        simp [hst] at hmv
  refine ⟨hobj'.1, fun su h => ?_, hni.2⟩
  rcases hni.1 su with hne | ⟨hti, ct, rfl, hct⟩
  · exact absurd h hne
  · exact .inr ⟨hobj'.2 hti, ct, rfl, hct⟩

end Move

end LLVM2Lean.IR.ThreadWalk
