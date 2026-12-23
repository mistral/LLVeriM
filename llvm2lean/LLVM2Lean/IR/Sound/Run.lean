import LLVM2Lean.IR.Sound.Main

/-!
# Checker soundness of the whole-program run (docs: reading a module, "The checker is sound")

`IR.run` initialises the module (`initModule`), then runs the machine above the start frame
(`rootStack`). Initialisation establishes the invariant `Inv m 0` (`ST.initModule`): it allocates
the blocks and fills the address table, then evaluates each initialiser under `InitInv`, a
`ConstInv` that also records that each global's block can hold its initialiser (`GlobalBlock`;
memory operations never resize a block, `KeepsSizes`). When the entry function returns `v`, the start frame runs the `__cxa_atexit`
handlers (`exitStep`), each a call of the module, and then returns `v`; an exception out of the
entry function passes through it.

The start frame is no frame of a call (`EnvFrame.NotStart` excludes it), so it has its own frame
assertion, `RootFrame`: once the entry function of the call `c` has returned `v`, the frame is in
exit processing to end as `.ret v`, and `v` is a result of `c`. Its loop is an activation with its
own frame assertion whose callees meet the call contract (`FrameInv.iter_local`,
`FrameInv.contBig`), so the machine above `rootStack` keeps the call contract
(`ST.runM_rootStack`). Together: `ST.runModule`, and the corollary `Module.run_not_illFormed`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR
variable {w : Who}

variable {m : Module}

/-! ## Module initialisation -/

/-- `mm'` keeps every block of `mm`, at its size. -/
def KeepsSizes (mm mm' : Mem) : Prop :=
  ∀ b k, mm.meta? b = some k → ∃ k', mm'.meta? b = some k' ∧ k'.size = k.size

namespace KeepsSizes
variable {mm mm' mm'' : Mem}

theorem refl (mm : Mem) : KeepsSizes mm mm := fun _ k h => ⟨k, h, rfl⟩

theorem trans (h : KeepsSizes mm mm') (h' : KeepsSizes mm' mm'') : KeepsSizes mm mm'' :=
  fun b k hk => by
    obtain ⟨k', hk', hs⟩ := h b k hk
    obtain ⟨k'', hk'', hs'⟩ := h' b k' hk'
    exact ⟨k'', hk'', hs'.trans hs⟩

theorem of_blocks (h : mm'.blocks = mm.blocks) : KeepsSizes mm mm' :=
  fun b k hk => ⟨k, by simpa [Mem.meta?, h] using hk, rfl⟩

theorem push (k : BlockMeta) : KeepsSizes mm { mm with blocks := mm.blocks.push k } :=
  fun b k' hk => by
    refine ⟨k', ?_, rfl⟩
    have hb : b < mm.blocks.size := Mem.meta?_lt hk
    simp only [Mem.meta?] at hk ⊢
    simp [Array.getElem?_push, Nat.ne_of_lt hb, hk]

theorem modifyMeta {f : BlockMeta → BlockMeta} (hf : ∀ k, (f k).size = k.size) (b : BlockId) :
    KeepsSizes mm (mm.modifyMeta b f) := fun b' k hk => by
  simp only [Mem.meta?, Mem.modifyMeta, Array.getElem?_modify] at hk ⊢
  split
  · subst_vars; rw [hk]; exact ⟨f k, rfl, hf k⟩
  · exact ⟨k, hk, rfl⟩

theorem alloc {size align : Nat} {kind : Kind} {live : Live} {c : Nat} {u l : Bool}
    {sp : AddrSpace} {p : Ptr} (h : mm.alloc size align kind live c u l sp = .ok (p, mm')) :
    KeepsSizes mm mm' ∧ ∃ k, mm'.meta? p.blk = some k ∧ k.size = size := by
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok h
  exact ⟨push _, { size, align, addr := BitVec.ofNat 64 x, kind, space := sp, unnamed := u,
                   label := l, startsDead := live == .dead, live }, by simp [Mem.meta?], rfl⟩

theorem initGlobal {b : BlockId} {t : Ty} {v : Val} (h : mm.initGlobal b t v = .ok mm') :
    KeepsSizes mm mm' ∧ mm'.frames = mm.frames := by
  unfold Mem.initGlobal at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h; exact ⟨of_blocks rfl, rfl⟩
    · cases h
  · cases h

end KeepsSizes

/-- The block at `p` can hold the global `g`: its initialiser, or a declaration's environment
bytes, one per byte of its allocation. -/
def GlobalBlock (mm : Mem) (g : Global) (p : Ptr) : Prop :=
  ∃ k, mm.meta? p.blk = some k ∧ g.ty.allocSize ≤ k.size

theorem GlobalBlock.keep {mm mm' : Mem} (h : KeepsSizes mm mm') {g : Global} {p : Ptr}
    (hg : GlobalBlock mm g p) : GlobalBlock mm' g p := by
  obtain ⟨k, hk, hs⟩ := hg
  obtain ⟨k', hk', hs'⟩ := h _ k hk
  exact ⟨k', hk', hs' ▸ hs⟩

/-- What module initialisation keeps before the address table is set: no frame, no active
function, no exit handler. -/
def InitBase (s : St) : Prop := s.mem.frames = [] ∧ s.active = [] ∧ s.atexit.handlers = []

theorem InitBase.bump {s : St} (h : InitBase s) (k : ChoiceKind) : InitBase (HasTicks.bump s k) := h

theorem InitBase.setMem {s : St} (h : InitBase s) {mm : Mem} (hf : mm.frames = s.mem.frames) :
    InitBase (s.setMem mm) := ⟨hf.trans h.1, h.2⟩

/-- `allocCode n u` allocates `n` blocks, keeping an assertion that ticks and its code
allocations (the `i`-th with flag `u i`) keep. -/
theorem ST.allocCode {J : St → Prop} {u : Nat → Bool} (hb : ∀ s k, J s → J (HasTicks.bump s k))
    (ha : ∀ s c i p mm, J s → s.mem.allocFunc c (u i) = .ok (p, mm) → J (s.setMem mm))
    (n : Nat) : ST J (IR.allocCode n u) (fun ps s => ps.size = n ∧ J s) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine (ST.forIn_prefix (fun pre ps s => ps.size = pre.length ∧ J s) (fun pre x ps => ?_) _ []
    #[]).pre (fun s h => ⟨rfl, h⟩) |>.bind fun ps => ST.pure ps fun s ⟨h1, h2⟩ => ⟨by simpa [Std.Legacy.Range.size] using h1, h2⟩
  refine ST.chooseInt.bind fun c => ?_
  refine (ST.liftMem (P := fun s => ∃ s₀, (ps.size = pre.length ∧ J s₀) ∧ s = HasTicks.bump s₀ .int)
    (Q := fun p s => ps.size = pre.length ∧ J s) fun s hs => ?_).bind fun p => ?_
  · obtain ⟨s₀, ⟨h1, h2⟩, rfl⟩ := hs
    cases h : (HasTicks.bump s₀ ChoiceKind.int).mem.allocFunc c (u x) with
    | error e =>
      simp only [Mem.allocFunc, Mem.alloc] at h
      split at h <;> cases h; trivial
    | ok pm => exact ⟨h1, ha _ c x pm.1 pm.2 (hb _ _ h2) h⟩
  · exact ST.pure _ fun s ⟨h1, h2⟩ => ⟨_, rfl, by simp [h1], h2⟩

/-- The address table has an entry for the block address `key`. -/
def Present (bl : List ((FnId × Label) × Ptr)) (key : FnId × Label) : Prop :=
  ((bl.find? (·.1 == key)).map (·.2)).isSome = true

theorem Present.cons {bl : List ((FnId × Label) × Ptr)} {key : FnId × Label} (h : Present bl key)
    (e : (FnId × Label) × Ptr) : Present (e :: bl) key := by
  unfold Present at h ⊢
  rw [List.find?_cons]; split <;> simp_all

theorem Present.head (bl : List ((FnId × Label) × Ptr)) (key : FnId × Label) (p : Ptr) :
    Present ((key, p) :: bl) key := by
  simp [Present]

/-- Before the address table is set: `InitBase`, and the blocks `gs` hold the globals'
initialisers. -/
def InitPre (m : Module) (gs : Array Ptr) (s : St) : Prop :=
  InitBase s ∧ ListRel (GlobalBlock s.mem) m.globals.toList gs.toList

theorem InitPre.bump {gs : Array Ptr} {s : St} (h : InitPre m gs s) (k : ChoiceKind) :
    InitPre m gs (HasTicks.bump s k) := h

theorem InitPre.alloc {gs : Array Ptr} {s : St} (h : InitPre m gs s) {size align : Nat} {kind : Kind}
    {live : Live} {c : Nat} {u l : Bool} {sp : AddrSpace} {p : Ptr} {mm : Mem}
    (ha : s.mem.alloc size align kind live c u l sp = .ok (p, mm)) : InitPre m gs (s.setMem mm) :=
  ⟨h.1.setMem (Mem.alloc_frames ha), h.2.imp fun _ _ => GlobalBlock.keep (KeepsSizes.alloc ha).1⟩


/-- After the address table is set: the state invariant, and the blocks `gs` hold the globals'
initialisers. -/
def InitInv (m : Module) (gs : Array Ptr) (s : St) : Prop :=
  Inv m 0 s ∧ ListRel (GlobalBlock s.mem) m.globals.toList gs.toList

theorem InitInv.keep {gs : Array Ptr} {s : St} (h : InitInv m gs s) {mm : Mem}
    (hk : KeepsSizes s.mem mm) (hf : mm.frames = s.mem.frames) : InitInv m gs (s.setMem mm) :=
  ⟨h.1.setMem (by rw [hf]; exact h.1.frames), h.2.imp fun _ _ => GlobalBlock.keep hk⟩

/-- The constants of the initialisers evaluate under `InitInv`. -/
def InitInv.const (m : Module) (gs : Array Ptr) : ConstInv m where
  I := InitInv m gs
  ok _ h := h.1.1
  expose s q h :=
    (show InitInv m gs (s.noteHeld s.mem.meta? [q]) from
      ⟨⟨⟨h.1.1.1, h.1.1.2, h.1.1.3, h.1.1.4, h.1.1.5, h.1.1.6⟩, h.1.2⟩, h.2⟩).keep
      (KeepsSizes.modifyMeta (f := fun k => { k with escaped := true }) (fun _ => rfl) q.blk) rfl
  tagged _ h := ⟨⟨⟨h.1.1.1, h.1.1.2, h.1.1.3, h.1.1.4, h.1.1.5, h.1.1.6⟩, h.1.2⟩, h.2⟩

/-- **Module initialisation establishes the invariant** (`Inv m 0`), without `illFormed`: the
address table gets one entry per global, function, declaration and block address, and every
initialiser is a constant of its global's type (`Global.wf`), evaluated under `InitInv`, written
into a block at least its store size. -/
theorem ST.initModule (hm : m.wf = .ok ()) :
    ST InitBase (IR.initModule m) (fun _ s => Inv m 0 s) := by
  unfold IR.initModule
  split
  · exact ST.unsupported _
  dsimp only
  -- the globals' blocks
  refine ST.bind (R := fun gs s => InitPre m gs s) ?_ fun gs => ?_
  · rw [← Array.forIn_toList]
    refine ((ST.forIn_prefix (fun pre gs s => InitBase s ∧ ListRel (GlobalBlock s.mem) pre gs.toList)
      (fun pre g gs => ?_) _ [] #[]).pre fun s h => ⟨h, .nil⟩)
    refine ST.chooseInt.bind fun c => ?_
    refine (ST.liftMem
      (P := fun s => ∃ s₀, (InitBase s₀ ∧ ListRel (GlobalBlock s₀.mem) pre gs.toList) ∧
        s = HasTicks.bump s₀ .int)
      (Q := fun p s => (InitBase s ∧ ListRel (GlobalBlock s.mem) pre gs.toList) ∧ GlobalBlock s.mem g p)
      fun s hs => ?_).bind fun p => ?_
    · obtain ⟨s₀, ⟨h1, h2⟩, rfl⟩ := hs
      cases h : (HasTicks.bump s₀ ChoiceKind.int).mem.allocGlobal g.ty.allocSize
        g.blockAlign g.isConst c (g.isConst && g.unnamedAddr) g.space with
      | error e =>
        simp only [Mem.allocGlobal, Mem.alloc] at h
        split at h <;> cases h; trivial
      | ok pm =>
        obtain ⟨q, mm⟩ := pm
        have ha := (KeepsSizes.alloc h)
        obtain ⟨k, hk, hsz⟩ := ha.2
        exact ⟨⟨(h1.bump _).setMem (Mem.alloc_frames h), h2.imp fun _ _ => GlobalBlock.keep ha.1⟩,
          k, hk, hsz ▸ Nat.le_refl g.ty.allocSize⟩
    · exact ST.pure _ fun s ⟨⟨h1, h2⟩, h3⟩ => ⟨_, rfl, h1, by simpa using h2.append (.cons h3 .nil)⟩
  -- the functions' and declarations' blocks
  have hb : ∀ s k, InitPre m gs s → InitPre m gs (HasTicks.bump s k) := fun _ k h => h.bump k
  have ha : ∀ s c u p mm, InitPre m gs s → s.mem.allocFunc c u = .ok (p, mm) →
      InitPre m gs (s.setMem mm) := fun _ _ _ _ _ h hc => h.alloc hc
  refine (ST.allocCode hb (fun s c _ p mm => ha s c _ p mm) m.funcs.size).bind fun funcs => ?_
  refine ST.pure_pre fun hfs => ?_
  refine (ST.allocCode hb (fun s c _ p mm => ha s c _ p mm) m.decls.size).bind fun decls => ?_
  refine ST.pure_pre fun hds => ?_
  -- the block addresses
  refine ST.bind (R := fun bl s => InitPre m gs s ∧ ∀ x ∈ m.funcs.toList.zipIdx, ∀ l < x.1.addrCount,
    Present bl (x.2, l)) ?_ fun bl => ?_
  · refine ((ST.forIn_prefix (fun pre bl s => InitPre m gs s ∧ ∀ x ∈ pre, ∀ l < x.1.addrCount,
      Present bl (x.2, l)) (fun pre x bl => ?_) _ [] []).pre fun s h => ⟨h, by simp⟩).post
      fun _ _ h => by simpa using h
    obtain ⟨fn, f⟩ := x
    dsimp only
    refine ST.bind (R := fun bl s => InitPre m gs s ∧ (∀ x ∈ pre, ∀ l < x.1.addrCount,
      Present bl (x.2, l)) ∧ ∀ l < fn.addrCount, Present bl (f, l)) ?_ fun bl' => ?_
    · refine ((ST.forIn_prefix (fun q bl s => InitPre m gs s ∧ (∀ x ∈ pre, ∀ l < x.1.addrCount,
        Present bl (x.2, l)) ∧ ∀ l ∈ q, Present bl (f, l)) (fun q l bl => ?_) _ [] bl).pre
        fun s ⟨h1, h2⟩ => ⟨h1, h2, by simp⟩).post fun _ _ ⟨h1, h2, h3⟩ =>
          ⟨h1, h2, fun l hl => h3 l (by simpa using hl)⟩
      refine ST.chooseInt.bind fun c => ?_
      refine (ST.liftMem (P := fun s => ∃ s₀, (InitPre m gs s₀ ∧ (∀ x ∈ pre, ∀ l < x.1.addrCount,
          Present bl (x.2, l)) ∧ ∀ l ∈ q, Present bl (f, l)) ∧ s = HasTicks.bump s₀ .int)
        (Q := fun _ s => InitPre m gs s ∧ (∀ x ∈ pre, ∀ l < x.1.addrCount,
          Present bl (x.2, l)) ∧ ∀ l ∈ q, Present bl (f, l)) fun s hs => ?_).bind fun p => ?_
      · obtain ⟨s₀, ⟨h1, h2, h3⟩, rfl⟩ := hs
        cases h : (HasTicks.bump s₀ ChoiceKind.int).mem.allocFunc c (label := true) with
        | error e =>
          simp only [Mem.allocFunc, Mem.alloc] at h
          split at h <;> cases h; trivial
        | ok pm => exact ⟨(h1.bump _).alloc h, h2, h3⟩
      · refine ST.pure _ fun s ⟨h1, h2, h3⟩ => ⟨_, rfl, h1, fun x hx l hl => (h2 x hx l hl).cons _,
          fun l' hl' => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hl'
        rcases hl' with hl' | rfl
        · exact (h3 l' hl').cons _
        · exact Present.head _ _ _
    · refine ST.pure _ fun s ⟨h1, h2, h3⟩ => ⟨_, rfl, h1, fun x hx l hl => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h2 x hx l hl
      · exact h3 l hl
  -- the address table
  refine (ST.modify (Q := fun _ s => InitInv m gs s) fun s hs => ?_).bind fun _ => ?_
  · obtain ⟨⟨⟨hfr, hact, hh⟩, hg⟩, hbl⟩ := hs
    refine ⟨⟨{ globals := ?_, funcs := hfs, decls := hds, blocks := ?_, active := ?_, handlers := ?_ },
      by simp [StG.setAddrs, hfr]⟩, hg⟩
    · simpa using hg.length_eq.symm
    · intro f fn l hf hl
      exact hbl (fn, f) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hf)) l hl
    · simp [StG.setAddrs, hact]
    · simp [StG.setAddrs, hh]
  -- the initialisers
  refine (ST.forIn_list (fun _ s => InitInv m gs s) fun x hx _ => ?_).bind fun _ =>
    ST.pure _ fun _ h => h.1
  obtain ⟨g, p⟩ := x
  have hgm : g ∈ m.globals.toList := List.of_mem_zip hx |>.1
  obtain ⟨hsized, hinit⟩ := Global.wf_facts (Module.wf_global hm hgm)
  dsimp only
  split
  · rename_i c hc
    obtain ⟨hcw, hct⟩ := hinit c hc
    refine (constOk_aux c (InitInv.const m gs) hcw (hct ▸ hsized)
      (Const.gepSigned_of_wf c hcw)).bind fun v => ?_
    refine (ST.memWrite (P := fun s => ConstVal c v ∧ InitInv m gs s)
      (Q := fun _ s => InitInv m gs s) fun s ⟨hv, h⟩ => ?_).bind fun _ => ST.pure _ fun _ h => h
    obtain ⟨k, hk, hsz⟩ := h.2.mem_zip hx
    have hadm : g.ty.admits v = true := admits_of_hasTy _ _ (hct ▸ hv.1)
    cases hig : s.mem.initGlobal p.blk g.ty v with
    | error e =>
      unfold Mem.initGlobal at hig
      split at hig
      · cases hig; trivial
      · simp [hk, hadm, Nat.le_trans (Ty.storeSize_le_allocSize g.ty) hsz] at hig
    | ok mm =>
      have ⟨hks, hfr⟩ := KeepsSizes.initGlobal hig
      exact h.keep hks hfr
  · -- a declaration: the environment's bytes, which always fit its block (`Mem.initGlobal_ofEnv`)
    refine (ST.chooseEnvs (P := InitInv m gs) (fun _ h => ⟨h.1.bump .env, h.2⟩)
      g.ty.allocSize).bind fun ks => ?_
    refine (ST.memWrite (P := fun s => ks.length = g.ty.allocSize ∧ InitInv m gs s)
      (Q := fun _ s => InitInv m gs s) fun s ⟨_, h⟩ => ?_).bind fun _ => ST.pure _ fun _ h => h
    obtain ⟨k, hk, hsz⟩ := h.2.mem_zip hx
    have hig := Mem.initGlobal_ofEnv ks hk hsz
    rw [hig]
    have ⟨hks, hfr⟩ := KeepsSizes.initGlobal hig
    exact h.keep hks hfr

/-! ## The start frame -/

theorem sem_fstep_env (cfg : SemCfg) (e : EnvFrame) : (sem cfg m).fstep (.env e) = envStep cfg m e :=
  rfl

theorem sem_resume_env (cfg : SemCfg) (e : EnvFrame) (r : Ret) :
    (sem cfg m).resume (.env e) r = EnvFrame.resume e r := rfl

/-- **The start frame after the entry function returned**, for the entry call `c`: in exit
processing to end as `.ret v`, with `v` a result of `c`. -/
def RootFrame (m : Module) (c : CallTarget) : CallFrame → Prop
  | .env e => ∃ v, e.exit = some (.ret v) ∧ c.RetOk m (.ret v)
  | .fn _ => False

/-- The postcondition of a step of the start frame at depth `g`: the frame continues, the run
returns with the entry call's postcondition, or an exit handler is called from `Pre`. -/
def RootStepOk (m : Module) (g : Nat) (c : CallTarget) : StepRes → St → Prop
  | .inl fr, s => RootFrame m c fr ∧ Inv m g s
  | .inr (.inl r), s => Post m g c r s
  | .inr (.inr (c', fr)), s => RootFrame m c fr ∧ Pre m g c' s

/-- The postcondition of a resumption of the start frame. -/
def RootResumeOk (m : Module) (g : Nat) (c : CallTarget) : CallFrame ⊕ Ret → St → Prop
  | .inl fr, s => RootFrame m c fr ∧ Inv m g s
  | .inr r, s => Post m g c r s

/-- **A step of the start frame** calls the next exit handler, with arguments that fit it, or
returns the entry function's result. -/
theorem ST.rootStep (cfg : SemCfg) (g : Nat) (c : CallTarget) (fr : CallFrame) :
    ST (fun s => RootFrame m c fr ∧ Inv m g s) ((sem cfg m).fstep fr) (RootStepOk m g c) := by
  refine ST.pure_pre fun hfr => ?_
  cases fr with
  | fn _ => exact hfr.elim
  | env e =>
    obtain ⟨v, hv, hret⟩ := hfr
    rw [sem_fstep_env]
    unfold IR.envStep
    split
    · rename_i how hhow
      rw [hv] at hhow; cases hhow
      exact ST.exitStep_of (by simp) (fun v' s h hs => by cases h; exact ⟨hs, hret⟩)
        fun c' s hc' hs => ⟨⟨v, hv, hret⟩, hs, hc'⟩
    · rename_i hnone
      exact absurd hv (hnone _)

/-- **A resumption of the start frame** after an exit handler returned continues exit
processing; an exception out of a handler is `trap`. -/
theorem ST.rootResume (cfg : SemCfg) (g : Nat) (c : CallTarget) (fr : CallFrame) (c' : CallTarget)
    (r : Ret) (hfr : RootFrame m c fr) :
    ST (Post m g c' r) ((sem cfg m).resume fr r) (RootResumeOk m g c) := by
  cases fr with
  | fn _ => exact hfr.elim
  | env e =>
    obtain ⟨v, hv, hret⟩ := hfr
    rw [sem_resume_env]
    cases r with
    | ret w =>
      simp only [EnvFrame.resume, hv]
      exact ST.pure _ fun _ h => ⟨⟨v, hv, hret⟩, h.1⟩
    | unwind p =>
      simp only [EnvFrame.resume, hv]
      exact (ST.emit _).bind fun _ => ST.throw (e := .trap) trivial

/-- **The start frame receives the entry call's result**: a returned value begins exit
processing; an exception passes through. -/
theorem ST.startResume (cfg : SemCfg) (g : Nat) (c : CallTarget) (r : Ret) :
    ST (Post m g c r) ((sem cfg m).resume (.env EnvFrame.start) r) (RootResumeOk m g c) := by
  rw [sem_resume_env]
  cases r with
  | ret v =>
    simp only [EnvFrame.resume, EnvFrame.start]
    refine (ST.modify (Q := fun _ s => Post m g c (.ret v) s) fun s ⟨hs, hr⟩ =>
      ⟨⟨hs.ok.setAtexit fun hd h => hs.ok.handlers hd h, hs.frames⟩, hr⟩).bind fun _ => ?_
    exact ST.pure _ fun _ ⟨hs, hr⟩ => ⟨⟨v, rfl, hr⟩, hs⟩
  | unwind p =>
    simp only [EnvFrame.resume, EnvFrame.start]
    exact (ST.emit _).bind fun _ => ST.throw (e := .trap) trivial

/-! ## The machine above the start frame -/

/-- **The machine above the start frame keeps the call contract**: a call started at depth `g`
from `Pre`, run above `rootStack`, ends (if it ends) in `Post` and never raises `illFormed`; the
exit handlers run between the entry function's return and the end are calls of the module from
`Pre`. -/
theorem ST.runM_rootStack {cfg : SemCfg} (S : FrameSteps cfg m) (g : Nat) (c : CallTarget) :
    ST (Pre m g c) (runM (sem cfg m) (.call c rootStack)) (Post m g c) := by
  let I := frameInv S
  let J : CallFrame → SemM.Assn St Event := fun fr _ s _ => RootFrame m c fr ∧ Inv m g s
  let Q : Ret → SemM.Assn St Event := fun r _ s _ => Post m g c r s
  have hpost : ∀ x : StepRes, ∀ o s h, RootStepOk m g c x s →
      stepPost J Q (fun fr c' => ⌜RootFrame m c fr⌝ ⊓ I.pre g c') x o s h := by
    intro x o s h hx
    match x, hx with
    | .inl _, hx => exact hx
    | .inr (.inl _), hx => exact hx
    | .inr (.inr (c', fr)), ⟨hr, hp⟩ =>
      simp only [stepPost_call, meet_apply, meet_prop_eq_and, CompleteLattice.ofProp_apply,
        ofProp_prop_eq]
      exact ⟨hr, hp⟩
  have hres : ∀ x : CallFrame ⊕ Ret, ∀ o s h, RootResumeOk m g c x s → resumePost J Q x o s h :=
    fun x _ _ _ hx => by cases x <;> exact hx
  have hstep : ∀ fr, Triple ((sem cfg m).fstep fr) (J fr)
      (stepPost J Q (fun s c' => ⌜RootFrame m c s⌝ ⊓ I.pre ((fun _ _ => g) s c') c')) noIll :=
    fun fr => ⟨fun o s hh hs => Triple.entails_wp_of_post (ST.rootStep cfg g c fr)
      (fun x o s h hx => hpost x o s h hx) o s hh hs⟩
  have hresume : ∀ fr c' r, RootFrame m c fr → Triple ((sem cfg m).resume fr r)
      (I.post ((fun _ _ => g) fr c') c' r) (resumePost J Q) noIll :=
    fun fr c' r hfr => ⟨fun o s hh hs => Triple.entails_wp_of_post
      (ST.rootResume cfg g c fr c' r hfr) (fun x o s h hx => hres x o s h hx) o s hh hs⟩
  refine I.runM_call g c rootStack (Q := Q) fun r => ?_
  have hnil : (contBig (sem cfg m) (.env EnvFrame.start) r >>= resumeBig (sem cfg m) []) =
      contBig (sem cfg m) (.env EnvFrame.start) r := bind_pure _
  rw [rootStack, resumeBig_cons, hnil]
  exact I.contBig J Q (fun fr _ => RootFrame m c fr) (fun _ _ => g) (fun _ => divOK_noIll _)
    hstep hresume ⟨fun o s hh hs => Triple.entails_wp_of_post (ST.startResume cfg g c r)
      (fun x o s h hx => hres x o s h hx) o s hh hs⟩

/-! ## The whole-program run -/

/-- The initial state of `runAt` satisfies `InitBase`. -/
theorem InitBase.empty : InitBase { mem := Mem.empty } := ⟨rfl, rfl, rfl⟩

/-- **The whole-program run keeps the call contract**: from a state with no frame, no active
function and no exit handler, `IR.run` of a defined function `f` with arguments of its parameter
types initialises the module, runs `f` and the exit handlers, never raises `illFormed`, and if it
returns a value, that value has `f`'s return type. The environment's obligations are the main
thread's (`Who.main`), whose run `IR.run` is. -/
theorem ST.runModule {cfg : SemCfg} (hm : m.wf = .ok ())
    (hL : haveI : Who := Who.main; LibcExecOk cfg m) (hA : haveI : Who := Who.main; EnvActOk cfg m)
    {f : FnId} {fn : Func} (hf : m.funcs[f]? = some fn) {args : List Val}
    (hargs : Val.haveTys args fn.ty.params = true) :
    ST InitBase (IR.run cfg m f args) (Post m 0 { code := .fn f, args }) := by
  have hl := Typing.haveTys_length hargs
  unfold IR.run
  refine (ST.initModule hm).bind fun _ => ?_
  refine ((ST.runM_rootStack (frameSteps hm hL hA) 0 { code := .fn f, args }).pre
    fun s h => ⟨h, fn, hf, by rw [← hl, List.take_length]; exact hargs, Or.inr hl⟩).bind fun r => ?_
  cases r with
  | ret v => exact ST.pure _ fun _ h => h
  | unwind _ => exact ST.throw (e := .trap) trivial

/-- **No whole-program run of a checked module ends in `illFormed`** (docs: reading a module, "The
checker is sound"), at every oracle: the reference run `runAt` (`IR.run` from the empty memory) of a
defined function with arguments of its parameter types. Assumed, each a named hypothesis: the two
hypotheses on the environment (`LibcExecOk`, `EnvActOk`; both hold for a module without
declarations, and `LibcExecOk` is false for one that declares a built-in that can set `errno`), for
the main thread (`Who.main`), whose run it is. -/
theorem Module.run_not_illFormed {cfg : SemCfg} (hm : m.wf = .ok ())
    (hL : haveI : Who := Who.main; LibcExecOk cfg m) (hA : haveI : Who := Who.main; EnvActOk cfg m)
    {f : FnId} {fn : Func} (hf : m.funcs[f]? = some fn) {args : List Val}
    (hargs : Val.haveTys args fn.ty.params = true) (o : Orc) :
    ∀ l e s', runAt cfg m f args o = .ret l (.error e, s') → ¬ IsIllFormed e := by
  intro l e s' hrun ⟨w, hw⟩
  have key := (ST.runModule hm hL hA hf hargs).run (o := o) InitBase.empty
  rw [show (IR.run cfg m f args).run o { mem := Mem.empty } = runAt cfg m f args o from rfl, hrun] at key
  subst hw; exact key

end LLVM2Lean.IR.Sound
