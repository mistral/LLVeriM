import Equiv.Ops.MemInvInitMain
import LLVM2Lean.IR.CallKept.Keeps

/-!
# LLVM2Lean's module initialisation, inverted

What a returning run of `initModule` (`../../llvm2lean/LLVM2Lean/IR/Sem/Run.lean`)
and of `mainSetupL` (`Sim/LCfg.lean`) did to the memory, as pure data about memories (no Vellvm):

* `GChain m gs ps m'`: one `allocGlobal` per global, in order, from `m` to `m'`, giving the
  pointers `ps`;
* `FChain m m'`: any number of `allocFunc` steps (the code blocks of the functions, declarations
  and block labels);
* `IChain m gps m'`: the initialiser loop over the globals zipped with their pointers: a global
  without initialiser gets the environment's bytes (`chooseEnvs` answers `ks`, written as
  `Val.ofEnv` at `[allocSize x i8]`; LLVM2Lean `IR/Sem/Run.lean`), one with
  `init = some c` writes `c`'s value (`initGlobal`).

Results:
* `initModule_inv`: a `KT` triple from `s0` to the final state, relating its memory to `s0.mem`.
* `initModule_run_inv`: the same, read off a returning run.
* `mainSetupL_run_inv`: `mainSetupL m f "todo"` from `St.init`, then `argvSetupL "todo"`'s two
  allocations and writes (the string, `MemInvLateExamples.strBytes "todo"`, then `argv`).
* helpers: `GChain.blocks` (the `i`-th pointer is the block `m.blocks.size + i` at offset 0, with
  the allocated metadata), `FChain.meta?_old` and `IChain.meta?` (existing blocks keep their
  metadata).
-/

namespace Equiv.Ops.MemInvInitF4

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept

/-! ## The chains -/

/-- The globals' allocations (`Run.lean:100`), in order. -/
inductive GChain : Mem → List Global → List Ptr → Mem → Prop
  | nil (m : Mem) : GChain m [] [] m
  | cons {m m1 m' : Mem} {g : Global} {gs ps} {p : Ptr} (c : Nat)
      (h : m.allocGlobal g.ty.allocSize g.blockAlign g.isConst c (g.isConst && g.unnamedAddr)
        g.space .all = .ok (p, m1))
      (tl : GChain m1 gs ps m') : GChain m (g :: gs) (p :: ps) m'

/-- Code blocks: any number of `allocFunc` steps. -/
inductive FChain : Mem → Mem → Prop
  | refl (m : Mem) : FChain m m
  | step {m m1 m' : Mem} (c : Nat) (u l : Bool) (p : Ptr) (h : m.allocFunc c u l = .ok (p, m1))
      (tl : FChain m1 m') : FChain m m'

section
variable [Who]

/-- The initialiser loop over the globals and their pointers (`IR/Sem/Run.lean:167-175`). In
LLVM2Lean, a global without initialiser is not skipped: its block gets the environment's
bytes, `Val.ofEnv` of the `chooseEnvs` answers `ks` at `[allocSize x i8]`. -/
inductive IChain : Mem → List (Global × Ptr) → Mem → Prop
  | nil (m : Mem) : IChain m [] m
  | none {m m1 m' : Mem} {g : Global} {p : Ptr} {rest} (h : g.init = Option.none) (ks : List Nat)
      (hw : m.initGlobal p.blk (.arr g.ty.allocSize (.int 8)) (Val.ofEnv g.ty.allocSize ks) = .ok m1)
      (tl : IChain m1 rest m') : IChain m ((g, p) :: rest) m'
  | some {m m1 m' : Mem} {g : Global} {p : Ptr} {rest} (c : Const) (v : Val)
      (h : g.init = Option.some c)
      (hv : (Const.eval c : M Val) = pure v) (hw : m.initGlobal p.blk g.ty v = .ok m1)
      (tl : IChain m1 rest m') : IChain m ((g, p) :: rest) m'

end

/-! ## Appending a step -/

theorem GChain.snoc {m m1 m2 : Mem} {gs : List Global} {ps : List Ptr} {g : Global} {p : Ptr}
    (h : GChain m gs ps m1) (c : Nat)
    (e : m1.allocGlobal g.ty.allocSize g.blockAlign g.isConst c (g.isConst && g.unnamedAddr)
      g.space .all = .ok (p, m2)) : GChain m (gs ++ [g]) (ps ++ [p]) m2 := by
  induction h with
  | nil => exact .cons c e (.nil _)
  | cons c' h _ ih => exact .cons c' h (ih e)

theorem FChain.snoc {m m1 m2 : Mem} (h : FChain m m1) {c : Nat} {u l : Bool} {p : Ptr}
    (e : m1.allocFunc c u l = .ok (p, m2)) : FChain m m2 := by
  induction h with
  | refl => exact .step c u l p e (.refl _)
  | step c' u' l' p' h _ ih => exact .step c' u' l' p' h (ih e)

theorem FChain.trans {m m1 m2 : Mem} (h : FChain m m1) (h' : FChain m1 m2) : FChain m m2 := by
  induction h with
  | refl => exact h'
  | step c u l p h _ ih => exact .step c u l p h (ih h')

section
variable [Who]

theorem IChain.snoc_none {m m1 m2 : Mem} {gps : List (Global × Ptr)} {g : Global} {p : Ptr}
    (h : IChain m gps m1) (hg : g.init = Option.none) (ks : List Nat)
    (hw : m1.initGlobal p.blk (.arr g.ty.allocSize (.int 8)) (Val.ofEnv g.ty.allocSize ks) = .ok m2) :
    IChain m (gps ++ [(g, p)]) m2 := by
  induction h with
  | nil => exact .none hg ks hw (.nil _)
  | none h' ks' hw' _ ih => exact .none h' ks' hw' (ih hw)
  | some c v h' hv hw' _ ih => exact .some c v h' hv hw' (ih hw)

theorem IChain.snoc_some {m m1 m2 : Mem} {gps : List (Global × Ptr)} {g : Global} {p : Ptr}
    (h : IChain m gps m1) (c : Const) (v : Val) (hg : g.init = Option.some c)
    (hv : (Const.eval c : M Val) = pure v) (hw : m1.initGlobal p.blk g.ty v = .ok m2) :
    IChain m (gps ++ [(g, p)]) m2 := by
  induction h with
  | nil => exact .some c v hg hv hw (.nil _)
  | none h' ks' hw' _ ih => exact .none h' ks' hw' (ih hw)
  | some c' v' h' hv' hw' _ ih => exact .some c' v' h' hv' hw' (ih hw)

end

/-! ## Metadata facts -/

theorem allocGlobal_eq {m m' : Mem} {size al c : Nat} {ro u : Bool} {sp : AddrSpace} {r : Region}
    {p : Ptr} (h : m.allocGlobal size al ro c u sp r = .ok (p, m')) :
    p = ⟨m.blocks.size, 0, []⟩ ∧ m'.blocks.size = m.blocks.size + 1 ∧
      (∀ b, b < m.blocks.size → m'.meta? b = m.meta? b) ∧
      ∃ x, m'.meta? m.blocks.size = some
        { size := size, align := al, addr := BitVec.ofNat 64 x,
          kind := (if ro then .const else .global), space := sp, region := r, unnamed := u,
          label := false, copy := false, startsDead := false, live := .alive } := by
  unfold Mem.allocGlobal at h
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok h
  refine ⟨rfl, by simp, fun b hb => ?_, x, ?_⟩
  · rw [Mem.meta?_push, ite_eq_right (fun e => absurd e (Nat.ne_of_lt hb))]
  · rw [Mem.meta?_push]; simp

theorem allocFunc_meta?_old {m m' : Mem} {c : Nat} {u l : Bool} {p : Ptr}
    (h : m.allocFunc c u l = .ok (p, m')) :
    m'.blocks.size = m.blocks.size + 1 ∧ ∀ b, b < m.blocks.size → m'.meta? b = m.meta? b := by
  unfold Mem.allocFunc at h
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok h
  exact ⟨by simp, fun b hb => by rw [Mem.meta?_push, ite_eq_right (fun e => absurd e (Nat.ne_of_lt hb))]⟩

/-- **The globals' blocks**: the `i`-th pointer of a `GChain` from `m` is block
`m.blocks.size + i` at offset 0, and that block's metadata in the final memory is the allocated
one; older blocks keep their metadata. -/
theorem GChain.blocks {m m' : Mem} {gs : List Global} {ps : List Ptr} (h : GChain m gs ps m') :
    ps.length = gs.length ∧ m'.blocks.size = m.blocks.size + gs.length ∧
      (∀ b, b < m.blocks.size → m'.meta? b = m.meta? b) ∧
      ∀ i (hi : i < gs.length), ∃ (hp : i < ps.length) (x : Nat), ps[i] = ⟨m.blocks.size + i, 0, []⟩ ∧
        m'.meta? (m.blocks.size + i) = some
          { size := gs[i].ty.allocSize, align := gs[i].blockAlign, addr := BitVec.ofNat 64 x,
            kind := (if gs[i].isConst then .const else .global), space := gs[i].space,
            region := .all, unnamed := gs[i].isConst && gs[i].unnamedAddr, label := false,
            copy := false, startsDead := false, live := .alive } := by
  induction h with
  | nil => exact ⟨rfl, by simp, fun _ _ => rfl, fun i hi => by simp at hi⟩
  | @cons m m1 m' g gs ps p c e tl ih =>
    obtain ⟨hp, hsz, hold, x, hx⟩ := allocGlobal_eq e
    obtain ⟨ihl, ihsz, ihold, ihi⟩ := ih
    refine ⟨by simp [ihl], by simp [ihsz, hsz]; omega, fun b hb => ?_, fun i hi => ?_⟩
    · rw [ihold b (by omega), hold b hb]
    · cases i with
      | zero =>
        refine ⟨by simp, x, by simpa using hp, ?_⟩
        rw [Nat.add_zero, ihold _ (by omega), hx]; rfl
      | succ i =>
        obtain ⟨hp', y, hpi, hy⟩ := ihi i (by simpa using hi)
        refine ⟨by simpa using hp', y, ?_, ?_⟩
        · simpa [hsz, Nat.add_assoc, Nat.add_comm 1 i] using hpi
        · have : m.blocks.size + (i + 1) = m1.blocks.size + i := by omega
          rw [this]; simpa using hy

/-- Code blocks keep the metadata of the blocks that exist. -/
theorem FChain.meta?_old {m m' : Mem} (h : FChain m m') :
    m.blocks.size ≤ m'.blocks.size ∧ ∀ b, b < m.blocks.size → m'.meta? b = m.meta? b := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | step c u l p e _ ih =>
    obtain ⟨hsz, hold⟩ := allocFunc_meta?_old e
    exact ⟨by omega, fun b hb => by rw [ih.2 b (by omega), hold b hb]⟩

theorem initGlobal_blocks {m m' : Mem} {b : BlockId} {t : Ty} {v : Val}
    (h : m.initGlobal b t v = .ok m') : m'.blocks = m.blocks := by
  unfold Mem.initGlobal at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- The initialiser loop writes bytes only: the metadata array is unchanged. -/
theorem IChain.blocks_eq [Who] {m m' : Mem} {gps : List (Global × Ptr)} (h : IChain m gps m') :
    m'.blocks = m.blocks := by
  induction h with
  | nil => rfl
  | none _ _ hw _ ih => rw [ih, initGlobal_blocks hw]
  | some _ _ _ _ hw _ ih => rw [ih, initGlobal_blocks hw]

theorem IChain.meta? [Who] {m m' : Mem} {gps : List (Global × Ptr)} (h : IChain m gps m')
    (b : BlockId) : m'.meta? b = m.meta? b := by
  simp only [Mem.meta?, h.blocks_eq]

/-! ## A prefix-indexed `forIn` rule for `KT` -/

theorem KT.forIn_prefix {β γ : Type} {f : γ → β → M (ForInStep β)} (S : γ → Prop)
    (I : List γ → β → St → Prop)
    (hf : ∀ pre x b, S x → KT (I pre b) (f x b) (fun r s => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' s)) :
    ∀ (xs pre : List γ) (b : β), (∀ x ∈ xs, S x) → KT (I pre b) (forIn xs b f) (I (pre ++ xs))
  | [], pre, b, _ => by
    rw [List.forIn_nil, List.append_nil]; exact KT.pure b fun _ h => h
  | x :: xs, pre, b, hS => by
    rw [List.forIn_cons]
    refine (hf pre x b (hS x (List.mem_cons_self ..))).bind fun r => ?_
    cases r with
    | done b' => exact KT.false.conseq (fun _ ⟨_, h, _⟩ => by cases h) fun _ _ h => h
    | yield b' =>
      refine ((KT.forIn_prefix S I hf xs (pre ++ [x]) b'
        fun y hy => hS y (List.mem_cons_of_mem _ hy)).conseq (fun s ⟨b'', h, hs⟩ => ?_)
        fun _ _ h => by simpa using h)
      cases h; exact hs

/-! ## `initModule` -/

section
variable [Who]

omit [Who] in
theorem KT.chooseInt' [Who] {P : St → Prop} :
    KT P (chooseInt : M Nat) (fun _ s => ∃ s₀, P s₀ ∧ s = HasTicks.bump s₀ .int) :=
  ST.toKT Sound.ST.chooseInt

omit [Who] in
/-- `n` environment answers (`chooseEnvs`, `IR/Sem/Havoc.lean:1108`) keep an invariant that tick
bumps keep: they only bump the environment's tick counter. -/
theorem KT.chooseEnvs' [Who] {P : St → Prop} (hb : ∀ s, P s → P (HasTicks.bump s .env)) (n : Nat) :
    KT P (chooseEnvs n : M (List Nat)) (fun _ => P) :=
  KT.conseq (ST.toKT (Sound.ST.chooseEnvs hb n)) (fun _ h => h) fun _ _ h => h.2

/-- `allocCode` keeps an invariant that tick bumps and `allocFunc` steps keep. -/
theorem kt_allocCode (J : St → Prop) (hb : ∀ s k, J s → J (HasTicks.bump s k))
    (ha : ∀ s c u l p mm, J s → s.mem.allocFunc c u l = .ok (p, mm) → J (s.setMem mm))
    (n : Nat) (u : Nat → Bool) : KT J (IR.allocCode n u : M _) (fun _ => J) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [access_mem, memAccess]
  refine (KT.forIn_list (fun _ => J) fun x _ b => ?_).bind fun ps => KT.pure ps fun _ h => h
  refine KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun _ => J) fun s hs a mm e => ?_).bind fun p => KT.pure _ fun _ h => h
  obtain ⟨s₀, h₀, rfl⟩ := hs
  exact ha _ _ _ _ _ _ (hb _ _ h₀) e

/-- **`initModule`, inverted**: from `s0`, a returning run ends in a state whose memory is
`s0.mem` after the globals' allocations (`GChain`, giving the pointers that the address table
records), code blocks (`FChain`) and the initialisers (`IChain`). -/
theorem initModule_inv {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c → ∃ v, (Const.eval c : M Val) = pure v)
    (s0 : St) :
    KT (fun s => s = s0) (IR.initModule m : M Unit) (fun _ s => ∃ ps mG mC,
      GChain s0.mem m.globals.toList ps mG ∧ FChain mG mC ∧ s.addrs.globals.toList = ps ∧
      IChain mC (m.globals.toList.zip ps) s.mem) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact KT.unsupported _
  -- the globals' blocks
  refine KT.bind (R := fun gs s => GChain s0.mem m.globals.toList gs.toList s.mem) ?_ fun gs => ?_
  · refine ((KT.forIn_prefix (fun _ => True)
      (fun pre gs s => GChain s0.mem pre gs.toList s.mem) (fun pre g gs _ => ?_)
      m.globals.toList [] #[] (fun _ _ => trivial)).conseq
      (fun s hs => by subst hs; exact .nil _) fun _ _ h => by simpa using h)
    refine KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun p s => GChain s0.mem (pre ++ [g]) (gs.toList ++ [p]) s.mem)
      fun s hs p mm e => ?_).bind fun p => KT.pure _ fun s h => ⟨_, rfl, by simpa using h⟩
    obtain ⟨s₀, h₀, rfl⟩ := hs
    exact h₀.snoc c e
  -- the code blocks
  let J : St → Prop := fun s => ∃ mG, GChain s0.mem m.globals.toList gs.toList mG ∧ FChain mG s.mem
  have hb : ∀ s k, J s → J (HasTicks.bump s k) := fun _ _ h => h
  have ha : ∀ s c u l p mm, J s → s.mem.allocFunc c u l = .ok (p, mm) → J (s.setMem mm) :=
    fun _ _ _ _ _ _ ⟨mG, h1, h2⟩ e => ⟨mG, h1, h2.snoc e⟩
  refine (KT.conseq (P' := fun s => GChain s0.mem m.globals.toList gs.toList s.mem) (kt_allocCode J hb ha _ _) (fun s h => ⟨s.mem, h, .refl _⟩)
    fun _ _ h => h).bind fun funcs => ?_
  refine (kt_allocCode J hb ha _ _).bind fun decls => ?_
  refine KT.bind (R := fun _ => J) ?_ fun bl => ?_
  · refine KT.forIn_list (fun _ => J) fun x _ b => ?_
    refine (KT.forIn_list (fun _ => J) fun l _ b' => ?_).bind fun r => KT.pure _ fun s h => h
    refine KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun _ => J) fun s hs a mm e => ?_).bind fun p =>
      KT.pure _ fun s h => h
    obtain ⟨s₀, h₀, rfl⟩ := hs
    exact ha _ _ _ _ _ _ (hb _ _ h₀) e
  -- the address table
  refine (KT.modify (Q := fun _ s => s.addrs.globals = gs ∧ ∃ mG mC,
      GChain s0.mem m.globals.toList gs.toList mG ∧ FChain mG mC ∧ IChain mC [] s.mem)
    fun s ⟨mG, h1, h2⟩ => ⟨rfl, mG, s.mem, h1, h2, .nil _⟩).bind fun _ => ?_
  -- the initialisers
  refine (KT.forIn_prefix (fun x => x.1 ∈ m.globals.toList)
    (fun pre _ s => s.addrs.globals = gs ∧ ∃ mG mC,
      GChain s0.mem m.globals.toList gs.toList mG ∧ FChain mG mC ∧ IChain mC pre s.mem)
    (fun pre x _ hx => ?_) (m.globals.toList.zip gs.toList) [] PUnit.unit
    (fun x hx => (List.of_mem_zip hx).1)).bind fun _ =>
      KT.pure () fun s ⟨h1, mG, mC, h2, h3, h4⟩ => ⟨gs.toList, mG, mC, h2, h3, by rw [h1], h4⟩
  obtain ⟨g, p⟩ := x
  dsimp only at hx ⊢
  split
  · rename_i c hc
    obtain ⟨v, hv⟩ := heval g hx c hc
    rw [hv, pure_bind]
    refine (KT.memWrite (Q := fun _ s => s.addrs.globals = gs ∧ ∃ mG mC,
        GChain s0.mem m.globals.toList gs.toList mG ∧ FChain mG mC ∧ IChain mC (pre ++ [(g, p)]) s.mem)
      fun s ⟨h1, mG, mC, h2, h3, h4⟩ mm e => ⟨h1, mG, mC, h2, h3, h4.snoc_some c v hc hv e⟩).bind
      fun _ => KT.pure _ fun s h => ⟨_, rfl, h⟩
  · -- `init = none`: the environment's bytes (`chooseEnvs`, `Val.ofEnv`; LLVM2Lean
    -- `IR/Sem/Run.lean`)
    rename_i hc
    refine (KT.chooseEnvs' (fun _ h => h) g.ty.allocSize).bind fun ks => ?_
    refine (KT.memWrite (Q := fun _ s => s.addrs.globals = gs ∧ ∃ mG mC,
        GChain s0.mem m.globals.toList gs.toList mG ∧ FChain mG mC ∧ IChain mC (pre ++ [(g, p)]) s.mem)
      fun s ⟨h1, mG, mC, h2, h3, h4⟩ mm e => ⟨h1, mG, mC, h2, h3, h4.snoc_none hc ks e⟩).bind
      fun _ => KT.pure _ fun s h => ⟨_, rfl, h⟩

end

/-- **`initModule`, inverted, on a run** (as the main thread). -/
theorem initModule_run_inv {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {o : Orc} {s0 sL : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o s0 = .ret l (.ok (), sL)) :
    ∃ ps mG mC, GChain s0.mem m.globals.toList ps mG ∧ FChain mG mC ∧
      sL.addrs.globals.toList = ps ∧
      (letI : Who := Who.main; IChain mC (m.globals.toList.zip ps) sL.mem) := by
  letI : Who := Who.main
  have := (initModule_inv heval s0).run (o := o) (s := s0) rfl
  rw [hrun] at this
  exact this

/-! ## `mainSetupL` with file `"todo"` -/

section
variable [Who]

/-- `argvSetupL "todo"`'s two allocations and writes, from memory `mI`; the address table is
kept. -/
theorem argvSetupL_inv (mI : Mem) (A : Addrs) :
    KT (fun s => s.mem = mI ∧ s.addrs = A) (Sim.L.argvSetupL "todo" : M Val)
      (fun v s => s.addrs = A ∧ ∃ pl c c2 str m1 mB, v = .ptr (.val pl) ∧
        mI.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false c = .ok (str, m1) ∧
        (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).allocGlobal 16 8 false c2 =
          .ok (pl, mB) ∧
        s.mem = mB.writeBytes pl.blk 0 (encode .ptr (.ptr (.val str)) ++
          List.replicate 8 (Byte.ofBits 0))) := by
  unfold Sim.L.argvSetupL
  refine KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun str s => s.addrs = A ∧ ∃ m1,
      mI.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false c = .ok (str, m1) ∧ s.mem = m1)
    fun s hs str mm e => ?_).bind fun str => ?_
  · obtain ⟨s₀, ⟨h1, h2⟩, rfl⟩ := hs
    exact ⟨h2, mm, by rw [← h1]; exact e, rfl⟩
  refine (KT.memWrite (Q := fun _ s => s.addrs = A ∧ ∃ m1,
      mI.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false c = .ok (str, m1) ∧
      s.mem = m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo"))
    fun s ⟨h1, m1, h2, h3⟩ mm e => ⟨h1, m1, h2, by cases e; rw [h3]; rfl⟩).bind fun _ => ?_
  refine KT.chooseInt'.bind fun c2 => ?_
  refine (KT.liftMem (Q := fun arr s => s.addrs = A ∧ ∃ m1,
      mI.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false c = .ok (str, m1) ∧
      (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).allocGlobal 16 8 false c2 =
        .ok (arr, s.mem))
    fun s hs arr mm e => ?_).bind fun arr => ?_
  · obtain ⟨s₀, ⟨h1, m1, h2, h3⟩, rfl⟩ := hs
    exact ⟨h1, m1, h2, by rw [← h3]; exact e⟩
  refine (KT.memWrite (Q := fun _ s => s.addrs = A ∧ ∃ m1 mB,
      mI.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false c = .ok (str, m1) ∧
      (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).allocGlobal 16 8 false c2 =
        .ok (arr, mB) ∧
      s.mem = mB.writeBytes arr.blk 0 (encode .ptr (.ptr (.val str)) ++
        List.replicate 8 (Byte.ofBits 0)))
    fun s ⟨h1, m1, h2, h3⟩ mm e => ⟨h1, m1, s.mem, h2, h3, by cases e; rfl⟩).bind fun _ => ?_
  exact KT.pure _ fun s ⟨h1, m1, mB, h2, h3, h4⟩ => ⟨h1, arr, c, c2, str, m1, mB, rfl, h2, h3, h4⟩

end

/-- **`mainSetupL m f "todo"`, inverted**: a run from `St.init` to the call of `f` with
`[i32 1, ptr pl]` is `initModule` (as `initModule_run_inv`, from `Mem.empty`) and then
`argvSetupL "todo"`'s string block, its bytes, `argv`'s block and its bytes. -/
theorem mainSetupL_run_inv {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {f : FnId} {o : Orc} {sL : St} {pl : Ptr}
    (hrun : (Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ ps mG mC mI, GChain Mem.empty m.globals.toList ps mG ∧ FChain mG mC ∧
      sL.addrs.globals.toList = ps ∧
      (letI : Who := Who.main; IChain mC (m.globals.toList.zip ps) mI) ∧
      ∃ c c2 str m1 mB, mI.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false c = .ok (str, m1) ∧
        (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).allocGlobal 16 8 false c2 =
          .ok (pl, mB) ∧
        sL.mem = mB.writeBytes pl.blk 0 (encode .ptr (.ptr (.val str)) ++
          List.replicate 8 (Byte.ofBits 0)) := by
  letI : Who := Who.main
  have hk : KT (fun s => s = St.init) (Sim.L.mainSetupL m f "todo" : M CallTarget)
      (fun ct s => ∃ ps mG mC mI, GChain Mem.empty m.globals.toList ps mG ∧ FChain mG mC ∧
        s.addrs.globals.toList = ps ∧ IChain mC (m.globals.toList.zip ps) mI ∧
        ∃ pl c c2 str m1 mB, ct = ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ ∧
          mI.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false c = .ok (str, m1) ∧
          (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).allocGlobal 16 8 false c2 =
            .ok (pl, mB) ∧
          s.mem = mB.writeBytes pl.blk 0 (encode .ptr (.ptr (.val str)) ++
            List.replicate 8 (Byte.ofBits 0))) := by
    unfold Sim.L.mainSetupL
    refine (initModule_inv heval St.init).bind fun _ => ?_
    refine KT.intro fun s1 ⟨ps, mG, mC, h1, h2, h3, h4⟩ => ?_
    rw [bind_assoc]
    refine (KT.conseq (P' := fun s => s = s1) (argvSetupL_inv s1.mem s1.addrs)
      (fun s hs => by subst hs; exact ⟨rfl, rfl⟩) fun _ _ h => h).bind fun v => ?_
    rw [pure_bind]
    exact KT.pure _ fun s ⟨hA, pl, c, c2, str, m1, mB, hv, e1, e2, e3⟩ =>
      ⟨ps, mG, mC, s1.mem, h1, h2, by rw [hA, h3], h4, pl, c, c2, str, m1, mB, by subst hv; rfl,
        e1, e2, e3⟩
  have := hk.run (o := o) (s := St.init) rfl
  rw [hrun] at this
  obtain ⟨ps, mG, mC, mI, h1, h2, h3, h4, pl', c, c2, str, m1, mB, hc, e1, e2, e3⟩ := this
  simp only [CallTarget.mk.injEq, List.cons.injEq, Val.ptr.injEq, PPtr.val.injEq, and_true,
    true_and] at hc
  subst hc
  exact ⟨ps, mG, mC, mI, h1, h2, h3, h4, c, c2, str, m1, mB, e1, e2, e3⟩

end Equiv.Ops.MemInvInitF4
