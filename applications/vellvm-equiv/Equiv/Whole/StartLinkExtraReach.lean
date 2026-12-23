import Equiv.Whole.StartLinkExtra
import Equiv.Whole.StartLinkInit
import Equiv.Whole.ArgvStrLowKeep
import Equiv.Ops.MemInvInitF4L

/-!
# `ExtraBound` at every reachable linked configuration

`StartLinkExtra`'s two statements `extraBound_init_stmt` and
`extraBound_step_stmt cls` both follow from one class-free fact,
`extraBound_reachL_stmt`: under the same premises, `ExtraBound m lm xL` holds at **every**
`ReachL lm (Start.startFn lm) (pure [])` configuration `xL`.

Why it is class-free: `ExtraBound` is linked-side only (`exBytes xL.2.mem (extrasList c)`; it names
neither `X` nor `StRen`), and the extras are blocks of the linked initialisation (`b' < c.initL`).
Every continuing machine step keeps every existing block's size (`ArgvStrEq.Keep.addrSizeKept_machineT`,
any module, any oracle), and a step only ever adds blocks past the current block count, which is at
least `c.initL` from the set-up on. So the extras' sizes are frozen at their initial values, and
there (as in the init argument) every extra has size `0` except `errno`'s block `c.g + 1`
(4 bytes, when the module needs it): the start function's and the start declarations' code and
label blocks have size 0 (`allocFunc`); `argv`/`startVec` blocks are allocated by the start
function's run, past `c.initL`, so they are not extras.

* `ExtraInv c mem`: every extra's block exists, has size `0` unless it is `errno`'s block
  `c.g + 1`, and size at most `4`. `ExtraInv.bound` turns it into `ExtraBound`.
* `ExtraInv.step`: a continuing machine step keeps it (`addrSizeKept_machineT`).
* `extraInv_init`: it holds at the linked set-up's end. That is the `extraBound_init` argument
  (`initModule_run_inv`: globals, then size-0 code and label blocks), plus the extras' existence
  from the block count: `kt_initModule_blocks` gives `1 + initBlocks lm` blocks, which is
  `c.initL` (`initL_eq`, from `linkWith`'s appends).
* `extraBound_reachL`: by induction on `ReachL`. `extraBound_init`, `extraBound_step cls`: the two
  statements, as corollaries (`extraBound_init_of_reachL`, `extraBound_step_of_reachL`).

**Status: proved.** Three standard axioms, no `sorry`.
-/

namespace Equiv.Whole.StartLinkRel.ExtraReach
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept
open Equiv.Whole.StartLinkRen (liveAt exBytes)
open Equiv.Whole.StartLink (withStart startOf)
set_option autoImplicit false

/-- **`ExtraBound` at every reachable linked configuration** (class-free), under
`extraBound_step_stmt`'s premises. A `Prop`. -/
def extraBound_reachL_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc),
    Equiv.Fragment.InF4 p → Equiv.Corr.scalarParamsD p = true → Equiv.Corr.CorrP p m →
    GlueF4.RunHypF4 p → StartLink.StartFileOk file → UBFreeOracleIndep.NoWrapGep p →
    Start.refusal? m = none →
    Start.link m = .ok lm → startL m file = some (f, args) → LibOk m file o →
    ∀ xL : MCfg, ReachL lm (Start.startFn lm) (pure []) (withStart (startOf m lm file) o) xL →
      ExtraBound m lm xL

/-- **`extraBound_init_stmt` from `extraBound_reachL_stmt`** (`ReachL.start`). -/
theorem extraBound_init_of_reachL (h : extraBound_reachL_stmt) : extraBound_init_stmt :=
  fun p m lm file f args o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ _ _ hrun =>
    h p m lm file f args o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ (ReachL.start hrun)

/-- **`extraBound_step_stmt cls` from `extraBound_reachL_stmt`**, at every class
(`ReachL.step`; the `ExtraBound` premise at `xL` is not needed). -/
theorem extraBound_step_of_reachL (h : extraBound_reachL_stmt) (cls : Cls) :
    extraBound_step_stmt cls :=
  fun p m lm file f args o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ _ _ hr _ hst _ =>
    h p m lm file f args o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ (ReachL.step hr hst)

/-! ## The block count after `initModule` -/

/-- The number of blocks `initModule m` allocates: one per global, function and declaration
(`allocCode`), one per label block (`Func.addrCount`). -/
def initBlocks (m : Module) : Nat :=
  m.globals.size + m.funcs.size + m.decls.size + (m.funcs.toList.map (·.addrCount)).sum

theorem allocFunc_size {m m' : Mem} {c : Nat} {u l : Bool} {p : Ptr}
    (e : m.allocFunc c u l = .ok (p, m')) : m'.blocks.size = m.blocks.size + 1 := by
  unfold Mem.allocFunc at e
  obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok e
  simp

section
variable [Who]

theorem kt_allocCode_blocks (k n : Nat) (u : Nat → Bool) :
    KT (fun s => s.mem.blocks.size = k) (IR.allocCode n u : M _)
      (fun _ s => s.mem.blocks.size = k + n) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [access_mem, memAccess]
  refine ((Equiv.Ops.MemInvInitF4.KT.forIn_prefix (fun _ => True)
    (fun pre _ s => s.mem.blocks.size = k + pre.length)
    (fun pre x b _ => ?_) _ [] #[] (fun _ _ => trivial)).conseq
    (fun s hs => by simpa using hs) fun _ _ h => by simpa using h).bind fun ps =>
      KT.pure ps fun _ h => h
  refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun _ s => s.mem.blocks.size = k + (pre ++ [x]).length)
    fun s hs a mm e => ?_).bind fun p => KT.pure _ fun s h => ⟨_, rfl, h⟩
  obtain ⟨s₀, h₀, rfl⟩ := hs
  have j := allocFunc_size e
  show mm.blocks.size = _
  rw [j, show (HasTicks.bump s₀ ChoiceKind.int).mem = s₀.mem from rfl, h₀]
  simp only [List.length_append, List.length_singleton]; omega

/-- **`initModule`'s block count**: a returning run adds `initBlocks m` blocks. -/
theorem kt_initModule_blocks (m : Module)
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c → ∃ v, (Const.eval c : M Val) = pure v)
    (k : Nat) :
    KT (fun s => s.mem.blocks.size = k) (IR.initModule m : M Unit)
      (fun _ s => s.mem.blocks.size = k + initBlocks m) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact KT.unsupported _
  refine KT.bind (R := fun _ s => s.mem.blocks.size = k + m.globals.size) ?_ fun gs => ?_
  · refine (Equiv.Ops.MemInvInitF4.KT.forIn_prefix (fun _ => True)
      (fun pre _ s => s.mem.blocks.size = k + pre.length)
      (fun pre g gs _ => ?_) m.globals.toList [] #[] (fun _ _ => trivial)).conseq
      (fun s hs => by simpa using hs) fun _ _ h => by simpa using h
    refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun _ s => s.mem.blocks.size = k + (pre ++ [g]).length)
      fun s hs p mm e => ?_).bind fun p => KT.pure _ fun s h => ⟨_, rfl, h⟩
    obtain ⟨s₀, h₀, rfl⟩ := hs
    obtain ⟨-, j, -⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e
    show mm.blocks.size = _
    rw [j, show (HasTicks.bump s₀ ChoiceKind.int).mem = s₀.mem from rfl, h₀]
    simp only [List.length_append, List.length_singleton]; omega
  refine (kt_allocCode_blocks _ _ _).bind fun funcs => ?_
  refine (kt_allocCode_blocks _ _ _).bind fun decls => ?_
  let k1 := k + m.globals.size + m.funcs.size + m.decls.size
  refine KT.bind (R := fun _ s => s.mem.blocks.size = k1 + (m.funcs.toList.map (·.addrCount)).sum)
    ?_ fun bl => ?_
  · have hz : m.funcs.toList.zipIdx.map (·.1.addrCount) = m.funcs.toList.map (·.addrCount) := by
      rw [← List.zipIdx_map_fst 0 m.funcs.toList, List.map_map, List.zipIdx_map_fst]; rfl
    refine (Equiv.Ops.MemInvInitF4.KT.forIn_prefix (fun _ => True)
      (fun pre _ s => s.mem.blocks.size = k1 + (pre.map (·.1.addrCount)).sum)
      (fun pre x b _ => ?_) m.funcs.toList.zipIdx [] [] (fun _ _ => trivial)).conseq
      (fun s hs => by simp only [List.map_nil, List.sum_nil]; omega)
      fun _ _ h => by rw [List.nil_append, hz] at h; exact h
    refine KT.bind (R := fun _ s => s.mem.blocks.size = k1 + ((pre ++ [x]).map (·.1.addrCount)).sum)
      ?_ fun r => KT.pure _ fun s h => ⟨_, rfl, h⟩
    refine (Equiv.Ops.MemInvInitF4.KT.forIn_prefix (fun _ => True)
      (fun pre' _ s => s.mem.blocks.size = k1 + (pre.map (·.1.addrCount)).sum + pre'.length)
      (fun pre' l b' _ => ?_) (List.range x.1.addrCount) [] b (fun _ _ => trivial)).conseq
      (fun s hs => by simpa using hs)
      fun _ _ h => by simp only [List.nil_append, List.length_range] at h; simp; omega
    refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun _ s => s.mem.blocks.size =
        k1 + (pre.map (·.1.addrCount)).sum + (pre' ++ [l]).length)
      fun s hs a mm e => ?_).bind fun p => KT.pure _ fun s h => ⟨_, rfl, h⟩
    obtain ⟨s₀, h₀, rfl⟩ := hs
    have j := allocFunc_size e
    show mm.blocks.size = _
    rw [j, show (HasTicks.bump s₀ ChoiceKind.int).mem = s₀.mem from rfl, h₀]
    simp only [List.length_append, List.length_singleton]; omega
  refine (KT.modify (Q := fun _ s => s.mem.blocks.size = k + initBlocks m)
    fun s hs => by rw [St.mem_setAddrs, hs]; simp only [initBlocks, k1]; omega).bind fun _ => ?_
  refine (KT.forIn_list (fun _ s => s.mem.blocks.size = k + initBlocks m) fun x hx _ => ?_).bind
    fun _ => KT.pure () fun s h => h
  obtain ⟨g, p⟩ := x
  have hgm : g ∈ m.globals.toList := (List.of_mem_zip hx).1
  dsimp only
  split
  · rename_i c hc
    obtain ⟨v, hv⟩ := heval g hgm c hc
    rw [hv, pure_bind]
    refine (KT.memWrite (Q := fun _ s => s.mem.blocks.size = k + initBlocks m)
      fun s hs mm e => ?_).bind fun _ => KT.pure _ fun s h => h
    show mm.blocks.size = _
    rw [Equiv.Ops.MemInvInitF4.initGlobal_blocks e]; exact hs
  · refine (Equiv.Ops.MemInvInitF4.KT.chooseEnvs' (fun _ h => h) _).bind fun ks => ?_
    refine (KT.memWrite (Q := fun _ s => s.mem.blocks.size = k + initBlocks m)
      fun s hs mm e => ?_).bind fun _ => KT.pure _ fun s h => h
    show mm.blocks.size = _
    rw [Equiv.Ops.MemInvInitF4.initGlobal_blocks e]; exact hs

end

/-! ## The invariant -/

/-- **The extras' invariant** at a linked memory: every extra's block exists, has size `0` unless
it is `errno`'s block `c.g + 1`, and size at most `4`. -/
def ExtraInv (c : Cut) (mem : Mem) : Prop :=
  ∀ b', c.extra b' → ∃ k, mem.meta? b' = some k ∧ (b' ≠ c.g + 1 → k.size = 0) ∧ k.size ≤ 4

/-- **A continuing machine step keeps the invariant** (`addrSizeKept_machineT`: every block keeps
its size), at any module and oracle. -/
theorem ExtraInv.step {c : Cut} {lm : Module} {o : Orc} {x x' : MCfg} {l : List Event}
    (h : ExtraInv c x.2.mem) (hst : machineT {} lm o x = .ret l (.inl x')) :
    ExtraInv c x'.2.mem := by
  intro b' hb
  obtain ⟨k, hk, h0, h4⟩ := h b' hb
  obtain ⟨k', hk', -, hs⟩ := Equiv.Whole.ArgvStrEq.Keep.addrSizeKept_machineT hst b' k hk
  exact ⟨k', hk', fun hne => hs ▸ h0 hne, hs ▸ h4⟩

theorem xr_sum_zero (f : Nat → Nat) : ∀ (l : List Nat), (∀ x ∈ l, f x = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | a :: t, h => by
    simp only [List.map_cons, List.sum_cons, h a (List.mem_cons_self ..),
      xr_sum_zero f t (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- A sum over a duplicate-free list that vanishes off one point `b`, and is at most `n` there. -/
theorem xr_sum_le (f : Nat → Nat) (b n : Nat) :
    ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x ≠ b → f x = 0) → (∀ x ∈ l, x = b → f x ≤ n) →
      (l.map f).sum ≤ n
  | [], _, _, _ => Nat.zero_le _
  | a :: t, hl, h0, hb => by
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : a = b
    · subst ha
      have : (t.map f).sum = 0 :=
        xr_sum_zero f t (fun x hx => h0 x (List.mem_cons_of_mem _ hx) (fun e => hl.1 (e ▸ hx)))
      have := hb a (List.mem_cons_self ..) rfl
      omega
    · rw [h0 a (List.mem_cons_self ..) ha]
      have := xr_sum_le f b n t hl.2 (fun x hx => h0 x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      omega

/-- **The invariant gives the bound.** -/
theorem ExtraInv.bound {m lm : Module} {xL : MCfg} (h : ExtraInv (Cut.ofLink m lm) xL.2.mem) :
    ExtraBound m lm xL := by
  unfold ExtraBound exBytes
  generalize Cut.ofLink m lm = c at h
  have hle : ∀ b', c.extra b' → ∀ k, xL.2.mem.meta? b' = some k → liveAt xL.2.mem b' ≤ k.size :=
    fun b' _ k hk => by simp only [liveAt, hk]; split <;> omega
  refine xr_sum_le (liveAt xL.2.mem) (c.g + 1) 4 (extrasList c) ((List.nodup_range).filter _)
    (fun x hx hne => ?_) (fun x hx _ => ?_)
  · obtain ⟨k, hk, h0, -⟩ := h x (mem_extrasList.mp hx)
    have := hle x (mem_extrasList.mp hx) k hk
    rw [h0 hne] at this; omega
  · obtain ⟨k, hk, -, h4⟩ := h x (mem_extrasList.mp hx)
    exact Nat.le_trans (hle x (mem_extrasList.mp hx) k hk) h4

/-! ## The invariant at the set-up's end -/

/-- Code blocks have size 0: every block an `FChain` adds has size 0 (
`StartLinkExtraInit.FChain.new_size`, restated here). -/
theorem fchain_new_size {m m' : Mem} (h : Equiv.Ops.MemInvInitF4.FChain m m') :
    ∀ b k, m.blocks.size ≤ b → m'.meta? b = some k → k.size = 0 := by
  induction h with
  | refl m =>
    intro b k hb hk
    simp [Mem.meta?, Array.getElem?_eq_none hb] at hk
  | step c u l p e tl ih =>
    rename_i m0 m1 m2
    intro b k hb hk
    have e' := e
    unfold Mem.allocFunc at e'
    obtain ⟨x, -, -, hm1⟩ := Mem.alloc_eq_ok e'
    have hsz : m1.blocks.size = m0.blocks.size + 1 := by rw [hm1]; simp
    by_cases hlt : b < m1.blocks.size
    · rw [(Equiv.Ops.MemInvInitF4.FChain.meta?_old tl).2 b hlt, hm1, Mem.meta?_push] at hk
      have hbe : b = m0.blocks.size := by omega
      simp [hbe] at hk
      rw [← hk]
    · exact ih b k (by omega) hk

/-- The set-up `mainSetupG lm f (pure [])` is `initModule lm`, then `pure`. -/
theorem setup_initModule {lm : Module} {f : FnId} {o : Orc} {l : List Event} {c : CallTarget} {s : St}
    (hrun : (mainSetupG lm f (pure [])).run o St.init = .ret l (.ok c, s)) :
    ∃ l1, (letI : Who := Who.main; (IR.initModule lm : M Unit)).run o St.init =
      .ret l1 (.ok (), s) := by
  letI : Who := Who.main
  unfold mainSetupG at hrun
  rw [SemM.run_bind] at hrun
  rcases h1 : (IR.initModule lm : M Unit).run o St.init with ⟨l1, ⟨r1, s1⟩⟩ | d
  · rw [h1] at hrun
    cases r1 with
    | error e => simp at hrun
    | ok u =>
      simp only [T.ret_bind, pure_bind] at hrun
      simp at hrun
      obtain ⟨-, -, rfl⟩ := hrun
      exact ⟨l1, rfl⟩
  · rw [h1] at hrun; simp at hrun

/-- The linked global just past `m`'s is `errno`, of 4 bytes. -/
theorem errno_allocSize {m lm : Module} {c : Cut}
    (hg : lm.globals = m.globals ++ (if Start.needsErrno m then #[Start.errnoGlobal] else #[]))
    (hcg : c.g = m.globals.size) (hi : c.g < lm.globals.toList.length) :
    (lm.globals.toList[c.g]'hi).ty.allocSize = 4 := by
  have key : ∀ (L : List Global) (h : c.g < L.length),
      L = m.globals.toList ++ (if Start.needsErrno m then [Start.errnoGlobal] else []) →
      (L[c.g]'h).ty.allocSize = 4 := by
    intro L h hL
    subst hL
    have hlen : m.globals.toList.length = c.g := by simp [hcg]
    rw [List.getElem_append_right (by omega)]
    by_cases hn : Start.needsErrno m = true
    · simp only [hn, ite_true]; simp [hlen]; rfl
    · simp only [hn] at h; simp at h; omega
  exact key _ hi (by rw [hg]; split <;> simp)

/-- **The linked initialisation's block count is `c.initL`.** -/
theorem initL_eq {m : Module} {main start : Func}
    (hg : m.globals.size ≤ (Start.linkWith m main start false).globals.size) :
    (Cut.ofLink m (Start.linkWith m main start false)).initL =
      1 + initBlocks (Start.linkWith m main start false) := by
  simp only [Cut.initL, Cut.ofLink, initBlocks, Start.linkWith, Array.size_push, Array.size_append,
    Array.back?_push, Option.map_some, Option.getD_some, Array.toList_push, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [Start.linkWith] at hg
  have hf : (fun x : Func => x.addrCount) = Func.addrCount := rfl
  simp only [hf] at *
  omega

/-- **The invariant at the linked set-up's end** (`extraBound_init` argument, plus the
extras' existence from the block count). -/
theorem extraInv_init {p : Equiv.Fragment.Prog} {m lm : Module} {f : FnId} {o : Orc}
    {l : List Event} {cl : CallTarget} {s : St}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm)
    (hrun : (mainSetupG lm f (pure [])).run o St.init = .ret l (.ok cl, s)) :
    ExtraInv (Cut.ofLink m lm) s.mem := by
  letI : Who := Who.main
  obtain ⟨main, start, rfl⟩ := Equiv.Whole.StartLinkInit.link_eq hl
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hp
  obtain ⟨-, hI, -, -⟩ := Equiv.Ops.InitModuleNoOomF4.premises hM
    (Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 hp) (Equiv.Corr.globalsSmallD_of_inF4D hD)
  have hdb : Equiv.Corr.DeclsBuiltin m := Equiv.Corr.declsBuiltin_of_corr5 hc.1
    (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp.inF5.inF6)
  have hsome : ∀ g ∈ m.globals.toList, g.init.isSome = true := by
    intro gl hgl
    obtain ⟨g, -, hr⟩ := Equiv.Corr.forall2_mem_right hM.globals gl hgl
    obtain ⟨-, -, -, -, -, ⟨e, c, -, hci, -⟩, -⟩ := hr
    simp [hci]
  have hg : (Start.linkWith m main start false).globals =
      m.globals ++ (if Start.needsErrno m then #[Start.errnoGlobal] else #[]) :=
    Equiv.Whole.StartLinkInit.linkGlobals_F4 hdb hsome
  have hmem : ∀ g ∈ (Start.linkWith m main start false).globals.toList,
      g ∈ m.globals.toList ∨ g = Start.errnoGlobal := by
    intro g h
    rw [hg] at h
    split at h <;> simp_all
  have heval : ∀ g ∈ (Start.linkWith m main start false).globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v := by
    intro g h c hc'
    rcases hmem g h with h | rfl
    · obtain ⟨v, hv, -⟩ := hI g h c hc'; exact ⟨v, hv⟩
    · obtain ⟨v, hv, -⟩ := Equiv.Whole.StartLinkInit.errno_init c hc'; exact ⟨v, hv⟩
  obtain ⟨l1, hi⟩ := setup_initModule hrun
  -- the block count
  have hcount : s.mem.blocks.size = 1 + initBlocks (Start.linkWith m main start false) := by
    have := (kt_initModule_blocks _ heval 1).run (o := o) (s := St.init) rfl
    rw [hi] at this; exact this
  have hgle : m.globals.size ≤ (Start.linkWith m main start false).globals.size := by
    rw [hg]; simp
  have hinit := initL_eq hgle
  obtain ⟨ps, mG, mC, hG, hF, -, hIC⟩ := Equiv.Ops.MemInvInitF4.initModule_run_inv heval hi
  obtain ⟨-, hGsz, -, hGm⟩ := hG.blocks
  have h0 : St.init.mem.blocks.size = 1 := rfl
  rw [h0] at hGsz hGm
  have hFo := Equiv.Ops.MemInvInitF4.FChain.meta?_old hF
  have hFn := fchain_new_size hF
  generalize hcdef : Cut.ofLink m (Start.linkWith m main start false) = c at hinit ⊢
  have hcg : c.g = m.globals.size := by rw [← hcdef]; rfl
  intro b' hx
  have hlt' : b' < s.mem.blocks.size := by rw [hcount, ← hinit]; exact hx.1
  obtain ⟨k, hk⟩ : ∃ k, s.mem.meta? b' = some k := by
    simp only [Mem.meta?]; exact ⟨_, Array.getElem?_eq_getElem hlt'⟩
  have hk0 := hk
  rw [Equiv.Ops.MemInvInitF4.IChain.meta? hIC] at hk0
  have hgt : c.g < b' := Nat.lt_of_not_le fun hle =>
    hx.2 b' (by unfold Cut.ren; simp [hle])
  have hl2 : mG.blocks.size ≤ m.globals.size + 2 := by
    rw [hGsz, hg]; split <;> simp <;> omega
  by_cases hlt : b' < mG.blocks.size
  · -- `errno`'s block
    have h3 : b' < c.g + 2 := by rw [hcg]; exact Nat.lt_of_lt_of_le hlt hl2
    have hbe : b' = c.g + 1 := Nat.le_antisymm (Nat.le_of_lt_succ h3) hgt
    subst hbe
    have hi' : c.g < (Start.linkWith m main start false).globals.toList.length := by
      have h4 := hlt; rw [hGsz, Nat.add_comm 1] at h4; exact Nat.lt_of_succ_lt_succ h4
    obtain ⟨-, x, -, hkg⟩ := hGm c.g hi'
    rw [hFo.2 _ hlt, Nat.add_comm, hkg] at hk0
    cases hk0
    refine ⟨_, hk, fun h => absurd rfl h, Nat.le_of_eq ?_⟩
    exact errno_allocSize hg hcg hi'
  · have := hFn b' k (Nat.le_of_not_lt hlt) hk0
    exact ⟨k, hk, fun _ => this, by omega⟩

/-! ## The theorems -/

/-- **`ExtraBound` at every reachable linked configuration.** The invariant `ExtraInv` holds at
the set-up's end (`extraInv_init`) and every continuing step keeps it (`ExtraInv.step`). -/
theorem extraBound_reachL : extraBound_reachL_stmt := by
  intro p m lm file f args o hp _ hc _ _ _ _ hl _ _ xL hr
  refine ExtraInv.bound ?_
  induction hr with
  | start hrun => exact extraInv_init hp hc hl hrun
  | step _ hst ih => exact ih.step hst

/-- **`extraBound_init_stmt`, proved.** -/
theorem extraBound_init : extraBound_init_stmt := extraBound_init_of_reachL extraBound_reachL

/-- **`extraBound_step_stmt cls`, proved** at every class. -/
theorem extraBound_step (cls : Cls) : extraBound_step_stmt cls :=
  extraBound_step_of_reachL extraBound_reachL cls

end Equiv.Whole.StartLinkRel.ExtraReach
