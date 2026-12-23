import Equiv.Whole.StartLinkRInitTicks

/-!
# R-init under (4), group (c): the address tables at the init pair

`initModule m` from a memory of `k` blocks sets an address table that depends
only on `m` and `k` (`initAddrsOf`): the globals at blocks `k ..`, then the functions, the
declarations and the label blocks, each at offset 0 without tags. `StRen`'s fields `globals`,
`funcs`, `decls`, `blocks`, `named`, `named_extra` follow at the init pair by comparing
`initAddrsOf m 1` with `initAddrsOf lm 1`.
-/

open LLVM2Lean LLVM2Lean.IR FVM LLVM2Lean.IR.CallKept
open Equiv.Whole.StartLinkRel Equiv.Whole.StartLinkRen

namespace Equiv.Whole.StartLinkRInitBook
set_option autoImplicit false

/-- The pointers of `n` consecutive blocks from `k`. -/
def runPtrs (k n : Nat) : List Ptr := (List.range n).map fun i => ⟨k + i, 0, []⟩

theorem runPtrs_succ (k n : Nat) : runPtrs k (n + 1) = runPtrs k n ++ [⟨k + n, 0, []⟩] := by
  simp [runPtrs, List.range_succ]

/-- The label blocks' keys, in `initModule`'s order: for each function `f` (with its index), its
labels `0 ..< addrCount`. -/
def labelsOf (fs : List (Func × Nat)) : List (FnId × Label) :=
  fs.flatMap fun x => (List.range x.1.addrCount).map fun l => (x.2, l)

/-- The label blocks' table from block `base` on (`initModule` prepends, so it is reversed). -/
def blocksOf (ls : List (FnId × Label)) (base : Nat) : List ((FnId × Label) × Ptr) :=
  (ls.zipIdx.map fun x => (x.1, (⟨base + x.2, 0, []⟩ : Ptr))).reverse

theorem blocksOf_snoc (ls : List (FnId × Label)) (a : FnId × Label) (base : Nat) :
    blocksOf (ls ++ [a]) base = (a, ⟨base + ls.length, 0, []⟩) :: blocksOf ls base := by
  simp [blocksOf, List.zipIdx_append]

/-- **The address table `initModule m` sets from a memory of `k` blocks.** -/
structure InitAddrs (m : Module) (k : Nat) (A : Addrs) : Prop where
  globals : A.globals.toList = runPtrs k m.globals.size
  funcs : A.funcs.toList = runPtrs (k + m.globals.size) m.funcs.size
  decls : A.decls.toList = runPtrs (k + m.globals.size + m.funcs.size) m.decls.size
  blocks : A.blocks = blocksOf (labelsOf m.funcs.toList.zipIdx)
    (k + m.globals.size + m.funcs.size + m.decls.size)
  named : A.named = m.namedBlocks A.globals A.funcs A.decls

/-- A state-free fact carried across a triple. -/
theorem KT.pureFrame {α : Type} {P : St → Prop} {x : M α} {Q : α → St → Prop} {φ : Prop}
    (h : φ → KT P x Q) : KT (fun s => P s ∧ φ) x (fun a s => Q a s ∧ φ) :=
  KT.of_run fun o s ⟨hs, hφ⟩ => by
    have a := (h hφ).run (o := o) hs
    revert a
    split
    · exact fun a => ⟨a, hφ⟩
    · exact fun _ => trivial
    · exact fun _ => trivial

section
variable [Who]

/-- **`allocCode`'s pointers**: from `k` blocks, `n` consecutive blocks. -/
theorem kt_allocCode_ptrs (k n : Nat) (u : Nat → Bool) :
    KT (fun s => s.mem.blocks.size = k) (IR.allocCode n u : M _)
      (fun ps s => s.mem.blocks.size = k + n ∧ ps.toList = runPtrs k n) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [access_mem, memAccess]
  refine ((Equiv.Ops.MemInvInitF4.KT.forIn_prefix (fun _ => True)
    (fun pre b s => s.mem.blocks.size = k + pre.length ∧ b.toList = runPtrs k pre.length)
    (fun pre x b _ => ?_) _ [] #[] (fun _ _ => trivial)).conseq
    (fun s hs => by simpa [runPtrs] using hs) fun _ _ h => by simpa using h).bind fun ps =>
      KT.pure ps fun _ h => h
  refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun p s => s.mem.blocks.size = k + (pre ++ [x]).length ∧
      p = ⟨k + pre.length, 0, []⟩ ∧ b.toList = runPtrs k pre.length)
    fun s hs a mm e => ?_).bind fun p => KT.pure _ fun s h => ⟨_, rfl, ?_⟩
  · obtain ⟨s₀, ⟨h₀, hb⟩, rfl⟩ := hs
    unfold Mem.allocFunc at e
    obtain ⟨y, -, rfl, rfl⟩ := Mem.alloc_eq_ok e
    refine ⟨?_, ?_, hb⟩
    · show (s₀.mem.blocks.push _).size = _
      simp only [Array.size_push, h₀, List.length_append, List.length_singleton]; omega
    · show (⟨s₀.mem.blocks.size, 0, []⟩ : Ptr) = _
      rw [h₀]
  · obtain ⟨h1, rfl, h2⟩ := h
    refine ⟨h1, ?_⟩
    simp only [Array.toList_push, h2, List.length_append, List.length_singleton, runPtrs_succ]

/-- **`initModule`'s address table** from a memory of `k` blocks: `InitAddrs m k`. -/
theorem kt_initModule_initAddrs (m : Module) (k : Nat) :
    KT (fun s => s.mem.blocks.size = k) (IR.initModule m : M Unit)
      (fun _ s => InitAddrs m k s.addrs) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact KT.unsupported _
  refine KT.bind (R := fun gs s => s.mem.blocks.size = k + m.globals.size ∧
      gs.toList = runPtrs k m.globals.size) ?_ fun gs => ?_
  · refine (Equiv.Ops.MemInvInitF4.KT.forIn_prefix (fun _ => True)
      (fun pre b s => s.mem.blocks.size = k + pre.length ∧ b.toList = runPtrs k pre.length)
      (fun pre g b _ => ?_) m.globals.toList [] #[] (fun _ _ => trivial)).conseq
      (fun s hs => by simpa [runPtrs] using hs) fun _ _ h => by simpa using h
    refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun p s => s.mem.blocks.size = k + (pre ++ [g]).length ∧
        p = ⟨k + pre.length, 0, []⟩ ∧ b.toList = runPtrs k pre.length)
      fun s hs p mm e => ?_).bind fun p => KT.pure _ fun s h => ⟨_, rfl, ?_⟩
    · obtain ⟨s₀, ⟨h₀, hb⟩, rfl⟩ := hs
      obtain ⟨hp, j, -⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e
      refine ⟨?_, ?_, hb⟩
      · show mm.blocks.size = _
        rw [j, show (HasTicks.bump s₀ ChoiceKind.int).mem = s₀.mem from rfl, h₀]
        simp only [List.length_append, List.length_singleton]; omega
      · rw [hp, show (HasTicks.bump s₀ ChoiceKind.int).mem = s₀.mem from rfl, h₀]
    · obtain ⟨h1, rfl, h2⟩ := h
      refine ⟨h1, ?_⟩
      simp only [Array.toList_push, h2, List.length_append, List.length_singleton, runPtrs_succ]
  refine (KT.pureFrame (φ := gs.toList = runPtrs k m.globals.size)
    fun _ => kt_allocCode_ptrs _ _ _).bind fun funcs => ?_
  refine ((KT.pureFrame (φ := funcs.toList = runPtrs (k + m.globals.size) m.funcs.size ∧
      gs.toList = runPtrs k m.globals.size)
    fun _ => kt_allocCode_ptrs _ _ _).conseq (fun s ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩)
    fun _ _ h => h).bind fun decls => ?_
  let k3 := k + m.globals.size + m.funcs.size + m.decls.size
  refine KT.bind (R := fun bl s => bl = blocksOf (labelsOf m.funcs.toList.zipIdx) k3 ∧
      decls.toList = runPtrs (k + m.globals.size + m.funcs.size) m.decls.size ∧
      funcs.toList = runPtrs (k + m.globals.size) m.funcs.size ∧
      gs.toList = runPtrs k m.globals.size) ?_ fun bl => ?_
  · refine ((KT.pureFrame (φ := decls.toList = runPtrs (k + m.globals.size + m.funcs.size)
        m.decls.size ∧ funcs.toList = runPtrs (k + m.globals.size) m.funcs.size ∧
        gs.toList = runPtrs k m.globals.size) fun _ => ?_).conseq
      (fun s ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) fun _ _ h => ⟨h.1, h.2⟩)
    refine (Equiv.Ops.MemInvInitF4.KT.forIn_prefix (fun _ => True)
      (fun pre b s => s.mem.blocks.size = k3 + (labelsOf pre).length ∧
        b = blocksOf (labelsOf pre) k3)
      (fun pre x b _ => ?_) m.funcs.toList.zipIdx [] [] (fun _ _ => trivial)).conseq
      (fun s hs => by simp [labelsOf, blocksOf, k3]; omega) fun _ _ h => h.2
    refine KT.bind (R := fun r s => s.mem.blocks.size = k3 + (labelsOf (pre ++ [x])).length ∧
        r = blocksOf (labelsOf (pre ++ [x])) k3) ?_ fun r => KT.pure _ fun s h => ⟨_, rfl, h⟩
    have hl : ∀ n, labelsOf pre ++ (List.range n).map (fun l => (x.2, l)) =
        labelsOf pre ++ (List.range n).map (fun l => (x.2, l)) := fun _ => rfl
    refine (Equiv.Ops.MemInvInitF4.KT.forIn_prefix (fun _ => True)
      (fun pre' b' s => s.mem.blocks.size = k3 + (labelsOf pre ++ pre'.map (fun l => (x.2, l))).length ∧
        b' = blocksOf (labelsOf pre ++ pre'.map (fun l => (x.2, l))) k3)
      (fun pre' l b' _ => ?_) (List.range x.1.addrCount) [] b (fun _ _ => trivial)).conseq
      (fun s hs => by simpa using hs)
      fun _ _ h => by simpa [labelsOf] using h
    refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun p s =>
        s.mem.blocks.size = k3 + (labelsOf pre ++ (pre' ++ [l]).map (fun l => (x.2, l))).length ∧
        p = ⟨k3 + (labelsOf pre ++ pre'.map (fun l => (x.2, l))).length, 0, []⟩ ∧
        b' = blocksOf (labelsOf pre ++ pre'.map (fun l => (x.2, l))) k3)
      fun s hs a mm e => ?_).bind fun p => KT.pure _ fun s h => ⟨_, rfl, ?_⟩
    · obtain ⟨s₀, ⟨h₀, hb⟩, rfl⟩ := hs
      unfold Mem.allocFunc at e
      obtain ⟨y, -, rfl, rfl⟩ := Mem.alloc_eq_ok e
      refine ⟨?_, ?_, hb⟩
      · show (s₀.mem.blocks.push _).size = _
        simp only [Array.size_push, h₀, List.length_append, List.length_map,
          List.length_singleton]; omega
      · show (⟨s₀.mem.blocks.size, 0, []⟩ : Ptr) = _
        rw [h₀]
    · obtain ⟨h1, rfl, rfl⟩ := h
      refine ⟨h1, ?_⟩
      rw [List.map_append, List.map_singleton, ← List.append_assoc, blocksOf_snoc]
  refine (KT.modify (Q := fun _ s => InitAddrs m k s.addrs) fun s ⟨hb, hd, hf, hg⟩ =>
    ⟨hg, hf, hd, hb, rfl⟩).bind fun _ => ?_
  refine KT.bind (ArgvStrEq.Keep.kt_akeeps ?_ (InitAddrs m k)) fun _ => KT.pure () fun _ h => h
  refine Fixes.forIn_list fun x _ => ?_
  obtain ⟨g, p⟩ := x
  dsimp only
  open Equiv.Ops.AddrsKeep in
  split <;> keeps <;> exact akeeps_constEval _

end

/-! ## The init pair's tables (`AddrRen`) -/

theorem runPtrs_zipIdx (k n : Nat) :
    (runPtrs k n).zipIdx = (List.range n).map fun i => ((⟨k + i, 0, []⟩ : Ptr), i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runPtrs_succ, List.zipIdx_append, ih, List.range_succ, List.map_append]
    simp [runPtrs]

theorem mem_namedBlocks {M : Module} {gs fs ds : Array Ptr} {kg kf kd G F D : Nat}
    (hg : gs.toList = runPtrs kg G) (hf : fs.toList = runPtrs kf F) (hd : ds.toList = runPtrs kd D)
    (b' : Nat) :
    b' ∈ M.namedBlocks gs fs ds ↔ b' = 0 ∨
      (∃ i, i < G ∧ b' = kg + i ∧ i ∉ M.localGlobals) ∨
      (∃ i, i < F ∧ b' = kf + i ∧ i ∉ M.localFns) ∨
      (∃ i, i < D ∧ b' = kd + i) := by
  unfold Module.namedBlocks
  rw [hg, hf, hd, runPtrs_zipIdx, runPtrs_zipIdx]
  simp only [List.mem_cons, List.mem_append, List.mem_filterMap, List.mem_map, List.mem_range,
    runPtrs, or_assoc]
  constructor
  · rintro (h | ⟨x, ⟨i, hi, rfl⟩, hx⟩ | ⟨x, ⟨i, hi, rfl⟩, hx⟩ | ⟨x, ⟨i, hi, rfl⟩, hx⟩)
    · exact .inl h
    · refine .inr (.inl ⟨i, hi, ?_⟩)
      dsimp only at hx; split at hx
      · cases hx
      · cases hx; exact ⟨rfl, fun hm => ‹¬_› (by simp [hm])⟩
    · refine .inr (.inr (.inl ⟨i, hi, ?_⟩))
      dsimp only at hx; split at hx
      · cases hx
      · cases hx; exact ⟨rfl, fun hm => ‹¬_› (by simp [hm])⟩
    · exact .inr (.inr (.inr ⟨i, hi, hx.symm⟩))
  · rintro (h | ⟨i, hi, rfl, hl⟩ | ⟨i, hi, rfl, hl⟩ | ⟨i, hi, rfl⟩)
    · exact .inl h
    · exact .inr (.inl ⟨_, ⟨i, hi, rfl⟩, by simpa using hl⟩)
    · exact .inr (.inr (.inl ⟨_, ⟨i, hi, rfl⟩, by simpa using hl⟩))
    · exact .inr (.inr (.inr ⟨_, ⟨i, hi, rfl⟩, rfl⟩))

theorem blocksOf_append (A B : List (FnId × Label)) (base : Nat) :
    blocksOf (A ++ B) base = blocksOf B (base + A.length) ++ blocksOf A base := by
  rw [← List.reverse_reverse B]
  induction B.reverse with
  | nil => simp [blocksOf]
  | cons x C ih =>
    rw [List.reverse_cons, ← List.append_assoc, blocksOf_snoc, blocksOf_snoc, ih,
      List.length_append, Nat.add_assoc]
    rfl

theorem blocksOf_map (ren : BlockId → BlockId) (A : List (FnId × Label)) (bU bL : Nat)
    (h : ∀ i < A.length, ren (bU + i) = bL + i) :
    blocksOf A bL = (blocksOf A bU).map fun x => (x.1, renPtr ren x.2) := by
  obtain ⟨R, rfl⟩ : ∃ R : List (FnId × Label), A = R.reverse := ⟨A.reverse, by simp⟩
  induction R with
  | nil => rfl
  | cons x C ih =>
    rw [List.reverse_cons] at h ⊢
    rw [blocksOf_snoc, blocksOf_snoc, ih fun i hi => h i (by simp at hi ⊢; omega), List.map_cons]
    simp only [renPtr, h C.reverse.length (by simp)]

theorem runPtrs_map (ren : BlockId → BlockId) (kU kL n : Nat) (h : ∀ i < n, ren (kU + i) = kL + i) :
    (runPtrs kU n).map (renPtr ren) = runPtrs kL n := by
  simp only [runPtrs, List.map_map]
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp, renPtr, h i (List.mem_range.1 hi)]

theorem runPtrs_take (k n e : Nat) : (runPtrs k (n + e)).take n = runPtrs k n := by
  simp [runPtrs, ← List.map_take, List.take_range]

theorem labelsOf_length (fs : List (Func × Nat)) :
    (labelsOf fs).length = (fs.map fun x => x.1.addrCount).sum := by
  simp [labelsOf, List.length_flatMap]

theorem zipIdx_addrCount (fs : List Func) :
    ((fs.zipIdx).map fun x => x.1.addrCount) = fs.map Func.addrCount := by
  rw [show (fun x : Func × Nat => x.1.addrCount) = Func.addrCount ∘ Prod.fst from rfl,
    ← List.map_map]
  simp
theorem ren_cases_aux (g e f d lab s sl b : Nat) :
    let r := (if b ≤ g then b
     else if b ≤ g + f then b + e
     else if b ≤ g + f + d then b + e + 1
     else if b ≤ g + f + d + lab then b + e + 1 + s
     else b + e + 1 + s + sl)
    (b ≤ g ∧ r = b) ∨ (g < b ∧ b ≤ g + f ∧ r = b + e) ∨
      (g + f < b ∧ b ≤ g + f + d ∧ r = b + e + 1) ∨
      (g + f + d < b ∧ b ≤ g + f + d + lab ∧ r = b + e + 1 + s) ∨
      (g + f + d + lab < b ∧ r = b + e + 1 + s + sl) := by
  intro r
  simp only [r]
  split
  · omega
  split
  · omega
  split
  · omega
  split <;> omega

theorem renCases (c : Cut) (b : Nat) :
    (b ≤ c.g ∧ @Eq Nat (c.ren b) b) ∨ (c.g < b ∧ b ≤ c.g + c.f ∧ @Eq Nat (c.ren b) (b + c.e)) ∨
      (c.g + c.f < b ∧ b ≤ c.g + c.f + c.d ∧ @Eq Nat (c.ren b) (b + c.e + 1)) ∨
      (c.g + c.f + c.d < b ∧ b ≤ c.g + c.f + c.d + c.lab ∧
        @Eq Nat (c.ren b) (b + c.e + 1 + c.s)) ∨
      (c.g + c.f + c.d + c.lab < b ∧ @Eq Nat (c.ren b) (b + c.e + 1 + c.s + c.sl)) :=
  ren_cases_aux c.g c.e c.f c.d c.lab c.s c.sl b
theorem environLocals_nil {m : Module} (hS : Equiv.Whole.StartLinkWf.Shape m) (sc : Bool) :
    Start.environLocals m sc = [] := by
  unfold Start.environLocals; simp [hS.needsEnviron]

theorem libStateLocals_nil {m : Module} (hS : Equiv.Whole.StartLinkWf.Shape m) (sc : Bool) :
    Start.libStateLocals m sc = [] := by
  unfold Start.libStateLocals; simp [hS.libStateObjects]

theorem errnoLocals_ge {m : Module} (hS : Equiv.Whole.StartLinkWf.Shape m) (sc : Bool) :
    ∀ i ∈ Start.errnoLocals m sc, m.globals.size ≤ i := by
  intro i hi
  unfold Start.errnoLocals at hi
  rw [hS.linkGlobals] at hi
  split at hi <;> simp_all

/-- The link's parts, for `Cut.ofLink`. -/
structure LinkParts (m lm : Module) (start : Func) : Prop where
  gsz : lm.globals.size = (Cut.ofLink m lm).g + (Cut.ofLink m lm).e
  fns : lm.funcs.toList = m.funcs.toList ++ [start]
  dsz : lm.decls.size = (Cut.ofLink m lm).d + (Cut.ofLink m lm).s
  lg : ∀ i < m.globals.size, i ∈ lm.localGlobals ↔ i ∈ m.localGlobals
  lf : ∀ i < m.funcs.size, i ∈ lm.localFns ↔ i ∈ m.localFns
  sl : (Cut.ofLink m lm).sl = start.addrCount

theorem linkParts {m lm : Module} (hS : Equiv.Whole.StartLinkWf.Shape m)
    (hl : Start.link m = .ok lm) : ∃ start, LinkParts m lm start := by
  obtain ⟨f, main, start, -, -, rfl⟩ := Equiv.Whole.StartLinkPrologue.link_parts hl
  refine ⟨start, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show _ = m.globals.size + ((Start.linkWith m main start).globals.size - m.globals.size)
    simp only [Start.linkWith, hS.linkGlobals, Array.size_append]; omega
  · simp [Start.linkWith]
  · show _ = m.decls.size + ((Start.linkWith m main start).decls.size - m.decls.size)
    simp only [Start.linkWith, Array.size_append]; omega
  · intro i hi
    simp only [Start.linkWith, environLocals_nil hS, libStateLocals_nil hS, List.append_nil,
      List.mem_append]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd (errnoLocals_ge hS false i h) (by omega)
    · exact .inl
  · intro i hi
    simp only [Start.linkWith, List.mem_append, List.mem_singleton]
    constructor
    · rintro (h | h)
      · exact h
      · omega
    · exact .inl
  · show ((Start.linkWith m main start).funcs.back?.map Func.addrCount).getD 0 = _
    simp [Start.linkWith]

/-- **The address tables at the init pair**: `initModule m` and `initModule lm` from one block. -/
structure AddrRen (c : Cut) (AU AL : Addrs) : Prop where
  globals : AL.globals.toList.take c.g = AU.globals.toList.map (renPtr c.ren)
  funcs : AL.funcs.toList.take c.f = AU.funcs.toList.map (renPtr c.ren)
  decls : AL.decls.toList.take c.d = AU.decls.toList.map (renPtr c.ren)
  blocks : ∃ sb, AL.blocks = sb ++ AU.blocks.map fun x => (x.1, renPtr c.ren x.2)
  named : ∀ b, c.ren b ∈ AL.named ↔ b ∈ AU.named
  named_extra : ∀ b' ∈ AL.named, (∃ b, c.ren b = b') ∨ c.extra b'

theorem addrRen {m lm : Module} {start : Func} (hP : LinkParts m lm start) {AU AL : Addrs}
    (hU : InitAddrs m 1 AU) (hL : InitAddrs lm 1 AL) : AddrRen (Cut.ofLink m lm) AU AL := by
  have hg : (Cut.ofLink m lm).g = m.globals.size := rfl
  have hf : (Cut.ofLink m lm).f = m.funcs.size := rfl
  have hd : (Cut.ofLink m lm).d = m.decls.size := rfl
  have hlab : (Cut.ofLink m lm).lab = (labelsOf m.funcs.toList.zipIdx).length := by
    rw [labelsOf_length, zipIdx_addrCount]; rfl
  have hfs : lm.funcs.size = m.funcs.size + 1 := by
    rw [← Array.length_toList, hP.fns]; simp
  obtain ⟨gsz, fns, dsz, lg, lf, sl⟩ := hP
  generalize Cut.ofLink m lm = c at hg hf hd hlab gsz dsz sl ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL.globals, hU.globals, gsz, runPtrs_take, ← hg, runPtrs_map _ _ _ _ fun i hi => ?_]
    show @Eq Nat _ _
    rcases renCases c (1 + i) with h | h | h | h | h <;> omega
  · rw [hL.funcs, hU.funcs, hfs, gsz, ← hf, runPtrs_take, ← hg,
      runPtrs_map _ _ _ _ fun i hi => ?_]
    show @Eq Nat _ _
    rcases renCases c (1 + c.g + i) with h | h | h | h | h <;> omega
  · rw [hL.decls, hU.decls, dsz, ← hd, runPtrs_take, runPtrs_map _ _ _ _ fun i hi => ?_]
    show @Eq Nat _ _
    rcases renCases c (1 + m.globals.size + m.funcs.size + i) with h | h | h | h | h <;> omega
  · rw [hL.blocks, hU.blocks, fns, List.zipIdx_append, labelsOf, List.flatMap_append,
      ← labelsOf, ← labelsOf, blocksOf_append]
    refine ⟨_, congrArg _ (blocksOf_map _ _ _ _ fun i hi => ?_)⟩
    show @Eq Nat _ _
    rcases renCases c (1 + m.globals.size + m.funcs.size + m.decls.size + i) with
      h | h | h | h | h <;> omega
  · intro b
    rw [hL.named, hU.named, mem_namedBlocks hL.globals hL.funcs hL.decls,
      mem_namedBlocks hU.globals hU.funcs hU.decls]
    have hc := renCases c b
    obtain ⟨r, hr⟩ : ∃ r : Nat, c.ren b = r := ⟨_, rfl⟩
    rw [hr] at hc ⊢
    constructor
    · rintro (h0 | ⟨i, hi, rfl, hn⟩ | ⟨i, hi, rfl, hn⟩ | ⟨i, hi, rfl⟩)
      · left; rcases hc with h | h | h | h | h <;> omega
      · have : @Eq Nat b (1 + i) ∧ i < c.g := by rcases hc with h | h | h | h | h <;> omega
        exact .inr (.inl ⟨i, by omega, this.1, fun h => hn ((lg i (by omega)).2 h)⟩)
      · have : @Eq Nat b (1 + m.globals.size + i) ∧ i < c.f := by
          rcases hc with h | h | h | h | h <;> omega
        exact .inr (.inr (.inl ⟨i, by omega, this.1, fun h => hn ((lf i (by omega)).2 h)⟩))
      · have : @Eq Nat b (1 + m.globals.size + m.funcs.size + i) ∧ i < c.d := by
          rcases hc with h | h | h | h | h <;> omega
        exact .inr (.inr (.inr ⟨i, by omega, this.1⟩))
    · rintro (h0 | ⟨i, hi, rfl, hn⟩ | ⟨i, hi, rfl, hn⟩ | ⟨i, hi, rfl⟩)
      · left; rcases hc with h | h | h | h | h <;> omega
      · have : r = 1 + i := by rcases hc with h | h | h | h | h <;> omega
        exact .inr (.inl ⟨i, by omega, this, fun h => hn ((lg i hi).1 h)⟩)
      · have : r = 1 + lm.globals.size + i := by rcases hc with h | h | h | h | h <;> omega
        exact .inr (.inr (.inl ⟨i, by omega, this, fun h => hn ((lf i hi).1 h)⟩))
      · have : r = 1 + lm.globals.size + lm.funcs.size + i := by
          rcases hc with h | h | h | h | h <;> omega
        exact .inr (.inr (.inr ⟨i, by omega, this⟩))
  · intro b' hb'
    rw [hL.named, mem_namedBlocks hL.globals hL.funcs hL.decls] at hb'
    have hlt : ∀ x : Nat, x < 1 + lm.globals.size + lm.funcs.size + lm.decls.size →
        x < c.initL := fun x hx => by
      show x < 1 + c.g + c.e + c.f + 1 + c.d + c.s + c.lab + c.sl
      omega
    have hno : ∀ x : Nat, (∀ n : Nat, (n ≤ c.g ∧ n = x) ∨ (c.g < n ∧ n ≤ c.g + c.f ∧ n + c.e = x) ∨
        (c.g + c.f < n ∧ n ≤ c.g + c.f + c.d ∧ n + c.e + 1 = x) ∨
        (c.g + c.f + c.d < n ∧ n ≤ c.g + c.f + c.d + c.lab ∧ n + c.e + 1 + c.s = x) ∨
        (c.g + c.f + c.d + c.lab < n ∧ n + c.e + 1 + c.s + c.sl = x) → False) →
        ∀ b, c.ren b ≠ x := by
      intro x hx b hb
      have hb' : @Eq Nat (c.ren b) x := hb
      apply hx b
      rcases renCases c b with h | h | h | h | h <;> omega
    rcases hb' with h0 | ⟨i, hi, rfl, -⟩ | ⟨i, hi, rfl, -⟩ | ⟨i, hi, rfl⟩
    · exact .inl ⟨0, by rw [h0]; simp [Cut.ren]⟩
    · by_cases hig : i < c.g
      · refine .inl ⟨1 + i, ?_⟩
        show @Eq Nat _ _
        rcases renCases c (1 + i) with h | h | h | h | h <;> omega
      · exact .inr ⟨hlt _ (by omega), hno _ fun n h => by omega⟩
    · by_cases hif : i < c.f
      · refine .inl ⟨1 + c.g + i, ?_⟩
        show @Eq Nat _ _
        rcases renCases c (1 + c.g + i) with h | h | h | h | h <;> omega
      · exact .inr ⟨hlt _ (by omega), hno _ fun n h => by omega⟩
    · by_cases hid : i < c.d
      · refine .inl ⟨1 + c.g + c.f + i, ?_⟩
        show @Eq Nat _ _
        rcases renCases c (1 + c.g + c.f + i) with h | h | h | h | h <;> omega
      · exact .inr ⟨hlt _ (by omega), hno _ fun n h => by omega⟩

/-! ## At the set-ups' end states -/

/-- The unlinked set-up's address table is `initModule m`'s from one block (`mainArgsL` keeps it). -/
theorem initAddrs_unlinked {m : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} {l : List Event} {c : CallTarget} {sU : St}
    (hst : Equiv.Whole.startL m file = some (f, args))
    (hrun : (Equiv.Whole.mainSetupG m f args).run o St.init = .ret l (.ok c, sU)) :
    InitAddrs m 1 sU.addrs := by
  letI : Who := Who.main
  obtain ⟨fn, ha⟩ : ∃ fn, Equiv.Whole.mainArgsL file fn = .ok args := by
    unfold Equiv.Whole.startL at hst
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨f₀, -, fn, -, h⟩ := hst
    revert h
    split
    · rename_i a ha; intro h; cases h; exact ⟨fn, ha⟩
    · intro h; cases h
  have hk : KT (fun s => s.mem.blocks.size = 1) (Equiv.Whole.mainSetupG m f args)
      (fun _ s => InitAddrs m 1 s.addrs) := by
    unfold Equiv.Whole.mainSetupG
    refine (kt_initModule_initAddrs m 1).bind fun _ => ?_
    refine KT.bind (R := fun _ s => InitAddrs m 1 s.addrs) ?_ fun _ => KT.pure _ fun _ h => h
    exact kt_mainArgsL_keeps _ (fun s h => h) (fun s mm h => h) ha
  have := hk.run (o := o) (s := St.init) rfl
  rw [hrun] at this
  exact this

/-- The linked set-up's address table is `initModule lm`'s from one block. -/
theorem initAddrs_linked {lm : Module} {o : Orc} {l : List Event} {c : CallTarget} {s1 : St}
    (hrun : (Equiv.Whole.mainSetupG lm (Start.startFn lm) (pure [])).run o St.init =
      .ret l (.ok c, s1)) :
    InitAddrs lm 1 s1.addrs := by
  letI : Who := Who.main
  obtain ⟨l1, hi⟩ := Equiv.Whole.StartLinkRel.ExtraReach.setup_initModule hrun
  have := (kt_initModule_initAddrs lm 1).run (o := o) (s := St.init) rfl
  rw [hi] at this
  exact this

/-- **`StRen`'s address fields at the init pair** (`globals`, `funcs`, `decls`, `blocks`, `named`,
`named_extra`), on `sU` and the linked set-up's `s1` (the start prologue keeps `addrs`). -/
theorem addrRen_init {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o oL : Orc} {lU l1 : List Event} {cU c1 : CallTarget} {sU s1 : St}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm)
    (hst : Equiv.Whole.startL m file = some (f, args))
    (hU : (Equiv.Whole.mainSetupG m f args).run o St.init = .ret lU (.ok cU, sU))
    (hL : (Equiv.Whole.mainSetupG lm (Start.startFn lm) (pure [])).run oL St.init =
      .ret l1 (.ok c1, s1)) :
    AddrRen (Cut.ofLink m lm) sU.addrs s1.addrs := by
  obtain ⟨start, hP⟩ := linkParts (Equiv.Whole.StartLinkWf.shape_of_F6fr hp.inF5.inF6.inF6fr hc.1) hl
  exact addrRen hP (initAddrs_unlinked hst hU) (initAddrs_linked hL)

end Equiv.Whole.StartLinkRInitBook
