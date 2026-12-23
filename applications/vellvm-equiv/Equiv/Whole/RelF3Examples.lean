import Equiv.Whole.RelF3

/-!
# Mutations for the F3 entry premises

The mutations add `hAF : s1.accessFree = true` to `R_F3_callee_entry`
and `R_F3_main_entry0`, and `hLM : LogMatch μ x s1.mem` and `hAL : ArgsLive …` to
`R_F3_callee_entry`. Without them the statements are false. These kernel-checked mutations show
why:
* `tagged_not_framesF3` and `act_not_framesF3`: a caller state that is not access-free (tagged, or
  with an activation whose memory effect is not `readwrite`) makes `FramesF3` false at the callee's
  entry state `enterSt`, which every `R_F3` pair carries;
* `unmapped_log_not_R_F3`: a position whose log has an allocation that `μ` does not map is in no
  `R_F3` pair (`LogMatch`, `LocalsLive`'s (L2)), whatever the segments.
-/

namespace Equiv.Whole.RelF3Examples

open LLVM2Lean.IR Equiv.Whole.RelF3 Equiv.Whole.RunHypF3
open Equiv.Bridge (MemMap)
open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- Mutation (`hAF`): a tagged caller state breaks `FramesF3` at the callee's entry. -/
theorem tagged_not_framesF3 (m : Module) (g : FnId) (a : FnAttrs) (s1 : St)
    (ht : s1.tagged = true) :
    ¬ FramesF3 m g s1 (haveI : Who := Who.main; enterSt {} g a s1) := by
  intro h
  have := h.2.2.2.2.2.1
  simp [StG.accessFree, enterSt, ht] at this

/-- Mutation (`hAF`): a caller activation whose memory effect is not `readwrite` breaks
`FramesF3` at the callee's entry. -/
theorem act_not_framesF3 (m : Module) (g : FnId) (a : FnAttrs) (s1 : St) (x : Act)
    (hx : x ∈ s1.acts) (hm : x.mem ≠ .readwrite) :
    ¬ FramesF3 m g s1 (haveI : Who := Who.main; enterSt {} g a s1) := by
  intro h
  have := h.2.2.2.2.2.1
  simp [StG.accessFree, enterSt] at this
  exact hm (by simpa using this.1.2.2 x hx)

/-- Mutation (`hLM`): a logged allocation that `μ` does not map puts the position in no `R_F3`
pair. `R_F3_callee_entry` fixes only `x.top` and `x.st`, so without `hLM` the log is arbitrary. -/
theorem unmapped_log_not_R_F3 (q ws m F genv o μ) (x : VPos) (cv cl) (aid : N) (le : LogE)
    (hl : x.log aid = some le) (hμ : μ.ι.blockOf aid = none) :
    ¬ R_F3 q ws m F genv o μ x cv cl := by
  rintro ⟨_, d, w, _, hA | hM⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟨⟨_, _, _, hLM⟩, _⟩, _⟩, _⟩ := hA
    obtain ⟨b, k, hb, _⟩ := hLM aid le hl; rw [hμ] at hb; cases hb
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟨⟨_, _, _, hLM⟩, _⟩, _⟩, _⟩ := hM
    obtain ⟨b, k, hb, _⟩ := hLM aid le hl; rw [hμ] at hb; cases hb

/-- Mutation (`hAL`): an argument pointer with wildcard provenance breaks `ArgsLive`'s (L0). -/
theorem wild_arg_not_argsLive (μ : MemMap) (x : VPos) (mem : Mem) (a : Z) (vs : List Val) :
    ¬ ArgsLive μ x mem [(DTYPE_Pointer, DVALUE_Base (DVALUE_Pointer (a, none)))] vs := by
  intro ⟨h0, _⟩
  rcases h0 _ (List.mem_singleton_self _) (a, none) (by simp [dvPtrs]) with ⟨_, h⟩ | h <;>
    simp at h

/-- Mutation (`lock_main_argc_F3`'s `hkind`): at `@main`'s entry (empty log), an `argv` on a
non-global block (here a stack block) breaks `ArgsLive`'s (L1): its allocation is neither logged
nor `GlobalAid`. LLVM2Lean's driver allocates `argv` with `allocGlobal` (`argvSetupL`), so the
premise holds there. -/
theorem stack_argv_not_argsLive (μ : MemMap) (x : VPos) (mem : Mem) (a : Z) (aid : N)
    (b : BlockId) (r : Z) (k : BlockMeta) (vs : List Val)
    (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k) (hs : k.kind = .stack)
    (hlog : x.log aid = none) :
    ¬ ArgsLive μ x mem [(DTYPE_Pointer, DVALUE_Base (DVALUE_Pointer (a, some [aid])))] vs := by
  intro ⟨_, _, h1⟩
  rcases h1 _ (List.mem_singleton_self _) aid (by simp [dvAids, Equiv.Bridge.VPtr.aid?]) with
    ⟨b', r', k', hb', hk', hg⟩ | ⟨le, _, _, hle, _⟩
  · rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; cases hg
  · rw [hlog] at hle; cases hle

/-! ## `LiveF3`'s frame invariants (`StackLogged`, `ArgvOnly`, `PadG`) -/

/-- Mutation (`StackLogged`): a mapped stack allocation missing from the log breaks it. -/
theorem unlogged_stack_not_stackLogged (μ : MemMap) (x : VPos) (mem : Mem) (aid : N) (b : BlockId)
    (base : Z) (k : BlockMeta) (hb : μ.ι.blockOf aid = some (b, base)) (hk : mem.meta? b = some k)
    (hs : k.kind = .stack) (hl : x.log aid = none) : ¬ StackLogged μ x mem := by
  intro h; have := h aid b base k hb hk hs; rw [hl] at this; cases this

/-- Instance (`StackLogged`): with no stack block (`@main`'s entry, `Ops.NoStack`) it holds for
any log. -/
theorem stackLogged_of_noStack (μ : MemMap) (x : VPos) (mem : Mem)
    (hNS : ∀ b k, mem.meta? b = some k → k.kind ≠ .stack) : StackLogged μ x mem :=
  fun _ b _ k _ hk hs => (hNS b k hk hs).elim

/-- Mutation (`ArgvOnly`): a local other than `ex` holding an allocation of a global block. -/
theorem global_local_not_argvOnly (μ : MemMap) (ex : Option Vellvm.Syntax.LLVMAst.raw_id) (x : VPos) (mem : Mem)
    (i : Vellvm.Syntax.LLVMAst.raw_id) (v : dvalue) (aid : N) (hv : Maps.lookup i (Equiv.Sim.VInstr.locals x.st) = some v)
    (hex : ex ≠ some i) (ha : aid ∈ dvAids v) (hG : GlobalAid μ mem aid) :
    ¬ ArgvOnly μ ex x mem :=
  fun h => h i v hv hex aid ha hG

/-- Control (`ArgvOnly`): the excepted local `ex` (`argv`) may hold a global allocation. -/
theorem argvOnly_at_ex (μ : MemMap) (x : VPos) (mem : Mem) (i : Vellvm.Syntax.LLVMAst.raw_id)
    (hloc : ∀ j v, Maps.lookup j (Equiv.Sim.VInstr.locals x.st) = some v → j = i) :
    ArgvOnly μ (some i) x mem :=
  fun j v hv hex => (hex (by rw [hloc j v hv])).elim

/-- Mutation (`PadG`): padding on a stack block breaks it. -/
theorem pad_stack_not_padG (μ : MemMap) (mem : Mem) (b : BlockId) (o : Nat) (k : BlockMeta)
    (hp : μ.pad b o = true) (hk : mem.meta? b = some k) (hs : k.kind = .stack) : ¬ PadG μ mem := by
  intro h; obtain ⟨k', hk', hs'⟩ := h b o hp; rw [hk] at hk'; cases hk'; exact hs' hs

/-- Instance (`PadG`): an empty padding map (F3's entry: no globals). -/
theorem padG_of_noPad (μ : MemMap) (mem : Mem) (hp : ∀ b o, μ.pad b o = false) : PadG μ mem :=
  fun b o h => by rw [hp b o] at h; cases h

/-! ## `AlignInv` (`LiveF3`'s fifth conjunct) -/

/-- Instance (`AlignInv`): `@main`'s entry, an empty log and no stack block. -/
theorem alignInv_of_noStack (μ : MemMap) (x : VPos) (mem : Mem)
    (hNS : ∀ b k, mem.meta? b = some k → k.kind ≠ .stack) (hl : ∀ aid, x.log aid = none) :
    AlignInv μ x mem :=
  ⟨fun _ b _ k _ hk hs => (hNS b k hk hs).elim, fun aid le h => (by rw [hl] at h; cases h),
    fun aid le h => (by rw [hl] at h; cases h)⟩

/-- Mutation (`StackAlignPos`): a mapped stack block of alignment `0`. `LogMatch`'s divisibility
clause holds for it (`al ∣ 0`), so only `StackAlignPos` excludes it. -/
theorem align0_not_alignInv (μ : MemMap) (x : VPos) (mem : Mem) (aid : N) (b : BlockId) (base : Z)
    (k : BlockMeta) (hb : μ.ι.blockOf aid = some (b, base)) (hk : mem.meta? b = some k)
    (hs : k.kind = .stack) (h0 : k.align = 0) : ¬ AlignInv μ x mem := by
  intro h; have := h.1 aid b base k hb hk hs; omega

/-- The divisibility of `LogMatch` does not give `0 < k.align`: every `al` divides `0`. -/
theorem logMatch_dvd_zero (le : LogE) : ∀ al ∈ [1, 2, 4, 8], al ∣ le.align.toNat → al ∣ (0 : Nat) :=
  fun _ _ _ => Nat.dvd_zero _

/-- Mutation (`LogAlignPos`): a log entry of alignment `0`. -/
theorem logAlign0_not_alignInv (μ : MemMap) (x : VPos) (mem : Mem) (aid : N) (le : LogE)
    (hl : x.log aid = some le) (h0 : le.align = 0) : ¬ AlignInv μ x mem := by
  intro h; have := h.2.1 aid le hl; rw [h0] at this; simp at this

/-- Mutation (`LogAligned`): a logged base that is not a multiple of its alignment `2`. -/
theorem misaligned_not_alignInv (μ : MemMap) (x : VPos) (mem : Mem) (aid : N)
    (hl : x.log aid = some ⟨1, 4, 2⟩) : ¬ AlignInv μ x mem := by
  intro h; have := h.2.2 aid _ hl (by decide); revert this; decide

/-! ## `PosAt` (the position conjunct of `AtBlockF3`/`MidBlockF3`) -/

/-- Instance: a position is at its own block, code, terminator and state. -/
theorem posAt_self (x : VPos) : PosAt (some x) x.top.cur x.top.code x.top.term x.st :=
  fun _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- `none` (RelF4's default) asks nothing. -/
theorem posAt_none (x : VPos) : PosAt none x.top.cur x.top.code x.top.term x.st :=
  fun _ h => by cases h

/-- Mutation: a position whose current block is not `cur` is not `PosAt` `cur`, so `R_F3` (which
passes `some x`) ties `x` to the block named inside `AtBlockF3`/`MidBlockF3`. -/
theorem posAt_other_cur (x y : VPos) (h : x.top.cur ≠ y.top.cur) :
    ¬ PosAt (some x) y.top.cur x.top.code x.top.term x.st :=
  fun hp => h (hp x rfl).1

/-- Mutation: a position at a different state is not `PosAt` that state. -/
theorem posAt_other_st (x y : VPos) (h : x.st ≠ y.st) :
    ¬ PosAt (some x) x.top.cur x.top.code x.top.term y.st :=
  fun hp => h (hp x rfl).2.2.2

/-! ## `StackKept`, `LogExt` and `LogMatch` after a return (`StepF3G`'s alternative 1 and resume) -/

/-- Instance (`StackKept`): a callee that changes no block record (`StackKept.refl`). -/
theorem stackKept_same (m : Mem) : Equiv.Whole.GlueF3.StackKept m m :=
  Equiv.Whole.GlueF3.StackKept.refl m

/-- Mutation (`StackKept`): a callee after which an alive, unhidden stack block of a caller frame is
dead (as if the callee popped the caller's frame, or freed it) breaks it. -/
theorem dead_stack_not_stackKept (m m' : Mem) (fr : Frame) (b : BlockId) (k : BlockMeta)
    (hfr : fr ∈ m.frames) (hb : b ∈ fr.blks) (hk : m.meta? b = some k) (hl : k.live = .alive)
    (hh : k.hidden = false) (hs : k.kind = .stack)
    (hd : ∀ k', m'.meta? b = some k' → k'.live ≠ .alive) :
    ¬ Equiv.Whole.GlueF3.StackKept m m' := by
  intro h; obtain ⟨k', hk', hl', -⟩ := h fr hfr b hb k hk hl hh hs; exact hd k' hk' hl'

/-- Mutation (`LogExt`): a return position whose log drops a caller's entry. -/
theorem dropped_not_logExt (l l' : N → Option LogE) (aid : N) (le : LogE) (h : l aid = some le)
    (h' : l' aid = none) : ¬ LogExt l l' := by
  intro hx; have := hx aid le h; rw [h'] at this; cases this

/-- Mutation (`LogMatch` after a return): a logged entry whose allocation `μ'` does not map. -/
theorem unmapped_not_logMatch (μ : MemMap) (x : VPos) (mem : Mem) (aid : N) (le : LogE)
    (hl : x.log aid = some le) (hμ : μ.ι.blockOf aid = none) :
    ¬ Equiv.Whole.GlueF3.LogMatch μ x mem := by
  intro h; obtain ⟨b, k, hb, -⟩ := h aid le hl; rw [hμ] at hb; cases hb

/-! ## `InvF3`'s `StackKept` and `AtBlockF3`'s `phiVals3` (statement delta for the terminator step) -/

/-- Mutation (`InvF3`): a callee memory in which a caller's alive, unhidden stack block is dead is
not `InvF3`, whatever `LiveF3` gives (the return's `StackKept cl.s0.mem s'.mem` would fail). -/
theorem not_invF3_dead (μ : MemMap) (ex : Option Vellvm.Syntax.LLVMAst.raw_id) (x : VPos)
    (cl : Equiv.Whole.GlueF1.SegL) (ρ : Env) (m' : Mem) (fr : Frame) (b : BlockId) (k : BlockMeta)
    (hfr : fr ∈ cl.s0.mem.frames) (hb : b ∈ fr.blks) (hk : cl.s0.mem.meta? b = some k)
    (hl : k.live = .alive) (hh : k.hidden = false) (hs : k.kind = .stack)
    (hd : ∀ k', m'.meta? b = some k' → k'.live ≠ .alive) : ¬ InvF3 μ ex x cl ρ m' :=
  fun h => dead_stack_not_stackKept _ _ fr b k hfr hb hk hl hh hs hd h.2.1

/-- Instance (`InvF3`'s `StackKept`): at a function entry (`stackKept_enterSt`). -/
theorem invF3_stackKept_entry (g : FnId) (a : FnAttrs) (s : St) :
    Equiv.Whole.GlueF3.StackKept s.mem (haveI : Who := Who.main; enterSt {} g a s).mem :=
  stackKept_enterSt {} g a s

open Vellvm.Syntax.LLVMAst in
/-- The φ `%p = phi ptr [null, %a]`, entered from `%a`. -/
def nullPhi : List ((local_id × phi dtyp) × List (metadata dtyp)) :=
  [((.Anon 1, Phi [] (.DTYPE_Base .DTYPE_Pointer) [(.Anon 2, EXP_Null)]), [])]

open Vellvm.Syntax.LLVMAst in
/-- Mutation (`phiVals3`): F2's `phiVals2` has no value for a `null` φ operand (`phiOkD3` admits
it), so `AtBlockF3` over `phiVals2` would be false at the target of an in-F3 jump. -/
theorem phiVals2_null_none (l : Vellvm.Semantics.Handlers.Local.local_env) :
    Equiv.Sim.InstrF2.phiVals2 l (.Anon 2) nullPhi = none := by
  have : Vellvm.Utils.Assoc.assoc (Vellvm.Syntax.LLVMAst.raw_id.Anon 2)
      [(Vellvm.Syntax.LLVMAst.raw_id.Anon 2, (EXP_Null : exp dtyp))] = some EXP_Null := by rfl
  simp only [nullPhi, Equiv.Sim.InstrF2.phiVals2, this]
  rfl

open Vellvm.Syntax.LLVMAst in
/-- Instance (`phiVals3`): the same φ has Vellvm's `null` as its value. -/
theorem phiVals3_null (l : Vellvm.Semantics.Handlers.Local.local_env) :
    Equiv.Sim.AtomF3.phiVals3 l (.Anon 2) nullPhi = some [(.Anon 1, Equiv.Sim.AtomF3.vnullT)] := by
  have : Vellvm.Utils.Assoc.assoc (Vellvm.Syntax.LLVMAst.raw_id.Anon 2)
      [(Vellvm.Syntax.LLVMAst.raw_id.Anon 2, (EXP_Null : exp dtyp))] = some EXP_Null := by rfl
  simp only [nullPhi, Equiv.Sim.AtomF3.phiVals3, this, Equiv.Sim.AtomF3.atomValT3]

/-! ## `FixedKept`, `FramesF3`'s top frame, and `ArgsOKrP` (deltas (6)–(8)) -/

/-- Mutation (`InvF3`'s `FixedKept`): a callee memory in which a caller block's fixed fields
(size, alignment, address, kind) differ is not `InvF3` (the return's `FixedKept cl.s0.mem s'.mem`
would fail). -/
theorem not_invF3_fixed (μ : MemMap) (ex : Option Vellvm.Syntax.LLVMAst.raw_id) (x : VPos)
    (cl : Equiv.Whole.GlueF1.SegL) (ρ : Env) (m' : Mem) (b : BlockId) (k : BlockMeta)
    (hk : cl.s0.mem.meta? b = some k)
    (hd : ∀ k', m'.meta? b = some k' → k'.fixed ≠ k.fixed) : ¬ InvF3 μ ex x cl ρ m' := by
  intro h
  obtain ⟨k', hk', hf⟩ := h.2.2 b k hk
  exact hd k' hk' hf

/-- Instance (`FixedKept`): at a function entry (`fixedKept_enterSt`). -/
theorem invF3_fixedKept_entry (g : FnId) (a : FnAttrs) (s : St) :
    Equiv.Whole.GlueF3.FixedKept s.mem (haveI : Who := Who.main; enterSt {} g a s).mem :=
  fixedKept_enterSt {} g a s

/-- Mutation (`FramesF3`'s last conjunct): for a function with no `alloca`, a top frame that owns
a block breaks `FramesF3`. -/
theorem not_framesF3_top (m : Module) (g : FnId) (s0 s : St) (fn : Func) (fr : Frame)
    (frs : List Frame) (b : BlockId) (hg : m.funcs[g]? = some fn)
    (ha : Equiv.Corr.hasAllocaL fn = false) (hfr : s.mem.frames = fr :: frs) (hb : b ∈ fr.blks) :
    ¬ FramesF3 m g s0 s := by
  intro h
  obtain ⟨fr', frs', he, hn⟩ := h.2.2.2.2.2.2 fn hg ha
  rw [hfr] at he; cases he
  rw [hn] at hb; cases hb

/-- Instance (`ArgsOKrP`): the poison pointer under empty attributes, which `ArgsOKr` rejects. -/
theorem argsOKrP_poison (m : Mem) : Equiv.Whole.GlueF3.ArgsOKrP m [(.ptr .poison, {})] := by
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- `ArgOK` never accepts the poison pointer: `argOK` is `false` on pointers and the pointer arm
needs `.val p`. So `ArgsOKrP`'s second disjunct is the only way a poison pointer passes. -/
theorem not_argOK_poison (m : Mem) (a : ParamAttrs) : ¬ ArgOK m (.ptr .poison) a := by
  rintro (h | ⟨-, p, hp, -⟩)
  · simp [argOK] at h
  · cases hp

/-- Control (`ArgsOKrP` is a real widening): `ArgsOKr` rejects the poison pointer even under empty
attributes, so `argsOKrP_poison` is not an instance of `ArgsOKrP.of_argsOKr`. -/
theorem not_argsOKr_poison (m : Mem) : ¬ ArgsOKr m [(.ptr .poison, ({} : ParamAttrs))] := by
  intro h
  exact not_argOK_poison m _ (h _ (List.mem_singleton.2 rfl))

/-- Mutation (`ArgsOKrP`): a poison pointer under non-empty entry attributes (e.g. `nonnull` or
`noundef`, where LLVM2Lean's entry check must not pass it) is rejected. -/
theorem not_argsOKrP_poison_attrs (m : Mem) (a : ParamAttrs) (ha : a.forEntry ≠ {}) :
    ¬ Equiv.Whole.GlueF3.ArgsOKrP m [(.ptr .poison, a)] := by
  intro h
  rcases h _ (List.mem_singleton.2 rfl) with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact not_argOK_poison m _ h
  · exact ha h
  · exact ha h

/-- Instance (`ArgsOKrP`'s third alternative): a by-value aggregate
`{i32 1, i32 2}` under empty attributes, which `checkAttrs {}` passes unchanged
(`L.checkAttrs_empty_ptrFree`). -/
theorem argsOKrP_agg (m : Mem) :
    Equiv.Whole.GlueF3.ArgsOKrP m [(.agg [.int 32 (.val 1), .int 32 (.val 2)], {})] := by
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- Control (the third alternative is a real widening): `ArgsOKr` rejects that aggregate, since
`ArgOK` covers only integers and pointers with provenance. -/
theorem not_argsOKr_agg (m : Mem) :
    ¬ ArgsOKr m [(.agg [.int 32 (.val 1), .int 32 (.val 2)], ({} : ParamAttrs))] := by
  intro h
  rcases h _ (List.mem_singleton.2 rfl) with h | ⟨-, p, hp, -⟩
  · simp [argOK] at h
  · cases hp

/-- Mutation (`ArgsOKrP`): the same aggregate under non-empty entry attributes is rejected. -/
theorem not_argsOKrP_agg_attrs (m : Mem) (a : ParamAttrs) (ha : a.forEntry ≠ {}) :
    ¬ Equiv.Whole.GlueF3.ArgsOKrP m [(.agg [.int 32 (.val 1), .int 32 (.val 2)], a)] := by
  intro h
  rcases h _ (List.mem_singleton.2 rfl) with h | ⟨-, h⟩ | ⟨h, -⟩
  · rcases h with h | ⟨-, p, hp, -⟩
    · simp [argOK] at h
    · cases hp
  · cases h
  · exact ha h

/-- Mutation (`ArgsOKrP`): a vector with a pointer lane, `<1 x ptr poison>`, is rejected even
under empty attributes (`checkAttrs {}` looks at a vector's lanes). -/
theorem not_argsOKrP_vecPtr (m : Mem) :
    ¬ Equiv.Whole.GlueF3.ArgsOKrP m [(.vec [.ptr .poison], ({} : ParamAttrs))] := by
  intro h
  rcases h _ (List.mem_singleton.2 rfl) with h | ⟨-, h⟩ | ⟨-, h⟩
  · rcases h with h | ⟨-, p, hp, -⟩
    · simp [argOK] at h
    · cases hp
  · cases h
  · simp [Equiv.Sim.L.Val.ptrFreeTop] at h

end Equiv.Whole.RelF3Examples
