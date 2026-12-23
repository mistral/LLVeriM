import Equiv.Whole.MemF6InitF6
import Equiv.Whole.F6OracleTick

/-!
# `argv`'s two blocks are high at F6's witness oracle

`MemF6InitF6.memF6_init_argc(_str)` takes `ArgvBlocksHigh sL.mem` as a named premise: the last two
blocks after `mainSetupL` (`argv`'s string and array) lie at or above `F6.argvLow`, which gives
`MemF6.place`'s `ArgvHigh`. `argvBlocksHigh_of_run` proves it for `i32 @main(i32, ptr)` at an
oracle whose first answers are `initAns6` (`oracleFrom6_oracleOf6`):

* `LowOcc mem`: every alive range of `mem` is empty or ends at or below `argvLow`. `initModule`
  ends in a `LowOcc` memory (`lowOcc_initModule`). The globals are at Vellvm's addresses
  (`RelF6Entry.GChainO.placed`), and `¬ BadPlaceInit`'s second clause keeps each of them below
  `argvLow`. Functions, declarations and label blocks are zero-size (`allocFunc`), and the
  initialisers allocate nothing.
* `argvSetupL_oracle`: `argvSetupL`'s two reads are answered at the counters `t` and `t + 1`,
  where `t = initTicks m` after `initModule` (`F6OracleTick.kt_initModule_tick`). `initAns6`
  answers them `argvLow` and `argvLow + 2^33` (`initAns6_drop`).
* Both answers are admissible against a `LowOcc` memory, so `Mem.place` keeps them
  (`place_eq_of_admissible`).
-/

namespace Equiv.Whole.MemF6InitArgvHigh

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept
open Equiv.Ops.MemInvInitF4
open Equiv.Whole.RelF6Entry
open Equiv.Whole.F6OracleTick (initTicks argcTy)
open Equiv.Whole.F6 (argvLow initAns6 BadPlaceInit)
open Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **Every alive range of `mem` is empty or ends at or below `t`.** -/
def LowOccAt (t : Nat) (mem : Mem) : Prop := ∀ r ∈ mem.occupied, r.size = 0 ∨ r.base + r.size ≤ t

/-- `LowOccAt argvLow`. -/
abbrev LowOcc (mem : Mem) : Prop := LowOccAt argvLow mem

/-- An answer admissible against the alive ranges is kept by `Mem.place`. -/
theorem place_eq_of_admissible {m : Mem} {size align c : Nat}
    (h : Layout.Admissible Mem.layout m.occupied size align c) :
    m.place .alive size align c = some c := by
  unfold Mem.place
  rw [if_pos h.toStatic]
  split
  · rfl
  · simp [Mem.rivals, Layout.decode, h]

/-- **A global allocated at an admissible answer** is the next block at that address, and its range
is added to the alive ranges. -/
theorem allocGlobal_at {m m' : Mem} {size al c : Nat} {ro u : Bool} {sp : AddrSpace} {rg : Region}
    {p : Ptr} (hA : Layout.Admissible Mem.layout m.occupied size (max al 1) c)
    (h : m.allocGlobal size al ro c u sp rg = .ok (p, m')) :
    p = ⟨m.blocks.size, 0, []⟩ ∧ m'.blocks.size = m.blocks.size + 1 ∧
      (∀ b, b < m.blocks.size → m'.meta? b = m.meta? b) ∧
      (∃ k, m'.meta? m.blocks.size = some k ∧ k.addr = BitVec.ofNat 64 c) ∧
      m'.occupied = m.occupied ++ [⟨c, size⟩] := by
  unfold Mem.allocGlobal at h
  obtain ⟨x, hx, rfl, rfl⟩ := Mem.alloc_eq_ok h
  rw [place_eq_of_admissible hA] at hx
  cases hx
  have hfit : c < 2 ^ 64 := by
    have := hA.fits; change _ + _ < 2 ^ 47 at this; omega
  refine ⟨rfl, by simp, fun b hb => ?_, ⟨_, by rw [Mem.meta?_push, if_pos rfl], rfl⟩, ?_⟩
  · rw [Mem.meta?_push, if_neg (Nat.ne_of_lt hb)]
  · rw [Equiv.Sim.L.occupied_push, if_pos rfl]
    simp [BlockMeta.range, Nat.mod_eq_of_lt hfit]

/-- Code blocks are zero-size, so `FChain` keeps `LowOcc`. -/
theorem lowOcc_fchain {m m' : Mem} (h : FChain m m') (hl : LowOcc m) : LowOcc m' := by
  induction h with
  | refl => exact hl
  | step c u l p e tl ih =>
    apply ih
    unfold Mem.allocFunc at e
    obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok e
    intro r hr
    rw [Equiv.Sim.L.occupied_push, if_pos rfl, List.mem_append] at hr
    rcases hr with hr | hr
    · exact hl r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact .inl rfl

/-- The ranges of `globRanges` are the globals' answers and sizes. -/
theorem mem_globRanges {oi : Nat → Nat} : ∀ {t : Nat} {gs : List Global} {r : Layout.Range},
    r ∈ globRanges oi t gs → ∃ i, ∃ hi : i < gs.length, r = ⟨oi (t + i), gs[i].ty.allocSize⟩
  | _, [], _, h => by simp [globRanges] at h
  | t, g :: gs, r, h => by
    simp only [globRanges, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := mem_globRanges h
      exact ⟨i + 1, by simpa using hi, by simp [Nat.add_assoc, Nat.add_comm 1 i]⟩

section Init
open Vellvm.Semantics.InterpretationStack

/-- **`initModule` at an `initAns6` oracle ends in a `LowOcc` memory.** -/
theorem lowOcc_initModule {q : mcfg dtyp} {m : Module} {env : FusedS} {o : Orc}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    (hbad : ¬ BadPlaceInit q env) (hG : Equiv.Whole.GlueF4.GenvPin q env)
    (ho : ∀ j (hj : j < (initAns6 m env).length), o.int j = (initAns6 m env)[j])
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {s1 : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init =
      .ret l (.ok (), s1)) :
    LowOcc s1.mem := by
  letI : Who := Who.main
  have hO := initModule_oracle heval o St.init St.init rfl
  rw [hrun] at hO
  obtain ⟨ps, mG, mC, hgc, hfc, -, hic⟩ := hO
  have ht0 : HasTicks.tick St.init .int = 0 := rfl
  rw [ht0] at hgc
  have hlen := Equiv.Ops.MemInvInitF4.forall2_length hR
  -- as in `initModule_places`
  have hpin : ∀ i (hi : i < q.m_globals.length), ∃ (a : Z) (aid : N),
      Maps.lookup q.m_globals[i].g_ident env.2.2 = some (Equiv.Ops.vptr (a, some [aid])) ∧
      o.int (0 + i) = a.toInt.toNat := by
    intro i hi
    obtain ⟨a, aid, hlk, -, -⟩ := hG _ (List.getElem_mem hi)
    have hi' : i < m.globals.toList.length := hlen ▸ hi
    have hr := Equiv.Ops.MemInvInitF4.forall2_getElem? hR (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem hi')
    have hA := initAns6_glob hr.1 (List.getElem?_eq_getElem hi') hlk
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hA
    exact ⟨a, aid, hlk, by rw [Nat.zero_add, ho i hlt, heq]⟩
  have hadm := admissible_of_not_bad hR hbad (oi := o.int) (t := 0) hpin
  obtain ⟨-, hocc, -⟩ := hgc.placed Mem.Wf.empty hadm
  -- the globals end below `argvLow` (`¬ BadPlaceInit`'s second clause)
  have hG0 : LowOcc mG := by
    intro r hr
    rw [hocc, List.mem_append, show St.init.mem = Mem.empty from rfl, empty_occupied] at hr
    rcases hr with hr | hr
    · simp only [List.mem_singleton] at hr; subst hr; exact .inl rfl
    obtain ⟨i, hi, rfl⟩ := mem_globRanges hr
    right
    have hiq : i < q.m_globals.length := hlen ▸ hi
    obtain ⟨a, aid, hlk, hoa⟩ := hpin i hiq
    have hr := Equiv.Ops.MemInvInitF4.forall2_getElem? hR (List.getElem?_eq_getElem hiq)
      (List.getElem?_eq_getElem hi)
    have ht := Equiv.Bridge.toTy?_complete hr.2.1
    have hsplit : q.m_globals =
        q.m_globals.take i ++ q.m_globals[i] :: q.m_globals.drop (i + 1) := by simp
    refine Nat.le_of_not_lt fun hlt => hbad (.inl ⟨_, _, _, _, _, a, aid, hsplit, ht, hlk, by
      simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?], .inr (.inl ?_)⟩)
    dsimp only at hlt
    rw [hoa] at hlt
    omega
  have hC := lowOcc_fchain hfc hG0
  intro r hr
  exact hC r (by simpa only [Mem.occupied, hic.blocks_eq] using hr)

end Init

/-! ## `argv`'s two reads -/

/-- **`argvSetupL` at oracle `o`**: `argvSetupL_inv`, with its two answers read at the counters
`t` and `t + 1` of the start state. -/
theorem argvSetupL_oracle [Who] (o : Orc) (s1 : St) :
    OKT o (fun s => s = s1) (Sim.L.argvSetupL "todo" : M Val)
      (fun _ s => ∃ str pl m1 mB,
        s1.mem.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false (o.int s1.ticks.int) =
          .ok (str, m1) ∧
        (m1.writeBytes str.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes "todo")).allocGlobal 16 8 false
          (o.int (s1.ticks.int + 1)) = .ok (pl, mB) ∧
        s.mem = mB.writeBytes pl.blk 0 (encode .ptr (.ptr (.val str)) ++
          List.replicate 8 (Byte.ofBits 0))) := by
  unfold Sim.L.argvSetupL
  refine OKT.chooseInt.bind fun c => ?_
  refine (OKT.of_KT (KT.liftMem (Q := fun str s => s.ticks.int = s1.ticks.int + 1 ∧ ∃ m1,
      s1.mem.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false (o.int s1.ticks.int) =
        .ok (str, m1) ∧ s.mem = m1)
    fun s hs str mm e => ?_)).bind fun str => ?_
  · obtain ⟨s₀, rfl, rfl, rfl⟩ := hs
    exact ⟨by rw [St.ticks_setMem, F6OracleTick.ticks_bump_int], mm, e, rfl⟩
  refine (OKT.of_KT (KT.memWrite (Q := fun _ s => s.ticks.int = s1.ticks.int + 1 ∧ ∃ m1,
      s1.mem.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false (o.int s1.ticks.int) =
        .ok (str, m1) ∧
      s.mem = m1.writeBytes str.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes "todo"))
    fun s ⟨h0, m1, h1, h2⟩ mm e => ⟨by rw [St.ticks_setMem, h0], m1, h1, by
      cases e; rw [h2]; rfl⟩)).bind fun _ => ?_
  refine OKT.chooseInt.bind fun c2 => ?_
  refine (OKT.of_KT (KT.liftMem (Q := fun arr s => ∃ m1,
      s1.mem.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false (o.int s1.ticks.int) =
        .ok (str, m1) ∧
      (m1.writeBytes str.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes "todo")).allocGlobal 16 8 false
        (o.int (s1.ticks.int + 1)) = .ok (arr, s.mem))
    fun s hs arr mm e => ?_)).bind fun arr => ?_
  · obtain ⟨s₀, ⟨h0, m1, h1, h2⟩, rfl, rfl⟩ := hs
    refine ⟨m1, h1, ?_⟩
    rw [← h2]
    have : HasTicks.tick s₀ .int = s1.ticks.int + 1 := h0
    rw [this] at e
    exact e
  refine (OKT.of_KT (KT.memWrite (Q := fun _ s => ∃ m1 mB,
      s1.mem.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false (o.int s1.ticks.int) =
        .ok (str, m1) ∧
      (m1.writeBytes str.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes "todo")).allocGlobal 16 8 false
        (o.int (s1.ticks.int + 1)) = .ok (arr, mB) ∧
      s.mem = mB.writeBytes arr.blk 0 (encode .ptr (.ptr (.val str)) ++
        List.replicate 8 (Byte.ofBits 0)))
    fun s ⟨m1, h1, h2⟩ mm e => ⟨m1, s.mem, h1, h2, by cases e; rfl⟩)).bind fun _ => ?_
  exact OKT.pure _ fun s ⟨m1, mB, h1, h2, h3⟩ => ⟨str, arr, m1, mB, h1, h2, h3⟩

/-- **`initAns6`'s last two answers are `argv`'s** when `main` is `i32 (i32, ptr)`. -/
theorem initAns6_drop {m : Module} {f : FnId} {fn : Func} (hmi : Equiv.Whole.mainIdx m = some f)
    (hf : m.funcs[f]? = some fn) (hty : fn.ty = argcTy)
    (env : Vellvm.Semantics.InterpretationStack.FusedS) :
    (initAns6 m env).drop (initTicks m) = [argvLow, argvLow + 2 ^ 33] := by
  unfold initAns6
  simp only [hmi, Option.bind_some, hf, hty]
  rw [if_pos (by decide)]
  refine List.drop_left' ?_
  unfold initTicks
  simp only [List.length_append, List.length_map, Array.length_toList, List.length_flatMap,
    List.length_replicate]

/-- `initAns6`'s answer at `initTicks m + i` for `i < 2`. -/
theorem initAns6_argv {m : Module} {f : FnId} {fn : Func} (hmi : Equiv.Whole.mainIdx m = some f)
    (hf : m.funcs[f]? = some fn) (hty : fn.ty = argcTy)
    (env : Vellvm.Semantics.InterpretationStack.FusedS) {o : Orc}
    (ho : ∀ j (hj : j < (initAns6 m env).length), o.int j = (initAns6 m env)[j]) :
    o.int (initTicks m) = argvLow ∧ o.int (initTicks m + 1) = argvLow + 2 ^ 33 := by
  have hd := initAns6_drop hmi hf hty env
  have h0 : (initAns6 m env)[initTicks m]? = some argvLow := by
    have := congrArg (·[0]?) hd; simpa [List.getElem?_drop] using this
  have h1 : (initAns6 m env)[initTicks m + 1]? = some (argvLow + 2 ^ 33) := by
    have := congrArg (·[1]?) hd; simpa [List.getElem?_drop] using this
  obtain ⟨l0, e0⟩ := List.getElem?_eq_some_iff.1 h0
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 h1
  exact ⟨by rw [ho _ l0, e0], by rw [ho _ l1, e1]⟩

/-- `writeBytes` keeps the alive ranges. -/
theorem occupied_writeBytes (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte) :
    (m.writeBytes b o bs).occupied = m.occupied := by
  simp [Mem.occupied]

/-- An address at or above `t`, aligned to 8, below the top, is admissible against a `LowOccAt t`
memory. -/
theorem admissible_high {t : Nat} {m : Mem} (hl : LowOccAt t m) {size x : Nat} (hx : t ≤ x)
    (h0 : x ≠ 0) (h8 : x % 8 = 0) (htop : x + size < 2 ^ 47) :
    Layout.Admissible Mem.layout m.occupied size (max 8 1) x := by
  refine ⟨⟨h0, by simpa using h8, htop⟩, fun r hr => ?_⟩
  rcases hl r hr with h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (by simp only [Layout.Range.stop]; omega)))

/-- A `LowOccAt t` memory with one more alive range below `t'` is `LowOccAt t'` (`t ≤ t'`). -/
theorem lowOccAt_snoc {t t' : Nat} {m m' : Mem} (hl : LowOccAt t m) (htt : t ≤ t') {r : Layout.Range}
    (hr : r.base + r.size ≤ t') (ho : m'.occupied = m.occupied ++ [r]) : LowOccAt t' m' := by
  intro r' h'
  rw [ho, List.mem_append, List.mem_singleton] at h'
  rcases h' with h' | rfl
  · rcases hl r' h' with h | h
    · exact .inl h
    · exact .inr (by omega)
  · exact .inr hr

/-- **`argv`'s two blocks are high at F6's witness oracle** (`ArgvBlocksHigh`, the premise `hAH` of
`MemF6InitF6.memF6_init_argc(_str)`): at an oracle whose first answers are `initAns6`
(`StartsInit6`), with `@main : i32 (i32, ptr)`, `initModule` leaves every alive range below
`argvLow` (`lowOcc_initModule`), and `argvSetupL`'s two reads, at counters `initTicks m` and
`initTicks m + 1`, are answered `argvLow` and `argvLow + 2^33`, which `Mem.place` keeps. -/
theorem argvBlocksHigh_of_run {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    {s0 : Vellvm.Semantics.InterpretationStack.FusedS}
    (hbad : ¬ BadPlaceInit q s0) (hGP : Equiv.Whole.GlueF4.GenvPin q s0)
    {f : FnId} {fn : Func} (hmi : Equiv.Whole.mainIdx m = some f)
    (hf : m.funcs[f]? = some fn) (hty : fn.ty = argcTy) {o : Orc}
    (ho : ∀ j (hj : j < (initAns6 m s0).length), o.int j = (initAns6 m s0)[j])
    {pl : Ptr} {sL : St}
    (hrun : (Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    MemF6InitF6.ArgvBlocksHigh sL.mem := by
  letI : Who := Who.main
  obtain ⟨s1, hi1, ha1⟩ := MemF6InitF6.mainSetupL_split hrun
  have hlow := lowOcc_initModule hM.globals hbad hGP ho (heval_of hM) hi1
  have ht : s1.ticks.int = 0 + initTicks m := by
    have := (F6OracleTick.kt_initModule_tick m 0).run (o := o) (s := St.init) rfl
    rw [hi1] at this; exact this
  rw [Nat.zero_add] at ht
  have hA := argvSetupL_oracle o s1 s1 rfl
  rw [ha1] at hA
  obtain ⟨str, pl', m1, mB, e1, e2, e3⟩ := hA
  obtain ⟨c0, c1⟩ := initAns6_argv hmi hf hty s0 ho
  rw [ht, c0] at e1
  rw [ht, c1] at e2
  have hL : argvLow = 2 ^ 46 := rfl
  have h4 : "todo".toUTF8.toList.length = 4 := by decide +kernel
  rw [h4] at e1
  obtain ⟨-, hs1, -, ⟨k1, hk1, ha1'⟩, ho1⟩ :=
    allocGlobal_at (admissible_high hlow (Nat.le_refl _) (by rw [hL] <;> omega) (by rw [hL] <;> omega)
      (by rw [hL] <;> omega)) e1
  have hlow1 : LowOccAt (argvLow + 2 ^ 33)
      (m1.writeBytes str.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes "todo")) :=
    lowOccAt_snoc hlow (by omega) (r := ⟨argvLow, 4 + 1⟩) (by simp only; omega)
      (by rw [occupied_writeBytes, ho1])
  obtain ⟨-, hs2, hold2, ⟨k2, hk2, ha2⟩, -⟩ :=
    allocGlobal_at (admissible_high hlow1 (Nat.le_refl _) (by rw [hL] <;> omega) (by rw [hL] <;> omega)
      (by rw [hL] <;> omega)) e2
  rw [LLVM2Lean.IR.Mem.blocks_writeBytes, hs1] at hs2 hold2 hk2
  intro b k hb hk
  rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
  rw [e3, LLVM2Lean.IR.Mem.blocks_writeBytes, hs2] at hb
  have hlt := Equiv.Ops.MemInvInitF4.lt_of_meta hk
  rw [hs2] at hlt
  rcases Nat.lt_or_ge b (s1.mem.blocks.size + 1) with h | h
  · rw [hold2 b h, LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
    obtain rfl : b = s1.mem.blocks.size := by omega
    rw [hk1] at hk; cases hk
    rw [ha1', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hL] <;> omega)]
    exact Nat.le_refl _
  · have hb' : b = s1.mem.blocks.size + 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) h
    subst hb'
    rw [hk2] at hk; cases hk
    rw [ha2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hL] <;> omega)]
    omega

end Equiv.Whole.MemF6InitArgvHigh
