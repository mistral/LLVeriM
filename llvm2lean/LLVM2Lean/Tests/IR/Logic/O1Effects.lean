import LLVM2Lean.Tests.IR.Logic.Support
import LLVM2Lean.Tests.IR.Own.Programs.Effect
import Std.Tactic.Do
import LLVM2Lean.IR.Own.BlockExit
import LLVM2Lean.IR.Own.WriterPair
import LLVM2Lean.IR.Own.Concrete
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.Globals

/-!
# Tests: own `alloca`s, constants, writing callees and out-parameters under default `-O1`

Cases the effect rules must accept, on Clang 23.1.3's default `-O1` output
(`clang --target=x86_64-unknown-linux-gnu -O1 -S -emit-llvm`) and on functions with its attributes:

* the exemption (`Act.exempt`, `LangRef c46feed:2341-2344`): `keep(int x) { int y = x; return y; }`
  is `memory(none)` and stores into and loads from its own `alloca`; `lookup` reads a constant
  table under `memory(none)`; `main` passes a constant array to `sum`; `local_sum` passes its own
  `alloca` to `fill` and `sum`; a callee entered from an `-O1` function makes its own `alloca`;
* a `writeonly` callee called from an `-O1` caller that tracks nothing (`reset` calling `fill`);
* an out-parameter: `setpt(struct pt *p, int x, int y) { p->x = x; p->y = y; }`, `writeonly
  initializes((0, 8))` under `memory(argmem: write)`;
* an out-parameter read back (`inc2`), one with two ranges whose marks stay two intervals
  (`set_ab`), and a load straight through a global and the effect VC of one through a constant
  `getelementptr` (`get_hdr`).

Executable checks of the semantics against the predicates first, then proofs.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Logic LLVM2Lean.Tests.IR.Logic.Effect
  FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own FVM.Memory.MemModel
set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Logic.O1Effects
variable {w : Who}

/-! ## Executable checks: the exemption -/

/-- `memory(none)`. -/
def noneMem : MemEffects :=
  { argmem := .none, inaccessiblemem := .none, errnomem := .none, other := .none }

/-- `memory(argmem: write)`. -/
def argWrite : MemEffects :=
  { argmem := .write, inaccessiblemem := .none, errnomem := .none, other := .none }

/-- Inside a `memory(none)` function (`keep`, `local_sum`, `main`) entered from `s0`. -/
def noneS : St := stOf (enter (o1Attrs noneMem) [] [] s0)
/-- Its state after its own `alloca` (block 4, made after its activation began, `mark = 4`). -/
def noneA : St := noneS.setMem (noneS.mem.newBlock (arrMeta 0x4000)).2

-- The semantics lets its stores and loads into its own `alloca` through (`Act.exempt`), and
-- `StG.passesPtr` agrees; `StG.passes`, which ignores the exemption, does not.
#guard quiet noneA (ptrTo 4) 4 true && quiet noneA (ptrTo 4) 4 false
#guard noneA.passesPtr (ptrTo 4) true && noneA.passesPtr (ptrTo 4) false
#guard !noneA.passes [] true && !noneA.passes [] false
-- A read of a constant (block 3) is exempt; a write to it is not, nor any access to a block that
-- existed before the activation (block 1, the caller's array): UB, and `StG.passesPtr` says no.
#guard quiet noneA (ptrTo 3) 4 false && noneA.passesPtr (ptrTo 3) false
#guard isUB (check noneA (ptrTo 3) 4 true) && !noneA.passesPtr (ptrTo 3) true
#guard isUB (check noneA (ptrTo 1) 4 false) && !noneA.passesPtr (ptrTo 1) false
-- `Act.passesStack`: the activation's mark (4) is at or below the `alloca`'s block, not the array's.
#guard noneA.acts.all (Act.passesStack 4) && !noneA.acts.all (Act.passesStack 1)

/-- `sum` (`readonly`, `memory(argmem: read)`) entered from the `memory(none)` function with its own
`alloca` (`local_sum`): the argument carries `sum`'s root (id 1). -/
def sumInNone : St :=
  stOf (enter (o1Attrs argRead) [roParam, {}] [.ptr (.val (ptrTo 4)), .int 32 (.val 4)] noneA)
/-- `sum` entered with the constant (`main` passing `@__const.main.a`). -/
def sumInMain : St :=
  stOf (enter (o1Attrs argRead) [roParam, {}] [.ptr (.val (ptrTo 3)), .int 32 (.val 4)] noneS)

-- The callee's loads pass both activations: its own through its parameter, the caller's by the
-- exemption. `StG.passesPtr` agrees; the caller meets `StG.CallerPasses`'s verdict.
#guard sumInNone.acts.length == 2 && quiet sumInNone (argPtr 1 0 .none 4) 4 false
#guard sumInNone.passesPtr (argPtr 1 0 .none 4) false
#guard !sumInNone.passes [.arg 1 0 .none] false
#guard sumInMain.acts.length == 2 && quiet sumInMain (argPtr 1 0 .none 3) 4 false
#guard sumInMain.passesPtr (argPtr 1 0 .none 3) false
#guard noneA.passesPtr (ptrTo 4) false && noneS.passesPtr (ptrTo 3) false

/-- An unattributed callee `g` entered from `sum` (`memory(argmem: read)`) makes its own `alloca`
(block 4): the exemption applies at every depth of calls. -/
def gA : St :=
  let s := stOf (enter {} [] [] sumS)
  s.setMem (s.mem.newBlock (arrMeta 0x4000)).2

-- `sum`'s activation exempts `g`'s `alloca` (made after `sum` began) and the constant.
#guard gA.acts.length == 2 && quiet gA (ptrTo 4) 4 true && gA.passesPtr (ptrTo 4) true
#guard quiet gA (ptrTo 3) 4 false && gA.passesPtr (ptrTo 3) false
#guard isUB (check gA (ptrTo 1) 4 false) && !gA.passesPtr (ptrTo 1) false

/-! ## Executable checks: a `writeonly` callee under an `-O1` caller -/

/-- `ptr nofree noundef writeonly captures(none)` (`fill`'s `a`). -/
def woParam1 : ParamAttrs := { noundef := true, writeonly := true, nofree := true, captures := .none }

/-- `reset(int *a, int n)`: `memory(argmem: readwrite)`, its parameter neither `readonly` nor
`writeonly`; entered from `s0` with the caller's array (block 1). -/
def resetS : St := stOf (enter (o1Attrs argRW) [rwParam, {}] [.ptr (.val (ptrTo 1)),
  .int 32 (.val 4)] s0)
/-- `fill(int *a, int n, int v)`, `memory(argmem: write)`, entered from `reset` with its pointer. -/
def fillE : Option (St × List Val) :=
  enter (o1Attrs argWrite) [woParam1, {}, {}] [.ptr (.val (argPtr 1 0 .none 1)), .int 32 (.val 4),
    .int 32 (.val 0)] resetS
def fillS : St := stOf fillE
def fillA : Ptr := ⟨1, 0, [.arg 2 0 .none, .arg 1 0 .none]⟩

#guard match fillE with | some (_, [.ptr (.val q), _, _]) => q == fillA | _ => false
-- The store through `fill`'s pointer passes; only `fill`'s activation notes it.
#guard match check fillS fillA 4 true with
  | some (.ok [], acts) => acts.tail == resetS.acts && (acts.head?.map (·.written)) == some [(1, [(0, 4)])]
  | _ => false
-- The predicates: not `StG.passes` (the callee tracks), but `StG.admitsWritePtr`; the caller lets the
-- write through its own pointer pass (`StG.CallerPasses q true`'s verdict), and the noted state is
-- `StG.noteWriteAt`'s.
#guard !fillS.passes fillA.tags true && fillS.admitsWritePtr fillA
#guard resetS.passesPtr (argPtr 1 0 .none 1) true
#guard match check fillS fillA 4 true with
  | some (_, acts) => (fillS.noteWriteAt fillA 4).acts == acts
  | none => false

/-- `fill` entered from the `memory(none)` function with its own `alloca` (`local_sum`). -/
def fillInNone : St :=
  stOf (enter (o1Attrs argWrite) [woParam1, {}, {}] [.ptr (.val (ptrTo 4)), .int 32 (.val 4),
    .int 32 (.val 0)] noneA)

#guard match check fillInNone ⟨4, 0, [.arg 1 0 .none]⟩ 4 true with
  | some (.ok [], acts) => acts.tail == noneA.acts
  | _ => false
#guard fillInNone.admitsWritePtr ⟨4, 0, [.arg 1 0 .none]⟩ && noneA.passesPtr (ptrTo 4) true

/-! ## Executable checks: an out-parameter -/

/-- `ptr nofree noundef writeonly captures(none) initializes((0, 8))` (`setpt`'s `p`). -/
def outParam : ParamAttrs :=
  { noundef := true, writeonly := true, nofree := true, captures := .none, initializes := [(0, 8)] }

/-- `setpt` entered from `s0` with the caller's array (block 1). -/
def setE : Option (St × List Val) :=
  enter (o1Attrs argWrite) [outParam, {}, {}] [.ptr (.val (ptrTo 1)), .int 32 (.val 1),
    .int 32 (.val 2)] s0
def setS : St := stOf setE
def setP : Ptr := argPtr 1 0 .none 1

/-- After the store of `p->x`. -/
def setS1 : St := match check setS setP 4 true with
  | some (_, acts) => setS.setActs acts
  | none => setS
/-- After the store of `p->y`. -/
def setS2 : St := match check setS1 (setP.add 4) 4 true with
  | some (_, acts) => setS1.setActs acts
  | none => setS1

-- Each store passes; the shadow marks `[0, 4)`, then `[0, 8)`; the activation notes the bytes too.
#guard match setS2.acts with
  | [a] => a.params.map (·.marked) == [[(0, 8)]] && a.written == [(1, [(0, 8)])]
  | _ => false
-- `EffectMarked`'s verdict and `StG.markWriteAt`'s state are the check's.
#guard setS.admitsMarkPtr setP && setS1.admitsMarkPtr (setP.add 4)
#guard (setS.markWriteAt setP 4).acts == setS1.acts
#guard ((setS1.markWriteAt (setP.add 4) 4).acts == setS2.acts)
-- `EffectNoted` does not hold of it (the shadow has ranges), `EffectMarked` does.
#guard !setS.admitsWritePtr setP
-- The return writes nothing where the range is marked; an unmarked byte becomes poison (`finalizeMem`).
#guard (finalizeMem 0 setS2).byteAt 1 0 == setS2.mem.byteAt 1 0 &&
  (finalizeMem 0 setS2).byteAt 1 7 == setS2.mem.byteAt 1 7
#guard (finalizeMem 0 setS1).byteAt 1 4 == Byte.poison
-- A load of marked bytes through the out-parameter changes nothing (`StG.readsMarkedPtr`,
-- `checkEffect_readsMarked_run`), its mask empty (the activation wrote them: `writeonly`); before
-- the marks it is not let through (the check would poison the unmarked bytes of the range).
#guard setS2.readsMarkedPtr setP 8 && setS2.readMask setP 8 == [] && quiet setS2 setP 8 false
#guard setS1.readsMarkedPtr setP 4 && !setS1.readsMarkedPtr setP 8
#guard !setS.readsMarkedPtr setP 4 && !setS.passesPtr setP false

/-! ## A `memory(none)` function's own `alloca`

`keep(int x) { int y = x; return y; }` with Clang's default `-O1` attributes on its `-O0` body
(`-O1` itself promotes `y` to a register; the `-O0` body keeps the `alloca`): under
`memory(none)` the store and the load into its own `alloca` pass (the block is the next one, of kind
`stack`; every activation that restricts began before: `St.passesAt_stack`). The caller's
activations either restrict nothing or began before the `alloca` (`Act.passesStack`). Proved over
owned memory, its block entered from any state: `llvm_lvcgen` walks the `alloca` (a new block owned
in full, `ltripleL_allocaReq`), the store filling it (`ltripleL_store_ownOut`), the load reading it
back, each access's check passing every activation (`KPost.pol`), and the `ret`'s pop freeing the
new block and the blocks the frame owned before (`ltripleL_popFrame_cons`). The original block
lemma `keepBlk` follows with `Mem.Wf` added, which gives the frame's older blocks' records
(`own_recsPt`). -/

ll_def keepMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define dso_local i32 @keep(i32 noundef %0) local_unnamed_addr #0 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
  %3 = load i32, ptr %2, align 4
  ret i32 %3
}
attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable }
"

/-- No UB: only the `alloca` may fail, by running out of memory. -/
abbrev EM : SemM.EPost Outcome St Event := ((fun e _ _ => e = .oom), DivPost.partial)
/-- **On `keep`'s block's entry**: the innermost frame owning the blocks `bs` (each made before),
the activation `keep` builds (`memory(none)`, mark `mark`) on `rest`, which lets an access to the
next block pass (`Act.passesStack`). -/
def KPre (bs : List BlockId) (nb mark : Nat) (rest : List Act) (s : St) : Prop :=
  (∃ fr frs, s.mem.frames = fr :: frs ∧ fr.blks = bs) ∧ (∀ c ∈ bs, c < nb) ∧ s.mem.blocks.size = nb ∧
    s.acts = keepMod.f0.attrs.act mark :: rest ∧ mark ≤ nb ∧ rest.all (Act.passesStack nb) = true

/-- **After the `alloca` of block `b`**: the innermost frame owning `b` and `bs`, `b` new; the
guards of four bytes at `b`; `b` a stack block every activation lets an access pass to. -/
def KPost (bs : List BlockId) (b : BlockId) (s : St) : Prop :=
  ((∃ fr frs, s.mem.frames = fr :: frs ∧ fr.blks = b :: bs) ∧ b ∉ bs) ∧
    (AccessOK (glob (stL.get s)) ⟨b, 0, []⟩ 4 4 .write ∧
      AccessOK (glob (stL.get s)) ⟨b, 0, []⟩ 4 4 .read) ∧
    (∃ k, s.mem.meta? b = some k ∧ k.kind = .stack) ∧ s.acts.all (Act.passesStack b) = true

/-- What the `alloca` leaves: `KPost` of its block. -/
def KAllocΨ (bs : List BlockId) (nb : Nat) (p : Ptr) (s : St) : Prop := p = ⟨nb, 0, []⟩ ∧ KPost bs nb s

theorem KPre.frames {bs : List BlockId} {nb mark : Nat} {rest : List Act} (s : St)
    (h : KPre bs nb mark rest s) : s.mem.frames ≠ [] := by
  obtain ⟨⟨fr, frs, hf, -⟩, -⟩ := h
  rw [hf]; exact List.cons_ne_nil _ _

theorem KPre.charge {bs : List BlockId} {nb mark : Nat} {rest : List Act} {n : Nat} (s : St)
    (m' : Mem) (h : KPre bs nb mark rest s) (hg : glob m' = chargedG (glob (stL.get s)) n) :
    KPre bs nb mark rest (stL.set m' s) := by
  have hf : m'.frames = s.mem.frames := congrArg Glob.frames hg
  have hb : m'.blocks.size = s.mem.blocks.size := by
    have := congrArg (fun g => g.blocks.size) hg
    simp only [chargedG, glob_eq, globOf, Array.size_map] at this
    exact this
  obtain ⟨⟨fr, frs, h1, h2⟩, hlt, hn, hs, hm, hr⟩ := h
  exact ⟨⟨fr, frs, hf.trans h1, h2⟩, hlt, hb.trans hn, hs, hm, hr⟩

theorem kallocΨ_of {bs : List BlockId} {nb mark : Nat} {rest : List Act} {size align : Nat}
    (hsz : 4 ≤ size) (ha : 0 < align) (ha4 : align % 4 = 0) (p : Ptr) (s : St) (m' : Mem)
    (h : KPre bs nb mark rest s)
    (hA : AllocaG size align (if false = true then .dead else .alive) p (glob (stL.get s))
      (glob m')) : KAllocΨ bs nb p (stL.set m' s) := by
  have hw := hA.accessOK_new .write hsz ha ha4
  have hr := hA.accessOK_new .read hsz ha ha4
  obtain ⟨rfl, -, x', fr, frs, hf, hg⟩ := hA
  obtain ⟨⟨fr', frs', h1, h2⟩, hlt, hn, hs, hm, hrest⟩ := h
  have hsz' : (glob (stL.get s)).blocks.size = nb := Array.size_map.trans hn
  have hf' : s.mem.frames = fr :: frs := hf
  rw [h1] at hf'
  cases hf'
  simp only [hsz'] at hw hr ⊢
  refine ⟨rfl, ⟨⟨_, frs, congrArg Glob.frames hg, by simp only [h2]; exact congrArg (· :: bs) hsz'⟩,
    fun hc => Nat.lt_irrefl _ (hlt _ hc)⟩, ⟨hw, hr⟩, ?_, ?_⟩
  · have hb := congrArg (fun g => g.blocks[nb]?) hg
    simp only [allocaGlob, ← hsz', Array.getElem?_push_size] at hb
    simp only [glob_eq, globOf, Array.getElem?_map] at hb
    obtain ⟨k, hk, hk'⟩ := Option.map_eq_some_iff.mp hb
    refine ⟨k, by rw [← hsz']; exact hk, ?_⟩
    have := congrArg (·.kind) hk'
    simpa [normLive, newMeta] using this
  · show s.acts.all _ = true
    rw [hs, List.all_cons, Bool.and_eq_true]
    exact ⟨by simp [Act.passesStack, FnAttrs.act, hm], hrest⟩

theorem KPost.keep (bs : List BlockId) (b : BlockId) (s : St) (m : Mem) (h : KPost bs b s)
    (hg : glob m = glob (stL.get s)) : KPost bs b (stL.set m s) := by
  obtain ⟨⟨⟨fr, frs, h1, h2⟩, hn⟩, ⟨hw, hr⟩, ⟨k, hk, hst⟩, ha⟩ := h
  have hfr : m.frames = s.mem.frames := congrArg Glob.frames hg
  refine ⟨⟨⟨fr, frs, hfr.trans h1, h2⟩, hn⟩, ⟨?_, ?_⟩, ?_, ha⟩
  · show AccessOK (glob m) _ 4 4 .write; rw [hg]; exact hw
  · show AccessOK (glob m) _ 4 4 .read; rw [hg]; exact hr
  · have := kind_of_globBlocks (m := s.mem) (m' := m) (congrArg Glob.blocks hg) b
    rw [hk] at this
    obtain ⟨k', hk', hkk⟩ := Option.map_eq_some_iff.mp this
    exact ⟨k', hk', hkk.trans hst⟩

/-- The verdict on an access to the `alloca`'s block: every activation lets it pass
(`St.passesAt_stack`), the state unchanged. -/
theorem KPost.pol {bs : List BlockId} {b : BlockId} {s : St} (h : KPost bs b s) (n : Nat)
    (wr : Bool) : PolPass (KPost bs b) s ⟨b, 0, []⟩ n wr := by
  obtain ⟨k, hk, hst⟩ := h.2.2.1
  refine polPass_of_passesPtr h n ?_
  rw [St.passesPtr_of_meta hk wr (St.errnoAt_of_stack hk hst)]
  exact St.passesAt_stack hst h.2.2.2 wr

theorem size_i32 : (1#32).toNat * (Ty.int 32).allocSize = 4 := by decide

theorem live_false : (if false = true then Live.dead else Live.alive) = .alive := rfl

/-- **`keep`'s block over owned memory** (its run, as `llvm_lvcgen` walks it): from the frame's
blocks' records owned (`recsPt`), the `alloca` makes block `b` owned in full, the store and the
load into it pass every activation (`memory(none)`: `KPost.pol`), the load returns `x`, and the
`ret`'s pop frees the frame's blocks; or the `alloca` runs out of memory (`oom`). No UB. -/
theorem keep_body (x : BitVec 32) (bs : List BlockId) (lv : BlockId → Live) (nb mark : Nat)
    (rest : List Act) (call : CallTarget → M Ret) (D : DivPost Event) :
    LTriple stL (fnBody {} keepMod call 0 keepMod.f0 (0, #[.int 32 (.val x)])).run
      (fun _ s _ r => KPre bs nb mark rest s ∧ recsPt bs lv r)
      (fun v _ _ _ _ => v = .ok (.ret (.int 32 (.val x))))
      (fun e _ _ _ => e = .oom) D := by
  have hpol : ∀ s, KPost bs nb s → ∀ n wr, PolPass (KPost bs nb) s ⟨nb, 0, []⟩ n wr :=
    fun _ h => h.pol
  have hld := fun F QE D => ltripleL_loadInt_ownArr (wd := 32) (by decide)
    (q := ⟨nb, 0, []⟩) (π := Perm.full) (bs := encode (.int 32) (.int 32 (.val x))) (xs := [x])
    (i := 0) (a := 4) (by simp) (KPost bs nb)
    (fun s h => ⟨by rw [Nat.zero_mul, Ptr.add_zero]; exact h.2.1.2, readsInts_encode32 _ _ x (by simp),
      by simp [length_encode]⟩) F QE D
  simp only [Nat.zero_mul, Ptr.add_zero, List.getElem_cons_zero] at hld
  llvm_lvcgen [KAllocΨ, size_i32, live_false, newBlockPt_eq_blockPt, ownOut, ownArr,
      blockPt_eq_sep, Ptr.mk.injEq]
    specs [ltripleL_chooseInt (KPre bs nb mark rest) (fun _ h => h),
      ltripleL_stackCharge (B := none) (KPre bs nb mark rest) (KPre bs nb mark rest)
        (fun _ _ _ h => nomatch h) KPre.charge,
      ltripleL_allocaReq (size := (1#32).toNat * (Ty.int 32).allocSize)
        (align := alignOr (Ty.int 32) 4) (d := false) (by decide) (KPre bs nb mark rest)
        (KAllocΨ bs nb) KPre.frames (kallocΨ_of (by decide) (by decide) (by decide)),
      ltripleL_checkInstEffect_pol (Φ := KPost bs nb),
      ltripleL_store_ownOut (q := ⟨nb, 0, []⟩) (f := fun _ => none) (t := .int 32)
        (v := .int 32 (.val x)) rfl rfl (KPost bs nb) (fun _ h => h.2.1.1) (KPost.keep bs nb),
      hld,
      ltripleL_popFrame_cons nb bs lv (KPost bs nb) (fun _ => True) (fun _ h => h.1)
        (fun _ _ _ _ _ => trivial)]
    using hpol

/-- **`keep`'s block**: the store and the load into its own `alloca` (`memory(none)`), the value
loaded, the exit, and the failures (only `oom`). Derived from `keep_body` with `Mem.Wf` added: the
frame's blocks are the memory's (`Mem.Wf.owned`), their records owned (`own_recsPt`), made
before the `alloca`'s block (`Mem.meta?_lt`). -/
theorem keepBlk (x : BitVec 32) (mark : Nat) (rest : List Act) (call : CallTarget → M Ret)
    (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => s.mem.frames ≠ [] ∧ 0 < s.mem.blocks.size ∧
        s.acts = keepMod.f0.attrs.act mark :: rest ∧ mark ≤ s.mem.blocks.size ∧
        rest.all (Act.passesStack s.mem.blocks.size) = true ∧ s.mem.Wf⦄
      fnBody {} keepMod call 0 keepMod.f0 (0, #[.int 32 (.val x)])
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val x)); (I, EM)⦄ := by
  refine triple_block_of_run ⟨fun o s hi ⟨hfr, _, hs, hm, hr, hwf⟩ => ?_⟩
  obtain ⟨fr, frs, hf⟩ := List.exists_cons_of_ne_nil hfr
  have hown : ∀ c ∈ fr.blks, ∃ k, s.mem.meta? c = some k := fun c hc => by
    obtain ⟨k, hk, -⟩ := hwf.owned fr (by rw [hf]; exact List.mem_cons_self) c hc
    exact ⟨k, hk⟩
  refine (triple_of_ltripleL (keep_body x fr.blks (fun c => (infoOf s.mem c).getD .alive)
    s.mem.blocks.size mark rest call DivPost.partial)
    (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = hi) (EΦ := fun e _ _ => e = .oom)
    ?_ ?_ ?_).le_wp o s hi ⟨rfl, rfl, rfl⟩
  · rintro _ _ _ ⟨rfl, rfl, rfl⟩
    refine ⟨hwf, own_mono (fun _ h => ⟨⟨⟨fr, frs, hf, rfl⟩, fun c hc => ?_, rfl, hs, hm, hr⟩, h⟩)
      (own_recsPt fun c hc => ?_)⟩
    · obtain ⟨k, hk⟩ := hown c hc; simp [hk]
    · obtain ⟨k, hk⟩ := hown c hc; exact Mem.meta?_lt hk
  · rintro _ _ _ ⟨rfl, rfl, rfl⟩ v o' s' hi' - ho
    exact own_elim ho fun _ h => by subst h; rfl
  · rintro _ _ _ ⟨rfl, rfl, rfl⟩ e s' hi' - ho
    exact own_elim ho fun _ h => h

/-- Inside `keep`: one frame pushed on the empty memory, owning no block; `keep` (`keepMod.f0`) the
active function, its activation alone, its mark the next block. -/
def keepS : St := { mem := globalsMem [] 1, active := [0], acts := [keepMod.f0.attrs.act 1] }

/-- `keep_body`'s precondition at `keepS` (`Applies`): the frame owns no block, so no record is
owned. -/
theorem keep_body_applies (call : CallTarget → M Ret) (D : DivPost Event) :
    Applies (keep_body (w := Who.main) 5 [] (fun _ => .alive) 1 1 [] call D) keepS :=
  fun _ _ => ⟨globalsMem_wf _ _, own_mono (fun _ h => ⟨⟨⟨_, _, rfl, rfl⟩, by simp, by decide, rfl,
    by decide, rfl⟩, by rw [recsPt_nil]; exact h⟩) (own_emp _)⟩

/-- `keepBlk`'s precondition (the original's, with `Mem.Wf`) at `keepS`. -/
example : keepS.mem.frames ≠ [] ∧ 0 < keepS.mem.blocks.size ∧
    keepS.acts = keepMod.f0.attrs.act 1 :: [] ∧ 1 ≤ keepS.mem.blocks.size ∧
    ([] : List Act).all (Act.passesStack keepS.mem.blocks.size) = true ∧ keepS.mem.Wf :=
  ⟨by decide, by decide, rfl, by decide, rfl, globalsMem_wf _ _⟩


/-! ## A `writeonly` callee under any caller that lets its write pass

`put(ptr writeonly %p)` (`Effect.lean`'s `effMod`), the shape of `fill`'s store, entered from a
caller whose activations restrict (an `-O1` caller): its store is noted by its own activation only
(`ArgNoteR`), the caller's activations stay. Proved over owned memory, its block entered from any
state: `llvm_lvcgen` walks the block, the store's check is noted (`NoteInvB.polW`), the store
fills element 0's cells (`ltripleL_store_ownOutAt`), and the frame pop leaves the activations below
(`ltripleL_popFrame_tail`). The original block lemma `putBlkR` follows with `Mem.Wf` and
`NoArgFrag` added (`triple_of_upd32_at`, `triple_block_of_run`). -/

/-- **The state facts of `put`'s block**, entered from any state: the frame owning no block, the
activations below `rest`, the blocks of the snapshot `m₀`, and `%p` a parameter whose writes the
top activation notes (`NoteInvB`). -/
abbrev NI (p : Ptr) (rest : List Act) (m₀ : Mem) : St → Prop := NoteInvB 0 p rest m₀

/-- **`put`'s block over owned memory, entered from any state** (its run, as `llvm_lvcgen` walks
it): from `NI` and the `L` elements at `p` owned whatever they hold with their write guards
(`ownOutG`, read off the snapshot `m₀`), the store is noted and fills element 0's cells with `v`,
and the activations below are left, the blocks kept; no UB, no divergence. -/
theorem put_body (p : Ptr) (v : BitVec 32) (L : Nat) (hL : 0 < L) (rest : List Act) (m₀ : Mem)
    (f : BlockId × Nat → Option Byte) (call : CallTarget → M Ret) :
    LTriple stL (fnBody {} effMod call 2 effMod.f2 (0, #[.ptr (.val p), .int 32 (.val v)])).run
      (fun _ s _ r => NI p rest m₀ s ∧ ownOutG m₀ 32 p 4 L f r)
      (fun r _ s _ res => ((r = .ok (.ret .unit) ∧ s.acts = rest) ∧
        (globOf s.mem).blocks = (globOf m₀).blocks) ∧ IntsOK m₀ 32 p 4 L .write ∧
        ownOut p (L * (Ty.int 32).storeSize) (storeCells p (.int 32) (.int 32 (.val v)) f) res)
      (fun _ _ _ _ => False) DivPost.total := by
  have hpol : ∀ s, NI p rest m₀ s → PolPass (NI p rest m₀) s p 4 true :=
    fun _ h => h.polW rfl rfl 4
  have hG : ∀ s, NI p rest m₀ s → IntsOK m₀ 32 p 4 L .write →
      AccessOK (glob (stL.get s)) p (Ty.int 32).storeSize 4 .write := fun s h hok => by
    have := (hok.kept h.kept).2 0 hL
    rwa [Nat.zero_mul, Ptr.add_zero] at this
  have hin : p.off.toNat ≤ p.off.toNat ∧
      p.off.toNat + (Ty.int 32).storeSize ≤ p.off.toNat + L * (Ty.int 32).storeSize :=
    ⟨Nat.le_refl _, Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hL) _⟩
  llvm_lvcgen
    specs [ltripleL_checkStore_polTo (lvl := 0) (Φ := NI p rest m₀) (Ψ := NI p rest m₀),
      ltripleL_store_ownOutAt (m₀ := m₀) (r := p) rfl (NI p rest m₀) hG
        (NoteInvB.keep 0 p rest m₀) (hin := hin),
      ltripleL_popFrame_tail m₀ rest (NI p rest m₀) (fun _ h => h.exit)]
    using hpol, NoteInvB.top

/-- **`put`'s block entered from any caller that lets the write pass**. Derived from `put_body`
with `Mem.Wf` added (`triple_of_upd32_at`): the array's stored bytes, whatever they are, are the
cells `put_body` starts from; its store replaces element 0 (`updI32`). `triple_of_upd32_at` also
asks that they hold no fragment of a parameter-based pointer (`NoArgFrag`): an integer load of one
is refused under `captures(none)`. -/
theorem putBlkR (p : Ptr) (xs : List (BitVec 32)) (hn : 0 < xs.length) (v : BitVec 32)
    (rest : List Act) (call : CallTarget → M Ret) (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => (IntArrW s.mem 32 4 4 p xs ∧ TopFrameEmpty s.mem) ∧ ArgNoteR 0 p s ∧
        s.acts.tail = rest ∧ s.mem.Wf ∧ Own.NoArgFrag (Own.storedBytes s.mem p (xs.length * 4))⦄
      fnBody {} effMod call 2 effMod.f2 (0, #[.ptr (.val p), .int 32 (.val v)])
    ⦃fun r _ s _ => r = .ret .unit ∧ IntArrW s.mem 32 4 4 p (xs.set 0 v) ∧ s.acts = rest;
      (I, ET)⦄ := by
  refine triple_block_of_run ⟨fun o s hi ⟨⟨hW, htop⟩, hN, ht, hwf, hf⟩ => ?_⟩
  refine (triple_of_upd32_at (P := NI p rest s.mem) (L := xs.length) (xs := xs)
    (ys := xs.set 0 v) (B := fun r s' => r = .ok (.ret .unit) ∧ s'.acts = rest) s.mem
    (fun f => storeCells p (.int 32) (.int 32 (.val v)) f)
    (fun f => put_body p v xs.length hn rest s.mem f call) ?_ rfl (by simp) hn
    (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = hi) (EΦ := fun _ _ _ => False) ⟨?_, ?_⟩).le_wp
    o s hi ⟨rfl, rfl, rfl⟩
  · intro bs hbl hR hnw
    have h0 : 0 * 4 + 4 ≤ bs.length := by rw [hbl]; omega
    exact ⟨updI32 bs 0 v, by rw [length_updI32 h0, hbl],
      fun l hl => storeCells_updI32 v h0 rfl (by simp) (by rw [hbl]; exact hl) rfl,
      readsInts32_updI32 hR hnw hn v⟩
  · rintro o' s' hi' ⟨-, rfl, -⟩
    exact ⟨rfl, ⟨htop, ht, rfl, hN⟩, hW, hwf, hf⟩
  · rintro r o' s' hi' ⟨rfl, hr⟩ - hW'
    exact ⟨rfl, hW', hr⟩

/-! ### `put`'s block at a concrete state

`put_body` applies (`Applies`) inside `put` at a concrete state: one writable global block of one
`int`, one frame pushed, `put`'s activation alone, the argument rooted in it; the element owned
whatever it holds from `IntArrU`, the invariant `NI` from the activation's shape. `putBlkR`'s
precondition with `Mem.Wf` and `NoArgFrag` holds there too. -/

/-- One writable global block of one `int`, aligned to 4, one frame pushed. -/
def putMem : Mem := globalsMem [.ints 32 [0] 4] 1

/-- `put`'s argument: the block's start, rooted in activation 1. -/
def putP : Ptr := ⟨1, 0, [.arg 1 0 .none]⟩

/-- Inside `put`: `put` (`effMod.f2`) the active function, its activation (id 1) alone, the root
flag set. -/
def putS : St := { mem := putMem, active := [2], acts := [putAct 2 1 1], tagged := true }

theorem putS_top : TopFrameEmpty putS.mem := ⟨_, _, rfl, rfl⟩

theorem putS_note : ArgNoteR 0 putP putS :=
  ⟨rfl, putAct 2 1 1, [], .none, [], rfl, rfl, by decide, rfl, rfl, by decide,
    St.passesPtr_of_passes (St.passes_nil_of_untaggedFree (s := putS.setActs []) rfl true)⟩

theorem putU : IntArrU putMem 32 4 4 putP 1 :=
  IntArrU.of_intArrW (xs := [0]) (by decide +kernel)

/-- `put_body`'s precondition at `putS`. -/
theorem put_body_applies (call : CallTarget → M Ret) :
    Applies (put_body (w := Who.main) putP 7 1 (by decide) [] putMem
      (fun l => putMem.contents[l]?) call) putS :=
  fun _ _ => ⟨globalsMem_wf _ _, own_mono (fun _ h => ⟨⟨putS_top, rfl, rfl, putS_note⟩, h⟩)
    (own_ownOutG_of_intArrU putU (by decide))⟩

/-- `putBlkR`'s precondition (the original's, with `Mem.Wf` and `NoArgFrag`) at `putS`. -/
example : (IntArrW putS.mem 32 4 4 putP [0] ∧ TopFrameEmpty putS.mem) ∧ ArgNoteR 0 putP putS ∧
    putS.acts.tail = [] ∧ putS.mem.Wf ∧ Own.NoArgFrag (Own.storedBytes putS.mem putP 4) :=
  ⟨⟨by decide +kernel, putS_top⟩, putS_note, rfl, globalsMem_wf _ _, by decide +kernel⟩

/-- **What a body entered from a caller meeting `StG.CallerPasses q true` gets**: `ArgNoteR` for
`put`'s parameter (`ArgNoteR.ofEntered`; `root_simp` evaluates `Act.admitsArg` on the entered
activation). -/
example (q : Ptr) (hb : q.blk ≠ 0) (v : BitVec 32) (s₀ s : St) (hc : s₀.CallerPasses q true)
    (he : EnteredR {} 2 effMod.f2 {} [.ptr (.val q), .int 32 (.val v)] s₀ s) :
    ArgNoteR 0 { q.pruneRoots s₀.acts with
      tags := .arg s₀.nextAct 0 .none :: (q.pruneRoots s₀.acts).tags } s :=
  ArgNoteR.ofEntered he hc (fun _ h => h) rfl rfl (by root_simp [hb])

/-- `reset`'s activation (`memory(argmem: readwrite)`, its parameter `nofree captures(none)`). -/
def resetAct (mark id b : Nat) : Act :=
  { (o1Attrs argRW).act mark with id := id, params := [{ idx := 0, blk := b, nofree := true }] }

/-- **`reset` passing its own parameter's pointer to `fill`** meets `StG.CallerPasses q true`
(`StG.CallerPasses.top`: its activation lets a write through its parameter pass, `rfl`). -/
example (s : St) (mark id b : Nat) (rest : List Act) (hs : s.acts = resetAct mark id b :: rest)
    (hids : s.IdsBelow) (q : Ptr) (hq : q.tags = [.arg id 0 .none]) (hid0 : id ≠ 0)
    (hu : (s.setActs rest).untaggedFree = true) (hid : rest.all (·.id != id) = true)
    (hen : s.errnoAt q.blk = false) :
    s.CallerPasses q true :=
  StG.CallerPasses.top hs hids hq hid0 hu hid rfl

/-- **`local_sum` passing its own `alloca` to `fill` and `sum`** (`memory(none)`) meets
`StG.CallerPasses q w`: the block is a stack block made after its activation began
(`StG.CallerPasses.stack`). -/
example (s : St) (mark : Nat) (rest : List Act) (hs : s.acts = (o1Attrs noneMem).act mark :: rest)
    (hids : s.IdsBelow) (q : Ptr) (hq : q.tags = []) (k : BlockMeta)
    (hk : s.mem.meta? q.blk = some k) (hst : k.kind = .stack) (hm : mark ≤ q.blk)
    (hr : rest.all (Act.passesStack q.blk) = true) (w : Bool)
    (hen : s.errnoAt q.blk = false) : s.CallerPasses q w :=
  StG.CallerPasses.stack hids hq hk hst (by simp [hs, Act.passesStack, FnAttrs.act, hm, hr]) w

/-- **`main` passing a constant to `sum`** (`memory(none)`) meets `StG.CallerPasses q false`
(`StG.CallerPasses.const`). -/
example (s : St) (mark : Nat) (rest : List Act) (hs : s.acts = (o1Attrs noneMem).act mark :: rest)
    (hids : s.IdsBelow) (q : Ptr) (hq : q.tags = []) (k : BlockMeta)
    (hk : s.mem.meta? q.blk = some k) (hc : k.kind = .const)
    (hr : rest.all (fun a => a.params.all (!·.noalias)) = true)
    (hen : s.errnoAt q.blk = false) : s.CallerPasses q false :=
  StG.CallerPasses.const hids hq hk (Or.inl hc) (by simp [hs, FnAttrs.act, hr])

/-- **`lookup`'s load from its constant table** (`memory(none)`): `EffectOK.const`. -/
example (s : St) (mark : Nat) (rest : List Act) (hs : s.acts = (o1Attrs noneMem).act mark :: rest)
    (hr : rest.all (fun a => a.params.all (!·.noalias)) = true) (ρ : Env) (lvl : Nat) (q : Ptr)
    (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = []) (k : BlockMeta)
    (hk : s.mem.meta? q.blk = some k) (hc : k.kind = .const)
    (hen : s.errnoAt q.blk = false) : EffectOK ρ lvl s false :=
  EffectOK.const hρ hq hk (Or.inl hc) (by simp [hs, FnAttrs.act, hr])

/-! ## An out-parameter: `setpt`

Clang 23.1.3's default `-O1` output of `void setpt(struct pt *p, int x, int y) { p->x = x;
p->y = y; }` (Clang 23.1.3, default `-O1`, metadata cut to what it uses), proved over owned memory
as `mkpt` (`LLVM2Lean/Tests/IR/Logic/Nested.lean`), its block entered from any state. The destination is
owned whatever it holds (`ownOutG`); `llvm_lvcgen` walks the block: each store's check marks its
bytes in the parameter's shadow (`OutInvB.polW`, one `ltripleL_checkStore_polTo` per store), each
store fills its cells (`ltripleL_store_ownOutAt`), the return writes nothing because the stores
marked `[0, 8)` (`ltripleL_finalizeInit_kept`), and the frame pop leaves the activations below
(`ltripleL_popFrame_tail`). The original block lemma `ptBlk`, from a caller that restricts
nothing, follows with `Mem.Wf` added (`triple_of_out32_at`, `triple_block_of_run`). -/

ll_def ptMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define dso_local void @setpt(ptr nofree noundef writeonly captures(none) initializes((0, 8)) %0, i32 noundef %1, i32 noundef %2) local_unnamed_addr #4 {
  store i32 %1, ptr %0, align 4, !tbaa !15
  %4 = getelementptr inbounds nuw i8, ptr %0, i64 4
  store i32 %2, ptr %4, align 4, !tbaa !17
  ret void
}

attributes #4 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: write) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!6 = !{!\"int\", !7, i64 0}
!7 = !{!\"omnipotent char\", !8, i64 0}
!8 = !{!\"Simple C/C++ TBAA\"}
!15 = !{!16, !6, i64 0}
!16 = !{!\"pt\", !6, i64 0, !6, i64 4}
!17 = !{!16, !6, i64 4}
"

-- The attributes reach the function: `initializes((0, 8))` on `p`, `memory(argmem: write)`.
#guard ptMod.f0.paramAttrs.map (·.initializes) == [[(0, 8)], [], []]
#guard ptMod.f0.attrs.mem.argmem == .write

/-- `setpt`'s shadow of `p`, its argument at offset `o` of block `b`, the bytes marked `m`. -/
def ptShadow (b o : Nat) (m : List (Nat × Nat)) : ParamShadow :=
  { idx := 0, blk := b, writeonly := true, nofree := true, inits := [(o, 8)], marked := m,
    addr := .none }

/-- The activation entering `setpt` builds, after the writes `w` it noted. -/
def ptAct (mark id b o : Nat) (m : List (Nat × Nat)) (w : List (BlockId × List (Nat × Nat))) : Act :=
  { (ptMod.f0.attrs).act mark with id := id, params := [ptShadow b o m], written := w }

/-- `ArgMark` for `setpt`'s parameter, from the activation's shape. -/
theorem pt_argMark {s : St} {mark id : Nat} {p : Ptr} {m : List (Nat × Nat)}
    {w : List (BlockId × List (Nat × Nat))} {rest : List Act}
    (hs : s.acts = ptAct mark id p.blk p.off.toNat m w :: rest) (ht : s.tagged = true)
    (hp : p.tags = [.arg id 0 .none]) (hid0 : id ≠ 0) (hu : rest.all Act.lax = true)
    (hid : rest.all (·.id != id) = true) 
    (hnone : s.addrs.errno = none := by errno_free) : ArgMark 0 p s :=
  ⟨ht, _, rest, .none, [], hs, hp, hid0, rfl, hid, rfl,
    St.passesPtr_of_passes (St.passes_nil_of_untaggedFree (s := s.setActs rest)
      (by simpa [St.untaggedFree_eq] using hu) true) (StG.errnoAt_of_none (s := s.setActs rest)
          hnone)⟩

/-- `p->y`'s pointer, `%4`, as the `getelementptr` computes it. -/
abbrev pt4 (p : Ptr) : Ptr := p.add ((4#64).toNat * 1)

theorem pt4_off (p : Ptr) (hnw : p.off.toNat + 8 < 2 ^ 63) : (pt4 p).off.toNat = p.off.toNat + 4 :=
  Ptr.add_off_toNat p (by simp; omega)

/-- **The state facts of `setpt`'s block**, entered from any state: the frame owning no block, the
activations below `rest`, the blocks of the snapshot `m₀`, `%0` an out-parameter whose range
`[p, p + 8)` has the bytes `iv` marked (`OutInvB`). -/
abbrev PI (p : Ptr) (rest : List Act) (m₀ : Mem) (iv : List (Nat × Nat)) : St → Prop :=
  OutInvB 0 p [(p.off.toNat, 8)] iv rest m₀

/-- The marks after the first store (`p->x`). -/
abbrev ptM1 (p : Ptr) : List (Nat × Nat) := [(p.off.toNat, p.off.toNat + 4)]

/-- The marks after the second store (`p->y`, through `%4`). -/
abbrev ptM2 (p : Ptr) : List (Nat × Nat) :=
  [((pt4 p).off.toNat, (pt4 p).off.toNat + 4), (p.off.toNat, p.off.toNat + 4)]

/-- The two stores mark `[p, p + 8)`: the return writes nothing. -/
theorem ptM2_covers (p : Ptr) (hnw : p.off.toNat + 8 < 2 ^ 63) :
    ∀ r ∈ [(p.off.toNat, 8)], r.1 + r.2 ≤ 2 ^ 64 ∧
      ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y (ptM2 p) = true := by
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  have ho := pt4_off p hnw
  exact ⟨by simp; omega, fun y h1 h2 => by simp [ivMem, ho]; omega⟩

-- The stored pointers `p` and `p + 4` are told apart by their form: `Ptr.add` is not unfolded,
-- so that the specification of one store fails at once on the other.
attribute [local irreducible] Ptr.add in
/-- **`setpt`'s block over owned memory, entered from any state** (its run, as `llvm_lvcgen`
walks it): from `PI` with nothing marked and the destination owned whatever it holds with its
write guards (read off the snapshot `m₀` whose blocks the state has, `ownOutG`), the two stores
mark `[p, p + 8)` and fill it with `[x, y]`, the return writes nothing, and the activations below
are left (`s.acts = rest`), the blocks kept; no UB, no divergence. -/
theorem pt_body (p : Ptr) (x y : BitVec 32) (rest : List Act) (m₀ : Mem)
    (hb₀ : (m₀.meta? p.blk).isSome = true) (hnw : p.off.toNat + 8 < 2 ^ 63)
    (f : BlockId × Nat → Option Byte) (call : CallTarget → M Ret) :
    LTriple stL
      (fnBody {} ptMod call 0 ptMod.f0 (0, #[.ptr (.val p), .int 32 (.val x), .int 32 (.val y)])).run
      (fun _ s _ r => PI p rest m₀ [] s ∧ ownOutG m₀ 32 p 4 2 f r)
      (fun v _ s _ r => ((v = .ok (.ret .unit) ∧ s.acts = rest) ∧
        (globOf s.mem).blocks = (globOf m₀).blocks) ∧ ownIntsG m₀ 32 p Perm.full .write 4 [x, y] r)
      (fun _ _ _ _ => False) DivPost.total := by
  have ho := pt4_off p hnw
  have hpol1 : ∀ s, PI p rest m₀ [] s → PolPass (PI p rest m₀ (ptM1 p)) s p 4 true :=
    fun _ h => h.polW (q := p) (by simp) hb₀ rfl rfl 4
  have hpol2 : ∀ s, PI p rest m₀ (ptM1 p) s → PolPass (PI p rest m₀ (ptM2 p)) s (pt4 p) 4 true :=
    fun _ h => h.polW (q := pt4 p) (by simp) hb₀ (Ptr.add_tags p _) (Ptr.add_blk p _) 4
  have hroom : ∀ s, PI p rest m₀ (ptM1 p) s → IntsOK m₀ 32 p 4 2 .write →
      Room s.mem p ((4#64).toNat * 1) := fun s h hok => h.kept.room (hok.room (by decide))
  have hG1 : ∀ s, PI p rest m₀ (ptM1 p) s → IntsOK m₀ 32 p 4 2 .write →
      AccessOK (glob (stL.get s)) p (Ty.int 32).storeSize 4 .write := fun s h hok => by
    have := (hok.kept h.kept).2 0 (by decide)
    rwa [Nat.zero_mul, Ptr.add_zero] at this
  have hG2 : ∀ s, PI p rest m₀ (ptM2 p) s → IntsOK m₀ 32 p 4 2 .write →
      AccessOK (glob (stL.get s)) (pt4 p) (Ty.int 32).storeSize 4 .write := fun s h hok =>
    (hok.kept h.kept).2 1 (by decide)
  refine (?_ : LTriple stL
      (fnBody {} ptMod call 0 ptMod.f0 (0, #[.ptr (.val p), .int 32 (.val x), .int 32 (.val y)])).run
      (fun _ s _ r => PI p rest m₀ [] s ∧ ownOutG m₀ 32 p 4 2 f r)
      (fun v _ s _ r => ((v = .ok (.ret .unit) ∧ s.acts = rest) ∧
        (globOf s.mem).blocks = (globOf m₀).blocks) ∧ IntsOK m₀ 32 p 4 2 .write ∧
        ownOut p (2 * (Ty.int 32).storeSize)
          (storeCells (pt4 p) (.int 32) (.int 32 (.val y))
            (storeCells p (.int 32) (.int 32 (.val x)) f)) r)
      (fun _ _ _ _ => False) DivPost.total).conseq (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨hv, hok, hr⟩ => ⟨hv, hok, by
      rw [show 2 * (Ty.int 32).storeSize = (intBytes 32 [x, y]).length by simp [length_intBytes],
        ownOut_eq_ownArr (storeCells_i32_pair p hnw x y f)] at hr
      exact hr⟩) (fun _ _ _ _ h => h)
  llvm_lvcgen
    specs [ltripleL_checkStore_polTo (lvl := 0) (Φ := PI p rest m₀ []) (Ψ := PI p rest m₀ (ptM1 p)),
      ltripleL_checkStore_polTo (lvl := 4) (Φ := PI p rest m₀ (ptM1 p)) (Ψ := PI p rest m₀ (ptM2 p)),
      ltripleL_store_ownOutAt (m₀ := m₀) (r := p) rfl (PI p rest m₀ (ptM1 p)) hG1
        (OutInvB.keep 0 p _ (ptM1 p) rest m₀),
      ltripleL_store_ownOutAt (m₀ := m₀) (r := pt4 p) rfl (PI p rest m₀ (ptM2 p)) hG2
        (OutInvB.keep 0 p _ (ptM2 p) rest m₀),
      ltripleL_finalizeInit_kept 0 (PI p rest m₀ (ptM2 p))
        (fun _ h => h.mark.finalizeQuiet (ptM2_covers p hnw)),
      ltripleL_popFrame_tail m₀ rest (PI p rest m₀ (ptM2 p)) (fun _ h => h.exit)]
    using hpol1, hpol2, hroom, OutInvB.top

/-- **`setpt`'s block** from a caller that restricts nothing: the two marked stores, the
`getelementptr`, the exit (the return writes nothing; the caller's activations back), no failure.
Derived from `pt_body` with `Mem.Wf` added: the destination writable (`IntArrW`) gives it owned
whatever it holds, the activation's shape gives `ArgMarked` with nothing marked (`pt_argMark`). -/
theorem ptBlk (p : Ptr) (x y a0 b0 : BitVec 32) (mark id : Nat) (rest : List Act)
    (hp : p.tags = [.arg id 0 .none]) (hid0 : id ≠ 0) (hu : rest.all Act.lax = true)
    (hid : rest.all (·.id != id) = true)
    (call : CallTarget → M Ret) (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => (IntArrW s.mem 32 4 4 p [a0, b0] ∧ TopFrameEmpty s.mem) ∧ s.tagged = true ∧
        s.acts = ptAct mark id p.blk p.off.toNat [] [] :: rest ∧ s.mem.Wf ∧ s.addrs.errno = none⦄
      fnBody {} ptMod call 0 ptMod.f0 (0, #[.ptr (.val p), .int 32 (.val x), .int 32 (.val y)])
    ⦃fun r _ s _ => r = .ret .unit ∧ IntArrW s.mem 32 4 4 p [x, y] ∧ s.acts = rest; (I, ET)⦄ := by
  refine triple_block_of_run ⟨fun o s hi ⟨⟨hW, htop⟩, ht, hs, hwf, hnone⟩ => ?_⟩
  have hU : IntArrU s.mem 32 4 4 p 2 := IntArrU.of_intArrW hW
  obtain ⟨⟨-, k, hk, -, hlt⟩, -⟩ := hU
  have hnw : p.off.toNat + 8 < 2 ^ 63 := by simpa using hlt
  have hM : ArgMarked 0 p [(p.off.toNat, 8)] [] s :=
    ArgMarked.ofArgMark (pt_argMark hs ht hp hid0 hu hid) fun a ha pr hpr _ => by
      rw [hs] at ha; cases ha
      simp only [ptAct, List.mem_singleton] at hpr
      subst hpr
      exact ⟨rfl, rfl, rfl⟩
  refine (triple_of_out32_at (P := PI p rest s.mem []) (ys := [x, y])
    (B := fun v s' => v = .ok (.ret .unit) ∧ s'.acts = rest) s.mem
    (fun f => pt_body p x y rest s.mem (by simp [hk]) hnw f call) (by decide)
    (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = hi) (EΦ := fun _ _ _ => False) ⟨?_, ?_⟩).le_wp
    o s hi ⟨rfl, rfl, rfl⟩
  · rintro o' s' hi' ⟨-, rfl, -⟩
    exact ⟨rfl, ⟨htop, by rw [hs]; rfl, rfl, hM⟩, IntArrU.of_intArrW hW, hwf⟩
  · rintro v o' s' hi' ⟨rfl, hr⟩ - hW'
    exact ⟨rfl, hW', hr⟩

/-! ### `setpt`'s block at a concrete state

`pt_body` applies (`Applies`) inside `setpt` at a concrete state: one writable global block of two
`int`s, one frame pushed, `setpt`'s activation alone with nothing marked, the argument rooted in
it; the destination owned whatever it holds from `IntArrU`, its invariant `PI` from the
activation's shape. `ptBlk`'s precondition with `Mem.Wf` holds there too. -/

/-- One writable global block of two `int`s, aligned to 4, one frame pushed. -/
def ptMem : Mem := globalsMem [.ints 32 [0, 0] 4] 1

/-- `setpt`'s argument: the block's start, rooted in activation 1. -/
def ptP : Ptr := ⟨1, 0, [.arg 1 0 .none]⟩

/-- Inside `setpt`: its activation (id 1, nothing marked) alone, the root flag set. -/
def ptS : St := { mem := ptMem, active := [0], acts := [ptAct 2 1 1 0 [] []], tagged := true }

theorem ptS_top : TopFrameEmpty ptS.mem := ⟨_, _, rfl, rfl⟩

theorem ptS_inv : PI ptP [] ptMem [] ptS :=
  ⟨ptS_top, rfl, rfl, ArgMarked.ofArgMark (pt_argMark (mark := 2) (id := 1) (p := ptP) rfl rfl rfl
    (by decide) rfl rfl) fun a ha pr hpr _ => by
      cases ha
      simp only [ptAct, List.mem_singleton] at hpr
      subst hpr
      exact ⟨rfl, rfl, rfl⟩⟩

theorem ptU : IntArrU ptMem 32 4 4 ptP 2 :=
  IntArrU.of_intArrW (xs := [0, 0]) (by decide +kernel)

/-- `pt_body`'s precondition at `ptS`. -/
theorem pt_body_applies (call : CallTarget → M Ret) :
    Applies (pt_body (w := Who.main) ptP 5 7 [] ptMem (by decide +kernel) (by decide) (fun l => ptMem.contents[l]?)
      call) ptS :=
  fun _ _ => ⟨globalsMem_wf _ _, own_mono (fun _ h => ⟨ptS_inv, h⟩)
    (own_ownOutG_of_intArrU ptU (by decide))⟩

/-- `ptBlk`'s precondition (the original's, with `Mem.Wf`) at `ptS`. -/
example : (IntArrW ptS.mem 32 4 4 ptP [0, 0] ∧ TopFrameEmpty ptS.mem) ∧ ptS.tagged = true ∧
    ptS.acts = ptAct 2 1 ptP.blk ptP.off.toNat [] [] :: [] ∧ ptS.mem.Wf :=
  ⟨⟨by decide +kernel, ptS_top⟩, rfl, rfl, globalsMem_wf _ _⟩

/-- **The entry gives `ArgMark`** for `setpt`'s out-parameter, from any caller meeting
`StG.CallerPasses q true` (`ArgMark.ofEntered`; `root_simp` evaluates `Act.marksArg`). -/
example (q : Ptr) (hb : q.blk ≠ 0) (x y : BitVec 32) (s₀ s : St) (hc : s₀.CallerPasses q true)
    (he : EnteredR {} 0 ptMod.f0 {} [.ptr (.val q), .int 32 (.val x), .int 32 (.val y)] s₀ s) :
    ArgMark 0 { q.pruneRoots s₀.acts with
      tags := .arg s₀.nextAct 0 .none :: (q.pruneRoots s₀.acts).tags } s :=
  ArgMark.ofEntered he hc (fun _ h => h) rfl rfl (by root_simp [hb])

/-- The entered activation is `ptAct` (the shadow's range at the argument's offset). -/
example (q : Ptr) (hb : q.blk ≠ 0) (x y : BitVec 32) (s₀ : St) :
    rootAct {} ptMod.f0 {} [.ptr (.val q), .int 32 (.val x), .int 32 (.val y)] s₀ =
      ptAct s₀.mem.blocks.size s₀.nextAct q.blk q.off.toNat [] [] := by
  root_simp [hb, ptAct, ptShadow, q.off.isLt]

/-! ## An out-parameter read back: `inc2`

Clang 23.1.3's default `-O1` output of `void inc2(int *p, int *q, int x) { *p = x; *q = 0;
p[1] = *p + 1; }` (Clang 23.1.3, default `-O1`, metadata cut to what it uses): `p` is an
`initializes((0, 8))` out-parameter it reads back, `q` a `writeonly initializes((0, 4))` one.
Proved over owned memory as `setpt` is (`rd_body`), its block entered from any state, both
destinations owned whatever they hold (`ownOutG`). The block's fact is `OutInvB2` (the marked bytes
of each out-parameter, kept by a store through the other: `ArgMarked.markWriteVia_other`) with the
top activation reading `p` as it is (`RI`). The load of `p[0]` reads bytes the first store marked:
the policy lets it through unmasked, the state unchanged (`ArgMarked.polR`, through
`polPass_readsMarked`), and it answers the value the store left in the destination's cells
(`ltripleL_loadInt32_ownOutAt`). The original block lemma `rdBlk` follows with `Mem.Wf` added: both
arrays are rewritten whole, so their data bytes at the return make them writable
(`intArrW_of_own`). The executable checks below show the mask a read of unmarked bytes gets. -/

/-- `ptr nofree noundef captures(none) initializes((0, 8))` (`inc2`'s `p`, read back). -/
def rdParam : ParamAttrs :=
  { noundef := true, nofree := true, captures := .none, initializes := [(0, 8)] }
/-- `ptr nofree noundef writeonly captures(none) initializes((0, 4))` (`inc2`'s `q`). -/
def rdOutParam : ParamAttrs :=
  { noundef := true, writeonly := true, nofree := true, captures := .none, initializes := [(0, 4)] }

/-- `inc2` entered from `s0`, `p` into block 1 and `q` into block 2. -/
def rdS : St := stOf (enter (o1Attrs argRW) [rdParam, rdOutParam, {}]
  [.ptr (.val (ptrTo 1)), .ptr (.val (ptrTo 2)), .int 32 (.val 0)] s0)
def rdP : Ptr := argPtr 1 0 .none 1
/-- After the store of `*p`. -/
def rdS1 : St := match check rdS rdP 4 true with
  | some (_, acts) => rdS.setActs acts
  | none => rdS

-- Before the store, the load of `*p` is not let through: it reads the unmarked bytes as poison (its
-- mask); after it, it is (`StG.readsMarkedPtr`), changing nothing, with no mask (`Act.readsArg`:
-- `p` is not `writeonly` and `argmem` is `readwrite`; `q` is `writeonly`).
#guard !rdS.readsMarkedPtr rdP 4 && maskOf (check rdS rdP 4 false) == some [0, 1, 2, 3]
#guard rdS1.readsMarkedPtr rdP 4 && rdS1.readMask rdP 4 == [] && quiet rdS1 rdP 4 false
#guard !rdS1.readsMarkedPtr rdP 8
#guard rdS.acts.all (Act.readsArg 0) && !rdS.acts.all (Act.readsArg 1)

ll_def rdMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define dso_local void @inc2(ptr nofree noundef captures(none) initializes((0, 8)) %p, ptr nofree noundef writeonly captures(none) initializes((0, 4)) %q, i32 noundef %x) local_unnamed_addr #0 {
entry:
  store i32 %x, ptr %p, align 4, !tbaa !9
  store i32 0, ptr %q, align 4, !tbaa !9
  %0 = load i32, ptr %p, align 4, !tbaa !9
  %add = add nsw i32 %0, 1
  %arrayidx = getelementptr inbounds nuw i8, ptr %p, i64 4
  store i32 %add, ptr %arrayidx, align 4, !tbaa !9
  ret void
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!6 = !{!\"int\", !7, i64 0}
!7 = !{!\"omnipotent char\", !8, i64 0}
!8 = !{!\"Simple C/C++ TBAA\"}
!9 = !{!6, !6, i64 0}
"

-- The attributes reach the function: `initializes((0, 8))` on `p`, `(0, 4)` on `q`.
#guard rdMod.f0.paramAttrs.map (·.initializes) == [[(0, 8)], [(0, 4)], []]

/-- `inc2`'s activation: shadows of `p` (block `bp`, offset `op`) and `q`. -/
def rdAct (mark id bp op bq oq : Nat) : Act :=
  { (rdMod.f0.attrs).act mark with id := id, params :=
      [{ idx := 0, blk := bp, nofree := true, inits := [(op, 8)], addr := .none },
       { idx := 1, blk := bq, writeonly := true, nofree := true, inits := [(oq, 4)],
         addr := .none }] }

example (p q : Ptr) (hp : p.blk ≠ 0) (hq : q.blk ≠ 0) (x : BitVec 32) (s₀ : St) :
    rootAct {} rdMod.f0 {} [.ptr (.val p), .ptr (.val q), .int 32 (.val x)] s₀ =
      rdAct s₀.mem.blocks.size s₀.nextAct p.blk p.off.toNat q.blk q.off.toNat := by
  root_simp [hp, hq, rdAct, p.off.isLt, q.off.isLt]

/-- `ArgMark` for `inc2`'s parameter `i`, from the activation's shape. -/
theorem rd_argMark {s : St} {mark id : Nat} {p q r : Ptr} {rest : List Act}
    (hs : s.acts = rdAct mark id p.blk p.off.toNat q.blk q.off.toNat :: rest) (ht : s.tagged = true)
    (hid0 : id ≠ 0) (hu : rest.all Act.lax = true) (hid : rest.all (·.id != id) = true) {i : Nat}
    (hr : r.tags = [.arg id i .none])
    (hm : (rdAct mark id p.blk p.off.toNat q.blk q.off.toNat).marksArg i = true) 
    (hnone : s.addrs.errno = none := by errno_free) : ArgMark i r s :=
  ⟨ht, _, rest, .none, [], hs, hr, hid0, rfl, hid, hm,
    St.passesPtr_of_passes (St.passes_nil_of_untaggedFree (s := s.setActs rest)
      (by simpa [St.untaggedFree_eq] using hu) true) (StG.errnoAt_of_none (s := s.setActs rest)
          hnone)⟩

/-- `ArgMarked` at entry for `inc2`'s parameter `i` (pointer `r`, ranges `R`). -/
theorem rd_argMarked {s : St} {mark id : Nat} {p q r : Ptr} {rest : List Act}
    (hs : s.acts = rdAct mark id p.blk p.off.toNat q.blk q.off.toNat :: rest) (ht : s.tagged = true)
    (hid0 : id ≠ 0) (hu : rest.all Act.lax = true) (hid : rest.all (·.id != id) = true) {i : Nat}
    (hr : r.tags = [.arg id i .none])
    (hm : (rdAct mark id p.blk p.off.toNat q.blk q.off.toNat).marksArg i = true)
    {R : List (Nat × Nat)}
    (h0 : ∀ pr ∈ (rdAct mark id p.blk p.off.toNat q.blk q.off.toNat).params, pr.idx = i →
      pr.blk = r.blk ∧ pr.inits = R ∧ pr.marked = []) 
    (hnone : s.addrs.errno = none := by errno_free) : ArgMarked i r R [] s :=
  ArgMarked.ofArgMark (rd_argMark hs ht hid0 hu hid hr hm) fun a ha => by
    rw [hs] at ha; cases ha; exact h0

/-- `add nsw` of `x` and `1` without signed overflow. -/
theorem rd_add {x : BitVec 32} (hx : x.saddOverflow 1#32 = false) :
    IBinOp.add.eval { nsw := true } (PVal.val x) (PVal.val 1#32) = .val (x + 1#32) := by
  have h := Logic.eval_add true false false false x 1#32
  rw [hx, Bool.true_and, Bool.false_and, Bool.or_false, PVal.poisonIf_false] at h
  exact h

/-- `p[1]`'s pointer, `%arrayidx`, as the `getelementptr` computes it. -/
abbrev rd4 (p : Ptr) : Ptr := p.add ((4#64).toNat * 1)

theorem rd4_off (p : Ptr) (hnw : p.off.toNat + 8 < 2 ^ 63) : (rd4 p).off.toNat = p.off.toNat + 4 :=
  Ptr.add_off_toNat p (by simp; omega)

section
variable [Who]

/-- **The state facts of `inc2`'s block**, entered from any state: `%p` (parameter 0, range
`[p, p + 8)`) and `%q` (parameter 1, range `[q, q + 4)`) out-parameters with the bytes `iv`, `iv'`
marked (`OutInvB2`), and the top activation reading `p` as it is (`Act.readsArg`: `p` is not
`writeonly`), so that a read of its marked bytes passes unmasked. -/
structure RI (p q : Ptr) (rest : List Act) (m₀ : Mem) (iv iv' : List (Nat × Nat)) (s : St) : Prop
    extends OutInvB2 0 p [(p.off.toNat, 8)] iv 1 q [(q.off.toNat, 4)] iv' rest m₀ s where
  reads : ∀ a ∈ s.acts.head?, a.readsArg 0 = true

end

section
variable {p q : Ptr} {rest : List Act} {m₀ : Mem} {iv iv' : List (Nat × Nat)} {s : St}

/-- A marked store keeps the top activation reading `p` as it is. -/
theorem rd_reads_markWriteAt (h : ∀ a ∈ s.acts.head?, a.readsArg 0 = true) (q' : Ptr) (n : Nat) :
    ∀ a ∈ (s.markWriteAt q' n).acts.head?, a.readsArg 0 = true := by
  rw [markWriteAt_eq_via]; exact St.readsArg_markWriteVia h _ 0 n

/-- **The verdict on a store through `p`**: marking its bytes, to `RI` with them added. -/
theorem RI.polW (h : RI p q rest m₀ iv iv' s) (hb₀ : (m₀.meta? p.blk).isSome = true) {p' : Ptr}
    (hq : p'.tags = p.tags) (hb : p'.blk = p.blk) (n : Nat) :
    PolPass (RI p q rest m₀ ((p'.off.toNat, p'.off.toNat + n) :: iv) iv') s p' n true :=
  h.mark.1.polW hq hb n ⟨h.toOutInvB2.markWriteAt (by decide) (by simp) hb₀ hq hb n,
    rd_reads_markWriteAt h.reads p' n⟩

/-- **The verdict on a store through `q`**: marking its bytes, to `RI` with them added. -/
theorem RI.polW' (h : RI p q rest m₀ iv iv' s) (hb₀ : (m₀.meta? q.blk).isSome = true) {q' : Ptr}
    (hq : q'.tags = q.tags) (hb : q'.blk = q.blk) (n : Nat) :
    PolPass (RI p q rest m₀ iv ((q'.off.toNat, q'.off.toNat + n) :: iv')) s q' n true :=
  h.mark'.1.polW hq hb n ⟨h.toOutInvB2.markWriteAt' (by decide) (by simp) hb₀ hq hb n,
    rd_reads_markWriteAt h.reads q' n⟩

/-- **The verdict on a read of `p`'s marked bytes**: unmasked, the state unchanged
(`ArgMarked.polR`). -/
theorem RI.polR (h : RI p q rest m₀ iv iv' s) {n : Nat}
    (hc : ∀ j < n, ivMem (p.off.toNat + j) iv = true) : PolPass (RI p q rest m₀ iv iv') s p n false :=
  h.mark.polR h.reads rfl rfl hc h

/-- **An owned store keeps `RI`**: the activations are the state's. -/
theorem RI.keep (p q : Ptr) (rest : List Act) (m₀ : Mem) (iv iv' : List (Nat × Nat)) :
    ∀ s m, RI p q rest m₀ iv iv' s → glob m = glob (stL.get s) → RI p q rest m₀ iv iv' (stL.set m s) :=
  fun s m h hg => ⟨OutInvB2.keep 0 p _ iv 1 q _ iv' rest m₀ s m h.toOutInvB2 hg, h.reads⟩

end

/-- The marks after the first store (`*p = x`). -/
abbrev rdM1 (p : Ptr) : List (Nat × Nat) := [(p.off.toNat, p.off.toNat + 4)]

/-- The marks after the third store (`p[1] = …`, through `%arrayidx`). -/
abbrev rdM2 (p : Ptr) : List (Nat × Nat) :=
  [((rd4 p).off.toNat, (rd4 p).off.toNat + 4), (p.off.toNat, p.off.toNat + 4)]

/-- The marks of `q` after the second store (`*q = 0`). -/
abbrev rdN1 (q : Ptr) : List (Nat × Nat) := [(q.off.toNat, q.off.toNat + 4)]

/-- `p`'s two stores mark `[p, p + 8)`. -/
theorem rdM2_covers (p : Ptr) (hnw : p.off.toNat + 8 < 2 ^ 63) :
    ∀ r ∈ [(p.off.toNat, 8)], r.1 + r.2 ≤ 2 ^ 64 ∧
      ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y (rdM2 p) = true := by
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  have ho := rd4_off p hnw
  exact ⟨by simp; omega, fun y h1 h2 => by simp [ivMem, ho]; omega⟩

/-- `q`'s store marks `[q, q + 4)`. -/
theorem rdN1_covers (q : Ptr) (hnw : q.off.toNat + 4 < 2 ^ 63) :
    ∀ r ∈ [(q.off.toNat, 4)], r.1 + r.2 ≤ 2 ^ 64 ∧
      ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y (rdN1 q) = true := by
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  exact ⟨by simp; omega, fun y h1 h2 => by simp [ivMem]; omega⟩

-- The stored pointers `p` and `p + 4` are told apart by their form, as in `pt_body`, and a store's
-- specification fails at once on a store through another pointer: neither `memWrite` nor
-- `Mem.store` is unfolded to compare the two (three stores through three pointers).
open MProp in
attribute [local irreducible] Ptr.add memWrite Mem.store in
/-- **`inc2`'s block over owned memory, entered from any state** (its run, as `llvm_lvcgen`
walks it): from `RI` with nothing marked and both destinations owned whatever they hold with their
write guards (`ownOutG`, read off the snapshot `m₀`), the store of `x` marks `[p, p + 4)` and fills
it, the store of `0` marks and fills `[q, q + 4)`, the load of `p[0]` reads the marked bytes back
(the policy's verdict `RI.polR`, the cells the store wrote: `ltripleL_loadInt32_ownOutAt`), the
store of `x + 1` marks and fills `[p + 4, p + 8)`; both returns write nothing, and the activations
below are left, the blocks kept; no UB, no divergence. -/
theorem rd_body (p q : Ptr) (x : BitVec 32) (hx : x.saddOverflow 1#32 = false) (rest : List Act)
    (m₀ : Mem) (hbp : (m₀.meta? p.blk).isSome = true) (hbq : (m₀.meta? q.blk).isSome = true)
    (hnw : p.off.toNat + 8 < 2 ^ 63) (hnwq : q.off.toNat + 4 < 2 ^ 63)
    (f g : BlockId × Nat → Option Byte) (call : CallTarget → M Ret) :
    LTriple stL
      (fnBody {} rdMod call 0 rdMod.f0 (0, #[.ptr (.val p), .ptr (.val q), .int 32 (.val x)])).run
      (fun _ s _ r => RI p q rest m₀ [] [] s ∧
        (IntsOK m₀ 32 p 4 2 .write ∧ IntsOK m₀ 32 q 4 1 .write) ∧ (ownOut p 8 f ∗ ownOut q 4 g) r)
      (fun v _ s _ r => ((v = .ok (.ret .unit) ∧ s.acts = rest) ∧
        (globOf s.mem).blocks = (globOf m₀).blocks) ∧
        (IntsOK m₀ 32 p 4 2 .write ∧ IntsOK m₀ 32 q 4 1 .write) ∧
        (ownOut p 8 (storeCells (rd4 p) (.int 32) (.int 32 (.val (x + 1#32)))
            (storeCells p (.int 32) (.int 32 (.val x)) f)) ∗
          ownOut q 4 (storeCells q (.int 32) (.int 32 (.val 0#32)) g)) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have ho := rd4_off p hnw
  have hpol1 : ∀ s, RI p q rest m₀ [] [] s → PolPass (RI p q rest m₀ (rdM1 p) []) s p 4 true :=
    fun _ h => h.polW hbp rfl rfl 4
  have hpol2 : ∀ s, RI p q rest m₀ (rdM1 p) [] s →
      PolPass (RI p q rest m₀ (rdM1 p) (rdN1 q)) s q 4 true :=
    fun _ h => h.polW' hbq rfl rfl 4
  have hpolR : ∀ s, RI p q rest m₀ (rdM1 p) (rdN1 q) s →
      PolPass (RI p q rest m₀ (rdM1 p) (rdN1 q)) s p (Ty.int 32).storeSize false :=
    fun _ h => h.polR fun j hj => by simp [ivMem, show (Ty.int 32).storeSize = 4 from rfl] at hj ⊢; omega
  have hpol3 : ∀ s, RI p q rest m₀ (rdM1 p) (rdN1 q) s →
      PolPass (RI p q rest m₀ (rdM2 p) (rdN1 q)) s (rd4 p) 4 true :=
    fun _ h => h.polW hbp (Ptr.add_tags p _) (Ptr.add_blk p _) 4
  have hroom : ∀ s, RI p q rest m₀ (rdM1 p) (rdN1 q) s → IntsOK m₀ 32 p 4 2 .write →
      Room s.mem p ((4#64).toNat * 1) := fun s h hok => h.kept.room (hok.room (by decide))
  have hG1 : ∀ s, RI p q rest m₀ (rdM1 p) [] s → IntsOK m₀ 32 p 4 2 .write →
      AccessOK (glob (stL.get s)) p (Ty.int 32).storeSize 4 .write := fun s h hok => by
    have := (hok.kept h.kept).2 0 (by decide)
    rwa [Nat.zero_mul, Ptr.add_zero] at this
  have hG2 : ∀ s, RI p q rest m₀ (rdM1 p) (rdN1 q) s → IntsOK m₀ 32 q 4 1 .write →
      AccessOK (glob (stL.get s)) q (Ty.int 32).storeSize 4 .write := fun s h hok => by
    have := (hok.kept h.kept).2 0 (by decide)
    rwa [Nat.zero_mul, Ptr.add_zero] at this
  have hGL : ∀ s, RI p q rest m₀ (rdM1 p) (rdN1 q) s → IntsOK m₀ 32 p 4 2 .write →
      AccessOK (globOf s.mem) p 4 4 .read := fun s h hok => by
    have := ((hok.kept h.kept).2 0 (by decide)).toRead
    rwa [Nat.zero_mul, Ptr.add_zero] at this
  have hG3 : ∀ s, RI p q rest m₀ (rdM2 p) (rdN1 q) s → IntsOK m₀ 32 p 4 2 .write →
      AccessOK (glob (stL.get s)) (rd4 p) (Ty.int 32).storeSize 4 .write := fun s h hok =>
    (hok.kept h.kept).2 1 (by decide)
  have hf : ∀ i < 4, storeCells p (.int 32) (.int 32 (.val x)) f (p.blk, p.off.toNat + i) =
      (encode (.int 32) (.int 32 (.val x)))[i]? := fun i hi => storeCells_at p _ _ f hi
  llvm_lvcgen [rd_add hx]
    specs [ltripleL_checkStore_polTo (lvl := 0) (Φ := RI p q rest m₀ [] [])
        (Ψ := RI p q rest m₀ (rdM1 p) []),
      ltripleL_store_ownOutAt (m₀ := m₀) (q := p) (r := p) rfl (RI p q rest m₀ (rdM1 p) []) hG1
        (RI.keep p q rest m₀ (rdM1 p) []),
      ltripleL_checkStore_polTo (lvl := 1) (Φ := RI p q rest m₀ (rdM1 p) [])
        (Ψ := RI p q rest m₀ (rdM1 p) (rdN1 q)),
      ltripleL_store_ownOutAt (m₀ := m₀) (q := q) (r := q) rfl (RI p q rest m₀ (rdM1 p) (rdN1 q))
        hG2 (RI.keep p q rest m₀ (rdM1 p) (rdN1 q)),
      ltripleL_checkLoad_polTo (lvl := 0) (Ψ := RI p q rest m₀ (rdM1 p) (rdN1 q)),
      ltripleL_loadInt32_ownOutAt (m₀ := m₀) (q := p) (r := p) (RI p q rest m₀ (rdM1 p) (rdN1 q))
        hGL (hr := rfl) (hf := hf),
      ltripleL_checkStore_polTo (lvl := 7) (Φ := RI p q rest m₀ (rdM1 p) (rdN1 q))
        (Ψ := RI p q rest m₀ (rdM2 p) (rdN1 q)),
      ltripleL_store_ownOutAt (m₀ := m₀) (q := p) (r := rd4 p) rfl
        (RI p q rest m₀ (rdM2 p) (rdN1 q)) hG3 (RI.keep p q rest m₀ (rdM2 p) (rdN1 q)),
      ltripleL_finalizeInit_kept 0 (RI p q rest m₀ (rdM2 p) (rdN1 q))
        (fun _ h => h.mark.finalizeQuiet (rdM2_covers p hnw)),
      ltripleL_finalizeInit_kept 1 (RI p q rest m₀ (rdM2 p) (rdN1 q))
        (fun _ h => h.mark'.finalizeQuiet (rdN1_covers q hnwq)),
      ltripleL_popFrame_tail m₀ rest (RI p q rest m₀ (rdM2 p) (rdN1 q)) (fun _ h => h.exit)]
    using hpol1, hpol2, hpolR, hpol3, hroom, fun s (h : RI p q rest m₀ [] [] s) => h.top

open MProp in
/-- **`inc2`'s block** (`*p = x; *q = 0; p[1] = *p + 1;`, Clang `-O1`): the three marked stores,
the load of `p[0]` reading its marked bytes back, the `getelementptr`, both `initializes` exits
(nothing written), no failure. Derived from `rd_body` with `Mem.Wf` added: the two arrays,
writable (`IntArrW`) in two blocks, give both destinations owned whatever they hold; the block
rewrites both whole, so at the return their data bytes make them writable arrays of `[x, x + 1]`
and `[0]` (`intArrW_of_own`); the activation's shape gives `ArgMarked` with nothing marked for
both parameters (`rd_argMarked`). -/
theorem rdBlk (p q : Ptr) (x a0 a1 b0 : BitVec 32) (mark id : Nat) (rest : List Act)
    (hp : p.tags = [.arg id 0 .none]) (hq : q.tags = [.arg id 1 .none]) (hpq : p.blk ≠ q.blk)
    (hid0 : id ≠ 0) (hu : rest.all Act.lax = true) (hid : rest.all (·.id != id) = true)
    (hx : x.saddOverflow 1#32 = false)
    (call : CallTarget → M Ret) (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => (IntArrW s.mem 32 4 4 p [a0, a1] ∧ IntArrW s.mem 32 4 4 q [b0] ∧
        TopFrameEmpty s.mem) ∧ s.tagged = true ∧
        s.acts = rdAct mark id p.blk p.off.toNat q.blk q.off.toNat :: rest ∧ s.mem.Wf ∧
        s.addrs.errno = none⦄
      fnBody {} rdMod call 0 rdMod.f0 (0, #[.ptr (.val p), .ptr (.val q), .int 32 (.val x)])
    ⦃fun r _ s _ => r = .ret .unit ∧ IntArrW s.mem 32 4 4 p [x, x + 1#32] ∧
        IntArrW s.mem 32 4 4 q [0] ∧ s.acts = rest; (I, ET)⦄ := by
  refine triple_block_of_run ⟨fun o s hi ⟨⟨hP, hQ, htop⟩, ht, hs, hwf, hnone⟩ => ?_⟩
  have hUP := IntArrU.of_intArrW hP
  have hUQ := IntArrU.of_intArrW hQ
  obtain ⟨⟨-, k, hk, -, hlt⟩, -⟩ := hUP
  obtain ⟨⟨-, kq, hkq, -, hltq⟩, -⟩ := hUQ
  have hnw : p.off.toNat + 8 < 2 ^ 63 := by simpa using hlt
  have hnwq : q.off.toNat + 4 < 2 ^ 63 := by simpa using hltq
  have hRI : RI p q rest s.mem [] [] s :=
    ⟨⟨⟨htop, by rw [hs]; rfl, rfl,
      rd_argMarked (R := [(p.off.toNat, 8)]) hs ht hid0 hu hid hp rfl
        (fun pr hpr hi => by simp [rdAct] at hpr; rcases hpr with rfl | rfl <;> simp_all)⟩,
      rd_argMarked (R := [(q.off.toNat, 4)]) hs ht hid0 hu hid hq rfl
        (fun pr hpr hi => by simp [rdAct] at hpr; rcases hpr with rfl | rfl <;> simp_all)⟩,
      fun a ha => by rw [hs] at ha; cases ha; rfl⟩
  have hown : own (ownOut p 8 (fun l => s.mem.contents[l]?) ∗
      ownOut q 4 (fun l => s.mem.contents[l]?)) s.mem :=
    own_sep_blockPt hpq (fun l h1 h2 => hpq (h1.1.symm.trans h2.1))
      (own_cells_of_intArrU (IntArrU.of_intArrW hP) (by simp))
      (own_cells_of_intArrU (IntArrU.of_intArrW hQ) (by simp))
  refine (triple_of_ltripleL (rd_body p q x hx rest s.mem (by simp [hk]) (by simp [hkq]) hnw hnwq
      (fun l => s.mem.contents[l]?) (fun l => s.mem.contents[l]?) call) (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = hi) (EΦ := fun _ _ _ => False)
    ?_ ?_ ?_).le_wp o s hi ⟨rfl, rfl, rfl⟩
  · rintro o' s' hi' ⟨-, rfl, -⟩
    exact ⟨hwf, own_mono (fun _ hr => ⟨hRI, ⟨IntArrU.intsOK (IntArrU.of_intArrW hP),
      IntArrU.intsOK (IntArrU.of_intArrW hQ)⟩, hr⟩) hown⟩
  · rintro o' s' hi' ⟨-, rfl, -⟩ v o'' s'' hi'' hw' ho
    obtain ⟨⟨rfl, hr⟩, hblk⟩ := own_elim ho fun _ h => h.1
    obtain ⟨hokP, hokQ⟩ := own_elim ho fun _ h => h.2.1
    have hP8 : ∀ f, ownOut p 8 (storeCells (rd4 p) (.int 32) (.int 32 (.val (x + 1#32)))
        (storeCells p (.int 32) (.int 32 (.val x)) f)) =
        ownArr p Perm.full (intBytes 32 [x, x + 1#32]) := fun f =>
      (congrArg (fun n => ownOut p n _) (by simp [length_intBytes] :
        8 = (intBytes 32 [x, x + 1#32]).length)).trans
        (ownOut_eq_ownArr (storeCells_i32_pair p hnw x (x + 1#32) _))
    have hQ4 : ∀ g, ownOut q 4 (storeCells q (.int 32) (.int 32 (.val 0#32)) g) =
        ownArr q Perm.full (intBytes 32 [0#32]) := fun g =>
      (congrArg (fun n => ownOut q n _) (by simp [length_intBytes] :
        4 = (intBytes 32 [0#32]).length)).trans (ownOut_eq_ownArr (storeCells_i32_one q 0#32 _))
    have hoP := own_weaken (own_mono (fun _ h => h.2.2) ho)
    have hoQ := own_weaken (own_mono (fun _ h => by rw [MProp.sep_comm]; exact h.2.2) ho)
    rw [hP8] at hoP
    rw [hQ4] at hoQ
    have hK := GuardsKept.of_blocks hblk
    exact ⟨rfl, intArrW_of_own (wd := 32) (by decide) hw' hoP (hokP.kept hK)
        (readsInts_intBytes (by decide) _ _ _ (by simp; omega)),
      intArrW_of_own (wd := 32) (by decide) hw' hoQ (hokQ.kept hK)
        (readsInts_intBytes (by decide) _ _ _ (by simp; omega)), hr⟩
  · rintro _ _ _ _ _ _ _ _ ho
    exact own_elim ho fun _ h => h

/-! ### `inc2`'s block at a concrete state

`rd_body` applies (`Applies`) inside `inc2` at a concrete state: two writable global blocks (two
`int`s, then one), one frame pushed, `inc2`'s activation alone with nothing marked, both arguments
rooted in it; the two destinations owned whatever they hold from `IntArrU`, the invariant `RI` from
the activation's shape. `rdBlk`'s precondition with `Mem.Wf` holds there too. -/

/-- Two writable global blocks, two `int`s then one, aligned to 4, one frame pushed. -/
def rdMem : Mem := globalsMem [.ints 32 [0, 0] 4, .ints 32 [0] 4] 1

/-- `inc2`'s `p`: the first block's start, rooted in activation 1 as parameter 0. -/
def rdPp : Ptr := ⟨1, 0, [.arg 1 0 .none]⟩

/-- `inc2`'s `q`: the second block's start, rooted in activation 1 as parameter 1. -/
def rdPq : Ptr := ⟨2, 0, [.arg 1 1 .none]⟩

/-- Inside `inc2`: its activation (id 1, nothing marked) alone, the root flag set. -/
def rdSt : St := { mem := rdMem, active := [0], acts := [rdAct 3 1 1 0 2 0], tagged := true }

theorem rdSt_top : TopFrameEmpty rdSt.mem := ⟨_, _, rfl, rfl⟩

theorem rdSt_inv : RI rdPp rdPq [] rdMem [] [] rdSt :=
  ⟨⟨⟨rdSt_top, rfl, rfl,
    rd_argMarked (mark := 3) (id := 1) (p := rdPp) (q := rdPq) (R := [(0, 8)]) rfl rfl (by decide)
      rfl rfl rfl rfl (fun pr hpr _ => by
        simp [rdAct] at hpr; rcases hpr with rfl | rfl <;> simp_all [rdPp])⟩,
    rd_argMarked (mark := 3) (id := 1) (p := rdPp) (q := rdPq) (R := [(0, 4)]) rfl rfl (by decide)
      rfl rfl rfl rfl (fun pr hpr _ => by
        simp [rdAct] at hpr; rcases hpr with rfl | rfl <;> simp_all [rdPq])⟩,
    fun a ha => by cases ha; rfl⟩

theorem rdUp : IntArrU rdMem 32 4 4 rdPp 2 := IntArrU.of_intArrW (xs := [0, 0]) (by decide +kernel)

theorem rdUq : IntArrU rdMem 32 4 4 rdPq 1 := IntArrU.of_intArrW (xs := [0]) (by decide +kernel)

open MProp in
/-- `rd_body`'s precondition at `rdSt`. -/
theorem rd_body_applies (call : CallTarget → M Ret) :
    Applies (rd_body (w := Who.main) rdPp rdPq 5 (by decide) [] rdMem (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (fun l => rdMem.contents[l]?)
      (fun l => rdMem.contents[l]?) call) rdSt :=
  fun _ _ => ⟨globalsMem_wf _ _, own_mono (fun _ h => ⟨rdSt_inv, ⟨IntArrU.intsOK rdUp, IntArrU.intsOK rdUq⟩, h⟩)
    (own_sep_blockPt (by decide) (fun l h1 h2 => absurd (h1.1.symm.trans h2.1) (by decide))
      (own_cells_of_intArrU rdUp (by decide)) (own_cells_of_intArrU rdUq (by decide)))⟩

/-- `rdBlk`'s precondition (the original's, with `Mem.Wf`) at `rdSt`. -/
example : (IntArrW rdSt.mem 32 4 4 rdPp [0, 0] ∧ IntArrW rdSt.mem 32 4 4 rdPq [0] ∧
      TopFrameEmpty rdSt.mem) ∧ rdSt.tagged = true ∧
    rdSt.acts = rdAct 3 1 rdPp.blk rdPp.off.toNat rdPq.blk rdPq.off.toNat :: [] ∧ rdSt.mem.Wf :=
  ⟨⟨by decide +kernel, by decide +kernel, rdSt_top⟩, rfl, rfl, globalsMem_wf _ _⟩

/-! ## An out-parameter with two ranges: `set_ab`

`struct T { int a; int skip; int b; }; void set_ab(struct T *p, int x, int y) { p->a = x;
p->b = y; }` at Clang 23.1.3's default `-O1`:
`initializes((0, 4), (8, 12))`, the middle field skipped. The two stores mark two intervals, `[0, 4)` and `[8, 12)`,
which `ivInsert` does not merge; each range lies in one of them, so the return writes nothing
(`ParamShadow.finalize_of_covered`, through `ArgMarked.finalize`). -/

ll_def abMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define dso_local void @set_ab(ptr nofree noundef writeonly captures(none) initializes((0, 4), (8, 12)) %p, i32 noundef %x, i32 noundef %y) local_unnamed_addr #0 {
entry:
  store i32 %x, ptr %p, align 4, !tbaa !9
  %b = getelementptr inbounds nuw i8, ptr %p, i64 8
  store i32 %y, ptr %b, align 4, !tbaa !11
  ret void
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!6 = !{!\"int\", !7, i64 0}
!7 = !{!\"omnipotent char\", !8, i64 0}
!8 = !{!\"Simple C/C++ TBAA\"}
!9 = !{!10, !6, i64 0}
!10 = !{!\"T\", !6, i64 0, !6, i64 4, !6, i64 8}
!11 = !{!10, !6, i64 8}
"

-- `initializes((0, 4), (8, 12))` reaches the function, as two `(start, len)` ranges.
#guard abMod.f0.paramAttrs.map (·.initializes) == [[(0, 4), (8, 12)], [], []]

-- The marks `ivInsert` keeps for `set_ab`'s two stores (at offset 0): two intervals, sorted; the
-- return finds no gap in either range. An unsorted list would hide a covered byte from `ivGaps`
-- (`IvSorted` is what `ParamShadow.finalize_of_covered` asks).
#guard ivInsert 8 12 (ivInsert 0 4 []) == [(0, 4), (8, 12)]
#guard ivGaps 0 4 [(0, 4), (8, 12)] == [] && ivGaps 8 4 [(0, 4), (8, 12)] == []
#guard ivGaps 0 8 [(4, 8), (0, 4)] != []

/-- `set_ab`'s activation: the shadow of `p` (block `b`, offset `o`) with its two ranges. -/
def abAct (mark id b o : Nat) : Act :=
  { (abMod.f0.attrs).act mark with id := id, params :=
      [{ idx := 0, blk := b, writeonly := true, nofree := true, inits := [(o, 4), (o + 8, 4)],
         addr := .none }] }

example (p : Ptr) (hp : p.blk ≠ 0) (x y : BitVec 32) (s₀ : St) (ho : p.off.toNat + 8 < 2 ^ 64) :
    rootAct {} abMod.f0 {} [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)] s₀ =
      abAct s₀.mem.blocks.size s₀.nextAct p.blk p.off.toNat := by
  root_simp [hp, abAct, p.off.isLt, Nat.mod_eq_of_lt ho]

/-- `ArgMarked` for `set_ab`'s parameter at entry: nothing marked, the two ranges. -/
theorem ab_argMarked {s : St} {mark id : Nat} {p : Ptr} {rest : List Act}
    (hs : s.acts = abAct mark id p.blk p.off.toNat :: rest) (ht : s.tagged = true)
    (hp : p.tags = [.arg id 0 .none]) (hid0 : id ≠ 0) (hu : rest.all Act.lax = true)
    (hid : rest.all (·.id != id) = true) 
    (hnone : s.addrs.errno = none := by errno_free) :
    ArgMarked 0 p [(p.off.toNat, 4), (p.off.toNat + 8, 4)] [] s :=
  ArgMarked.ofArgMark ⟨ht, _, rest, .none, [], hs, hp, hid0, rfl, hid, rfl,
    St.passesPtr_of_passes (St.passes_nil_of_untaggedFree (s := s.setActs rest)
      (by simpa [St.untaggedFree_eq] using hu) true) (StG.errnoAt_of_none (s := s.setActs rest)
          hnone)⟩ fun a ha pr hpr _ => by
    rw [hs] at ha; cases ha; simp [abAct] at hpr; subst hpr; simp

/-- `p->b`'s pointer, `%b`, as the `getelementptr` computes it. -/
abbrev ab8 (p : Ptr) : Ptr := p.add ((8#64).toNat * 1)

theorem ab8_off (p : Ptr) (hnw : p.off.toNat + 12 < 2 ^ 63) :
    (ab8 p).off.toNat = p.off.toNat + 8 :=
  Ptr.add_off_toNat p (by simp; omega)

/-- `set_ab`'s two ranges, at `p`'s offset. -/
abbrev abR (p : Ptr) : List (Nat × Nat) := [(p.off.toNat, 4), (p.off.toNat + 8, 4)]

/-- **The state facts of `set_ab`'s block**, entered from any state: the frame owning no block,
the activations below `rest`, the blocks of the snapshot `m₀`, `%p` an out-parameter with the two
ranges whose bytes `iv` are marked (`OutInvB`). -/
abbrev AI (p : Ptr) (rest : List Act) (m₀ : Mem) (iv : List (Nat × Nat)) : St → Prop :=
  OutInvB 0 p (abR p) iv rest m₀

/-- The marks after the first store (`p->a`). -/
abbrev abM1 (p : Ptr) : List (Nat × Nat) := [(p.off.toNat, p.off.toNat + 4)]

/-- The marks after the second store (`p->b`, through `%b`): two intervals. -/
abbrev abM2 (p : Ptr) : List (Nat × Nat) :=
  [((ab8 p).off.toNat, (ab8 p).off.toNat + 4), (p.off.toNat, p.off.toNat + 4)]

/-- The two stores mark both ranges: the return writes nothing, although the middle field is not
marked. -/
theorem abM2_covers (p : Ptr) (hnw : p.off.toNat + 12 < 2 ^ 63) :
    ∀ r ∈ abR p, r.1 + r.2 ≤ 2 ^ 64 ∧ ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y (abM2 p) = true := by
  intro r hr
  have ho := ab8_off p hnw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> refine ⟨by simp only; omega, fun y h1 h2 => ?_⟩ <;>
    simp only at h1 h2 <;> simp [ivMem, ho] <;> omega

-- The stored pointers `p` and `p + 8` are told apart by their form, as in `pt_body`.
attribute [local irreducible] Ptr.add in
/-- **`set_ab`'s block over owned memory, entered from any state** (its run, as `llvm_lvcgen`
walks it): from `AI` with nothing marked and the three fields owned whatever they hold with their
write guards (`ownOutG`, read off the snapshot `m₀`), the two stores mark `[p, p + 4)` and
`[p + 8, p + 12)` and fill those cells with `x` and `y`, the middle field's cells untouched; the
return writes nothing, and the activations below are left, the blocks kept; no UB, no
divergence. -/
theorem ab_body (p : Ptr) (x y : BitVec 32) (rest : List Act) (m₀ : Mem)
    (hb₀ : (m₀.meta? p.blk).isSome = true) (hnw : p.off.toNat + 12 < 2 ^ 63)
    (f : BlockId × Nat → Option Byte) (call : CallTarget → M Ret) :
    LTriple stL
      (fnBody {} abMod call 0 abMod.f0 (0, #[.ptr (.val p), .int 32 (.val x), .int 32 (.val y)])).run
      (fun _ s _ r => AI p rest m₀ [] s ∧ ownOutG m₀ 32 p 4 3 f r)
      (fun v _ s _ r => ((v = .ok (.ret .unit) ∧ s.acts = rest) ∧
        (globOf s.mem).blocks = (globOf m₀).blocks) ∧ IntsOK m₀ 32 p 4 3 .write ∧
        ownOut p (3 * (Ty.int 32).storeSize)
          (storeCells (ab8 p) (.int 32) (.int 32 (.val y))
            (storeCells p (.int 32) (.int 32 (.val x)) f)) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have ho := ab8_off p hnw
  have hpol1 : ∀ s, AI p rest m₀ [] s → PolPass (AI p rest m₀ (abM1 p)) s p 4 true :=
    fun _ h => h.polW (q := p) (by simp) hb₀ rfl rfl 4
  have hpol2 : ∀ s, AI p rest m₀ (abM1 p) s → PolPass (AI p rest m₀ (abM2 p)) s (ab8 p) 4 true :=
    fun _ h => h.polW (q := ab8 p) (by simp) hb₀ (Ptr.add_tags p _) (Ptr.add_blk p _) 4
  have hroom : ∀ s, AI p rest m₀ (abM1 p) s → IntsOK m₀ 32 p 4 3 .write →
      Room s.mem p ((8#64).toNat * 1) := fun s h hok => h.kept.room (hok.room (by decide))
  have hG1 : ∀ s, AI p rest m₀ (abM1 p) s → IntsOK m₀ 32 p 4 3 .write →
      AccessOK (glob (stL.get s)) p (Ty.int 32).storeSize 4 .write := fun s h hok => by
    have := (hok.kept h.kept).2 0 (by decide)
    rwa [Nat.zero_mul, Ptr.add_zero] at this
  have hG2 : ∀ s, AI p rest m₀ (abM2 p) s → IntsOK m₀ 32 p 4 3 .write →
      AccessOK (glob (stL.get s)) (ab8 p) (Ty.int 32).storeSize 4 .write := fun s h hok =>
    (hok.kept h.kept).2 2 (by decide)
  llvm_lvcgen
    specs [ltripleL_checkStore_polTo (lvl := 0) (Φ := AI p rest m₀ []) (Ψ := AI p rest m₀ (abM1 p)),
      ltripleL_checkStore_polTo (lvl := 4) (Φ := AI p rest m₀ (abM1 p)) (Ψ := AI p rest m₀ (abM2 p)),
      ltripleL_store_ownOutAt (m₀ := m₀) (r := p) rfl (AI p rest m₀ (abM1 p)) hG1
        (OutInvB.keep 0 p _ (abM1 p) rest m₀),
      ltripleL_store_ownOutAt (m₀ := m₀) (r := ab8 p) rfl (AI p rest m₀ (abM2 p)) hG2
        (OutInvB.keep 0 p _ (abM2 p) rest m₀),
      ltripleL_finalizeInit_kept 0 (AI p rest m₀ (abM2 p))
        (fun _ h => h.mark.finalizeQuiet (abM2_covers p hnw)),
      ltripleL_popFrame_tail m₀ rest (AI p rest m₀ (abM2 p)) (fun _ h => h.exit)]
    using hpol1, hpol2, hroom, OutInvB.top

/-- **`set_ab`'s block**: two marked stores into the out-parameter, the skipped middle field
kept, the return writing nothing although the marks are two intervals, no failure. Derived from
`ab_body` with `Mem.Wf` added (`triple_of_upd32_at`): the array's stored bytes, whatever they
are, are the cells `ab_body` starts from; its stores replace elements 0 and 2 (`updI32`), and the
middle field's bytes, kept, still read `a1`. They hold no fragment of a parameter-based pointer
(`NoArgFrag`, which `triple_of_upd32_at` asks: an integer load of one is refused under
`captures(none)`). -/
theorem abBlk (p : Ptr) (x y a0 a1 a2 : BitVec 32) (mark id : Nat) (rest : List Act)
    (hp : p.tags = [.arg id 0 .none]) (hid0 : id ≠ 0) (hu : rest.all Act.lax = true)
    (hid : rest.all (·.id != id) = true)
    (call : CallTarget → M Ret) (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => (IntArrW s.mem 32 4 4 p [a0, a1, a2] ∧ TopFrameEmpty s.mem) ∧ s.tagged = true ∧
        s.acts = abAct mark id p.blk p.off.toNat :: rest ∧ s.mem.Wf ∧
        Own.NoArgFrag (Own.storedBytes s.mem p 12) ∧ s.addrs.errno = none⦄
      fnBody {} abMod call 0 abMod.f0 (0, #[.ptr (.val p), .int 32 (.val x), .int 32 (.val y)])
    ⦃fun r _ s _ => r = .ret .unit ∧ IntArrW s.mem 32 4 4 p [x, a1, y] ∧ s.acts = rest;
      (I, ET)⦄ := by
  refine triple_block_of_run ⟨fun o s hi ⟨⟨hW, htop⟩, ht, hs, hwf, hf, hnone⟩ => ?_⟩
  obtain ⟨⟨-, k, hk, -, hlt⟩, -⟩ := IntArrU.of_intArrW hW
  have hnw : p.off.toNat + 12 < 2 ^ 63 := by simpa using hlt
  have ho := ab8_off p hnw
  refine (triple_of_upd32_at (P := AI p rest s.mem []) (L := 3) (xs := [a0, a1, a2]) (ys := [x, a1, y])
    (B := fun v s' => v = .ok (.ret .unit) ∧ s'.acts = rest) s.mem
    (fun f => storeCells (ab8 p) (.int 32) (.int 32 (.val y))
      (storeCells p (.int 32) (.int 32 (.val x)) f))
    (fun f => ab_body p x y rest s.mem (by simp [hk]) hnw f call) ?_ rfl rfl (by decide)
    (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = hi) (EΦ := fun _ _ _ => False) ⟨?_, ?_⟩).le_wp
    o s hi ⟨rfl, rfl, rfl⟩
  · intro bs hbl hR hnw'
    have h1 : 0 * 4 + 4 ≤ bs.length := by omega
    have hl1 := length_updI32 h1 x
    have h2 : 2 * 4 + 4 ≤ (updI32 bs 0 x).length := by omega
    refine ⟨updI32 (updI32 bs 0 x) 2 y, by rw [length_updI32 h2, hl1, hbl], fun l hl => ?_,
      readsInts32_updI32 (readsInts32_updI32 hR hnw' (by simp) x) (by omega) (by simp) y⟩
    have hl' : cellsIn p.blk p.off.toNat bs.length l := by rw [hbl]; exact hl
    exact storeCells_updI32 y h2 (Ptr.add_blk p _) ho (by rw [hl1]; exact hl')
      (storeCells_updI32 x h1 rfl (by simp) hl' rfl)
  · rintro o' s' hi' ⟨-, rfl, -⟩
    exact ⟨rfl, ⟨htop, by rw [hs]; rfl, rfl, ab_argMarked hs ht hp hid0 hu hid⟩, hW, hwf, hf⟩
  · rintro v o' s' hi' ⟨rfl, hr⟩ - hW'
    exact ⟨rfl, hW', hr⟩

/-! ### `set_ab`'s block at a concrete state

`ab_body` applies (`Applies`) inside `set_ab` at a concrete state: one writable global block of
three `int`s, one frame pushed, `set_ab`'s activation alone with nothing marked, the argument rooted
in it; the fields owned whatever they hold from `IntArrU`, the invariant `AI` from the activation's
shape. `abBlk`'s precondition with `Mem.Wf` and `NoArgFrag` holds there
too. -/

/-- One writable global block of three `int`s, aligned to 4, one frame pushed. -/
def abMem : Mem := globalsMem [.ints 32 [0, 0, 0] 4] 1

/-- Inside `set_ab`: its activation (id 1, nothing marked) alone, the root flag set; the argument
is `ptP` (the block's start, rooted in activation 1). -/
def abS : St := { mem := abMem, active := [0], acts := [abAct 2 1 1 0], tagged := true }

theorem abS_top : TopFrameEmpty abS.mem := ⟨_, _, rfl, rfl⟩

theorem abS_inv : AI ptP [] abMem [] abS :=
  ⟨abS_top, rfl, rfl, ab_argMarked (mark := 2) (id := 1) (p := ptP) rfl rfl rfl (by decide) rfl rfl⟩

theorem abU : IntArrU abMem 32 4 4 ptP 3 :=
  IntArrU.of_intArrW (xs := [0, 0, 0]) (by decide +kernel)

/-- `ab_body`'s precondition at `abS`. -/
theorem ab_body_applies (call : CallTarget → M Ret) :
    Applies (ab_body (w := Who.main) ptP 5 7 [] abMem (by decide +kernel) (by decide)
      (fun l => abMem.contents[l]?) call) abS :=
  fun _ _ => ⟨globalsMem_wf _ _, own_mono (fun _ h => ⟨abS_inv, h⟩)
    (own_ownOutG_of_intArrU abU (by decide))⟩

/-- `abBlk`'s precondition (the original's, with `Mem.Wf` and `NoArgFrag`) at `abS`. -/
example : (IntArrW abS.mem 32 4 4 ptP [0, 0, 0] ∧ TopFrameEmpty abS.mem) ∧ abS.tagged = true ∧
    abS.acts = abAct 2 1 ptP.blk ptP.off.toNat :: [] ∧ abS.mem.Wf ∧
    Own.NoArgFrag (Own.storedBytes abS.mem ptP 12) :=
  ⟨⟨by decide +kernel, abS_top⟩, rfl, rfl, globalsMem_wf _ _, by decide +kernel⟩

/-! ## Loads through a global

Clang's default `-O1` output of `struct P { int hdr; int data[8]; } gp; int get_hdr(void) { return
gp.hdr; } int get3(void) { return gp.data[3]; }` (Clang 23.1.3, default `-O1`): the loads
go straight through `@gp` and through the constant `getelementptr inbounds nuw (i8, ptr @gp, i64
16)`, under `memory(read, argmem: none)`. Their effect check is `EffectConst`
(`Spec.checkInstEffect_load_const`): the constant runs to a pointer whose read passes. `get_hdr`'s
block is walked in body mode over the global's bytes owned (`hdr_blk`, `hdr_body`) and applies at a
concrete state (`hdr_body_applies`). -/

ll_def gMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
%struct.P = type { i32, [8 x i32] }
@gp = dso_local global %struct.P zeroinitializer, align 4
define dso_local i32 @get_hdr() local_unnamed_addr #4 {
entry:
  %0 = load i32, ptr @gp, align 4
  ret i32 %0
}
attributes #4 = { mustprogress nofree norecurse nosync nounwind willreturn memory(read, argmem: none, inaccessiblemem: none, target_mem: none) uwtable }
"

/-- `memory(read, argmem: none, inaccessiblemem: none)` (`get_hdr`). -/
def readNoArg : MemEffects :=
  { argmem := .none, inaccessiblemem := .none, errnomem := .read, other := .read }

/-- Inside a `memory(read, argmem: none)` function (`get_hdr`) entered from `s0`. -/
def hdrS : St := stOf (enter (o1Attrs readNoArg) [] [] s0)

-- A read through a pointer with no root (a global's address) passes and masks nothing; a write
-- through it is UB; and the fast path is off (`StG.accessFree`, what `Spec.checkInstEffect_load`
-- asked for a constant operand), as after any rooting call.
#guard quiet hdrS (ptrTo 1) 4 false && hdrS.passesPtr (ptrTo 1) false
#guard isUB (check hdrS (ptrTo 1) 4 true) && !hdrS.accessFree

/-- `get_hdr`'s activation (no parameter). -/
def gAct (mark id : Nat) : Act := { (gMod.f0.attrs).act mark with id := id }

section HdrBody
open MProp

/-- **The state facts of `get_hdr`'s block**: the table's entry of `@gp`, the frame owning no
block, `get_hdr`'s activation on top of `rest`, the blocks of a snapshot `m₀`, and the global's
first `int`: its access guard and its bytes `bs` read as `v`. -/
def HdrSt (gp : Ptr) (mark id : Nat) (rest : List Act) (m₀ : Mem) (bs : List Byte) (v : BitVec 32)
    (s : St) : Prop :=
  (s.addrs.globals[0]? = some gp ∧ s.addrs.errno = none) ∧ TopFrameEmpty s.mem ∧
    s.acts = gAct mark id :: rest ∧
    (globOf s.mem).blocks = (globOf m₀).blocks ∧ AccessOK (globOf s.mem) gp 4 4 .read ∧
    ReadsInts 32 (globOf s.mem) gp bs [v] ∧ gp.off.toNat + bs.length < 2 ^ 64

/-- A global's address in the body view's shape: `ltripleL_const_global`, no atom touched. -/
theorem body_const_global (g : Nat) (p : Ptr) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → s.addrs.globals[g]? = some p) (D : DivPost Event) (F : LProp) :
    LTriple stL (Const.eval (.global g) : M Val) (fun _ s _ r => (Φ s ∧ True) ∧ F r)
      (fun v _ s _ r => (v = .ptr (.val p) ∧ Φ s) ∧ F r) (fun _ _ _ _ => False) D :=
  (ltripleL_const_global g p Φ hΦ F _ D).conseq (fun _ _ _ _ h => ⟨h.1.1, h.2⟩)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- The load of the first `int` of an owned array, in the body view's shape
(`ltripleL_loadInt_ownArr` at element 0). -/
theorem body_loadInt32_head {q : Ptr} {π : Perm} {bs : List Byte} {x : BitVec 32} (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → AccessOK (globOf s.mem) q 4 4 .read ∧ ReadsInts 32 (globOf s.mem) q bs [x] ∧
      q.off.toNat + bs.length < 2 ^ 64) (D : DivPost Event) (F : LProp) :
    LTriple stL (loadInt 32 (.val q) 4) (fun _ s _ r => (Φ s ∧ True) ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => (v = .int 32 (.val x) ∧ Φ s) ∧ (ownArr q π bs ∗ F) r)
      (fun _ _ _ _ => False) D := by
  have h := ltripleL_loadInt_ownArr (wd := 32) (by decide) (q := q) (π := π) (bs := bs)
    (xs := [x]) (i := 0) (a := 4) (by simp) Φ
    (fun s hs => by simpa [Ptr.add_zero] using hΦ s hs) F (fun _ _ _ _ => False) D
  simp only [Nat.zero_mul, Ptr.add_zero] at h
  exact h.conseq (fun _ _ _ _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ _ _ ⟨hv, hΦ, hr⟩ => ⟨⟨hv, hΦ⟩, hr⟩)
    (fun _ _ _ _ h => h)

/-- The `ret`'s frame pop of a block entered from any state, in the body view's shape
(`ltripleL_popFrame_tail`): the activations below the top one after it, the blocks kept. -/
theorem body_popFrame_tail (m₀ : Mem) (rest : List Act) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → TopFrameEmpty s.mem ∧ s.acts.tail = rest ∧
      (globOf s.mem).blocks = (globOf m₀).blocks) (D : DivPost Event) (F : LProp) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ r => (Φ s ∧ True) ∧ F r)
      (fun v _ s _ r => (v = () ∧ (s.acts = rest ∧ (globOf s.mem).blocks = (globOf m₀).blocks)) ∧
        F r) (fun _ _ _ _ => False) D :=
  (ltripleL_popFrame_tail m₀ rest Φ hΦ F _ D).conseq (fun _ _ _ _ h => ⟨h.1.1, h.2⟩)
    (fun _ _ _ _ _ ⟨hk, hF⟩ => ⟨⟨rfl, hk⟩, hF⟩) (fun _ _ _ _ h => h)

/-- The measure: one block. -/
def μH (_ : Label × Env) : Nat := 0

section
variable [Who]

/-- The cut map of `get_hdr`: the entry only, the body's state over the global's first `int`. -/
abbrev cutH (gp : Ptr) (mark id : Nat) (rest : List Act) (m₀ : Mem) (π : Perm) (bs : List Byte)
    (v : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[]) ∧ Body stL R [ownArr gp π bs] (HdrSt gp mark id rest m₀ bs v) s

/-- **`get_hdr`'s block in body mode**, at the frame `R`, over the global's first `int` owned at
`π` (`ownArr gp π bs`): it returns that `int`, the activations below `get_hdr`'s left, the blocks
kept; no UB. -/
abbrev BBH (gp : Ptr) (mark id : Nat) (rest : List Act) (m₀ : Mem) (π : Perm) (bs : List Byte)
    (v : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : Prop :=
  ⦃fun _ s _ => Body stL R [ownArr gp π bs] (HdrSt gp mark id rest m₀ bs v) s⦄
    fnBody {} gMod call 0 gMod.f0 (0, #[])
  ⦃fun r _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun res =>
      (r = .ret (.int 32 (.val v)) ∧ (s.acts = rest ∧ (globOf s.mem).blocks = (globOf m₀).blocks)) ∧
        ownArr gp π bs res) (stL.get s);
    (fun j' => ⌜μH j' < μH (0, #[])⌝ ⊓ cutH gp mark id rest m₀ π bs v R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

/-- **`get_hdr`'s block, walked by `llvm_bwalk`**: a load straight through the global `@gp` under
`memory(read, argmem: none)`. The effect check is the constant operand's (`Spec.checkInstEffect_load_const`,
its VC `EffectConst`): the global's address, untagged, passes the activation's right `read`
(`St.passesPtr_untaggedTop`), whatever roots the run holds (the fast path is off under
`memory(read)`); the address by the table's entry (`body_const_global`), the load from the owned
bytes (`body_loadInt32_head`), the frame pop leaving `rest` (`body_popFrame_tail`). -/
theorem hdr_blk (gp : Ptr) (v : BitVec 32) (mark id : Nat) (rest : List Act) (m₀ : Mem)
    (π : Perm) (bs : List Byte) (hgt : gp.tags = []) (hu : rest.all Act.lax = true)
    (call : CallTarget → M Ret) (R : LProp) : BBH gp mark id rest m₀ π bs v call R := by
  llvm_bwalk [Spec.checkInstEffect_load_const,
    LTriple.bodySpec0 (body_const_global 0 gp (HdrSt gp mark id rest m₀ bs v) (fun _ h => h.1.1)
      DivPost.total) R [ownArr gp π bs],
    LTriple.bodySpecAtLit (body_loadInt32_head (π := π) (HdrSt gp mark id rest m₀ bs v)
      (fun _ h => h.2.2.2.2) DivPost.total) R [ownArr gp π bs] [ownArr gp π bs] [] [] rfl rfl,
    LTriple.bodySpec0 (body_popFrame_tail m₀ rest (HdrSt gp mark id rest m₀ bs v)
      (fun _ h => ⟨h.2.1, by rw [h.2.2.1]; rfl, h.2.2.2.1⟩) DivPost.total) R [ownArr gp π bs]]
  all_goals rename_i hb
  case vc1 =>
    obtain ⟨⟨hg, hnone⟩, -, hs, -⟩ := hb.facts
    exact EffectConst.global hg
      (St.passesPtr_untaggedTop hs hgt (by simpa [St.untaggedFree_eq] using hu) rfl
        (StG.errnoAt_of_none hnone))
  case vc2 => exact hb.toPost1 rfl

/-- **`get_hdr`'s body over owned memory**, entered from any state where `HdrSt` holds: it returns
the global's first `int`, the activations below `get_hdr`'s left, the blocks kept, the bytes given
back; no UB, no divergence. -/
theorem hdr_body (gp : Ptr) (v : BitVec 32) (mark id : Nat) (rest : List Act) (m₀ : Mem)
    (π : Perm) (bs : List Byte) (hgt : gp.tags = []) (hu : rest.all Act.lax = true)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} gMod call 0 gMod.f0) (0, #[]))
      (fun _ s _ r => HdrSt gp mark id rest m₀ bs v s ∧ ownArr gp π bs r)
      (fun r _ s _ res => (r = .ret (.int 32 (.val v)) ∧
        (s.acts = rest ∧ (globOf s.mem).blocks = (globOf m₀).blocks)) ∧ ownArr gp π bs res)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cutH gp mark id rest m₀ π bs v) μH _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (hdr_blk gp v mark id rest m₀ π bs hgt hu call R).le_wp o s hi hb

/-! ### `get_hdr`'s block at a concrete state

`hdr_body` applies inside `get_hdr` at a concrete state: one writable global block holding the
`int` `7`, its start as global `0`'s address, one frame pushed, `get_hdr`'s activation alone; the
block's bytes owned in full. -/

/-- One writable global block holding the bytes of `7`, aligned to 4, one frame pushed. -/
def hdrMem : Mem := globalsMem [{ size := 4, align := 4, bytes := intBytes 32 [7#32] }] 1

/-- Inside `get_hdr`: its activation (id 1, mark 2) alone, the root flag set, the global's address
in the table. -/
def hdrIn : St :=
  { mem := hdrMem, addrs := { globals := #[gptr 0] }, active := [0], acts := [gAct 2 1],
    tagged := true }

theorem hdrIn_st : HdrSt (gptr 0) 2 1 [] hdrMem (intBytes 32 [7#32]) 7#32 hdrIn :=
  ⟨⟨rfl, rfl⟩, ⟨_, _, rfl, rfl⟩, rfl, (rfl : (globOf hdrMem).blocks = _), by decide +kernel,
    readsInts_intBytes (by decide) _ _ _ (by decide), by decide⟩

/-- **`hdr_body`'s precondition holds at `hdrIn`**: it returns `7` there. -/
theorem hdr_body_applies (call : CallTarget → M Ret) :
    Applies (hdr_body (w := Who.main) (gptr 0) 7#32 2 1 [] hdrMem Perm.full (intBytes 32 [7#32])
      rfl rfl call) hdrIn :=
  fun _ _ => ⟨(globalsMem_wf _ _ : hdrMem.Wf), own_pure_and hdrIn_st (own_ownArr_of_holds (by decide +kernel))⟩

end HdrBody

/-- **The effect VC of a load through a constant `getelementptr` into the global** (`get3`'s
`gp.data[3]`): the constant runs to `gp.add 16` (`Const.run_gep_global`, `Room` for 16 bytes), and
its read passes `get_hdr`'s activation (both functions have the same attributes). -/
example (gp : Ptr) (s : St) (o : Orc) (mark id : Nat) (rest : List Act) (hgt : gp.tags = [])
    (hu : rest.all Act.lax = true) (hs : s.acts = gAct mark id :: rest)
    (hg : s.addrs.globals[0]? = some gp) (hr : Room s.mem gp 16) (hen : s.errnoAt gp.blk = false) :
    EffectConst (.gep { inbounds := true, nuw := true } (.int 8) (.global 0) [.int 64 16#64]) o s
      false :=
  Or.inr ⟨_, Const.run_gep_global rfl hg hr,
    St.passesPtr_untaggedTop hs hgt (by simpa [St.untaggedFree_eq] using hu) rfl⟩

end LLVM2Lean.Tests.IR.Logic.O1Effects
