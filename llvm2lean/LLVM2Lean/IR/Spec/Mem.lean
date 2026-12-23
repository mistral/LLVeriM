import LLVM2Lean.IR.Spec.Inst
import LLVM2Lean.IR.Spec.Block
import LLVM2Lean.IR.Sem.MemWf

/-!
# Memory-law corollaries for discharging VCs

(docs: memory, "Memory laws for proofs"; program logic, "Memory corollaries")

`vcgen` leaves a memory operation's success and failure as hypotheses on `Mem` functions
(`alloca … = .ok (p, m')`, `m'.store … = .error e`, …), which the memory laws
(`IR/Memory/Laws.lean`) decide.

Code with pointer arguments (benchmark B2):

* `Ptr.add`, `Room`: a pointer advanced by `d` bytes, and room for them in its block;
  `Spec.gep_val64`, the spec of a one-index `getelementptr` on a pointer with provenance;
* `IntArr`/`IntArrW`: an integer array as loads see it (readable; writable), with
  `IntArr.load_eq` (the load VC), `IntArrW.store_ok` and `IntArrW.store` (the store VCs: the store
  succeeds, and the array has the new element), `IntArr.congr` (the frame: anything that keeps the
  blocks and contents keeps the array);
* `TopFrameEmpty`, `popFrame_of_empty`: a function without `alloca` or `llvm.stacksave` returns
  without touching memory (in `IR/Sem/MemWf.lean`, which this module imports, so that CallKept
  reads them without this logic);
* the effect check of accesses through pointers with "based on" roots (Clang's default `-O1`
  attributes): `EffectOK`, `EffectNoted`, `EffectMarked`, `EffectRead` and their `vcgen` specs,
  with the exemption of a function's own `alloca`s and of constants read (`StG.passesPtr`,
  `EffectOK.stack`, `EffectOK.const`), accesses through a constant pointer operand
  (`EffectConst`), the full verdict `Spec.checkInstEffect_load_top`/`_store_top`, the facts a cut
  map carries for accesses through a rooted parameter (`ArgPass`, `ArgNote`; `ArgPassR`,
  `ArgNoteR`, `ArgMark` under any caller and for an `initializes` out-parameter, `ArgMarked` for
  its marked bytes), loads under a mask (`Spec.exec_load_int_ur`), and the return of an
  out-parameter's activation (`ParamShadow.finalize_of_covered`);
* the same under exact `noalias` (`SemCfg.noaliasExact`), where an access updates the `noalias`
  parameters' ledgers: `EffectNA` and its `vcgen` specs, the cut-map fact `ArgNA`, and the ledger's
  laws (`naAccess_within`) (the last section).
-/


open Lean Elab Tactic in
/-- `errno_free`'s search through the hypotheses: a relation between states that keeps the `errno`
object (`St.GlobKept`, `St.GlobAbove`, `St.Kept`, `InCall` and those that extend them) gives it by
its field `errno`, alone or composed with another's. -/
elab "errno_hyp" : tactic => withMainContext do
  let hs := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail || d.userName.hasMacroScopes then acc
    else acc.push (mkIdent d.userName)
  for h in hs do
    for stx in [← `(tactic| exact ($h).errno), ← `(tactic| exact ($h).errno.symm),
        ← `(tactic| exact LLVM2Lean.IR.StG.errnoAt_of_none ($h).errno)] do
      try
        withoutRecover <| evalTactic stx
        return
      catch _ => pure ()
  for h₁ in hs do
    for h₂ in hs do
      try
        withoutRecover <| evalTactic (← `(tactic| exact (($h₂).errno).trans (($h₁).errno)))
        return
      catch _ => pure ()
  throwError "errno_hyp: no hypothesis keeps the errno object"

/-- Closes the side condition that a block is not the running thread's `errno` object, or that
a step kept the object (`StG.errnoAt`, `Addrs.errno`): `rfl` on a state with none or one a step
left as it was, `decide`, a hypothesis, a stack block's record (`St.errnoAt_of_stack`), a state
without the object (`StG.errnoAt_of_none`), or a relation that keeps it (`errno_hyp`). -/
macro "errno_free" : tactic =>
  `(tactic| first
    | rfl
    | decide
    | assumption
    | exact LLVM2Lean.IR.St.errnoAt_of_stack (by assumption) (by assumption)
    | exact LLVM2Lean.IR.StG.errnoAt_of_none (by assumption)
    | errno_hyp)

namespace LLVM2Lean.IR.Logic
open FVM

open LLVM2Lean.IR

section
variable {w : Who}

theorem charge_none (n : Nat) (m : Mem) :
    m.charge none n = .ok { m with used := m.used + n, peak := max m.peak (m.used + n) } := by
  simp [Mem.charge]

/-- The frame pop drops the innermost frame. -/
theorem popFrame_frames {m m' : Mem} (h : m.popFrame = .ok m') : m'.frames = m.frames.tail := by
  unfold Mem.popFrame at h
  split at h
  · cases h
  · cases h; simp_all

end

end LLVM2Lean.IR.Logic

/-! ## Pointers into a block, `getelementptr` with one index -/

namespace LLVM2Lean.IR

open LLVM2Lean FVM Std.WP Lean.Order

section
variable [Who]

/-- `p` advanced by `d` bytes, modulo 2⁶⁴: a `getelementptr`'s result on a pointer with
provenance. -/
def Ptr.add (p : Ptr) (d : Nat) : Ptr := { p with off := p.off + BitVec.ofNat 64 d }

end

section
variable {w : Who}

@[simp] theorem Ptr.add_blk (p : Ptr) (d : Nat) : (p.add d).blk = p.blk := rfl

theorem Ptr.add_zero (p : Ptr) : p.add 0 = p := by simp [Ptr.add]

theorem Ptr.add_add (p : Ptr) (d e : Nat) : (p.add d).add e = p.add (d + e) := by
  simp only [Ptr.add, Ptr.mk.injEq, true_and, and_true]
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- Without wrapping, the offset of `p.add d` is the sum. -/
theorem Ptr.add_off_toNat (p : Ptr) {d : Nat} (h : p.off.toNat + d < 2 ^ 64) :
    (p.add d).off.toNat = p.off.toNat + d := by
  simp only [Ptr.add, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.add_mod_mod, Nat.mod_eq_of_lt h]

end

section
variable [Who]

/-- **Room for `d` bytes from `p` in its block**: the block exists and is not the null block, and
`p`'s offset plus `d` is at most its size and below 2⁶³ (no signed offset overflows). The
precondition of a `getelementptr inbounds`/`nuw`/`nusw` to `p + d`. -/
def Room (m : Mem) (p : Ptr) (d : Nat) : Prop :=
  p.blk ≠ 0 ∧ ∃ k, m.meta? p.blk = some k ∧ p.off.toNat + d ≤ k.size ∧ p.off.toNat + d < 2 ^ 63

end

section
variable {w : Who}

theorem Room.mono {m : Mem} {p : Ptr} {d e : Nat} (h : Room m p d) (he : e ≤ d) : Room m p e := by
  obtain ⟨h0, k, hk, h1, h2⟩ := h
  exact ⟨h0, k, hk, by omega, by omega⟩

/-- The block exists (what a pointer argument's entry check reads, `PtrArgOK.of_meta`). -/
theorem Room.blk_isSome {m : Mem} {p : Ptr} {d : Nat} (h : Room m p d) :
    (m.meta? p.blk).isSome = true := by
  obtain ⟨-, k, hk, -⟩ := h; simp [hk]

/-- `Room` reads only the block metadata. -/
theorem Room.congr {m m' : Mem} {p : Ptr} {d : Nat} (h : Room m p d) (hb : m'.blocks = m.blocks) :
    Room m' p d := by
  obtain ⟨h0, k, hk, h1, h2⟩ := h
  exact ⟨h0, k, by simpa [Mem.meta?, hb] using hk, h1, h2⟩

end
namespace Logic

section
variable {w : Who}

theorem idx64_64 (i : BitVec 64) (sz : Nat) (h : i.toNat * sz < 2 ^ 63) :
    (idx64 i).1 * (sz : Int) = ((i.toNat * sz : Nat) : Int) ∧
    ((idx64 i).1 % 2 ^ 64) * (sz : Int) = ((i.toNat * sz : Nat) : Int) ∧
    (idx64 i).2.1 = true ∧ (idx64 i).2.2 = true := by
  have hlt := BitVec.toInt_lt (x := i)
  have hge := BitVec.le_toInt (x := i)
  have hn := i.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos sz with hs | hs
    · subst hs; simp
    · have : i.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hs) h
      simp only [idx64, BitVec.signExtend_eq]
      rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
      push_cast; rfl
  · rcases Nat.eq_zero_or_pos sz with hs | hs
    · subst hs; simp
    · have : i.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hs) h
      simp only [idx64, BitVec.signExtend_eq]
      rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      push_cast; rfl
  · simp only [idx64, inI64]; simp; omega
  · simp [idx64]; omega

theorem gepTerms_one (t : Ty) (x : Int) : (gepTerms t [x] : M (List Int)) = pure [x * t.allocSize] := by
  simp [gepTerms, gepWalk]

theorem wp_blockSize_bind {α : Type} (b : BlockId) (f : Option Nat → M α)
    (Q : α → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc) (s : St)
    (h : List Event) :
    wp (blockSize? b >>= f) Q E o s h = wp (f ((s.mem.meta? b).map (·.size))) Q E o s h := by
  simp only [blockSize?, access_mem, memAccess_fixedOf, memRead, liftExcept_ok, getMem_mem,
    bind_assoc, pure_bind, Mem.fixedOf_map_size]
  exact M.wp_get_bind _ Q E o s h

theorem ofInt_add (p : Ptr) (d : Nat) :
    ({ p with off := BitVec.ofInt 64 (↑p.off.toNat + ↑d) } : Ptr) = p.add d := by
  simp only [Ptr.add]
  congr 1
  rw [show ((p.off.toNat : Int) + (d : Int)) = ((p.off.toNat + d : Nat) : Int) by push_cast; rfl,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

/-- `getelementptr` with one defined 64-bit index `i` on a pointer with provenance, under `Room`
for its `i · allocSize` bytes: `p.add (i · allocSize)`, whatever the flags. -/
theorem wp_gep_val64 (fl : GepFlags) (t : Ty) (p : Ptr) (i : BitVec 64) {as : AddrSpace}
    (Q : PPtr → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc) (s : St)
    (h : List Event) (hr : Room s.mem p (i.toNat * t.allocSize))
    (hq : Q (.val (p.add (i.toNat * t.allocSize))) o s h) :
    wp (gep fl t (.val p) [⟨64, .val i⟩] as) Q E o s h := by
  obtain ⟨h0, k, hk, hle, hlt⟩ := hr
  obtain ⟨hI, hU, h1, h2⟩ := idx64_64 i t.allocSize (by omega)
  unfold gep
  simp only [List.mapM_cons, List.mapM_nil]
  simp only [show (do let a ← some (idx64 i); let b ← (pure [] : Option _); pure (a :: b) :
    Option _) = some [idx64 i] from rfl]
  simp only [List.all_cons, List.all_nil, h1, h2, Bool.and_true, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, gepTerms_one, pure_bind, hI, hU]
  have hno : gepNoOverflow fl [((i.toNat * t.allocSize : Nat) : Int)]
      [((i.toNat * t.allocSize : Nat) : Int)] = true := by
    simp [gepNoOverflow, partialSums, inI64, inU64]; omega
  have hps : partialSums [((i.toNat * t.allocSize : Nat) : Int)] =
      [((i.toNat * t.allocSize : Nat) : Int)] := by
    simp [partialSums]
  simp only [hno, hps, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, h0,
    List.foldl_cons, List.foldl_nil, Int.zero_add, ofInt_add]
  split
  · rw [M.wp_pure]; exact hq
  · rw [wp_blockSize_bind, hk]
    simp only [Option.map_some, List.all_cons, List.all_nil, Bool.and_true]
    have c1 : (decide (0 ≤ (p.off.toNat : Int)) && decide ((p.off.toNat : Int) ≤ (k.size : Int))) =
        true := by
      simp; omega
    have c2 : (decide (0 ≤ (p.off.toNat : Int) + ((i.toNat * t.allocSize : Nat) : Int)) &&
        decide ((p.off.toNat : Int) + ((i.toNat * t.allocSize : Nat) : Int) ≤ (k.size : Int))) =
          true := by
      simp; omega
    simp only [c1, c2, Bool.or_true, Bool.and_self, ↓reduceIte]
    rw [M.wp_pure]; exact hq

/-- `getelementptr` into an array type with the indices `0, i` (defined, 64-bit) on a pointer with
provenance, under `Room` for its `i · allocSize` bytes: `p.add (i · allocSize)`, whatever the
flags. The first index is `0`, so its term and partial sum are `0` and the array's length does not
enter. -/
theorem wp_gep_arr_val64 (fl : GepFlags) (n : Nat) (t : Ty) (p : Ptr) (i : BitVec 64)
    {as : AddrSpace} (Q : PPtr → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc)
    (s : St) (h : List Event) (hr : Room s.mem p (i.toNat * t.allocSize))
    (hq : Q (.val (p.add (i.toNat * t.allocSize))) o s h) :
    wp (gep fl (.arr n t) (.val p) [⟨64, .val 0#64⟩, ⟨64, .val i⟩] as) Q E o s h := by
  obtain ⟨h0, k, hk, hle, hlt⟩ := hr
  obtain ⟨hI, hU, h1, h2⟩ := idx64_64 i t.allocSize (by omega)
  have z : idx64 (0#64) = (0, true, true) := by decide
  unfold gep
  simp only [List.mapM_cons, List.mapM_nil]
  simp only [z, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  simp only [List.all_cons, List.all_nil, h1, h2, Bool.and_true, Bool.not_true,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, gepTerms,
    gepWalk, pure_bind, hI, hU, Int.zero_mul, Int.zero_emod]
  have hno : gepNoOverflow fl [0, ((i.toNat * t.allocSize : Nat) : Int)]
      [0, ((i.toNat * t.allocSize : Nat) : Int)] = true := by
    simp [gepNoOverflow, partialSums, inI64, inU64]; omega
  have hps : partialSums [0, ((i.toNat * t.allocSize : Nat) : Int)] =
      [0, ((i.toNat * t.allocSize : Nat) : Int)] := by
    simp [partialSums]
  simp only [hno, hps, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, h0,
    List.foldl_cons, List.foldl_nil, Int.zero_add, Int.add_zero, ofInt_add]
  split
  · rw [M.wp_pure]; exact hq
  · rw [wp_blockSize_bind, hk]
    simp only [Option.map_some, List.all_cons, List.all_nil, Bool.and_true]
    have c1 : (decide (0 ≤ (p.off.toNat : Int)) && decide ((p.off.toNat : Int) ≤ (k.size : Int))) =
        true := by
      simp; omega
    have c2 : (decide (0 ≤ (p.off.toNat : Int) + 0) &&
        decide ((p.off.toNat : Int) + 0 ≤ (k.size : Int)) &&
        (decide (0 ≤ (p.off.toNat : Int) + ((i.toNat * t.allocSize : Nat) : Int)) &&
        decide ((p.off.toNat : Int) + ((i.toNat * t.allocSize : Nat) : Int) ≤ (k.size : Int)))) =
          true := by
      simp; omega
    simp only [c1, c2, Bool.or_true, Bool.and_self, ↓reduceIte]
    rw [M.wp_pure]; exact hq

end

end Logic

section
variable {w : Who}

/-- **`getelementptr` with one 64-bit index** (the B1 proofs needed it: `vcgen` stopped at the
indices' `Option.mapM` inside `gep`): on a pointer with provenance `p` and a defined index `i`, the
result is `p.add (i · allocSize)` for any flags, under `Room` for those bytes, a VC (what an
`inbounds`/`nuw` result needs to be defined). The common shape of array indexing (`gep inbounds nuw
T, ptr %a, i64 %i`) and of field access in Clang's canonical form (`gep inbounds nuw i8, ptr %p, i64
8`). -/
@[spec high] theorem Spec.gep_val64 (fl : GepFlags) (t : Ty) (p : Ptr) (i : BitVec 64)
    {as : AddrSpace} (Q : PPtr → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (gep fl t (.val p) [⟨64, .val i⟩] as)
      ((fun _ s _ => Room s.mem p (i.toNat * t.allocSize)) ⊓
        Q (.val (p.add (i.toNat * t.allocSize)))) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact Logic.wp_gep_val64 fl t p i Q E o s h hp.1 hp.2⟩

/-- **`getelementptr` into an array with indices `0, i`**: Clang's `-O0` form of `a[i]` on a local
array (`gep inbounds [1048 x i32], ptr %a, i64 0, i64 %i`), which `Spec.gep_val64` (one index)
does not match. On a pointer with provenance `p` and a defined index `i`, the result is
`p.add (i · allocSize)` of the element type for any flags, under `Room` for those bytes, a VC.
Ranked above `Spec.gep_arr_pval64`, which a symbolic index selects. -/
@[spec high + 1] theorem Spec.gep_arr_val64 (fl : GepFlags) (n : Nat) (t : Ty) (p : Ptr)
    (i : BitVec 64) {as : AddrSpace} (Q : PPtr → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (gep fl (.arr n t) (.val p) [⟨64, .val 0#64⟩, ⟨64, .val i⟩] as)
      ((fun _ s _ => Room s.mem p (i.toNat * t.allocSize)) ⊓
        Q (.val (p.add (i.toNat * t.allocSize)))) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact Logic.wp_gep_arr_val64 fl n t p i Q E o s h hp.1 hp.2⟩

/-- **`getelementptr` into an array with indices `0, x`, `x` any 64-bit value**: the index of
`a[i]` in a loop, read from memory and widened (`sext i32 %i to i64`), which `vcgen` keeps
symbolic. A defined index is `Spec.gep_arr_val64`'s case (its `Room` and result are the VC for
every value it may be); a poison index makes the result poison (`gep`). -/
@[spec high] theorem Spec.gep_arr_pval64 (fl : GepFlags) (n : Nat) (t : Ty) (p : Ptr)
    (x : PVal 64) {as : AddrSpace} (Q : PPtr → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (gep fl (.arr n t) (.val p) [⟨64, .val 0#64⟩, ⟨64, x⟩] as)
      ((fun o s h => ∀ i, x = .val i →
          Room s.mem p (i.toNat * t.allocSize) ∧ Q (.val (p.add (i.toNat * t.allocSize))) o s h) ⊓
        fun o s h => x = .poison → Q .poison o s h) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    obtain ⟨hv, hpz⟩ := hp
    cases x with
    | val i => exact Logic.wp_gep_arr_val64 fl n t p i Q E o s h (hv i rfl).1 (hv i rfl).2
    | poison =>
      unfold gep
      simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, Option.bind_none]
      rw [M.wp_pure]; exact hpz rfl⟩

/-- A load reads only the block metadata and the contents. -/
theorem Mem.load_congr {m m' : Mem} (hb : m'.blocks = m.blocks) (hc : m'.contents = m.contents)
    (t : Ty) (p : PPtr) (a : Nat) : m'.load t p a = m.load t p a := by
  obtain ⟨b, c, f, u, pk⟩ := m
  obtain ⟨b', c', f', u', pk'⟩ := m'
  simp only at hb hc; subst hb hc; rfl

end

/-! ## Integer arrays: a points-to as loads see it -/

section
variable [Who]

/-- **An integer array at `p`**: `xs.length` elements of type `iw`, one every `sz` bytes, each
loadable at alignment `al` with its value, and room for all of them in `p`'s block (`Room`, so that
every `getelementptr` to an element or one past the end is defined). Stated through `Mem.load`, so
that a loop's load VC (`∀ x, load … = .ok (.int w x) → …`) closes by `IntArr.load_eq`. -/
def IntArr (m : Mem) (w sz al : Nat) (p : Ptr) (xs : List (BitVec w)) : Prop :=
  Room m p (xs.length * sz) ∧
    ∀ i (h : i < xs.length), m.load (.int w) (.val (p.add (i * sz))) al = .ok (.int w (.val xs[i]))

/-- An integer array whose elements are also writable (`Mem.check` for a write succeeds). -/
def IntArrW (m : Mem) (w sz al : Nat) (p : Ptr) (xs : List (BitVec w)) : Prop :=
  IntArr m w sz al p xs ∧
    ∀ i < xs.length, ∃ k, m.check (p.add (i * sz)) (Ty.int w).storeSize al .write = .ok k

end

namespace IntArr
variable {w : Who}
variable {m : Mem} {w sz al : Nat} {p : Ptr} {xs : List (BitVec w)}

theorem room (h : IntArr m w sz al p xs) {i : Nat} (hi : i ≤ xs.length) : Room m p (i * sz) :=
  h.1.mono (Nat.mul_le_mul_right _ hi)

theorem load (h : IntArr m w sz al p xs) {i : Nat} (hi : i < xs.length) :
    m.load (.int w) (.val (p.add (i * sz))) al = .ok (.int w (.val xs[i])) := h.2 i hi

/-- The value a successful load of element `i` returned. -/
theorem load_eq (h : IntArr m w sz al p xs) {i : Nat} (hi : i < xs.length) {x : PVal w}
    (hl : m.load (.int w) (.val (p.add (i * sz))) al = .ok (.int w x)) : x = .val xs[i] := by
  rw [h.load hi] at hl; cases hl; rfl

theorem congr (h : IntArr m w sz al p xs) {m' : Mem} (hb : m'.blocks = m.blocks)
    (hc : m'.contents = m.contents) : IntArr m' w sz al p xs :=
  ⟨h.1.congr hb, fun i hi => by rw [Mem.load_congr hb hc]; exact h.2 i hi⟩

/-- **Frame of a store to another block**: the array is unchanged. -/
theorem store_other (h : IntArr m w sz al p xs) {m' : Mem} {t : Ty} {q : Ptr} {v : Val} {a : Nat}
    (hst : m.store t (.val q) v a = .ok m') (hb : q.blk ≠ p.blk) : IntArr m' w sz al p xs :=
  ⟨h.1.congr (Mem.store_meta hst).1, fun i hi => by
    rw [Mem.load_store_other_blk hst (by simpa using hb)]; exact h.2 i hi⟩

/-- The first element of a non-empty array, at `p` itself. -/
theorem load_head {x : BitVec w} {xs : List (BitVec w)} (h : IntArr m w sz al p (x :: xs)) :
    m.load (.int w) (.val p) al = .ok (.int w (.val x)) := by
  have := h.load (i := 0) (by simp)
  simpa [Ptr.add_zero, List.getElem_cons_zero] using this

end IntArr

namespace IntArrW
variable {w : Who}
variable {m : Mem} {w sz al : Nat} {p : Ptr} {xs : List (BitVec w)}

theorem congr (h : IntArrW m w sz al p xs) {m' : Mem} (hb : m'.blocks = m.blocks)
    (hc : m'.contents = m.contents) : IntArrW m' w sz al p xs :=
  ⟨h.1.congr hb hc, fun i hi => by
    obtain ⟨k, hk⟩ := h.2 i hi
    exact ⟨k, by
      rw [Mem.check_congr (m := m) (m' := m') _ _ _ (by simp [Mem.meta?, hb])
        (by simp [Mem.occupied, hb])]
      exact hk⟩⟩

/-- **A store into element `j` succeeds.** -/
theorem store_ok (h : IntArrW m w sz al p xs) (hw : 0 < w) {j : Nat} (hj : j < xs.length)
    (x : BitVec w) : ∃ m', m.store (.int w) (.val (p.add (j * sz))) (.int w (.val x)) al = .ok m' := by
  obtain ⟨k, hk⟩ := h.2 j hj
  refine ⟨m.writeBytes (p.add (j * sz)).blk (p.add (j * sz)).off.toNat
    (encode (.int w) (.int w (.val x))), ?_⟩
  simp only [Mem.store, Mem.deref, bind, Except.bind, Ty.storable, hw, decide_true, Ty.admits,
    beq_self_eq_true, hk]
  rfl

theorem off_add (h : IntArr m w sz al p xs) {i : Nat} (hi : i ≤ xs.length) :
    (p.add (i * sz)).off.toNat = p.off.toNat + i * sz := by
  obtain ⟨-, k, -, -, h2⟩ := h.1
  apply Ptr.add_off_toNat
  have : i * sz ≤ xs.length * sz := Nat.mul_le_mul_right _ hi
  omega

/-- **A store into element `j`** gives the array with `x` at `j`, still writable. -/
theorem store (h : IntArrW m w sz al p xs) (hsz : (Ty.int w).storeSize ≤ sz) {j : Nat}
    (hj : j < xs.length) {x : BitVec w} {m' : Mem}
    (hst : m.store (.int w) (.val (p.add (j * sz))) (.int w (.val x)) al = .ok m') :
    IntArrW m' w sz al p (xs.set j x) := by
  obtain ⟨hb, -⟩ := Mem.store_meta hst
  obtain ⟨q, k, hq, -, -, hck, rfl⟩ := Mem.store_eq_ok hst
  cases hq
  refine ⟨⟨by simpa using h.1.1.congr hb, fun i hi => ?_⟩, fun i hi => ?_⟩
  · simp only [List.length_set] at hi
    by_cases hij : i = j
    · subst hij
      rw [List.getElem_set_self]
      exact Mem.load_store_same hst
    · rw [List.getElem_set_ne (Ne.symm hij)]
      rw [Mem.load_store_disjoint hst ?_]
      · exact h.1.load hi
      · have hoj := off_add h.1 (Nat.le_of_lt hj)
        have hoi := off_add h.1 (Nat.le_of_lt hi)
        right
        rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
        · have : (i + 1) * sz ≤ j * sz := Nat.mul_le_mul_right _ hlt
          rw [Nat.succ_mul] at this
          right; omega
        · have : (j + 1) * sz ≤ i * sz := Nat.mul_le_mul_right _ hlt
          rw [Nat.succ_mul] at this
          left; omega
  · simp only [List.length_set] at hi
    obtain ⟨k', hk'⟩ := h.2 i hi
    exact ⟨k', by rw [Mem.check_writeBytes]; exact hk'⟩

/-- **Frame of a store to another block**: the array is unchanged and writable. -/
theorem store_other (h : IntArrW m w sz al p xs) {m' : Mem} {t : Ty} {q : Ptr} {v : Val} {a : Nat}
    (hst : m.store t (.val q) v a = .ok m') (hb : q.blk ≠ p.blk) : IntArrW m' w sz al p xs := by
  refine ⟨h.1.store_other hst hb, fun i hi => ?_⟩
  obtain ⟨k, hk⟩ := h.2 i hi
  obtain ⟨q', k', hq, -, -, -, rfl⟩ := Mem.store_eq_ok hst
  exact ⟨k, by rw [Mem.check_writeBytes]; exact hk⟩
end IntArrW

section PtrLoads
variable (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event)

/-! ### Pointer loads and comparisons with `null` (linked structures) -/

section
variable [Who]

/-- A load of a pointer, named so that `vcgen` keys its spec on it (`Spec.loadPtrM`). -/
def loadPtr (q : PPtr) (a : Nat) : M Val := memRead (·.loadU .ptr q a)

end

section
variable {w : Who}

/-- A successful pointer load is a pointer (`decode` at `.ptr`). -/
theorem load_ptr_ok {m : Mem} {q : PPtr} {a : Nat} {v : Val}
    (h : m.load .ptr q a = .ok v) : ∃ p, v = .ptr p := by
  unfold Mem.load at h
  cases hd : Mem.deref q Ty.ptr.storeSize a with
  | error e => rw [hd] at h; cases h
  | ok q' =>
    cases hc : m.check q' Ty.ptr.storeSize a .read with
    | error e =>
      simp only [hd, hc, bind, Except.bind] at h
      split at h <;> simp_all [throw, throwThe, MonadExceptOf.throw]
    | ok k =>
      simp only [hd, hc, bind, Except.bind] at h
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        exact ⟨_, h.symm⟩
      · simp_all [throw, throwThe, MonadExceptOf.throw]

/-- A successful pointer load with its refusal is a pointer (`load_ptr_ok`, `Mem.load_of_loadU`). -/
theorem loadU_ptr_ok {m : Mem} {q : PPtr} {a : Nat} {v : Val}
    (h : m.loadU .ptr q a = .ok v) : ∃ p, v = .ptr p :=
  load_ptr_ok (Mem.load_of_loadU h)

/-- **A pointer load** (`load ptr`): for every pointer the memory's `Mem.loadU` returns, the
continuation; on failure, its outcome (as `Spec.loadIntM`). -/
@[spec] theorem Spec.loadPtrM (q : PPtr) (a : Nat) :
    Triple (loadPtr q a)
      ((fun o s h => ∀ p, s.mem.loadU .ptr q a = .ok (.ptr p) → Q (.ptr p) o s h) ⊓
        (fun _ s h => ∀ e, s.mem.loadU .ptr q a = .error e → E.1 e s h)) Q E := by
  refine ⟨fun o s h hp => ?_⟩
  simp only [meet_apply_3] at hp
  refine (Spec.memReadM E _ Q).le_wp o s h ?_
  show wp (liftExcept (s.mem.loadU .ptr q a)) Q E o s h
  cases hl : s.mem.loadU .ptr q a with
  | ok v =>
    obtain ⟨p, rfl⟩ := loadU_ptr_ok hl
    rw [liftExcept_ok, M.wp_pure]; exact hp.1 p hl
  | error e =>
    rw [liftExcept_error, M.wp_throw]; exact hp.2 e hl

/-- **`load ptr`** (not volatile): the pointer load, then the value metadata. -/
@[spec high] theorem Spec.exec_load_ptr {tgt : Target} (ρ : Env) (p : Opd) (al : Nat) (md : ValMd)
    {fp : FpCfg} :
    Triple (Inst.exec ρ (.load .ptr p al false md) [] fp (tgt := tgt))
      (wp (do
        let r ← (← (← p.eval ρ).asPtr).resolveR Ty.ptr.storeSize (alignOr .ptr al)
        let v ← loadPtr r.1 r.2
        md.apply v) Q E) Q E :=
  triple_of_eq (by simp [Inst.exec, loadPtr, show Ty.ptr.readsAddrBits = false from rfl]) Q E

/-- Load metadata with no `!nonnull`/`!align`/`!range` on a pointer whose address is known: the
pointer (a pointer into a block that does not exist would read as poison). -/
theorem ValMd.apply_ptr (nu : Bool) (q : PPtr) (o : Orc) (s : St) (h : List Event)
    (hq : (q.addr? s.mem).isSome = true) (hQ : Q (.ptr q) o s h) :
    wp (ValMd.apply ⟨none, false, nu, none, none⟩ (.ptr q)) Q E o s h := by
  simp only [ValMd.apply, Val.noFPClass_none, ValMd.applyLeaf_ptr_mem, getMem_mem, bind_assoc, pure_bind]
  rw [M.wp_get_bind]
  obtain ⟨ad, had⟩ := Option.isSome_iff_exists.mp hq
  have hnp : (Val.ptr q).hasPoison = false := by
    cases q <;> simp_all [Val.hasPoison]
  simp only [had, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.all_none, Bool.not_true,
    pure_bind, hnp, Bool.and_false]
  rw [M.wp_pure]; exact hQ

/-- **A loaded pointer's metadata**: the pointer, its address known (a VC). -/
@[spec] theorem Spec.valMd_apply_ptr (nu : Bool) (q : PPtr) :
    Triple (ValMd.apply ⟨none, false, nu, none, none⟩ (.ptr q))
      ((fun _ s _ => (q.addr? s.mem).isSome = true) ⊓ Q (.ptr q)) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact ValMd.apply_ptr Q E nu q o s h hp.1 hp.2⟩

end

section
variable [Who]

/-- The null block is at address 0 and is neither `unnamed_addr` nor a label address: what a
comparison with `null` reads (`Mem.empty` has it; no step changes block 0). -/
def NullBlk (m : Mem) : Prop :=
  ∃ k, m.meta? 0 = some k ∧ k.addr = 0 ∧ k.unnamed = false ∧ k.label = false

end

/-- **A comparison of `q` with `null` reads nothing a `captures` keeps private**: no live
activation forbids capturing whether `q`'s address is null (`StG.addrCaptureBarredAt` at
`isNull`; `null` carries no root). The VC of a comparison with `null` (`StG.cmpRefused`), stated
by `q`'s roots: exactly what the step checks when nothing is known of `q`'s block (`.cmp` takes
any fixed fields `kq`), so the weakest VC `.cmp` can take. The step asks less of a pointer inside
its block, which reads nothing there whatever its roots (`cmpCapture`, `PPtr.inBlock`;
`NullCmpFree.cmp_inBlock`). The VC leaves that exemption out because it depends on `q`'s offset and
its block's size, which the transport lemmas cannot carry: `NullCmpFree.of_sub` gives the VC to
every pointer with `q`'s roots, `q` moved past its block's end included, whose comparison the step
refuses. -/
def NullCmpFree (s : St) (q : PPtr) : Prop :=
  ∀ r, q = .val r → s.addrCaptureBarredAt .isNull r = false

/-- `null` itself has no root. -/
theorem NullCmpFree.null (s : St) : NullCmpFree s (.val Ptr.null) := by
  intro r h; cases h; rfl

/-- A pointer without roots, or without provenance, is compared with `null` freely. -/
theorem NullCmpFree.of_nil (s : St) (b : BlockId) (off : BitVec 64) :
    NullCmpFree s (.val ⟨b, off, []⟩) := by
  intro r h; cases h; rfl

/-- In a comparison at `St`, no operand carries the root of an activation the step does not see
(`StG.addrUnseen_mem`): only a copy of an ended call's pointer is refused (`StG.cmpEnded`, never
in a comparison with null, `StG.cmpEnded_null`). -/
@[simp] theorem StG.cmpUnseen_mem (s : St) (p : ICmpPred) (ss : Bool) (ka kb : Option Fixed)
    (a b : PPtr) : s.cmpUnseen p ss ka kb a b = s.cmpEnded a b := by
  cases a <;> cases b <;> simp [StG.cmpUnseen]

/-- `NullCmpFree` passes the comparison of `q` with `null` (`StG.cmpRefused`), whatever the fixed
fields `kq` of `q`'s block: it reads at most whether `q`'s address is null. -/
theorem NullCmpFree.cmp {s : St} {q : PPtr} (hc : NullCmpFree s q) (kq k : Option Fixed)
    (hk : (PPtr.val Ptr.null).addrF k = some 0) :
    s.cmpRefused .eq false kq k q (.val Ptr.null) = false := by
  simp only [StG.cmpRefused, StG.cmpUnseen_mem, StG.cmpEnded_null, Bool.or_false]
  cases q with
  | val r =>
    have h := hc r rfl
    simp only [StG.cmpCaptureBarred, cmpCapture, ICmpPred.nullCapture, Bool.not_false,
      Bool.true_and, Ptr.null, StG.addrCaptureBarredAt_nil, Bool.or_false]
    split
    · exact StG.addrCaptureBarredAt_none s r
    · split
      · exact StG.addrCaptureBarredAt_none s r
      · simp only [show PPtr.addrF k (.val ⟨0, 0, []⟩) = some 0 from hk, beq_self_eq_true,
          ↓reduceIte]
        exact h
  | noprov a res sole =>
    simp only [StG.cmpCaptureBarred, Ptr.null, StG.addrCaptureBarredAt_nil, Bool.or_false]
  | poison =>
    simp only [StG.cmpCaptureBarred, Ptr.null, StG.addrCaptureBarredAt_nil, Bool.or_false]

/-- **A pointer inside its block is compared with `null` freely**, whatever its roots: every
placement puts its address in `(0, 2^47)`, so the comparison reads nothing (`cmpCapture`,
`PPtr.inBlock`; `corpus/llvm-readings/c68-capnone-nullchk.ll`). The part of the step's check that
`NullCmpFree` leaves out, for a caller that knows `q`'s block (`kq`). -/
theorem NullCmpFree.cmp_inBlock (s : St) {q : PPtr} {kq k : Option Fixed}
    (hb : q.inBlock kq = true) (hk : (PPtr.val Ptr.null).addrF k = some 0) :
    s.cmpRefused .eq false kq k q (.val Ptr.null) = false := by
  simp only [StG.cmpRefused, StG.cmpUnseen_mem, StG.cmpEnded_null, Bool.or_false]
  cases q with
  | val r =>
    simp only [StG.cmpCaptureBarred, cmpCapture, ICmpPred.nullCapture, Bool.not_false,
      Bool.true_and, Ptr.null, StG.addrCaptureBarredAt_nil, Bool.or_false]
    split
    · exact StG.addrCaptureBarredAt_none s r
    · simp only [show PPtr.addrF k (.val ⟨0, 0, []⟩) = some 0 from hk, beq_self_eq_true, hb,
        Bool.and_self, ↓reduceIte]
      exact StG.addrCaptureBarredAt_none s r
  | noprov a res sole => simp [PPtr.inBlock] at hb
  | poison => simp [PPtr.inBlock] at hb

/-- `NullCmpFree` reads only the live activations. -/
theorem NullCmpFree.of_acts {s s' : St} (h : s'.acts = s.acts) {q : PPtr}
    (hq : NullCmpFree s q) : NullCmpFree s' q := by
  intro r hr
  simpa only [StG.addrCaptureBarredAt, St.liveActs_eq, h] using hq r hr

/-- **Fewer roots**: a pointer whose roots are `q`'s, or roots of activations no longer live, is
compared with `null` as freely as `q`. -/
theorem NullCmpFree.of_sub {s : St} {q r : Ptr} (h : NullCmpFree s (.val q))
    (hsub : ∀ t ∈ r.tags, t ∈ q.tags ∨ ∀ x i k, t = .arg x i k → s.acts.all (·.id != x) = true) :
    NullCmpFree s (.val r) := by
  intro r' hr; cases hr
  have h0 := h q rfl
  simp only [StG.addrCaptureBarredAt, St.liveActs_eq, List.any_eq_false] at h0 ⊢
  intro t ht
  rcases hsub t ht with hm | hd
  · exact h0 t hm
  · cases t with
    | arg x i k =>
      have hl := hd x i k rfl
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, not_exists, not_and]
      intro act hact hid
      have := List.all_eq_true.mp hl act hact
      simp [hid] at this
    | inr _ _ => simp
    | env => simp
    | mask o g => simp

/-- **Roots of ended activations only**: none of them is live, so nothing is kept private. -/
theorem NullCmpFree.of_ended {s : St} {q : Ptr}
    (hq : ∀ t ∈ q.tags, ∀ x i k, t = .arg x i k → s.acts.all (·.id != x) = true) :
    NullCmpFree s (.val q) :=
  NullCmpFree.of_sub (q := Ptr.null) (NullCmpFree.null s) fun t ht => .inr (hq t ht)

/-- **A new top activation that allows the comparison**: what the activations below it allow,
the state with `a` above them allows, when every parameter of `a` lets whether its address is
null be captured. -/
theorem NullCmpFree.cons {s s₀ : St} {a : Act} (hs : s.acts = a :: s₀.acts)
    (ha : ∀ sh ∈ a.params, CaptureAddress.isNull ≤ sh.addr) {q : PPtr} (h : NullCmpFree s₀ q) :
    NullCmpFree s q := by
  intro r hq
  have h0 := h r hq
  simp only [StG.addrCaptureBarredAt, St.liveActs_eq, List.any_eq_false] at h0 ⊢
  intro t ht
  have h1 := h0 t ht
  cases t with
  | arg x i _ =>
    have hA : (a.params.any fun sh => sh.idx == i && sh.addr.barsRead .isNull) = false :=
      List.any_eq_false.mpr fun sh hsh => by
        simp [CaptureAddress.barsRead_of_le (ha sh hsh)]
    simpa only [hs, List.any_cons, hA, Bool.and_false, Bool.false_or] using h1
  | inr _ _ => simp
  | env => simp
  | mask o g => simp

section
variable {w : Who}

/-- `icmp eq ptr %q, null`: whether `q`'s address is 0 (`q` carries no `inrange` window, with
which the comparison would be poison: `inrCmpOK`; no live `captures` keeps whether it is null
private, `NullCmpFree`). -/
theorem icmp_null_eq (q : PPtr) (o : Orc) (s : St) (h : List Event) (hn : NullBlk s.mem)
    (hq : (q.addr? s.mem).isSome = true) (hi : q.inrFree = true) (hc : NullCmpFree s q)
    (hQ : Q (.int 1 (.val (BitVec.ofBool (q.addr? s.mem == some 0)))) o s h) :
    wp (icmpVal .eq false .ptr (.ptr q) (.ptr (.val Ptr.null))) Q E o s h := by
  obtain ⟨k, hk, hka, hku, hkl⟩ := hn
  obtain ⟨ad, had⟩ := Option.isSome_iff_exists.mp hq
  simp only [icmpVal, ptrIcmp, PPtr.fixedR_mem, getMem_mem, Val.asPtr_ptr, bind_assoc, pure_bind]
  rw [M.wp_get_bind, M.wp_get_bind]
  simp only [labelCmpUBF_fixedP, PPtr.addrF_fixedP, PPtr.unnamedF_val]
  have hnull : (PPtr.val Ptr.null).addr? s.mem = some 0 := by
    simp [Mem.addrOf, hk, hka, Ptr.null]
  have hun0 : s.mem.unnamedAt Ptr.null.blk = false := by simp [Mem.unnamedAt, Ptr.null, hk, hku]
  have hlab0 : (PPtr.val Ptr.null).labelOff? s.mem = none := by
    simp [PPtr.labelOff?, Mem.labelAt, Ptr.null, hk, hkl]
  have hub : labelCmpUB s.mem q (.val Ptr.null) = false := by simp [labelCmpUB, hnull, hlab0]
  have hok : inrCmpOK q (.val Ptr.null) = true := by
    show (q.inrFree && (PPtr.val Ptr.null).inrFree || _) = true
    rw [hi]; rfl
  simp only [hub, hnull, had, hun0, hok, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_or,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hcap := hc.cmp (s.mem.fixedP q) (s.mem.fixedP (.val Ptr.null)) (by rw [PPtr.addrF_fixedP, hnull])
  simp only [bind_assoc]
  rw [M.wp_get_bind]
  simp only [hcap, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [M.wp_pure]
  simpa [had, ICmpPred.eval, ICmpPred.evalBits, ICmpPred.bits, PVal.poisonIf, PVal.lift2] using hQ

/-- **`icmp eq ptr %q, null`**: whether `q`'s address is 0, given the null block (`NullBlk`),
`q`'s address, that `q` carries no `inrange` window and that no live `captures` keeps whether it
is null private (VCs; the last is `NullCmpFree`). -/
@[spec] theorem Spec.icmp_ptr_null (q : PPtr) :
    Triple (icmpVal .eq false .ptr (.ptr q) (.ptr (.val Ptr.null)))
      ((fun _ s _ => NullBlk s.mem ∧ (q.addr? s.mem).isSome = true ∧ q.inrFree = true ∧
          NullCmpFree s q) ⊓
        fun o s h => Q (.int 1 (.val (BitVec.ofBool (q.addr? s.mem == some 0)))) o s h) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact icmp_null_eq Q E q o s h hp.1.1 hp.1.2.1 hp.1.2.2.1 hp.1.2.2.2 hp.2⟩

end

end PtrLoads

/-! ### Arrays that may be empty and null -/

section
variable [Who]

/-- **An integer array argument that may be `NULL` when empty**: `p` points to `xs` (`IntArr`), or
`xs` is empty, `p` is null and the null block exists (`NullBlk`). C's `f(NULL, 0)` is a defined call
of a function that reads `n` elements; `IntArr` alone excludes it, since its `Room` needs a block
other than the null block. -/
def IntArrOrNull (m : Mem) (w sz al : Nat) (p : Ptr) (xs : List (BitVec w)) : Prop :=
  IntArr m w sz al p xs ∨ (p = Ptr.null ∧ xs = [] ∧ NullBlk m)

end

namespace IntArrOrNull
variable {w : Who}
variable {m : Mem} {w sz al : Nat} {p : Ptr} {xs : List (BitVec w)}

/-- A non-empty array is not null. -/
theorem arr (h : IntArrOrNull m w sz al p xs) (hn : 0 < xs.length) : IntArr m w sz al p xs := by
  rcases h with h | ⟨-, rfl, -⟩
  · exact h
  · simp at hn

/-- The pointer's block exists (an entry check reads its address, `PtrArgOK.of_meta`). -/
theorem blk_isSome (h : IntArrOrNull m w sz al p xs) : (m.meta? p.blk).isSome = true := by
  rcases h with ⟨⟨-, k, hk, -⟩, -⟩ | ⟨rfl, -, k, hk, -⟩ <;> simp [Ptr.null, *]

/-- The pointer has an address (a call's `noundef` check on it, `Spec.checkAttrsAll_ptr`). -/
theorem addrOf (h : IntArrOrNull m w sz al p xs) : ∃ ad, m.addrOf p = some ad := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h.blk_isSome
  exact ⟨k.addr + p.off, by simp [Mem.addrOf, hk]⟩

theorem congr (h : IntArrOrNull m w sz al p xs) {m' : Mem} (hb : m'.blocks = m.blocks)
    (hc : m'.contents = m.contents) : IntArrOrNull m' w sz al p xs := by
  rcases h with h | ⟨hp, hx, k, hk, hka⟩
  · exact Or.inl (h.congr hb hc)
  · exact Or.inr ⟨hp, hx, k, by simpa [Mem.meta?, hb] using hk, hka⟩

end IntArrOrNull

/-! ## Accesses off the fast path

`StG.accessFree` holds only while no root exists anywhere in the run (`St.tagged`), so after the
first `readonly`/`captures(none)` parameter or `inrange` constant the effect specs of `Block.lean`
no longer apply. An access through an untagged pointer under activations that restrict nothing
outside `argmem` (`StG.untaggedFree`) is free all the same (`wp_checkEffect_untagged`): the specs
below accept either, for an access through a local. -/

section
variable [Who]

/-- **Local `lvl` of `ρ` is a pointer based on no parameter**: one with provenance carries no
root (`Ptr.tags = []`); one without provenance is never judged by the activations, and exposure
does not make its use UB on `s` (`PPtr.unexposedIn`, ledger row R36). -/
def Env.untaggedPtrAt (ρ : Env) (lvl : Nat) (s : St) : Prop :=
  ∃ q : PPtr, ρ[lvl]? = some (.ptr q) ∧ (∀ r, q = .val r → r.tags = []) ∧
    ∀ n al, q.unexposedIn s n al = false

/-- **What an access through local `lvl` needs for its effect check to do nothing**: the fast
path (`StG.accessFree`), or activations that restrict nothing outside `argmem`
(`StG.untaggedFree`) and an untagged pointer, whatever roots exist elsewhere in the run. -/
def EffectFree (ρ : Env) (lvl : Nat) (s : St) : Prop :=
  s.accessFree = true ∨ (s.untaggedFree = true ∧ ρ.untaggedPtrAt lvl s)

end

section
variable {w : Who}

@[simp] theorem Ptr.add_tags (p : Ptr) (d : Nat) : (p.add d).tags = p.tags := rfl

/-- `checkEffect` on a pointer without root, or without provenance, when the activations restrict
nothing outside `argmem`: nothing, no byte masked. -/
theorem wp_checkEffect_untaggedP {q : PPtr} (hq : ∀ r, q = .val r → r.tags = []) (n : Nat)
    (w : Bool) (Q : List Nat → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc)
    (s : St) (h : List Event) (hf : s.untaggedFree = true) (hQ : Q [] o s h) :
    wp (checkEffect q n w) Q E o s h := by
  cases q with
  | val r => exact wp_checkEffect_untagged (hq r rfl) n w Q E o s h hf hQ
  | noprov a =>
    unfold checkEffect; rw [M.wp_get_bind]
    split <;> simp [M.wp_pure, hQ]
  | poison =>
    unfold checkEffect; rw [M.wp_get_bind]
    split <;> simp [M.wp_pure, hQ]

/-! ### The effect checks of a read and of a write as the instructions run them

`checkRead` is `checkEffect … (defer := true)` with what the read leaves for after it in the state
it starts from (`StG.readInits`): where the strict check passes, the deferred run is the strict one
(`checkEffect_defer_of_ok`) and `readInits` is the unmarked `initializes` bytes
(`readInits_of_run_ok`, `StG.unmarkedInits`), none when the check masks no byte
(`unmarkedInits_of_run_nil`); `checkWrite` is `checkEffect` with nothing masked. -/

/-- **A run of the effect check that passes is the same with the deferred verdict on a read under
a right `none`** (`checkEffect`'s `defer`): the deferral acts only where the check fails. -/
theorem checkEffect_defer_of_ok {p : PPtr} {n : Nat} {w : Bool} (d : Bool) {o : Orc} {s s' : St}
    {m : List Nat} (hr : (checkEffect p n w).run o s = .ret [] (.ok m, s')) :
    (checkEffect p n w d).run o s = .ret [] (.ok m, s') := by
  cases d
  · exact hr
  · unfold checkEffect at hr ⊢
    rw [M.run_get_bind] at hr ⊢
    cases hA : s.accessFree
    · cases p with
      | val q =>
        simp only [hA, Bool.false_eq_true, ↓reduceIte, checkForeign_mem, pure_bind] at hr ⊢
        cases hv : accessVerdict s q n w true with
        | error e =>
          simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr
          exact absurd hr (by intro h; cases h)
        | ok r =>
          simp only [hv] at hr ⊢
          rcases r with _ | ⟨k, acts, pz, ur⟩
          · exact hr
          · exact hr
      | noprov _ => simpa [hA] using hr
      | poison => simpa [hA] using hr
    · simpa [hA] using hr

/-- After a run of the effect check of a read that passes, what the read leaves for after it is
its unmarked `initializes` bytes (`StG.readInits`, `StG.unmarkedInits`): no deferred verdict. -/
theorem readInits_of_run_ok {p : PPtr} {n : Nat} {o : Orc} {s s' : St} {m : List Nat}
    (hr : (checkEffect p n false).run o s = .ret [] (.ok m, s')) :
    s.readInits p n = s.unmarkedInits p n := by
  cases p with
  | val q =>
    unfold StG.readInits
    dsimp only
    cases hA : s.accessFree
    · have hn : s.noneRead q n = none := by
        unfold checkEffect at hr
        rw [M.run_get_bind] at hr
        simp only [hA, Bool.false_eq_true, ↓reduceIte] at hr
        simp only [checkForeign_mem, pure_bind] at hr
        unfold StG.noneRead
        cases hv : accessVerdict s q n false true with
        | error e =>
          simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr
          exact absurd hr (by intro h; cases h)
        | ok r => rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hn]
    · simp [StG.unmarkedInits, hA]
  | noprov _ => rfl
  | poison => rfl

theorem checkRead_run_ok {p : PPtr} {n : Nat} {o : Orc} {s s' : St} {m : List Nat}
    (hr : (checkEffect p n false).run o s = .ret [] (.ok m, s')) :
    (checkRead p n).run o s = .ret [] (.ok (m, s.unmarkedInits p n), s') := by
  unfold checkRead
  rw [M.run_get_bind]
  dsimp only
  rw [SemM.run_bind, checkEffect_defer_of_ok true hr, T.ret_bind, T.prepend_nil,
    readInits_of_run_ok hr]
  rfl

theorem checkRead_run_error {p : PPtr} {n : Nat} {o : Orc} {s s' : St} {e : Outcome}
    (hr : (checkEffect p n false true).run o s = .ret [] (.error e, s')) :
    (checkRead p n).run o s = .ret [] (.error e, s') := by
  unfold checkRead
  rw [M.run_get_bind]
  dsimp only
  rw [SemM.run_bind, hr, T.ret_bind]
  rfl

theorem checkWrite_run_ok {p : PPtr} {n : Nat} {o : Orc} {s s' : St} {m : List Nat}
    (hr : (checkEffect p n true).run o s = .ret [] (.ok m, s')) :
    (checkWrite p n).run o s = .ret [] (.ok ([], none), s') := by
  unfold checkWrite
  rw [SemM.run_bind, hr, T.ret_bind, T.prepend_nil]
  rfl

theorem checkWrite_run_error {p : PPtr} {n : Nat} {o : Orc} {s s' : St} {e : Outcome}
    (hr : (checkEffect p n true).run o s = .ret [] (.error e, s')) :
    (checkWrite p n).run o s = .ret [] (.error e, s') := by
  unfold checkWrite
  rw [SemM.run_bind, hr, T.ret_bind]
  rfl

/-- **A read whose effect check masks no byte reads no unmarked `initializes` byte**: the check's
mask holds them. -/
theorem unmarkedInits_of_run_nil {p : PPtr} {n : Nat} {o : Orc} {s s' : St} {l : List Event}
    (hr : (checkEffect p n false).run o s = .ret l (.ok [], s')) : s.unmarkedInits p n = none := by
  unfold StG.unmarkedInits
  by_cases hA : s.accessFree = true
  · simp [hA]
  cases p with
  | val q =>
    simp only [hA, Bool.false_eq_true, ↓reduceIte]
    cases hv : accessVerdict s q n false true with
    | error e => rfl
    | ok r =>
      cases r with
      | none => rfl
      | some x =>
        obtain ⟨k, acts, pz, ur⟩ := x
        cases pz with
        | nil => rfl
        | cons y ys =>
          exfalso
          have hrun : (checkEffect (.val q) n false).run o s =
              .ret [] (.ok (ur ++ y :: ys), s.setActs acts) := by
            unfold checkEffect
            rw [M.run_get_bind]
            simp only [hA, Bool.false_eq_true, ↓reduceIte, hv, List.isEmpty_cons]
            rfl
          rw [hrun] at hr
          simp at hr
  | noprov _ => simp [hA]
  | poison => simp [hA]

/-- A first step that runs to `a` without events: the `wp` of the rest at `a`. -/
theorem M.wp_bind_of_run {α β : Type} {x : M α} {f : α → M β} {o : Orc} {s s' : St} {a : α}
    (hr : x.run o s = .ret [] (.ok a, s')) (Q : β → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) (h : List Event) :
    wp (x >>= f) Q E o s h = wp (f a) Q E o s' h := by
  obtain ⟨EU, D⟩ := E
  rw [SemM.wp_eq, SemM.wp_eq, SemM.run_bind, hr, T.ret_bind, T.prepend_nil]

/-- **A pointer resolved at its use** (`PPtr.resolveR`, docs: pointers, "Resolving a pointer made
from an integer") runs to its answer on the state (`PPtr.resolveIn`), which it leaves unchanged,
where exposure does not make the use UB (`PPtr.unexposedIn`). -/
theorem resolveR_run (p : PPtr) (n al : Nat) (c : Bool) (o : Orc) (s : St)
    (hx : p.unexposedIn s n al c = false) :
    (p.resolveR n al c : M (PPtr × Nat)).run o s = .ret [] (.ok (p.resolveIn s n al c), s) := by
  cases p with
  | val q => rfl
  | poison => rfl
  | noprov a r sl =>
    unfold PPtr.resolveR PPtr.resolveIn
    cases hn : Mem.noprovAccess a n al <;> simp only [hn, ↓reduceIte] <;>
      first
      | rfl
      | (rw [M.run_get_bind]; simp only [hx, Bool.false_eq_true, ↓reduceIte]; try rfl)

/-- **A load's effect check that changes nothing**: under `StG.accessFree`, or when the operand
evaluates to a pointer, the state unchanged, whose read check masks nothing: no byte masked, no
unmarked `initializes` byte. -/
theorem wp_readBody_nil {ρ : Env} {op : Opd} {n al : Nat} {vol : Bool}
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event)
    (o : Orc) (s : St) (h : List Event)
    (hev : s.accessFree = false → ∃ q : PPtr, (op.eval ρ : M Val).run o s = .ret [] (.ok (.ptr q), s)
      ∧ q.unexposedIn s n al = false
      ∧ (checkEffect (q.resolveIn s n al).1 n false).run o s = .ret [] (.ok [], s))
    (hQ : Q ([], none) o s h) :
    wp (do if (← get).accessFree then pure ([], none) else
        let q := (← (← (← op.eval ρ).asPtr).resolveR n al).1
        if vol then
          if (← get).volatileReaches q n then checkRead q n else pure ([], none)
        else checkRead q n : M (List Nat × Option InitPz)) Q E o s h := by
  rw [M.wp_get_bind]
  by_cases hA : s.accessFree = true
  · simp [hA, M.wp_pure, hQ]
  · obtain ⟨q, he, hx, hc⟩ := hev (by simpa using hA)
    simp only [hA, Bool.false_eq_true, ↓reduceIte]
    rw [M.wp_bind_of_run he]
    simp only [Val.asPtr_ptr, pure_bind]
    rw [M.wp_bind_of_run (resolveR_run q n al false o s hx)]
    have hr : wp (checkRead (q.resolveIn s n al).1 n) Q E o s h := by
      rw [M.wp_of_run (checkRead_run_ok hc) Q E h, unmarkedInits_of_run_nil hc]
      exact hQ
    -- A volatile load outside the module's memory skips the check: nothing either.
    split
    · rw [M.wp_get_bind]
      split
      · exact hr
      · simp [M.wp_pure, hQ]
    · exact hr

/-- **A store's effect check that changes nothing**, as for a load (`wp_readBody_nil`). -/
theorem wp_writeBody_nil {ρ : Env} {op : Opd} {n al : Nat}
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event)
    (o : Orc) (s : St) (h : List Event)
    (hev : s.accessFree = false → ∃ q : PPtr, (op.eval ρ : M Val).run o s = .ret [] (.ok (.ptr q), s)
      ∧ q.unexposedIn s n al = false
      ∧ (checkEffect (q.resolveIn s n al).1 n true).run o s = .ret [] (.ok [], s))
    (hQ : Q ([], none) o s h) :
    wp (do if (← get).accessFree then pure ([], none) else
        checkWrite (← (← (← op.eval ρ).asPtr).resolveR n al).1 n : M (List Nat × Option InitPz))
      Q E o s h := by
  rw [M.wp_get_bind]
  by_cases hA : s.accessFree = true
  · simp [hA, M.wp_pure, hQ]
  · obtain ⟨q, he, hx, hc⟩ := hev (by simpa using hA)
    simp only [hA, Bool.false_eq_true, ↓reduceIte]
    rw [M.wp_bind_of_run he]
    simp only [Val.asPtr_ptr, pure_bind]
    rw [M.wp_bind_of_run (resolveR_run q n al false o s hx)]
    rw [M.wp_of_run (checkWrite_run_ok hc) Q E h]
    exact hQ

/-- `checkEffect` through a pointer without root, or without provenance, under activations that
restrict nothing outside `argmem`: nothing, no byte masked. -/
theorem checkEffect_untaggedP_run {q : PPtr} (hq : ∀ r, q = .val r → r.tags = []) (n : Nat)
    (w : Bool) (o : Orc) (s : St) (hf : s.untaggedFree = true) :
    (checkEffect q n w).run o s = .ret [] (.ok [], s) := by
  cases q with
  | val r => exact checkEffect_untagged_run (hq r rfl) n w o s hf
  | noprov a => unfold checkEffect; rw [M.run_get_bind]; split <;> rfl
  | poison => unfold checkEffect; rw [M.run_get_bind]; split <;> rfl

theorem wp_checkInstEffect_loc_read {vol : Bool} {ρ : Env} {lvl : Nat} {n al : Nat}
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc)
    (s : St) (h : List Event) (hf : EffectFree ρ lvl s) (hQ : Q ([], none) o s h) :
    wp (do if (← get).accessFree then pure ([], none) else
        let q := (← (← (← (Opd.loc lvl).eval ρ).asPtr).resolveR n al).1
        if vol then
          if (← get).volatileReaches q n then checkRead q n else pure ([], none)
        else checkRead q n : M (List Nat × Option InitPz)) Q E o s h :=
  wp_readBody_nil Q E o s h (fun hA => by
    rcases hf with hf | ⟨hu, q, hρ, hq, hx⟩
    · simp [hA] at hf
    · exact ⟨q, by simp only [Opd.eval, hρ]; rfl, hx n al,
        checkEffect_untaggedP_run (PPtr.resolveIn_untagged hq) n false o s hu⟩) hQ

theorem wp_checkInstEffect_loc_write {ρ : Env} {lvl : Nat} {n al : Nat}
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc)
    (s : St) (h : List Event) (hf : EffectFree ρ lvl s) (hQ : Q ([], none) o s h) :
    wp (do if (← get).accessFree then pure ([], none) else
        checkWrite (← (← (← (Opd.loc lvl).eval ρ).asPtr).resolveR n al).1 n :
        M (List Nat × Option InitPz)) Q E o s h :=
  wp_writeBody_nil Q E o s h (fun hA => by
    rcases hf with hf | ⟨hu, q, hρ, hq, hx⟩
    · simp [hA] at hf
    · exact ⟨q, by simp only [Opd.eval, hρ]; rfl, hx n al,
        checkEffect_untaggedP_run (PPtr.resolveIn_untagged hq) n true o s hu⟩) hQ

/-- **An atomic or volatile write's check where a read would find no unmarked `initializes`
byte**: the write's check (`checkWrite`). -/
theorem checkAtomicWrite_run_of_none {p : PPtr} {n : Nat} {o : Orc} {s : St}
    (hz : s.unmarkedInits p n = none) :
    (checkAtomicWrite p n).run o s = (checkWrite p n).run o s := by
  unfold checkAtomicWrite
  rw [M.run_get_bind]
  simp only [hz, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- **An atomic or volatile write's check where a read would find an unmarked `initializes` byte**:
UB, the state unchanged (`LangRef c46feed:1881-1882`). -/
theorem checkAtomicWrite_run_of_some {p : PPtr} {n : Nat} {o : Orc} {s : St} {z : InitPz}
    (hz : s.unmarkedInits p n = some z) :
    (checkAtomicWrite p n).run o s = .ret []
      (.error (.ub "initializes: an atomic or volatile write to a byte not yet initialized"), s) := by
  unfold checkAtomicWrite
  rw [M.run_get_bind]
  simp only [hz] <;> rfl

/-- The effect check of a volatile `store` through local `lvl` under `EffectFree`: an untagged
pointer reads no unmarked `initializes` byte, so it is the plain store's
(`wp_checkInstEffect_loc_write`); outside the module's memory it is skipped. -/
theorem wp_checkInstEffect_loc_atomicWrite {ρ : Env} {lvl : Nat} {n al : Nat}
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc)
    (s : St) (h : List Event) (hf : EffectFree ρ lvl s) (hQ : Q ([], none) o s h) :
    wp (do if (← get).accessFree then pure ([], none) else
        let q := (← (← (← (Opd.loc lvl).eval ρ).asPtr).resolveR n al).1
        if (← get).volatileReaches q n then checkAtomicWrite q n else pure ([], none) :
        M (List Nat × Option InitPz))
      Q E o s h := by
  rw [M.wp_get_bind]
  by_cases hA : s.accessFree = true
  · simp [hA, M.wp_pure, hQ]
  · rcases hf with hf | ⟨hu, q₀, hρ, hq₀, hx⟩
    · exact absurd hf hA
    · simp only [hA, Bool.false_eq_true, ↓reduceIte]
      have he : ((Opd.loc lvl).eval ρ : M Val).run o s = .ret [] (.ok (.ptr q₀), s) := by
        simp only [Opd.eval, hρ]; rfl
      rw [M.wp_bind_of_run he]
      simp only [Val.asPtr_ptr, pure_bind]
      rw [M.wp_bind_of_run (resolveR_run q₀ n al false o s (hx n al))]
      have hq := PPtr.resolveIn_untagged (s := s) (n := n) (al := al) (c := false) hq₀
      generalize (q₀.resolveIn s n al false).1 = q at hq ⊢
      -- Outside the module's memory the check is skipped: nothing either.
      rw [M.wp_get_bind]
      split
      · have hz : s.unmarkedInits q n = none :=
          unmarkedInits_of_run_nil (checkEffect_untaggedP_run hq n false o s hu)
        rw [M.wp_of_run ((checkAtomicWrite_run_of_none hz).trans
          (checkWrite_run_ok (checkEffect_untaggedP_run hq n true o s hu))) Q E h]
        exact hQ
      · simp [M.wp_pure, hQ]

/-- **The effect check of a `load` through a local**: nothing, under
`EffectFree` (the fast path, or an untagged pointer under activations that restrict nothing
outside `argmem`), a VC; no byte masked. Preferred over `Spec.checkInstEffect_load`
(`StG.accessFree` only). `Spec.checkInstEffect_load_ok` (`EffectOK`, which `EffectFree` implies)
ranks above it, so `vcgen` reaches this one only when that one is erased. -/
@[spec high] theorem Spec.checkInstEffect_load_loc (ρ : Env) (t : Ty) (lvl al : Nat) (vol : Bool)
    (md : ValMd) (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.load t (.loc lvl) al vol md))
      ((fun _ s _ => EffectFree ρ lvl s) ⊓ Q ([], none)) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact wp_checkInstEffect_loc_read Q E o s h hp.1 hp.2⟩

/-- **The effect check of a `store` through a local**, as for a `load` (below
`Spec.checkInstEffect_store_ok` and `Spec.checkInstEffect_store_noted`). -/
@[spec high] theorem Spec.checkInstEffect_store_loc (ρ : Env) (t : Ty) (v : Opd) (lvl al : Nat)
    (vol : Bool) (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.store t v (.loc lvl) al vol))
      ((fun _ s _ => EffectFree ρ lvl s) ⊓ Q ([], none)) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    cases vol
    · exact wp_checkInstEffect_loc_write Q E o s h hp.1 hp.2
    · exact wp_checkInstEffect_loc_atomicWrite Q E o s h hp.1 hp.2⟩

end

/-! ## Accesses the "based on" shadows judge (default `-O1`)

At default `-O1` Clang marks pointer parameters `readonly`/`writeonly` `captures(none)` and
functions `memory(argmem: read)`/`memory(argmem: readwrite)`: entering such a function roots its
pointer arguments (`bindRoots`), so `StG.accessFree` fails for the rest of the run and every access
is judged by the activations' rights and shadows (`accessCheck`). This section gives that judgement
in the program logic:

* the verdict of an access judged by the top activation alone (`St.TopJudges`: the others restrict
  nothing through the pointer), based on one of its parameters or on none: UB when the activation
  forbids it (`Act.breaks`: its right of the access's kind, a `readonly` or `readnone` shadow), else
  the read's mask (`unreadBytes`, under `writeonly` or a right `write`) or the write it notes
  (`Act.noteWrite`) (`checkEffect_top_run`, `checkEffect_top_ub`, `Spec.checkInstEffect_store_top`,
  `Act.effectPost`); a `load`'s (`Spec.checkInstEffect_load_top`, `Act.readPost`) is UB only by a
  shadow, and not covered where only the activation's right `none` forbids the read (its
  `unsupported` comes after the access, `poisonInits`);
* `EffectOK`, which generalises `EffectFree` to every access that the live activations let pass
  without a change, by their rights or by exempting the block (`StG.passesPtr`: own `alloca`s,
  constants read), with the `vcgen` specs `Spec.checkInstEffect_load_ok` and
  `Spec.checkInstEffect_store_ok`; `EffectNoted` for a write that activations tracking their
  writes note (`Spec.checkInstEffect_store_noted`, `StG.noteWriteVia`); and `EffectMarked` for a
  store through an `initializes` out-parameter, which its shadow marks
  (`Spec.checkInstEffect_store_marked`, `StG.markWriteVia`).

The `EffectOK` specs rank above `Spec.checkInstEffect_load_loc`/`_store_loc` (`high`), whose
`EffectFree` they generalise.
`vcgen` takes the highest-ranked spec that matches and does not fall back to a lower one, and a
store's specs match the same program: a store that an activation notes erases the `EffectOK`
one, `vcgen [-Spec.checkInstEffect_store_ok]`, so that `Spec.checkInstEffect_store_noted`
applies; a store that an `initializes` shadow marks erases that one and `_store_loc` too, so that
`Spec.checkInstEffect_store_marked` (`high - 1`) applies. -/

section
variable [Who]

/-- **Activation `a` restricts no access through a pointer based on none of its parameters**: the
per-activation condition of `StG.untaggedFree` (`St.untaggedFree_eq`): the right `readwrite` on the
kinds other than `argmem`, `errnomem` included (the `errno` object's block, `Act.errnoView`), no
write tracked (`Act.tracksWrites`), no exact `noalias` shadow. -/
def Act.lax (a : Act) : Bool :=
  a.mem == .readwrite && a.errnomem == .readwrite && !a.tracksWrites && a.params.all (!·.noalias)

end

section
variable {w : Who}

theorem St.untaggedFree_eq (s : St) : s.untaggedFree = s.acts.all Act.lax := rfl

end

section
variable [Who]

/-- **Activation `a` restricts no access through a pointer carrying the roots `T`, none of which
is its own** (`Act.lax`, and no root of `T` is of a parameter of `a`): an outer activation, for an
access through a pointer based on the top activation's parameters or on none. -/
def Act.laxFor (T : List Root) (a : Act) : Bool := a.lax && !T.any (Root.ofAct a.id)

/-- A shadow whose parameter has no `initializes` ranges and no exact `noalias` shadow: an access
updates nothing in it (`ParamShadow.access`). Every shadow of Clang's default `-O1` output for B2
is (`noalias` is checked only under `SemCfg.noaliasExact`). -/
def ParamShadow.plain (pr : ParamShadow) : Bool := pr.inits.isEmpty && !pr.noalias && !pr.dead

/-- **A shadow an access through a pointer carrying `T` updates nothing in**: no exact `noalias`
shadow, and `initializes` ranges only when the pointer is not based on its parameter (a store based
on it marks them, a load based on it poisons the unmarked bytes: `ParamShadow.access`; an access
not based on it touches neither). `ParamShadow.plain` is the case for every pointer; an
out-parameter's shadow is `plainFor` every pointer but its own. -/
def ParamShadow.plainFor (aid : Nat) (T : List Root) (pr : ParamShadow) : Bool :=
  !pr.noalias && ((pr.inits.isEmpty && !pr.dead) || !T.any (Root.isArg aid pr.idx))

end

section
variable {w : Who}

theorem ParamShadow.plainFor_of_plain {pr : ParamShadow} (h : pr.plain = true) (aid : Nat)
    (T : List Root) : pr.plainFor aid T = true := by
  simp only [ParamShadow.plain, Bool.and_eq_true] at h
  simp [ParamShadow.plainFor, h.1, h.2]

theorem ParamShadow.all_plainFor_of_plain {prs : List ParamShadow}
    (h : prs.all ParamShadow.plain = true) (aid : Nat) (T : List Root) :
    prs.all (ParamShadow.plainFor aid T) = true :=
  List.all_eq_true.mpr fun pr hpr =>
    ParamShadow.plainFor_of_plain (List.all_eq_true.mp h pr hpr) aid T

end

section
variable {w : Who}

/-- What `ParamShadow.plainFor` gives `ParamShadow.access_ok`: no `noalias`, and no ranges when
based. -/
theorem ParamShadow.plainFor_iff {aid : Nat} {T : List Root} {pr : ParamShadow}
    (h : pr.plainFor aid T = true) :
    pr.noalias = false ∧
      (T.any (Root.isArg aid pr.idx) = true → pr.inits = [] ∧ pr.dead = false) := by
  simp only [ParamShadow.plainFor, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    List.isEmpty_iff] at h
  refine ⟨h.1, fun hb => ?_⟩
  rcases h.2 with h2 | h2
  · exact h2
  · rw [hb] at h2; cases h2

end

section
variable [Who]

/-- **Shadow `pr` of activation `aid` makes an access through a pointer carrying `T` UB** (a write
when `w`): the pointer is based on its parameter, which is `readnone`, or `readonly` for a write
(LangRef "Parameter Attributes", `LangRef c46feed:1817-1831`; `ParamShadow.access`). A read based on
a `writeonly` parameter is not UB: it reads poison before the activation's write
(`LangRef c46feed:1833-1841`, `Act.unreadAt`). -/
def ParamShadow.blocks (aid : Nat) (T : List Root) (w : Bool) (pr : ParamShadow) : Bool :=
  T.any (Root.isArg aid pr.idx) && (pr.readnone || (pr.readonly && w))

/-- **Activation `a` makes an access UB** (a write when `w`) to block `b` with metadata `k`
through a pointer carrying the roots `T`: its `memory(...)` right of the access's kind, `argmem`
when the pointer is based on one of its parameters (`Act.basedOn`), else the other kinds', does not
allow it and the block is not exempt (`Act.forbids`, `Act.exempt`: the activation's own `alloca`s,
and for a read the constants and code; `LangRef c46feed:2341-2344`), or one of its shadows forbids it
(`ParamShadow.blocks`). The two checks of `accessCheck` that judge an activation. -/
def Act.breaks (a : Act) (T : List Root) (b : BlockId) (k : BlockMeta) (w : Bool) : Bool :=
  a.forbids Mem.since (a.basedOn T) b k w || a.params.any (ParamShadow.blocks a.id T w)

/-- **Shadow `pr` of activation `aid` lets an access through a pointer carrying `T` pass
unchanged** (a write when `w`): no exact `noalias` shadow, and if the pointer is based on its
parameter, no `readnone`, no `readonly` for a write, no `writeonly` for a read (which masks it), no
`initializes` ranges (which a write marks and a read poisons), no `dead_on_*` for a write (which
records it). -/
def ParamShadow.passes (aid : Nat) (T : List Root) (w : Bool) (pr : ParamShadow) : Bool :=
  !pr.noalias && !(T.any (Root.isArg aid pr.idx) &&
    (pr.readnone || (pr.readonly && w) || (pr.writeonly && !w) || !pr.inits.isEmpty ||
      (pr.dead && w)))

/-- **Activation `a` lets an access through a pointer carrying the roots `T` pass, with nothing to
update and nothing masked** (a write when `w`): its right of the access's kind allows it
(`Access.allows`: a read under `write` would be masked), its shadows let it pass
(`ParamShadow.passes`), and for a write it tracks no write (`Act.tracksWrites`). -/
def Act.passes (T : List Root) (w : Bool) (a : Act) : Bool :=
  (a.right (a.basedOn T)).allows w && a.params.all (ParamShadow.passes a.id T w) &&
    (!w || !a.tracksWrites)

/-- **Activation `a` lets a write through a pointer carrying `T` pass**, noting it if it tracks its
writes (`Act.noteWrite`): `Act.passes` for a write, but for the tracking. -/
def Act.admitsWrite (T : List Root) (a : Act) : Bool :=
  (a.right (a.basedOn T)).allows true && a.params.all (ParamShadow.passes a.id T true)

/-- Root `r` makes no access UB by itself, given the live activations `acts` (`rootsForbid`): the
root of a parameter of a live activation, or of one whose `captures` withdrew nothing. -/
def Root.live (acts : List Act) : Root → Bool
  | .arg b _ keep => keep == .all || acts.any (·.id == b)
  | .inr .. | .env | .mask .. => false

/-- **In state `s`, an access through a pointer carrying the roots `T` passes the effect check
unchanged** (a write when `w`): no root forbids it (`Root.live`) and every live activation lets it
pass (`Act.passes`). Then `checkEffect` changes nothing and masks nothing
(`St.passesPtr_of_passes`, `checkEffect_passesPtr_run`). `StG.untaggedFree` is the case `T = []`
(`St.passes_nil_of_untaggedFree`). -/
def StG.passes (s : StG Mem) (T : List Root) (w : Bool) : Bool :=
  T.all (Root.live s.acts) && s.acts.all (Act.passes T w)

/-- **In state `s`, a write through a pointer carrying `T` passes the effect check**, noted by the
activations that track their writes (`StG.noteWriteAt`; `St.admitsWritePtr_of_admitsWrite`,
`checkEffect_notedPtr_run`). -/
def StG.admitsWrite (s : StG Mem) (T : List Root) : Bool :=
  T.all (Root.live s.acts) && s.acts.all (Act.admitsWrite T)

/-- **Activation `a` lets an access through a pointer carrying `T` to block `b` (metadata `k`)
pass unchanged** (a write when `w`): it lets every such access pass (`Act.passes`), or the block is
exempt for it (`Act.exempt`: a stack block made while it runs, its own `alloca`s and its callees';
for a read, a constant or code: "It is always valid to read and write allocas, and to read global
constants, even if `memory(none)` is used", `LangRef c46feed:2341-2344`) and its shadows let the
access pass (`ParamShadow.passes`: the exemption is from the `memory(...)` rights, not from the
parameter attributes). The check changes nothing for an exempt access either: an exempt write is
not noted (`Act.noteWrite`), an exempt read not masked (`Act.restrictsRead`). -/
def Act.passesAt (T : List Root) (b : BlockId) (k : BlockMeta) (w : Bool) (a : Act) : Bool :=
  a.passes T w || (a.exempt Mem.since b k w && a.params.all (ParamShadow.passes a.id T w))

/-- **Activation `a` lets a write through a pointer carrying `T` to block `b` (metadata `k`)
pass**, noting it if it tracks its writes and the block is not exempt for it: `Act.admitsWrite`,
or the block exempt (`Act.exempt`, `LangRef c46feed:2341-2344`) with the shadows letting it pass. -/
def Act.admitsWriteAt (T : List Root) (b : BlockId) (k : BlockMeta) (a : Act) : Bool :=
  a.admitsWrite T || (a.exempt Mem.since b k true && a.params.all (ParamShadow.passes a.id T true))

/-- **In state `s`, an access through a pointer carrying `T` to block `b` (metadata `k`) passes
the effect check unchanged** (a write when `w`): `StG.passes` with each activation's exemption
(`Act.passesAt`). -/
def StG.passesAt (s : StG Mem) (T : List Root) (b : BlockId) (k : BlockMeta) (w : Bool) : Bool :=
  T.all (Root.live s.acts) && s.acts.all (Act.passesAt T b k w)

/-- **In state `s`, a write through a pointer carrying `T` to block `b` (metadata `k`) passes the
effect check**, noted by the activations that track their writes and do not exempt the block
(`StG.noteWriteAt`). -/
def StG.admitsWriteAt (s : StG Mem) (T : List Root) (b : BlockId) (k : BlockMeta) : Bool :=
  T.all (Root.live s.acts) && s.acts.all (Act.admitsWriteAt T b k)

/-- **In state `s`, an access through `q` passes the effect check unchanged** (a write when `w`):
`StG.passesAt` at the metadata of `q`'s block (`Mem.meta?`), which decides what the activations
exempt (`Act.exempt`: their own `alloca`s, constants read). A block that does not exist is judged
by the roots alone (the check then does nothing; the access itself is UB). What `EffectOK` asks of
an access through a local; `StG.passes` implies it (`St.passesPtr_of_passes`). The block is not the
running thread's `errno` object (`StG.errnoAt`), whose accesses the
activations judge under `errnomem`, and `argmem` through a parameter (`Act.errnoView`). -/
def StG.passesPtr (s : StG Mem) (q : Ptr) (w : Bool) : Bool :=
  !s.errnoAt q.blk && match s.mem.meta? q.blk with
  | some k => s.passesAt q.tags q.blk k w
  | none => q.tags.all (Root.live s.acts)

/-- **In state `s`, a write through `q` passes the effect check, noted** (`StG.admitsWriteAt` at the
metadata of `q`'s block). What `EffectNoted` asks; `StG.admitsWrite` implies it. The block is not
the running thread's `errno` object (`StG.errnoAt`), whose accesses the
activations judge under `errnomem`, and `argmem` through a parameter (`Act.errnoView`). -/
def StG.admitsWritePtr (s : StG Mem) (q : Ptr) : Bool :=
  !s.errnoAt q.blk && match s.mem.meta? q.blk with
  | some k => s.admitsWriteAt q.tags q.blk k
  | none => q.tags.all (Root.live s.acts)

/-- **The state after a write of `n` bytes through `q` that the effect check let pass**: each
activation that tracks its writes notes the bytes (`Act.noteWrite`); `s` when `q`'s block does not
exist (the write itself is UB then). -/
def StG.noteWriteAt (s : StG Mem) (q : Ptr) (n : Nat) : St :=
  match s.mem.meta? q.blk with
  | some k => s.setActs (s.acts.map (Act.noteWrite Mem.since q.blk k q.off.toNat n))
  | none => s

/-- `StG.noteWriteAt` through the pointer that local `lvl` of `ρ` holds (`s` if it holds no pointer
with provenance). -/
def StG.noteWriteVia (s : StG Mem) (ρ : Env) (lvl n : Nat) : St :=
  match ρ[lvl]? with
  | some (.ptr (.val q)) => s.noteWriteAt q n
  | _ => s

omit [Who] in
@[simp] theorem St.addrs_noteWriteAt (s : St) (q : Ptr) (n : Nat) :
    (s.noteWriteAt q n).addrs = s.addrs := by
  unfold StG.noteWriteAt
  split <;> rfl

omit [Who] in
@[simp] theorem St.addrs_noteWriteVia (s : St) (ρ : Env) (lvl n : Nat) :
    (s.noteWriteVia ρ lvl n).addrs = s.addrs := by
  unfold StG.noteWriteVia StG.noteWriteAt
  split
  · split <;> rfl
  · rfl

end

section
variable {w : Who}

@[simp] theorem St.mem_noteWriteAt (s : St) (q : Ptr) (n : Nat) :
    (s.noteWriteAt q n).mem = s.mem := by
  unfold StG.noteWriteAt; split <;> rfl

@[simp] theorem St.mem_noteWriteVia (s : St) (ρ : Env) (lvl n : Nat) :
    (s.noteWriteVia ρ lvl n).mem = s.mem := by
  unfold StG.noteWriteVia; split <;> simp

@[simp] theorem St.tagged_noteWriteVia (s : St) (ρ : Env) (lvl n : Nat) :
    (s.noteWriteVia ρ lvl n).tagged = s.tagged := by
  unfold StG.noteWriteVia StG.noteWriteAt; split
  · split <;> rfl
  · rfl

/-- A noted write changes only the bytes an activation records (`Act.written`), which no
condition for passing reads. -/
@[simp] theorem Act.passes_noteWrite (T : List Root) (w : Bool) (a : Act)
    (since : Nat → BlockId → Bool) (b : BlockId) (k : BlockMeta) (x n : Nat) :
    (a.noteWrite since b k x n).passes T w = a.passes T w := by
  unfold Act.noteWrite; split <;> rfl

/-! ### The shadows and rights, one activation at a time -/

theorem Root.ofAct_of_isArg {act i : Nat} {r : Root} (h : r.isArg act i = true) :
    r.ofAct act = true := by
  cases r <;> simp_all [Root.isArg, Root.ofAct]

theorem Root.live_of_ofAct {a : Act} {acts : List Act} (ha : a ∈ acts) {r : Root}
    (h : r.ofAct a.id = true) : r.live acts = true := by
  cases r with
  | arg b i keep =>
    simp only [Root.ofAct, beq_iff_eq] at h
    subst h
    simp only [Root.live, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    exact Or.inr ⟨a, ha, rfl⟩
  | inr lo hi => simp [Root.ofAct] at h
  | env => simp [Root.ofAct] at h
  | mask o g => simp [Root.ofAct] at h

theorem rootsForbid_of_live {acts : List Act} {T : List Root} (h : T.all (Root.live acts) = true)
    (x n : Nat) (w : Bool) : rootsForbid acts T x n w = none := by
  unfold rootsForbid
  rw [List.findSome?_eq_none_iff]
  intro r hr
  have := List.all_eq_true.mp h r hr
  cases r with
  | arg b i keep => cases keep <;> simp_all [Root.live]
  | inr lo hi => simp [Root.live] at this
  | env => simp [Root.live] at this
  | mask o g => simp [Root.live] at this

/-- A pointer whose roots are all live is not one the environment produced: its only root set is
its own. -/
theorem St.rootSets_of_live {s : St} {q : Ptr} (h : q.tags.all (Root.live s.acts) = true) :
    s.rootSets q = [q.tags] := by
  have : Root.env ∉ q.tags := fun hc => by
    have := List.all_eq_true.mp h .env hc
    simp [Root.live] at this
  simp [StG.rootSets, rootSetsIn, this]

/-- A shadow without exact `noalias`, which, if the pointer is based on its parameter, neither
forbids the access nor has `initializes` ranges nor records a write (`dead_on_*`), is unchanged and
poisons nothing. -/
theorem ParamShadow.access_ok {aid : Nat} {T : List Root} {w : Bool} {pr : ParamShadow}
    (hna : pr.noalias = false)
    (hr : T.any (Root.isArg aid pr.idx) = true →
      pr.readnone = false ∧ (pr.readonly && w) = false ∧ pr.inits = [] ∧ (pr.dead && w) = false)
    (blk x n : Nat) (mk : Bool) :
    pr.access (T.any (Root.isArg aid pr.idx)) (!T.any (Root.isArg aid pr.idx)) blk x n w mk =
      .ok (pr, []) := by
  cases h : T.any (Root.isArg aid pr.idx)
  · simp [ParamShadow.access, ParamShadow.deadMark, hna]; rfl
  · obtain ⟨hrn, hro, hin, hd⟩ := hr h
    cases hro' : pr.readonly <;> cases w <;> cases hd' : pr.dead <;>
      simp_all [ParamShadow.access, ParamShadow.deadMark] <;> rfl

theorem ParamShadow.access_passes {aid : Nat} {T : List Root} {w : Bool} {pr : ParamShadow}
    (h : pr.passes aid T w = true) (blk x n : Nat) (mk : Bool) :
    pr.access (T.any (Root.isArg aid pr.idx)) (!T.any (Root.isArg aid pr.idx)) blk x n w mk =
      .ok (pr, []) := by
  simp only [ParamShadow.passes, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.or_eq_false_iff] at h
  refine ParamShadow.access_ok h.1 (fun hr => ?_) blk x n mk
  simp only [hr, Bool.true_eq_false, false_or] at h
  obtain ⟨-, ⟨⟨⟨⟨hrn, hro⟩, -⟩, hin⟩, hd⟩⟩ := h
  exact ⟨hrn, by rcases hro with h | h <;> simp [h], by simpa using hin,
    by rcases hd with h | h <;> simp [h]⟩

theorem ParamShadow.access_blocks {aid : Nat} {T : List Root} {w : Bool} {pr : ParamShadow}
    (h : pr.blocks aid T w = true) (blk x n : Nat) (mk : Bool) :
    ∃ e, pr.access (T.any (Root.isArg aid pr.idx)) (!T.any (Root.isArg aid pr.idx)) blk x n w
      mk = .error e := by
  simp only [ParamShadow.blocks, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hr, h⟩ := h
  rcases h with h | h
  · exact ⟨_, by simp [ParamShadow.access, ParamShadow.deadMark, hr, h]; rfl⟩
  · by_cases hn : pr.readnone = true
    · exact ⟨_, by simp [ParamShadow.access, ParamShadow.deadMark, hr, hn]; rfl⟩
    · exact ⟨_, by simp [ParamShadow.access, ParamShadow.deadMark, hr, hn, h.1, h.2]; rfl⟩

theorem ParamShadow.accessAll_passes (aid : Nat) (blk : BlockId) (T : List Root) (x n : Nat)
    (w mk : Bool) : ∀ prs : List ParamShadow, prs.all (ParamShadow.passes aid T w) = true →
      ParamShadow.accessAll aid blk [T] x n w mk prs = .ok (prs, [])
  | [], _ => rfl
  | pr :: prs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := ParamShadow.accessAll_passes aid blk T x n w mk prs h.2
    simp only [ParamShadow.accessAll, List.any_cons, List.any_nil, Bool.or_false,
      ParamShadow.access_passes h.1, ih]
    rfl

/-- Plain shadows (`ParamShadow.plain`) that do not forbid the access leave it unchanged. -/
theorem ParamShadow.accessAll_plain (aid : Nat) (blk : BlockId) (T : List Root) (x n : Nat)
    (w mk : Bool) : ∀ prs : List ParamShadow, prs.all (ParamShadow.plainFor aid T) = true →
      prs.any (ParamShadow.blocks aid T w) = false →
      ParamShadow.accessAll aid blk [T] x n w mk prs = .ok (prs, [])
  | [], _, _ => rfl
  | pr :: prs, h, hb => by
    simp only [List.all_cons, Bool.and_eq_true, List.any_cons, Bool.or_eq_false_iff] at h hb
    have ih := ParamShadow.accessAll_plain aid blk T x n w mk prs h.2 hb.2
    have hp := ParamShadow.plainFor_iff h.1
    have hacc := ParamShadow.access_ok (aid := aid) (T := T) (w := w) (pr := pr) hp.1
      (fun hr => by
        simp only [ParamShadow.blocks, hr, Bool.true_and, Bool.or_eq_false_iff] at hb
        exact ⟨hb.1.1, hb.1.2, (hp.2 hr).1, by simp [(hp.2 hr).2]⟩) blk x n mk
    simp only [ParamShadow.accessAll, List.any_cons, List.any_nil, Bool.or_false, hacc, ih]
    rfl

/-- Plain shadows one of which forbids the access: UB. -/
theorem ParamShadow.accessAll_blocks (aid : Nat) (blk : BlockId) (T : List Root) (x n : Nat)
    (w mk : Bool) : ∀ prs : List ParamShadow, prs.all (ParamShadow.plainFor aid T) = true →
      prs.any (ParamShadow.blocks aid T w) = true →
      ∃ e, ParamShadow.accessAll aid blk [T] x n w mk prs = .error e
  | [], _, hb => by simp at hb
  | pr :: prs, h, hb => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    by_cases hpr : pr.blocks aid T w = true
    · obtain ⟨e, he⟩ := ParamShadow.access_blocks hpr blk x n mk
      refine ⟨e, ?_⟩
      simp only [ParamShadow.accessAll, List.any_cons, List.any_nil, Bool.or_false, he]; rfl
    · have hb' : prs.any (ParamShadow.blocks aid T w) = true := by
        simp only [List.any_cons, Bool.or_eq_true] at hb; simp_all
      obtain ⟨e, he⟩ := ParamShadow.accessAll_blocks aid blk T x n w mk prs h.2 hb'
      have hp := ParamShadow.plainFor_iff h.1
      have hacc := ParamShadow.access_ok (aid := aid) (T := T) (w := w) (pr := pr) hp.1
        (fun hr => by
          simp only [ParamShadow.blocks, hr, Bool.true_and, Bool.or_eq_true, not_or,
            Bool.not_eq_true] at hpr
          exact ⟨hpr.1, by simpa using hpr.2, (hp.2 hr).1, by simp [(hp.2 hr).2]⟩) blk x n mk
      refine ⟨e, ?_⟩
      simp only [ParamShadow.accessAll, List.any_cons, List.any_nil, Bool.or_false, hacc, he]; rfl

/-- Activations whose shadows let the access pass leave every shadow unchanged. -/
theorem Act.accessAll_shadows (blk : BlockId) (T : List Root) (x n : Nat) (w mk : Bool) :
    ∀ as : List Act, as.all (fun a => a.params.all (ParamShadow.passes a.id T w)) = true →
      Act.accessAll blk [T] x n w mk as = .ok (as, [])
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := Act.accessAll_shadows blk T x n w mk as h.2
    have hp := ParamShadow.accessAll_passes a.id blk T x n w mk a.params h.1
    rcases a with ⟨mem, argmem, nofree, nocb, mark, id, params, written, ia, er, ns⟩
    simp only [Act.accessAll, ih] at hp ⊢
    cases params with
    | nil => rfl
    | cons pr prs => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hp]; rfl

theorem Act.accessAll_passes (blk : BlockId) (T : List Root) (x n : Nat) (w mk : Bool)
    (as : List Act) (h : as.all (Act.passes T w) = true) :
    Act.accessAll blk [T] x n w mk as = .ok (as, []) :=
  Act.accessAll_shadows blk T x n w mk as (List.all_eq_true.mpr fun a ha => by
    have := List.all_eq_true.mp h a ha
    simp only [Act.passes, Bool.and_eq_true] at this
    exact this.1.2)

/-- The top activation, with plain shadows none of which forbids the access, above activations that
let it pass: nothing changes. -/
theorem Act.accessAll_top (blk : BlockId) (T : List Root) (x n : Nat) (w mk : Bool) {a : Act}
    {rest : List Act} (hp : a.params.all (ParamShadow.plainFor a.id T) = true)
    (hb : a.params.any (ParamShadow.blocks a.id T w) = false)
    (hr : rest.all (fun a => a.params.all (ParamShadow.passes a.id T w)) = true) :
    Act.accessAll blk [T] x n w mk (a :: rest) = .ok (a :: rest, []) := by
  have ih := Act.accessAll_shadows blk T x n w mk rest hr
  have hpa := ParamShadow.accessAll_plain a.id blk T x n w mk a.params hp hb
  rcases a with ⟨mem, argmem, nofree, nocb, mark, id, params, written, ia, er, ns⟩
  simp only [Act.accessAll, ih] at hpa ⊢
  cases params with
  | nil => rfl
  | cons pr prs => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hpa]; rfl

theorem Act.accessAll_top_error (blk : BlockId) (T : List Root) (x n : Nat) (w mk : Bool)
    {a : Act} (rest : List Act) (hp : a.params.all (ParamShadow.plainFor a.id T) = true)
    (hb : a.params.any (ParamShadow.blocks a.id T w) = true) :
    ∃ e, Act.accessAll blk [T] x n w mk (a :: rest) = .error e := by
  obtain ⟨e, he⟩ := ParamShadow.accessAll_blocks a.id blk T x n w mk a.params hp hb
  refine ⟨e, ?_⟩
  rcases a with ⟨mem, argmem, nofree, nocb, mark, id, params, written, ia, er, ns⟩
  simp only at he
  cases params with
  | nil => simp at hb
  | cons pr prs =>
    simp only [Act.accessAll, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, he]; rfl

theorem Act.not_forbids_of_passes {a : Act} {T : List Root} {w : Bool} (h : a.passes T w = true)
    (b : BlockId) (k : BlockMeta) : a.forbids Mem.since (a.basedOn T) b k w = false := by
  simp only [Act.passes, Bool.and_eq_true] at h
  simp [Act.forbids, h.1.1]

theorem Act.noteWrite_of_passes {a : Act} {T : List Root} (h : a.passes T true = true)
    (since : Nat → BlockId → Bool) (b : BlockId) (k : BlockMeta) (x n : Nat) :
    a.noteWrite since b k x n = a := by
  simp only [Act.passes, Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h
  exact Act.noteWrite_of_not_tracks h.2 since b k x n

theorem Act.restrictsRead_of_passes {a : Act} {q : Ptr} (h : a.passes q.tags false = true)
    (k : BlockMeta) : a.restrictsRead Mem.since q k = false := by
  simp only [Act.passes, Bool.and_eq_true] at h
  obtain ⟨⟨hr, hp⟩, -⟩ := h
  have hw : (a.right (a.argOf q) == .write) = false := by
    simp only [Act.argOf]
    revert hr; cases a.right (a.basedOn q.tags) <;> simp [Access.allows]
  have hwo : (a.params.any fun pr => pr.writeonly && q.tags.any (Root.isArg a.id pr.idx)) =
      false := by
    rw [List.any_eq_false]
    intro pr hpr
    have := List.all_eq_true.mp hp pr hpr
    simp only [ParamShadow.passes, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, Bool.not_false, Bool.and_true] at this
    rcases this.2 with h1 | h1 <;> simp [h1]
  simp [Act.restrictsRead, hw, hwo]

theorem Act.restrictsRead_of_quiet {a : Act} (h : a.quiet = true) (q : Ptr) (k : BlockMeta) :
    a.restrictsRead Mem.since q k = false := by
  simp only [Act.quiet, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at h
  have hw : (a.right (a.argOf q) == .write) = false := by
    simp only [Act.tracksWrites, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [Act.right]; split <;> simp [h.2.1.1]
  simp [Act.restrictsRead, hw, h.1]

/-- An outer activation (`Act.laxFor`) lets the access pass. -/
theorem Act.passes_of_laxFor {T : List Root} {w : Bool} {a : Act} (h : a.laxFor T = true) :
    a.passes T w = true := by
  simp only [Act.laxFor, Act.lax, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hm, -⟩, ht⟩, hna⟩, hT⟩ := h
  have hb : a.basedOn T = false := by simp [Act.basedOn, hT]
  have hp : a.params.all (ParamShadow.passes a.id T w) = true :=
    List.all_eq_true.mpr fun pr hpr => by
      have h1 := List.all_eq_true.mp hna pr hpr
      have h2 : T.any (Root.isArg a.id pr.idx) = false :=
        List.any_eq_false.mpr fun r hr hi => by
          have := List.any_eq_false.mp hT r hr
          exact this (Root.ofAct_of_isArg hi)
      simp_all [ParamShadow.passes]
  simp [Act.passes, hb, Act.right, hm, Access.allows, hp, ht]

theorem Act.noteWrite_of_laxFor {T : List Root} {a : Act} (h : a.laxFor T = true)
    (since : Nat → BlockId → Bool) (b : BlockId) (k : BlockMeta) (x n : Nat) :
    a.noteWrite since b k x n = a :=
  Act.noteWrite_of_passes (Act.passes_of_laxFor h) since b k x n

/-- The usual way to meet `Act.laxFor` for a pointer based on the top activation `a`'s
parameters: an outer activation that is `Act.lax` and not `a`. -/
theorem Act.laxFor_of_ne {a a' : Act} {T : List Root} (hT : T.all (Root.ofAct a.id) = true)
    (hl : a'.lax = true) (hne : a'.id ≠ a.id) : a'.laxFor T = true := by
  simp only [Act.laxFor, hl, Bool.true_and, Bool.not_eq_true']
  exact List.any_eq_false.mpr fun r hr hr' => by
    have := List.all_eq_true.mp hT r hr
    cases r <;> simp_all [Root.ofAct]

theorem Act.all_laxFor_of_ne {a : Act} {rest : List Act} {T : List Root}
    (hT : T.all (Root.ofAct a.id) = true)
    (h : rest.all (fun a' => a'.lax && a'.id != a.id) = true) :
    rest.all (Act.laxFor T) = true :=
  List.all_eq_true.mpr fun a' ha' => by
    have := List.all_eq_true.mp h a' ha'
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact Act.laxFor_of_ne hT this.1 this.2

theorem St.setActs_of_eq {s : St} {l : List Act} (h : s.acts = l) : s.setActs l = s := by
  rw [← h]; rfl

/-! ### The verdict on an access no rule forbids, case by case

`accessVerdict` on a pointer whose roots are live (`St.rootSets_of_live`: its own root set is the
only one) and whose access no live activation forbids (`Act.forbids`): no verdict when its block
does not exist or every activation is quiet, else the activations `Act.accessAll` leaves (noted
for a write) and the read's mask; then the effect check's run (`checkEffect_run_none`,
`checkEffect_run_some`). The run lemmas of the passing, noted, marked and read-back accesses are
these cases. -/

/-- The `errno` view keeps every activation's id: no root's verdict changes. -/
theorem rootsForbid_errnoView (acts : List Act) (T : List Root) (x n : Nat) (w : Bool) :
    rootsForbid (acts.map Act.errnoView) T x n w = rootsForbid acts T x n w := by
  have h : ∀ a : Nat, (acts.map Act.errnoView).any (·.id == a) = acts.any (·.id == a) := by
    intro a; simp [List.any_map, Function.comp_def, Act.errnoView]
  unfold rootsForbid
  simp only [h]

/-- **`accessVerdict` outside the `errno` object** (`StG.errnoAt`): `accessCheckIn`'s judgement
under the activations' own rights. -/
theorem accessVerdict_of_not_errno {s : St} {q : Ptr} (he : s.errnoAt q.blk = false) (n : Nat)
    (w mk : Bool) :
    accessVerdict s q n w mk = (do
      match ← accessCheckIn s q.blk q.off.toNat (s.rootSets q) n w mk with
      | none => return none
      | some (k, acts, pz) =>
        return some (k, acts, pz, if w then [] else
          (s.rootSets q).flatMap fun T =>
            unreadBytes Mem.since { q with tags := T } k q.off.toNat n acts)) := by
  unfold accessVerdict accessVerdictIn
  simp only [accessCheck_of_not_errno he, he, Bool.false_eq_true, ↓reduceIte, HeapReg.since_mem]
  rfl

theorem accessVerdict_noBlock {s : St} {q : Ptr} (hl : q.tags.all (Root.live s.acts) = true)
    (hk : s.mem.meta? q.blk = none) (n : Nat) (w mk : Bool) :
    accessVerdict s q n w mk = .ok none := by
  have hroots : [q.tags].findSome? (rootsForbid s.acts · q.off.toNat n w) = none := by
    simp [rootsForbid_of_live hl]
  have hroots' : [q.tags].findSome? (rootsForbid (s.acts.map Act.errnoView) · q.off.toNat n w) =
      none := by
    simp [rootsForbid_errnoView, rootsForbid_of_live hl]
  rw [St.accessVerdict_eq]
  unfold accessVerdictIn accessCheck
  rw [St.rootSets_of_live hl]
  split
  · simp [accessCheckIn, StG.errnoView, hroots', hk, bind, Except.bind, pure, Except.pure,
      Functor.map, Except.map]
  · simp [accessCheckIn, hroots, hk, bind, Except.bind, pure, Except.pure]

theorem accessVerdict_quiet {s : St} {q : Ptr} (hl : q.tags.all (Root.live s.acts) = true)
    (hen : s.errnoAt q.blk = false) {k : BlockMeta} (hk : s.mem.meta? q.blk = some k) {w : Bool}
    (hf : (s.acts.any fun a => a.forbids Mem.since (a.basedOn q.tags) q.blk k w) = false)
    (hall : s.acts.all (·.quiet) = true) (n : Nat) (mk : Bool) :
    accessVerdict s q n w mk = .ok none := by
  have hroots : [q.tags].findSome? (rootsForbid s.acts · q.off.toNat n w) = none := by
    simp [rootsForbid_of_live hl]
  have hf' : (s.acts.any fun a => [q.tags].any fun T =>
      a.forbids Mem.since (a.basedOn T) q.blk k w) =
      false := by simpa using hf
  rw [accessVerdict_of_not_errno hen]
  unfold accessCheckIn
  rw [St.rootSets_of_live hl]
  simp only [St.liveActsFor_eq, hroots, hk, HeapReg.recsOf_mem, HeapReg.since_mem, hf', hall, Bool.false_eq_true, ↓reduceIte]
  simp [bind, Except.bind, pure, Except.pure]

theorem accessVerdict_accessAll {s : St} {q : Ptr} (hl : q.tags.all (Root.live s.acts) = true)
    (hen : s.errnoAt q.blk = false) {k : BlockMeta} (hk : s.mem.meta? q.blk = some k) {w : Bool}
    (hf : (s.acts.any fun a => a.forbids Mem.since (a.basedOn q.tags) q.blk k w) = false)
    (hall : s.acts.all (·.quiet) = false) {n : Nat} {mk : Bool} {acts : List Act} {pz : List Nat}
    (hacc : Act.accessAll q.blk [q.tags] q.off.toNat n w mk s.acts = .ok (acts, pz)) :
    accessVerdict s q n w mk = .ok (some (k,
      if w then acts.map (Act.noteWrite Mem.since q.blk k q.off.toNat n) else acts, pz,
      if w then [] else unreadBytes Mem.since q k q.off.toNat n acts)) := by
  have hroots : [q.tags].findSome? (rootsForbid s.acts · q.off.toNat n w) = none := by
    simp [rootsForbid_of_live hl]
  have hf' : (s.acts.any fun a => [q.tags].any fun T =>
      a.forbids Mem.since (a.basedOn T) q.blk k w) =
      false := by simpa using hf
  rw [accessVerdict_of_not_errno hen]
  unfold accessCheckIn
  rw [St.rootSets_of_live hl]
  simp only [St.liveActsFor_eq, hroots, hk, HeapReg.recsOf_mem, HeapReg.since_mem, hf', hall, Bool.false_eq_true, ↓reduceIte, hacc]
  cases w <;> simp [bind, Except.bind, pure, Except.pure]

/-- The effect check with no verdict: nothing changes, no byte masked. -/
theorem checkEffect_run_none {s : St} {q : Ptr} {n : Nat} {w : Bool} (hA : s.accessFree = false)
    (hv : accessVerdict s q n w true = .ok none) (o : Orc) :
    (checkEffect (.val q) n w).run o s = .ret [] (.ok [], s) := by
  unfold checkEffect
  rw [M.run_get_bind]
  simp only [hA, Bool.false_eq_true, ↓reduceIte, hv]; rfl

/-- The effect check with a verdict that poisons nothing: the new activations, the mask. -/
theorem checkEffect_run_some {s : St} {q : Ptr} {n : Nat} {w : Bool} (hA : s.accessFree = false)
    {k : BlockMeta} {acts : List Act} {ur : List Nat}
    (hv : accessVerdict s q n w true = .ok (some (k, acts, [], ur))) (o : Orc) :
    (checkEffect (.val q) n w).run o s = .ret [] (.ok ur, s.setActs acts) := by
  unfold checkEffect
  rw [M.run_get_bind]
  simp only [hA, Bool.false_eq_true, ↓reduceIte, hv, List.isEmpty_nil]; rfl

/-! ### Exempt blocks: own `alloca`s, constants read (`StG.passesAt`)

An activation whose right does not allow an access still lets it through when the block is
exempt for it (`Act.exempt`, `LangRef c46feed:2341-2344`): a stack block made while it runs, and
for a read a constant or code. So under `memory(none)` or `memory(argmem: …)` a function's stores
and loads into its own `alloca` pass, as do its reads of a constant table, and so do those of its
callees, at any depth. `StG.passesAt` is `StG.passes` with that exemption, block by block;
`StG.passesPtr` reads the block's metadata from memory (`Mem.meta?`). -/

theorem Act.passesAt_of_passes {a : Act} {T : List Root} {w : Bool} (h : a.passes T w = true)
    (b : BlockId) (k : BlockMeta) : a.passesAt T b k w = true := by
  simp [Act.passesAt, h]

/-- An exempt block (`Act.exempt`) passes whatever the right, given the shadows. -/
theorem Act.passesAt_of_exempt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta} {w : Bool}
    (he : a.exempt Mem.since b k w = true) (hs : a.params.all (ParamShadow.passes a.id T w) = true) :
    a.passesAt T b k w = true := by
  simp [Act.passesAt, he, hs]

theorem Act.shadows_of_passesAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta} {w : Bool}
    (h : a.passesAt T b k w = true) : a.params.all (ParamShadow.passes a.id T w) = true := by
  simp only [Act.passesAt, Act.passes, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨-, h⟩, -⟩ | ⟨-, h⟩ <;> exact h

theorem Act.not_forbids_of_passesAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta}
    {w : Bool} (h : a.passesAt T b k w = true) : a.forbids Mem.since (a.basedOn T) b k w = false := by
  simp only [Act.passesAt, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨he, -⟩
  · exact Act.not_forbids_of_passes h b k
  · simp [Act.forbids, he]

theorem Act.noteWrite_of_passesAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta}
    (h : a.passesAt T b k true = true) (x n : Nat) : a.noteWrite Mem.since b k x n = a := by
  simp only [Act.passesAt, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨he, -⟩
  · exact Act.noteWrite_of_passes h _ b k x n
  · simp [Act.noteWrite, he]

theorem Act.restrictsRead_of_passesAt {a : Act} {q : Ptr} {k : BlockMeta}
    (h : a.passesAt q.tags q.blk k false = true) : a.restrictsRead Mem.since q k = false := by
  simp only [Act.passesAt, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨he, -⟩
  · exact Act.restrictsRead_of_passes h k
  · simp [Act.restrictsRead, he]

theorem Act.admitsWriteAt_of_passesAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta}
    (h : a.passesAt T b k true = true) : a.admitsWriteAt T b k = true := by
  simp only [Act.passesAt, Act.admitsWriteAt, Act.passes, Act.admitsWrite, Bool.or_eq_true,
    Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨h1, h2⟩, -⟩ | h
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr h

theorem Act.shadows_of_admitsWriteAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta}
    (h : a.admitsWriteAt T b k = true) : a.params.all (ParamShadow.passes a.id T true) = true := by
  simp only [Act.admitsWriteAt, Act.admitsWrite, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h

theorem Act.not_forbids_of_admitsWriteAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta}
    (h : a.admitsWriteAt T b k = true) : a.forbids Mem.since (a.basedOn T) b k true = false := by
  simp only [Act.admitsWriteAt, Act.admitsWrite, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h, -⟩ | ⟨he, -⟩
  · simp [Act.forbids, h]
  · simp [Act.forbids, he]

/-- `Act.exempt` reads the block's kind only. -/
theorem Act.exempt_congr (a : Act) (since : Nat → BlockId → Bool) (b : BlockId) {k k' : BlockMeta}
    (hk : k'.kind = k.kind) (w : Bool) : a.exempt since b k' w = a.exempt since b k w := by
  simp [Act.exempt, hk]

theorem Act.passesAt_congr {a : Act} {T : List Root} {b : BlockId} {k k' : BlockMeta}
    (hk : k'.kind = k.kind) (w : Bool) : a.passesAt T b k' w = a.passesAt T b k w := by
  simp only [Act.passesAt, Act.exempt_congr a _ b hk]

theorem Act.admitsWriteAt_congr {a : Act} {T : List Root} {b : BlockId} {k k' : BlockMeta}
    (hk : k'.kind = k.kind) : a.admitsWriteAt T b k' = a.admitsWriteAt T b k := by
  simp only [Act.admitsWriteAt, Act.exempt_congr a _ b hk]

theorem St.passesAt_of_passes {s : St} {T : List Root} {w : Bool} (h : s.passes T w = true)
    (b : BlockId) (k : BlockMeta) : s.passesAt T b k w = true := by
  simp only [StG.passes, StG.passesAt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, List.all_eq_true.mpr fun a ha => Act.passesAt_of_passes (List.all_eq_true.mp h.2 a ha)
    b k⟩

theorem St.admitsWriteAt_of_passesAt {s : St} {T : List Root} {b : BlockId} {k : BlockMeta}
    (h : s.passesAt T b k true = true) : s.admitsWriteAt T b k = true := by
  simp only [StG.passesAt, StG.admitsWriteAt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, List.all_eq_true.mpr fun a ha =>
    Act.admitsWriteAt_of_passesAt (List.all_eq_true.mp h.2 a ha)⟩

theorem St.admitsWriteAt_of_admitsWrite {s : St} {T : List Root} (h : s.admitsWrite T = true)
    (b : BlockId) (k : BlockMeta) : s.admitsWriteAt T b k = true := by
  simp only [StG.admitsWrite, StG.admitsWriteAt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, List.all_eq_true.mpr fun a ha => by
    simp [Act.admitsWriteAt, List.all_eq_true.mp h.2 a ha]⟩

/-- `StG.passesPtr` at a block whose metadata is known. -/
theorem St.passesPtr_of_meta {s : St} {q : Ptr} {k : BlockMeta} (hk : s.mem.meta? q.blk = some k)
    (w : Bool) (hen : s.errnoAt q.blk = false := by errno_free) : s.passesPtr q w = s.passesAt
        q.tags q.blk k w := by
  simp [StG.passesPtr, hk, hen]

theorem St.admitsWritePtr_of_meta {s : St} {q : Ptr} {k : BlockMeta}
    (hk : s.mem.meta? q.blk = some k) (hen : s.errnoAt q.blk = false := by errno_free) :
    s.admitsWritePtr q = s.admitsWriteAt q.tags q.blk k := by
  simp [StG.admitsWritePtr, hk, hen]

/-- The per-pointer predicates exclude the `errno` object's block. -/
theorem St.notErrno_of_passesPtr {s : St} {q : Ptr} {w : Bool} (h : s.passesPtr q w = true) :
    s.errnoAt q.blk = false := by
  simp only [StG.passesPtr, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1

theorem St.notErrno_of_admitsWritePtr {s : St} {q : Ptr} (h : s.admitsWritePtr q = true) :
    s.errnoAt q.blk = false := by
  simp only [StG.admitsWritePtr, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1

/-- `StG.errnoAt` reads the `errno` object alone. -/
theorem StG.errnoAt_congr {s s' : St} (h : s'.addrs.errno = s.addrs.errno) (b : BlockId)
    (hk : (s'.mem.meta? b).map (·.kind) = (s.mem.meta? b).map (·.kind)) :
    s'.errnoAt b = s.errnoAt b := by
  have hk' : (s'.mem.meta? b).any (·.kind.errnoKind) = (s.mem.meta? b).any (·.kind.errnoKind) :=
      by
    cases h1 : s'.mem.meta? b <;> cases h2 : s.mem.meta? b <;> simp_all
  simp only [StG.errnoAt, h, HeapReg.recsOf_mem, hk']

/-- `StG.passes` (no exemption used) gives `StG.passesPtr`. -/
theorem St.passesPtr_of_passes {s : St} {q : Ptr} {w : Bool} (h : s.passes q.tags w = true)
    (hen : s.errnoAt q.blk = false := by errno_free) : s.passesPtr q w = true := by
  simp only [StG.passesPtr, hen, Bool.not_false, Bool.true_and]
  split
  · exact St.passesAt_of_passes h _ _
  · simp only [StG.passes, Bool.and_eq_true] at h; exact h.1

theorem St.admitsWritePtr_of_admitsWrite {s : St} {q : Ptr} (h : s.admitsWrite q.tags = true)
    (hen : s.errnoAt q.blk = false := by errno_free) : s.admitsWritePtr q = true := by
  simp only [StG.admitsWritePtr, hen, Bool.not_false, Bool.true_and]
  split
  · exact St.admitsWriteAt_of_admitsWrite h _ _
  · simp only [StG.admitsWrite, Bool.and_eq_true] at h; exact h.1

theorem St.admitsWritePtr_of_passesPtr {s : St} {q : Ptr} (h : s.passesPtr q true = true) :
    s.admitsWritePtr q = true := by
  have hen := St.notErrno_of_passesPtr h
  simp only [StG.passesPtr, hen, Bool.not_false, Bool.true_and] at h
  simp only [StG.admitsWritePtr, hen, Bool.not_false, Bool.true_and]
  split
  · rename_i k hk
    rw [hk] at h
    exact St.admitsWriteAt_of_passesAt h
  · rename_i hk
    rw [hk] at h
    exact h

theorem St.live_of_passesPtr {s : St} {q : Ptr} {w : Bool} (h : s.passesPtr q w = true) :
    q.tags.all (Root.live s.acts) = true := by
  simp only [StG.passesPtr, Bool.and_eq_true] at h
  replace h := h.2
  split at h
  · simp only [StG.passesAt, Bool.and_eq_true] at h; exact h.1
  · exact h

theorem St.live_of_admitsWritePtr {s : St} {q : Ptr} (h : s.admitsWritePtr q = true) :
    q.tags.all (Root.live s.acts) = true := by
  simp only [StG.admitsWritePtr, Bool.and_eq_true] at h
  replace h := h.2
  split at h
  · simp only [StG.admitsWriteAt, Bool.and_eq_true] at h; exact h.1
  · exact h

/-- **`StG.passesPtr` reads the activations and the kind of the pointer's block**: a state with the
same activations and the block of the same kind (a store, an `alloca` of another block, a callee
that keeps the metadata) gives the same verdict. -/
theorem St.passesPtr_congr {s s' : St} {q : Ptr} (he : s'.acts = s.acts)
    (hk : (s'.mem.meta? q.blk).map (·.kind) = (s.mem.meta? q.blk).map (·.kind)) (w : Bool)
    (hen : s'.addrs.errno = s.addrs.errno := by errno_free) :
    s'.passesPtr q w = s.passesPtr q w := by
  have hea : s'.errnoAt q.blk = s.errnoAt q.blk := StG.errnoAt_congr hen q.blk hk
  cases hx : s.errnoAt q.blk
  case true => simp [StG.passesPtr, hx, hea]
  cases h' : s'.mem.meta? q.blk with
  | none =>
    cases h : s.mem.meta? q.blk with
    | none => simp [StG.passesPtr, h, h', he, hx, hea]
    | some k => rw [h', h] at hk; cases hk
  | some k' =>
    cases h : s.mem.meta? q.blk with
    | none => rw [h', h] at hk; cases hk
    | some k =>
      rw [h', h] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      rw [St.passesPtr_of_meta h' w (hea.trans hx), St.passesPtr_of_meta h w hx]
      simp only [StG.passesAt, he, show Act.passesAt q.tags q.blk k' w =
        Act.passesAt q.tags q.blk k w from funext fun _ => Act.passesAt_congr hk w]

theorem St.admitsWritePtr_congr {s s' : St} {q : Ptr} (he : s'.acts = s.acts)
    (hk : (s'.mem.meta? q.blk).map (·.kind) = (s.mem.meta? q.blk).map (·.kind))
    (hen : s'.addrs.errno = s.addrs.errno := by errno_free) :
    s'.admitsWritePtr q = s.admitsWritePtr q := by
  have hea : s'.errnoAt q.blk = s.errnoAt q.blk := StG.errnoAt_congr hen q.blk hk
  cases hx : s.errnoAt q.blk
  case true => simp [StG.admitsWritePtr, hx, hea]
  cases h' : s'.mem.meta? q.blk with
  | none =>
    cases h : s.mem.meta? q.blk with
    | none => simp [StG.admitsWritePtr, h, h', he, hx, hea]
    | some k => rw [h', h] at hk; cases hk
  | some k' =>
    cases h : s.mem.meta? q.blk with
    | none => rw [h', h] at hk; cases hk
    | some k =>
      rw [h', h] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      rw [St.admitsWritePtr_of_meta h' (hea.trans hx), St.admitsWritePtr_of_meta h hx]
      simp only [StG.admitsWriteAt, he, show Act.admitsWriteAt q.tags q.blk k' =
        Act.admitsWriteAt q.tags q.blk k from funext fun _ => Act.admitsWriteAt_congr hk]

/-- **The effect check of an access that every live activation lets pass or exempts**
(`StG.passesPtr`): nothing changes, no byte masked. With the exemption of
`LangRef c46feed:2341-2344`: a store into the function's own `alloca` under `memory(none)`, a read
of a constant under `memory(argmem: read)`, at any depth of calls. -/
theorem checkEffect_passesPtr_run {q : Ptr} (n : Nat) (w : Bool) (o : Orc) (s : St)
    (h : s.passesPtr q w = true) :
    (checkEffect (.val q) n w).run o s = .ret [] (.ok [], s) := by
  have hen := St.notErrno_of_passesPtr h
  by_cases hA : s.accessFree = true
  · unfold checkEffect
    rw [M.run_get_bind]
    simp only [hA, ↓reduceIte]; rfl
  have hA' : s.accessFree = false := by simpa using hA
  have hl := St.live_of_passesPtr h
  cases hk : s.mem.meta? q.blk with
  | none => exact checkEffect_run_none hA' (accessVerdict_noBlock hl hk n w true) o
  | some k =>
    rw [St.passesPtr_of_meta hk w hen] at h
    simp only [StG.passesAt, Bool.and_eq_true] at h
    have hf : (s.acts.any fun a => a.forbids Mem.since (a.basedOn q.tags) q.blk k w) = false :=
      List.any_eq_false.mpr fun a ha => by
        simp [Act.not_forbids_of_passesAt (List.all_eq_true.mp h.2 a ha)]
    cases hall : s.acts.all (·.quiet)
    · rw [checkEffect_run_some hA' (accessVerdict_accessAll hl hen hk hf hall
        (Act.accessAll_shadows q.blk q.tags q.off.toNat n w true s.acts
          (List.all_eq_true.mpr fun a ha =>
            Act.shadows_of_passesAt (List.all_eq_true.mp h.2 a ha))))]
      cases w
      · simp only [Bool.false_eq_true, ↓reduceIte, St.setActs_of_eq rfl,
          unreadBytes_of_none Mem.since q k _ _ fun a ha =>
            Act.restrictsRead_of_passesAt (List.all_eq_true.mp h.2 a ha)]
      · have hw : s.acts.map (Act.noteWrite Mem.since q.blk k q.off.toNat n) = s.acts :=
          (List.map_congr_left fun a ha =>
            Act.noteWrite_of_passesAt (List.all_eq_true.mp h.2 a ha) _ n).trans (List.map_id _)
        simp only [↓reduceIte, hw, St.setActs_of_eq rfl]
    · exact checkEffect_run_none hA' (accessVerdict_quiet hl hen hk hf hall n true) o

/-- **The effect check of a write that every live activation admits or exempts**
(`StG.admitsWritePtr`): the activations that track their writes and do not exempt the block note it
(`StG.noteWriteAt`), nothing else changes. With the exemption: a callee's
store through its `writeonly` parameter into its caller's own `alloca`, under a caller that is
`memory(none)`. -/
theorem checkEffect_notedPtr_run {s : St} {q : Ptr} (hA : s.accessFree = false)
    (h : s.admitsWritePtr q = true) (n : Nat) (o : Orc) :
    (checkEffect (.val q) n true).run o s = .ret [] (.ok [], s.noteWriteAt q n) := by
  have hen := St.notErrno_of_admitsWritePtr h
  have hl := St.live_of_admitsWritePtr h
  cases hk : s.mem.meta? q.blk with
  | none =>
    rw [checkEffect_run_none hA (accessVerdict_noBlock hl hk n true true)]
    simp only [StG.noteWriteAt, hk]
  | some k =>
    have ha : s.acts.all (Act.admitsWriteAt q.tags q.blk k) = true := by
      rw [St.admitsWritePtr_of_meta hk hen] at h
      simp only [StG.admitsWriteAt, Bool.and_eq_true] at h
      exact h.2
    have hf : (s.acts.any fun a => a.forbids Mem.since (a.basedOn q.tags) q.blk k true) = false :=
      List.any_eq_false.mpr fun a ha' => by
        simp [Act.not_forbids_of_admitsWriteAt (List.all_eq_true.mp ha a ha')]
    cases hall : s.acts.all (·.quiet)
    · rw [checkEffect_run_some hA (accessVerdict_accessAll hl hen hk hf hall
        (Act.accessAll_shadows q.blk q.tags q.off.toNat n true true s.acts
          (List.all_eq_true.mpr fun a ha' =>
            Act.shadows_of_admitsWriteAt (List.all_eq_true.mp ha a ha'))))]
      simp only [StG.noteWriteAt, hk, ↓reduceIte]
    · rw [checkEffect_run_none hA (accessVerdict_quiet hl hen hk hf hall n true)]
      have hw : s.acts.map (Act.noteWrite Mem.since q.blk k q.off.toNat n) = s.acts :=
        (List.map_congr_left fun a ha' => Act.noteWrite_of_not_tracks (by
          have := List.all_eq_true.mp hall a ha'
          simp only [Act.quiet, Bool.and_eq_true, Bool.not_eq_true'] at this
          exact this.2) _ _ _ _ _).trans (List.map_id _)
      simp only [StG.noteWriteAt, hk, hw, St.setActs_of_eq rfl]

end

/-! ### The top activation's verdict -/

section
variable [Who]

/-- **State `s` judges an access through `q` by its top activation `a` alone**: the activations are
`a :: rest`, the check runs (`StG.accessFree` fails: a root exists, `bindRoots` sets `St.tagged`),
`q` carries roots of `a`'s parameters only (none: an access based on no parameter), `a`'s shadows
update nothing on the access (`ParamShadow.plainFor`: an `initializes` parameter's shadow only for
pointers not based on it, whose stores `EffectMarked` takes), and the outer activations restrict
nothing through `q` (`Act.laxFor`). What entering a function with Clang's default `-O1` attributes
from a caller that restricts nothing gives, for every access but those through an out-parameter
(`initializes`). -/
structure St.TopJudges (s : St) (a : Act) (rest : List Act) (q : Ptr) : Prop where
  acts : s.acts = a :: rest
  checked : s.accessFree = false
  roots : q.tags.all (Root.ofAct a.id) = true
  plain : a.params.all (ParamShadow.plainFor a.id q.tags) = true
  outer : rest.all (Act.laxFor q.tags) = true
  /-- The block is not the `errno` object, which `errnomem` alone judges (`StG.errnoAt`). -/
  notErrno : s.errnoAt q.blk = false

end

section
variable {w : Who}

theorem St.TopJudges.live {s : St} {a : Act} {rest : List Act} {q : Ptr}
    (hj : s.TopJudges a rest q) : q.tags.all (Root.live s.acts) = true :=
  List.all_eq_true.mpr fun r hr' =>
    Root.live_of_ofAct (hj.acts ▸ List.mem_cons_self) (List.all_eq_true.mp hj.roots r hr')

theorem St.accessFree_of_tagged {s : St} (h : s.tagged = true) : s.accessFree = false := by
  simp [StG.accessFree, h]

/-- The outer activations restrict nothing and are not `a`, as the entry states it: the state
with them alone is `StG.untaggedFree`, and their ids differ from `a`'s. -/
theorem Act.all_lax_ne_of_untaggedFree {s : St} {a : Act} {rest : List Act}
    (hu : (s.setActs rest).untaggedFree = true) (hid : rest.all (·.id != a.id) = true) :
    rest.all (fun a' => a'.lax && a'.id != a.id) = true :=
  List.all_eq_true.mpr fun a' ha' => by
    simp only [Bool.and_eq_true]
    exact ⟨List.all_eq_true.mp hu a' ha', List.all_eq_true.mp hid a' ha'⟩

/-- `St.TopJudges` for parameter `i`'s pointer (`Root.arg a.id i keep`, `bindRoots`), from the facts
the entry's precondition states (`s.tagged`; the outer activations `StG.untaggedFree` and not
`a`). The activation may be `{ a₀ with written := w }`: nothing here reads `written`. -/
theorem St.TopJudges.arg {s : St} {a : Act} {rest : List Act} {q : Ptr} {i : Nat} {keep : Keep}
    (hs : s.acts = a :: rest) (ht : s.tagged = true) (hq : q.tags = [.arg a.id i keep])
    (hp : a.params.all ParamShadow.plain = true) (hu : (s.setActs rest).untaggedFree = true)
    (hid : rest.all (·.id != a.id) = true) (hen : s.errnoAt q.blk = false := by errno_free) :
        s.TopJudges a rest q :=
  have hT : q.tags.all (Root.ofAct a.id) = true := by simp [hq, Root.ofAct]
  ⟨hs, St.accessFree_of_tagged ht, hT, ParamShadow.all_plainFor_of_plain hp _ _,
    Act.all_laxFor_of_ne hT (Act.all_lax_ne_of_untaggedFree hu hid), hen⟩

theorem unreadBytes_top {q : Ptr} {k : BlockMeta} {x n : Nat} {a : Act} {rest : List Act}
    (h : ∀ a' ∈ rest, a'.restrictsRead Mem.since q k = false) :
    unreadBytes Mem.since q k x n (a :: rest) = unreadBytes Mem.since q k x n [a] := by
  have hr : ∀ y, (rest.any fun a' => a'.unreadAt Mem.since q k y) = false := fun y =>
    List.any_eq_false.mpr fun a' ha' => by simp [Act.unreadAt, h a' ha']
  simp only [unreadBytes, List.any_cons, hr, Bool.or_false, List.any_nil]

end

/-! ### Several judging activations (nested calls) -/

section
variable [Who]

/-- **State `s` judges an access through `q` (a write when `w`) by its top activation `a`, the
others letting it pass**: the activations are `a :: rest`, the check runs, `q`'s roots forbid
nothing (`Root.live`), `a`'s shadows update nothing (`ParamShadow.plainFor`), and each outer
activation lets the access pass unchanged or exempts `q`'s block (`Act.passesAt`: through a pointer
based on one of its parameters, by its `argmem` right and that shadow; otherwise by its right on the
other kinds; or the block is its own `alloca`, or a constant read, `LangRef c46feed:2341-2344`).
`St.TopJudges` is the case where the outer activations restrict nothing (`St.TopJudges.judges`); an
`-O1` caller of an `-O1` callee is not: its activation judges the callee's accesses too (each live
activation checks every access made while it runs, its callees' included; docs: attributes and
operand bundles, "Limits on the callee"). -/
structure St.Judges (s : St) (a : Act) (rest : List Act) (q : Ptr) (w : Bool) : Prop where
  acts : s.acts = a :: rest
  checked : s.accessFree = false
  live : q.tags.all (Root.live s.acts) = true
  plain : a.params.all (ParamShadow.plainFor a.id q.tags) = true
  outer : ∀ k, s.mem.meta? q.blk = some k → rest.all (Act.passesAt q.tags q.blk k w) = true
  /-- The block is not the `errno` object, which `errnomem` alone judges (`StG.errnoAt`). -/
  notErrno : s.errnoAt q.blk = false

end

section
variable {w : Who}

theorem St.TopJudges.judges {s : St} {a : Act} {rest : List Act} {q : Ptr}
    (hj : s.TopJudges a rest q) (w : Bool) : s.Judges a rest q w :=
  ⟨hj.acts, hj.checked, hj.live, hj.plain, fun _ _ => List.all_eq_true.mpr fun a' ha' =>
    Act.passesAt_of_passes (Act.passes_of_laxFor (List.all_eq_true.mp hj.outer a' ha')) _ _,
    hj.notErrno⟩

theorem accessCheck_judged {s : St} {a : Act} {rest : List Act} (hs : s.acts = a :: rest)
    {T : List Root} (hlive : T.all (Root.live s.acts) = true)
    (hp : a.params.all (ParamShadow.plainFor a.id T) = true) {b : BlockId} {k : BlockMeta}
    (hk : s.mem.meta? b = some k) (hen : s.errnoAt b = false) (x n : Nat) (w mk : Bool)
    (hrp : rest.all (Act.passesAt T b k w) = true) (hb : a.breaks T b k w = false) :
    (accessCheck s b x [T] n w mk = .ok none ∧ a.quiet = true) ∨
      accessCheck s b x [T] n w mk =
        .ok (some (k, (if w then a.noteWrite Mem.since b k x n else a) :: rest, [])) := by
  simp only [Act.breaks, Bool.or_eq_false_iff] at hb
  have hroots : [T].findSome? (rootsForbid s.acts · x n w) = none := by
    simp [rootsForbid_of_live hlive]
  have hf : (s.acts.any fun a' => [T].any fun T => a'.forbids Mem.since (a'.basedOn T) b k w) = false := by
    rw [hs]
    simp only [List.any_cons, List.any_nil, Bool.or_false, hb.1, Bool.false_or]
    exact List.any_eq_false.mpr fun a' ha' => by
      simp [Act.not_forbids_of_passesAt (List.all_eq_true.mp hrp a' ha')]
  rw [accessCheck_of_not_errno hen]
  unfold accessCheckIn
  simp only [St.liveActsFor_eq, hroots, hk, HeapReg.recsOf_mem, HeapReg.since_mem, hf, Bool.false_eq_true, ↓reduceIte]
  by_cases hall : s.acts.all (·.quiet) = true
  · left
    refine ⟨by simp [hall]; rfl, ?_⟩
    rw [hs] at hall; simp only [List.all_cons, Bool.and_eq_true] at hall; exact hall.1
  · right
    simp only [hall, Bool.false_eq_true, ↓reduceIte]
    rw [hs, Act.accessAll_top b T x n w mk hp hb.2 (List.all_eq_true.mpr fun a' ha' =>
      Act.shadows_of_passesAt (List.all_eq_true.mp hrp a' ha'))]
    cases w with
    | true =>
      have hw : rest.map (Act.noteWrite Mem.since b k x n) = rest :=
        (List.map_congr_left fun a' ha' =>
          Act.noteWrite_of_passesAt (List.all_eq_true.mp hrp a' ha') x n).trans (List.map_id _)
      simp [hw, bind, Except.bind, pure, Except.pure]
    | false => simp [bind, Except.bind, pure, Except.pure]

theorem accessCheck_top {s : St} {a : Act} {rest : List Act} (hs : s.acts = a :: rest)
    {T : List Root} (hT : T.all (Root.ofAct a.id) = true)
    (hp : a.params.all (ParamShadow.plainFor a.id T) = true) (hr : rest.all (Act.laxFor T) = true)
    {b : BlockId} {k : BlockMeta} (hk : s.mem.meta? b = some k) (hen : s.errnoAt b = false) (x n :
        Nat) (w mk : Bool)
    (hb : a.breaks T b k w = false) :
    (accessCheck s b x [T] n w mk = .ok none ∧ a.quiet = true) ∨
      accessCheck s b x [T] n w mk =
        .ok (some (k, (if w then a.noteWrite Mem.since b k x n else a) :: rest, [])) :=
  accessCheck_judged hs (List.all_eq_true.mpr fun r hr' =>
      Root.live_of_ofAct (hs ▸ List.mem_cons_self) (List.all_eq_true.mp hT r hr')) hp hk hen x n w
          mk
    (List.all_eq_true.mpr fun a' ha' =>
      Act.passesAt_of_passes (Act.passes_of_laxFor (List.all_eq_true.mp hr a' ha')) _ _) hb

/-- Shadows one of which forbids the access: UB, whatever the others (`ParamShadow.blocks`). -/
theorem ParamShadow.accessAll_error_of_any (aid : Nat) (blk : BlockId) (T : List Root)
    (x n : Nat) (w mk : Bool) : ∀ prs : List ParamShadow,
      prs.any (ParamShadow.blocks aid T w) = true →
      ∃ e, ParamShadow.accessAll aid blk [T] x n w mk prs = .error e
  | [], hb => by simp at hb
  | pr :: prs, hb => by
    by_cases hpr : pr.blocks aid T w = true
    · obtain ⟨e, he⟩ := ParamShadow.access_blocks hpr blk x n mk
      refine ⟨e, ?_⟩
      simp only [ParamShadow.accessAll, List.any_cons, List.any_nil, Bool.or_false, he]; rfl
    · have hb' : prs.any (ParamShadow.blocks aid T w) = true := by
        simp only [List.any_cons, Bool.or_eq_true] at hb; simp_all
      obtain ⟨e, he⟩ := ParamShadow.accessAll_error_of_any aid blk T x n w mk prs hb'
      cases hacc : pr.access (T.any (Root.isArg aid pr.idx)) (!T.any (Root.isArg aid pr.idx)) blk x
          n w mk with
      | error e' =>
        refine ⟨e', ?_⟩
        simp only [ParamShadow.accessAll, List.any_cons, List.any_nil, Bool.or_false, hacc]; rfl
      | ok r =>
        obtain ⟨pr', p1⟩ := r
        refine ⟨e, ?_⟩
        simp only [ParamShadow.accessAll, List.any_cons, List.any_nil, Bool.or_false, hacc, he]; rfl

/-- An activation one of whose shadows forbids the access makes `Act.accessAll` fail, wherever it
is among the live activations. -/
theorem Act.accessAll_error_of_blocks (blk : BlockId) (T : List Root) (x n : Nat) (w mk : Bool) :
    ∀ as : List Act, ∀ c ∈ as, c.params.any (ParamShadow.blocks c.id T w) = true →
      ∃ e, Act.accessAll blk [T] x n w mk as = .error e
  | [], c, hc, _ => by simp at hc
  | a :: as, c, hc, hb => by
    rcases List.mem_cons.mp hc with rfl | hc'
    · obtain ⟨e, he⟩ := ParamShadow.accessAll_error_of_any c.id blk T x n w mk c.params hb
      refine ⟨e, ?_⟩
      rcases c with ⟨mem, argmem, nofree, nocb, mark, id, params, written, ia, er, ns⟩
      simp only at he hb
      cases params with
      | nil => simp at hb
      | cons pr prs =>
        simp only [Act.accessAll, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, he]; rfl
    · obtain ⟨e, he⟩ := Act.accessAll_error_of_blocks blk T x n w mk as c hc' hb
      rcases a with ⟨mem, argmem, nofree, nocb, mark, id, params, written, ia, er, ns⟩
      cases params with
      | nil => exact ⟨e, by simp only [Act.accessAll, List.isEmpty_nil, ↓reduceIte, he]; rfl⟩
      | cons pr prs =>
        cases hpa : ParamShadow.accessAll id blk [T] x n w mk (pr :: prs) with
        | error e' =>
          exact ⟨e', by
            simp only [Act.accessAll, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hpa]
            rfl⟩
        | ok r =>
          obtain ⟨ps, p1⟩ := r
          exact ⟨e, by
            simp only [Act.accessAll, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hpa, he]
            rfl⟩

/-- **An access that some live activation forbids is UB** (`Act.breaks`), whichever it is: its
right of the access's kind, or one of its shadows. -/
theorem accessCheck_ub_of_breaks {s : St} {T : List Root} (hlive : T.all (Root.live s.acts) = true)
    {b : BlockId} {k : BlockMeta} (hk : s.mem.meta? b = some k) (hen : s.errnoAt b = false) (x n :
        Nat) (w mk : Bool)
    {c : Act} (hc : c ∈ s.acts) (hb : c.breaks T b k w = true) :
    ∃ e, accessCheck s b x [T] n w mk = .error e := by
  have hroots : [T].findSome? (rootsForbid s.acts · x n w) = none := by
    simp [rootsForbid_of_live hlive]
  rw [accessCheck_of_not_errno hen]
  unfold accessCheckIn
  simp only [St.liveActsFor_eq, hroots, hk, HeapReg.recsOf_mem, HeapReg.since_mem]
  simp only [Act.breaks, Bool.or_eq_true] at hb
  by_cases hf : (s.acts.any fun a' => [T].any fun T => a'.forbids Mem.since (a'.basedOn T) b k w) = true
  · simp only [hf, ↓reduceIte]; exact ⟨_, rfl⟩
  · have hfc : c.forbids Mem.since (c.basedOn T) b k w = false := by
      simp only [List.any_eq_true, not_exists, not_and, List.any_cons, List.any_nil,
        Bool.or_false] at hf
      simpa using hf c hc
    have hsh : c.params.any (ParamShadow.blocks c.id T w) = true := by simp_all
    have hq : s.acts.all (·.quiet) = false := by
      have : c.quiet = false := by
        cases hpa : c.params with
        | nil => simp [hpa] at hsh
        | cons _ _ => simp [Act.quiet, hpa]
      exact List.all_eq_false.mpr ⟨c, hc, by simp [this]⟩
    simp only [hf, hq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨e, he⟩ := Act.accessAll_error_of_blocks b T x n w mk s.acts c hc hsh
    rw [he]
    exact ⟨e, rfl⟩

theorem accessCheck_top_ub {s : St} {a : Act} {rest : List Act} (hs : s.acts = a :: rest)
    {T : List Root} (hT : T.all (Root.ofAct a.id) = true)
    (hp : a.params.all (ParamShadow.plainFor a.id T) = true) {b : BlockId} {k : BlockMeta}
    (hk : s.mem.meta? b = some k) (hen : s.errnoAt b = false) (x n : Nat) (w mk : Bool) (hb :
        a.breaks T b k w = true) :
    ∃ e, accessCheck s b x [T] n w mk = .error e :=
  have _ := hp
  accessCheck_ub_of_breaks (List.all_eq_true.mpr fun r hr' =>
      Root.live_of_ofAct (hs ▸ List.mem_cons_self) (List.all_eq_true.mp hT r hr')) hk hen x n w mk
    (hs ▸ List.mem_cons_self) hb

theorem accessVerdict_judged {s : St} {a : Act} {rest : List Act} (hs : s.acts = a :: rest)
    {q : Ptr} (hlive : q.tags.all (Root.live s.acts) = true)
    (hp : a.params.all (ParamShadow.plainFor a.id q.tags) = true) {k : BlockMeta}
    (hk : s.mem.meta? q.blk = some k) (hen : s.errnoAt q.blk = false)
    (n : Nat) (w mk : Bool) (hr : rest.all (Act.passesAt q.tags q.blk k w) = true)
    (hb : a.breaks q.tags q.blk k w = false) :
    (accessVerdict s q n w mk = .ok none ∧ a.quiet = true) ∨
      accessVerdict s q n w mk = .ok (some (k,
        (if w then a.noteWrite Mem.since q.blk k q.off.toNat n else a) :: rest, [],
        if w then [] else unreadBytes Mem.since q k q.off.toNat n [a])) := by
  unfold accessVerdict accessVerdictIn
  rw [St.rootSets_of_live hlive]
  rcases accessCheck_judged hs hlive hp hk hen q.off.toNat n w mk hr hb with ⟨hc, hq⟩ | hc
  · left; exact ⟨by simp [hc, bind, Except.bind, pure, Except.pure], hq⟩
  · right
    cases w with
    | true => simp [hc, bind, Except.bind, pure, Except.pure]
    | false =>
      have hrr : ∀ a' ∈ rest, a'.restrictsRead Mem.since q k = false := fun a' ha' =>
        Act.restrictsRead_of_passesAt (List.all_eq_true.mp hr a' ha')
      simp [hc, hen, bind, Except.bind, pure, Except.pure, unreadBytes_top hrr]

theorem accessVerdict_top {s : St} {a : Act} {rest : List Act} (hs : s.acts = a :: rest)
    {q : Ptr} (hT : q.tags.all (Root.ofAct a.id) = true)
    (hp : a.params.all (ParamShadow.plainFor a.id q.tags) = true)
    (hr : rest.all (Act.laxFor q.tags) = true)
    {k : BlockMeta} (hk : s.mem.meta? q.blk = some k) (hen : s.errnoAt q.blk = false) (n : Nat) (w
        mk : Bool)
    (hb : a.breaks q.tags q.blk k w = false) :
    (accessVerdict s q n w mk = .ok none ∧ a.quiet = true) ∨
      accessVerdict s q n w mk = .ok (some (k,
        (if w then a.noteWrite Mem.since q.blk k q.off.toNat n else a) :: rest, [],
        if w then [] else unreadBytes Mem.since q k q.off.toNat n [a])) :=
  accessVerdict_judged hs (List.all_eq_true.mpr fun r hr' =>
      Root.live_of_ofAct (hs ▸ List.mem_cons_self) (List.all_eq_true.mp hT r hr')) hp hk hen n w mk
    (List.all_eq_true.mpr fun a' ha' =>
      Act.passesAt_of_passes (Act.passes_of_laxFor (List.all_eq_true.mp hr a' ha')) _ _) hb

/-- **The effect check of an access the top activation `a` allows, the outer ones letting it pass**
(`St.Judges`, `Act.breaks` false): as `checkEffect_top_run`, `a`'s mask for a read, `a`'s note for a
write; the outer activations change nothing. -/
theorem checkEffect_judged_run {s : St} {a : Act} {rest : List Act} {q : Ptr} {w : Bool}
    (hj : s.Judges a rest q w) {k : BlockMeta} (hk : s.mem.meta? q.blk = some k) (n : Nat)
    (o : Orc) (hb : a.breaks q.tags q.blk k w = false) :
    (checkEffect (.val q) n w).run o s =
      .ret [] (.ok (if w then [] else unreadBytes Mem.since q k q.off.toNat n [a]),
        if w then s.setActs (a.noteWrite Mem.since q.blk k q.off.toNat n :: rest) else s) := by
  unfold checkEffect
  rw [M.run_get_bind]
  simp only [hj.checked, Bool.false_eq_true, ↓reduceIte]
  rcases accessVerdict_judged hj.acts hj.live hj.plain hk hj.notErrno n w true (hj.outer k hk) hb
      with
    ⟨hv, hq⟩ | hv
  · simp only [hv]
    have hnt : a.tracksWrites = false := by
      simp only [Act.quiet, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.2
    cases w with
    | true =>
      rw [Act.noteWrite_of_not_tracks hnt, St.setActs_of_eq hj.acts]; rfl
    | false =>
      rw [unreadBytes_of_none Mem.since q k _ _ (fun a' ha' => by
        simp only [List.mem_singleton] at ha'; subst ha'; exact Act.restrictsRead_of_quiet hq q k)]
      rfl
  · simp only [hv, List.isEmpty_nil]
    cases w with
    | true => rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ← hj.acts]; rfl

/-- **The effect check of an access the top activation `a` allows** (`St.TopJudges`,
`Act.breaks` false), through `q` into an existing block: a read returns the offsets of the bytes it
reads before `a` wrote them (`unreadBytes` under `a` alone: through a `writeonly` parameter, or
under a right `write`; LangRef `memory`, `LangRef c46feed:2337-2340`), and changes nothing; a write
returns no offset and is noted by `a` if it tracks its writes (`Act.noteWrite`: the post-state's top
activation records the bytes). -/
theorem checkEffect_top_run {s : St} {a : Act} {rest : List Act} (hs : s.acts = a :: rest)
    (hA : s.accessFree = false) {q : Ptr} (hT : q.tags.all (Root.ofAct a.id) = true)
    (hp : a.params.all (ParamShadow.plainFor a.id q.tags) = true)
    (hr : rest.all (Act.laxFor q.tags) = true)
    {k : BlockMeta} (hk : s.mem.meta? q.blk = some k) (n : Nat) (w : Bool) (o : Orc)
    (hb : a.breaks q.tags q.blk k w = false) (hen : s.errnoAt q.blk = false := by errno_free) :
    (checkEffect (.val q) n w).run o s =
      .ret [] (.ok (if w then [] else unreadBytes Mem.since q k q.off.toNat n [a]),
        if w then s.setActs (a.noteWrite Mem.since q.blk k q.off.toNat n :: rest) else s) :=
  checkEffect_judged_run ((St.TopJudges.mk hs hA hT hp hr hen).judges w) hk n o hb

/-- **The effect check of an access that some live activation forbids** (`Act.breaks`), the
pointer's roots forbidding nothing themselves: UB, the state unchanged. -/
theorem checkEffect_ub_of_breaks {s : St} (hA : s.accessFree = false) {q : Ptr}
    (hlive : q.tags.all (Root.live s.acts) = true) {k : BlockMeta}
    (hk : s.mem.meta? q.blk = some k) (hen : s.errnoAt q.blk = false) (n : Nat) (w : Bool) (o : Orc)
        {c : Act} (hc : c ∈ s.acts)
    (hb : c.breaks q.tags q.blk k w = true) :
    ∃ why, (checkEffect (.val q) n w).run o s = .ret [] (.error (.ub why), s) := by
  obtain ⟨e, he⟩ := accessCheck_ub_of_breaks hlive hk hen q.off.toNat n w true hc hb
  have hv : accessVerdict s q n w true = .error e := by
    unfold accessVerdict accessVerdictIn; rw [St.rootSets_of_live hlive]; simp [he, bind, Except.bind]
  refine ⟨e, ?_⟩
  unfold checkEffect
  rw [M.run_get_bind]
  simp only [hA, Bool.false_eq_true, ↓reduceIte, hv]
  rfl

/-- **The effect check of an access the top activation `a` forbids** (`Act.breaks`): UB, the state
unchanged. -/
theorem checkEffect_top_ub {s : St} {a : Act} {rest : List Act} (hs : s.acts = a :: rest)
    (hA : s.accessFree = false) {q : Ptr} (hT : q.tags.all (Root.ofAct a.id) = true)
    (hp : a.params.all (ParamShadow.plainFor a.id q.tags) = true)
    {k : BlockMeta} (hk : s.mem.meta? q.blk = some k) (n : Nat) (w : Bool) (o : Orc)
    (hb : a.breaks q.tags q.blk k w = true) (hen : s.errnoAt q.blk = false := by errno_free) :
    ∃ why, (checkEffect (.val q) n w).run o s = .ret [] (.error (.ub why), s) :=
  have _ := hp
  checkEffect_ub_of_breaks hA (List.all_eq_true.mpr fun r hr' =>
      Root.live_of_ofAct (hs ▸ List.mem_cons_self) (List.all_eq_true.mp hT r hr')) hk hen n w o
    (hs ▸ List.mem_cons_self) hb

/-- The effect check of an access to a block that does not exist: nothing (the access is UB). -/
theorem checkEffect_noBlock_run {s : St} {q : Ptr} (hl : q.tags.all (Root.live s.acts) = true)
    (hk : s.mem.meta? q.blk = none) (n : Nat) (w : Bool) (o : Orc) :
    (checkEffect (.val q) n w).run o s = .ret [] (.ok [], s) := by
  by_cases hA : s.accessFree = true
  · unfold checkEffect
    rw [M.run_get_bind]
    simp only [hA, ↓reduceIte]; rfl
  · exact checkEffect_run_none (by simpa using hA) (accessVerdict_noBlock hl hk n w true) o

theorem M.wp_of_run_error {α : Type} {x : M α} {o : Orc} {s s' : St} {e : Outcome}
    (hr : x.run o s = .ret [] (.error e, s')) (Q : α → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) (h : List Event) : wp x Q E o s h = E.1 e s' h := by
  obtain ⟨EU, D⟩ := E; rw [SemM.wp_eq, hr]; simp

end

section
variable [Who]

/-- **What the effect check of an access through `q`** (`n` bytes, a write when `w`) **leads to
under the top activation `a`** (`St.TopJudges`): `Q []` if the block does not exist (the access is
UB); the UB outcome, whatever its message, if `a` forbids the access (`Act.breaks`); for a write,
`Q []` at the state where `a` noted it (`Act.noteWrite`); for a read, `Q` with the offsets it reads
as poison (`unreadBytes`), at the same state. -/
def Act.effectPost (a : Act) (rest : List Act) (q : Ptr) (n : Nat) (w : Bool)
    (Q : List Nat → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    SemM.Assn St Event := fun o s h =>
  match s.mem.meta? q.blk with
  | none => Q [] o s h
  | some k =>
    if a.breaks q.tags q.blk k w then ∀ why, E.1 (.ub why) s h
    else if w then Q [] o (s.setActs (a.noteWrite Mem.since q.blk k q.off.toNat n :: rest)) h
    else Q (unreadBytes Mem.since q k q.off.toNat n [a]) o s h

end

section
variable {w : Who}

/-- Under the top activation, a read through a block that exists and that it lets through reads
no unmarked `initializes` byte (`ParamShadow.plainFor`). -/
theorem unmarkedInits_of_top {s : St} {a : Act} {rest : List Act} {q : Ptr}
    (hj : s.TopJudges a rest q) (n : Nat) {k : BlockMeta} (hk : s.mem.meta? q.blk = some k)
    (hb : a.breaks q.tags q.blk k false = false) : s.unmarkedInits (.val q) n = none := by
  unfold StG.unmarkedInits
  simp only [hj.checked, Bool.false_eq_true, ↓reduceIte]
  rcases accessVerdict_top hj.acts hj.roots hj.plain hj.outer hk hj.notErrno n false true hb with
      ⟨hv, -⟩ | hv
  · simp [hv]
  · simp [hv]

/-- Relaxing the rights `none` keeps the fast path's answer (`StG.accessFree` reads whether a
right is `readwrite`, which `Act.relaxNone` keeps). -/
theorem St.accessFree_relaxNone (s : St) : s.relaxNone.accessFree = s.accessFree := by
  have h : ∀ x : Access, (x.relaxNone == .readwrite) = (x == .readwrite) := fun x => by
    cases x <;> rfl
  simp [StG.accessFree, StG.relaxNone, List.all_map, Function.comp_def, Act.relaxNone, h]

/-- Relaxing the rights `none` keeps every root's liveness (`Root.live` reads the ids). -/
theorem Root.live_relaxNone {s : St} {T : List Root} (h : T.all (Root.live s.acts) = true) :
    T.all (Root.live s.relaxNone.acts) = true := by
  refine List.all_eq_true.mpr fun r hr' => ?_
  have := List.all_eq_true.mp h r hr'
  cases r <;> simp_all [Root.live, StG.relaxNone, Act.relaxNone]

/-- **The effect check of a read deferred by `checkRead`, of an access one of the activation `c`'s
shadows forbids** (`ParamShadow.blocks`: `readnone`): UB, since the rights `none` read as `read`
(`StG.relaxNone`) leave the shadows as they are. -/
theorem checkEffect_defer_ub_of_blocks {s : St} (hA : s.accessFree = false) {q : Ptr}
    (hlive : q.tags.all (Root.live s.acts) = true) {k : BlockMeta}
    (hk : s.mem.meta? q.blk = some k) (hen : s.errnoAt q.blk = false) (n : Nat) (o : Orc) {c : Act}
        (hc : c ∈ s.acts)
    (hb : c.params.any (ParamShadow.blocks c.id q.tags false) = true) :
    ∃ why, (checkEffect (.val q) n false true).run o s = .ret [] (.error (.ub why), s) := by
  obtain ⟨e, he⟩ := accessCheck_ub_of_breaks hlive hk hen q.off.toNat n false true hc
    (by simp [Act.breaks, hb])
  have hv : accessVerdict s q n false true = .error e := by
    unfold accessVerdict accessVerdictIn; rw [St.rootSets_of_live hlive]; simp [he, bind, Except.bind]
  have hlive' : q.tags.all (Root.live s.relaxNone.acts) = true := Root.live_relaxNone hlive
  have hc' : c.relaxNone ∈ s.relaxNone.acts := by
    simp only [StG.relaxNone, St.acts_setActs]; exact List.mem_map_of_mem hc
  obtain ⟨e', he'⟩ := accessCheck_ub_of_breaks (s := s.relaxNone) hlive' hk hen q.off.toNat n false
    true hc' (by simp [Act.breaks, Act.relaxNone, hb])
  have hv' : accessVerdict s.relaxNone q n false true = .error e' := by
    unfold accessVerdict accessVerdictIn; rw [St.rootSets_of_live hlive']; simp [he', bind, Except.bind]
  refine ⟨e', ?_⟩
  unfold checkEffect
  rw [M.run_get_bind]
  simp only [hA, Bool.false_eq_true, ↓reduceIte, hv, hv', Bool.not_false, Bool.and_self]
  rfl

/-- **What the effect check of a read through `q` leads to under the top activation `a`**
(`St.TopJudges`, `checkRead`): `Q ([], none)` if the block does not exist (the access is UB); the
UB outcome, whatever its message, if one of `a`'s shadows forbids it (`ParamShadow.blocks`); for a
read that only `a`'s right `none` forbids, nothing (`False`: the read's `unsupported` comes after
the access, `poisonInits`, and this spec does not follow it); otherwise `Q` with the offsets it
reads as poison (`unreadBytes`). -/
def Act.readPost (a : Act) (q : Ptr) (n : Nat) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) : SemM.Assn St Event := fun o s h =>
  match s.mem.meta? q.blk with
  | none => Q ([], none) o s h
  | some k =>
    if a.params.any (ParamShadow.blocks a.id q.tags false) then ∀ why, E.1 (.ub why) s h
    else if a.breaks q.tags q.blk k false then False
    else Q (unreadBytes Mem.since q k q.off.toNat n [a], none) o s h

theorem wp_checkInstEffect_top_read {ρ : Env} {lvl : Nat} {q : Ptr}
    (hρ : ρ[lvl]? = some (.ptr (.val q))) {a : Act} {rest : List Act} {n al : Nat}
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc) (s : St)
    (h : List Event) (hj : s.TopJudges a rest q)
    (hQ : a.readPost q n Q E o s h) :
    wp (do if (← get).accessFree then pure ([], none) else
        checkRead (← (← (← (Opd.loc lvl).eval ρ).asPtr).resolveR n al).1 n :
        M (List Nat × Option InitPz)) Q E o s h := by
  rw [M.wp_get_bind]
  simp only [hj.checked, Bool.false_eq_true, ↓reduceIte, Opd.eval, hρ, pure_bind, Val.asPtr_ptr,
    PPtr.resolveR_val]
  unfold Act.readPost at hQ
  cases hk : s.mem.meta? q.blk with
  | none =>
    rw [hk] at hQ
    have hr := checkEffect_noBlock_run (hj.judges false).live hk n false o
    rw [M.wp_of_run (checkRead_run_ok hr) Q E h, unmarkedInits_of_run_nil hr]
    exact hQ
  | some k =>
    rw [hk] at hQ
    cases hs : a.params.any (ParamShadow.blocks a.id q.tags false) with
    | true =>
      simp only [hs, ↓reduceIte] at hQ
      obtain ⟨why, hr⟩ := checkEffect_defer_ub_of_blocks hj.checked (hj.judges false).live hk
        hj.notErrno n o
        (hj.acts ▸ List.mem_cons_self) hs
      exact (M.wp_of_run_error (checkRead_run_error hr) Q E h).symm ▸ hQ why
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at hQ
      cases hb : a.breaks q.tags q.blk k false with
      | true => simp only [hb, ↓reduceIte] at hQ
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hQ
        have hr := checkEffect_top_run hj.acts hj.checked hj.roots hj.plain hj.outer hk n false o hb
          hj.notErrno
        rw [M.wp_of_run (checkRead_run_ok hr) Q E h, unmarkedInits_of_top hj n hk hb]
        simpa using hQ

theorem wp_checkInstEffect_top_write {ρ : Env} {lvl : Nat} {q : Ptr}
    (hρ : ρ[lvl]? = some (.ptr (.val q))) {a : Act} {rest : List Act} {n al : Nat}
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc) (s : St)
    (h : List Event) (hj : s.TopJudges a rest q)
    (hQ : a.effectPost rest q n true (fun _ => Q ([], none)) E o s h) :
    wp (do if (← get).accessFree then pure ([], none) else
        checkWrite (← (← (← (Opd.loc lvl).eval ρ).asPtr).resolveR n al).1 n :
        M (List Nat × Option InitPz)) Q E o s h := by
  rw [M.wp_get_bind]
  simp only [hj.checked, Bool.false_eq_true, ↓reduceIte, Opd.eval, hρ, pure_bind, Val.asPtr_ptr,
    PPtr.resolveR_val]
  unfold Act.effectPost at hQ
  cases hk : s.mem.meta? q.blk with
  | none =>
    rw [hk] at hQ
    have hr := checkEffect_noBlock_run (hj.judges true).live hk n true o
    rw [M.wp_of_run (checkWrite_run_ok hr) Q E h]
    exact hQ
  | some k =>
    rw [hk] at hQ
    cases hb : a.breaks q.tags q.blk k true with
    | true =>
      simp only [hb, ↓reduceIte] at hQ
      obtain ⟨why, hr⟩ := checkEffect_top_ub hj.acts hj.checked hj.roots hj.plain hk n true o hb
        hj.notErrno
      exact (M.wp_of_run_error (checkWrite_run_error hr) Q E h).symm ▸ hQ why
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hQ
      have hr := checkEffect_top_run hj.acts hj.checked hj.roots hj.plain hj.outer hk n true o hb
        hj.notErrno
      rw [M.wp_of_run (checkWrite_run_ok hr) Q E h]
      simpa using hQ

/-- **The effect check of a `load` through local `lvl`, judged by the top activation `a`**
(`St.TopJudges`): its verdict (`Act.readPost`): UB when the pointer is based on a `readnone`
parameter; not covered when only `a`'s right `none` forbids the read (its `unsupported` comes after
the access); otherwise the bytes it reads before `a` wrote them (a `writeonly` parameter, a right
`write`) are masked. Not a `vcgen` spec (the
activation is an argument); use `Spec.checkInstEffect_load_ok` for the accesses that change
nothing. -/
theorem Spec.checkInstEffect_load_top (ρ : Env) (t : Ty) (lvl al : Nat) (md : ValMd)
    {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (a : Act) (rest : List Act)
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.load t (.loc lvl) al false md))
      (fun o s h => s.TopJudges a rest q ∧ a.readPost q t.storeSize Q E o s h) Q E :=
  ⟨fun o s h hp => wp_checkInstEffect_top_read hρ Q E o s h hp.1 hp.2⟩

/-- **The effect check of a `store` through local `lvl`, judged by the top activation `a`**: UB when
`a`'s right does not allow a write or the pointer is based on a `readonly` or `readnone` parameter;
otherwise `a` notes the write if it tracks its writes. -/
theorem Spec.checkInstEffect_store_top (ρ : Env) (t : Ty) (v : Opd) (lvl al : Nat)
    {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (a : Act) (rest : List Act)
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.store t v (.loc lvl) al false))
      (fun o s h => s.TopJudges a rest q ∧
        a.effectPost rest q t.storeSize true (fun _ => Q ([], none)) E o s h) Q E :=
  ⟨fun o s h hp => wp_checkInstEffect_top_write hρ Q E o s h hp.1 hp.2⟩

/-! ### The rules `Act.breaks` and the mask, case by case -/

/-- Through a pointer based on `a`'s parameters, the right is `argmem`'s (LangRef `argmem`,
`LangRef c46feed:2348-2349`). -/
theorem Act.breaks_based {a : Act} {T : List Root} (h : a.basedOn T = true) (b : BlockId)
    (k : BlockMeta) (w : Bool) :
    a.breaks T b k w = (!(a.argmem.allows w || a.argmem == .write) && !a.exempt Mem.since b k w ||
      a.params.any (ParamShadow.blocks a.id T w)) := by
  simp [Act.breaks, Act.forbids, Act.right, h]

/-- **What `Act.exempt` exempts**: a stack block made while the activation runs by its thread
(`since`, the heap's test, `HeapReg.since`; at `Mem` id `≥ a.mark`: its own `alloca`s and its
callees'), whatever the access (`LangRef c46feed:2341-2344`). -/
theorem Act.exempt_alloca {a : Act} {since : Nat → BlockId → Bool} {b : BlockId} {k : BlockMeta}
    (hb : since a.mark b = true) (hk : k.kind = .stack) (w : Bool) :
    a.exempt since b k w = true := by
  simp [Act.exempt, hb, hk]

/-- **What `Act.exempt` exempts, for a read**: a constant or a function's block. -/
theorem Act.exempt_const_read (a : Act) (since : Nat → BlockId → Bool) (b : BlockId)
    {k : BlockMeta} (hk : k.kind = .const ∨ k.kind = .func) : a.exempt since b k false = true := by
  rcases hk with hk | hk <;> simp [Act.exempt, hk]

/-- **A store through a `readonly` parameter is UB** (`LangRef c46feed:1817-1831`). -/
theorem Act.breaks_readonly {a : Act} {T : List Root} {pr : ParamShadow} (hpr : pr ∈ a.params)
    (hT : T.any (Root.isArg a.id pr.idx) = true) (hro : pr.readonly = true) (b : BlockId)
    (k : BlockMeta) : a.breaks T b k true = true := by
  simp only [Act.breaks, Bool.or_eq_true, List.any_eq_true]
  exact Or.inr ⟨pr, hpr, by simp [ParamShadow.blocks, hT, hro]⟩

/-- **Any access through a `readnone` parameter is UB** (`LangRef c46feed:1817-1831`). -/
theorem Act.breaks_readnone {a : Act} {T : List Root} {pr : ParamShadow} (hpr : pr ∈ a.params)
    (hT : T.any (Root.isArg a.id pr.idx) = true) (hrn : pr.readnone = true) (b : BlockId)
    (k : BlockMeta) (w : Bool) : a.breaks T b k w = true := by
  simp only [Act.breaks, Bool.or_eq_true, List.any_eq_true]
  exact Or.inr ⟨pr, hpr, by simp [ParamShadow.blocks, hT, hrn]⟩

end

/-! ### `EffectOK`: the accesses that change nothing, for `vcgen` -/

section
variable [Who]

/-- **What suffices for the effect check of an access through local `lvl` to do nothing** (a
write when `w`), generalising `EffectFree`: the fast path (`StG.accessFree`), or
every live activation lets the pointer's access pass or exempts its block (`StG.passesPtr`): a load
through a `readonly` parameter under `memory(argmem: read)`, a load or store through a parameter
under `argmem: readwrite`, a load under `memory(read)` through a pointer based on no parameter, a
store or load into the function's own `alloca` or a read of a constant under any `memory(...)`
(`LangRef c46feed:2341-2344`; `EffectOK.stack`, `EffectOK.const`). The access's size does not
matter: nothing in `StG.passesPtr` reads it. A store through a `writeonly` parameter is not among
them, since the activation notes it (`EffectNoted`). The pointer is the one the access runs with,
resolved at its use (`PPtr.resolveIn`, docs: pointers, "Resolving a pointer made from an integer"):
a pointer with provenance is its own, one without provenance that does not resolve is never
judged, and exposure does not make its use UB (`PPtr.unexposedIn`, ledger row R36). -/
def EffectOK (ρ : Env) (lvl : Nat) (s : St) (w : Bool) : Prop :=
  s.accessFree = true ∨
    ∃ q : PPtr, ρ[lvl]? = some (.ptr q) ∧
      (∀ n al r, (q.resolveIn s n al).1 = .val r → s.passesPtr r w = true) ∧
      ∀ n al, q.unexposedIn s n al = false

end

section
variable {w : Who}

theorem St.passes_nil_of_untaggedFree {s : St} (h : s.untaggedFree = true) (w : Bool) :
    s.passes [] w = true := by
  simp only [StG.passes, List.all_nil, Bool.true_and]
  exact List.all_eq_true.mpr fun a ha => Act.passes_of_laxFor (T := []) (by
    have := List.all_eq_true.mp h a ha
    simpa [Act.laxFor, Act.lax] using this)

theorem St.passes_top {s : St} {a : Act} {rest : List Act} (hs : s.acts = a :: rest)
    {T : List Root} {w : Bool} (hT : T.all (Root.ofAct a.id) = true)
    (hr : rest.all (Act.laxFor T) = true) (ha : a.passes T w = true) : s.passes T w = true := by
  have hlive : T.all (Root.live s.acts) = true := List.all_eq_true.mpr fun r hr' =>
    Root.live_of_ofAct (hs ▸ List.mem_cons_self) (List.all_eq_true.mp hT r hr')
  rw [hs] at hlive
  simp only [StG.passes, hs, hlive, Bool.true_and, List.all_cons, ha]
  exact List.all_eq_true.mpr fun a' ha' => Act.passes_of_laxFor (List.all_eq_true.mp hr a' ha')

end

section
variable [Who]

/-- **`Act.passes` for a pointer based on parameter `i`** (`Root.arg a.id i keep`), in a form that
reduces to `true` by `rfl` on an activation whose fields other than `mark`, `id`, `written` and the
shadows' blocks are literal (as entering builds it; `decide` refuses those free variables, which
this form does not read): the right `argmem` allows the access, and the shadows let it pass. -/
def Act.passesArg (i : Nat) (w : Bool) (a : Act) : Bool :=
  a.argmem.allows w &&
    a.params.all (fun pr => !pr.noalias && !(i == pr.idx &&
      (pr.readnone || (pr.readonly && w) || (pr.writeonly && !w) || !pr.inits.isEmpty ||
        (pr.dead && w)))) &&
    (!w || !a.tracksWrites)

end

section
variable {w : Who}

theorem Act.passes_arg {a : Act} (ha : a.id ≠ 0) (i : Nat) (keep : Keep) (w : Bool) :
    a.passes [.arg a.id i keep] w = a.passesArg i w := by
  have hb : a.basedOn [.arg a.id i keep] = true := by simp [Act.basedOn, ha, Root.ofAct]
  simp only [Act.passes, Act.passesArg, hb, Act.right, ↓reduceIte]
  congr 2
  exact congrArg _ (funext fun pr => by simp [ParamShadow.passes, Root.isArg])

end

section
variable [Who]

/-- **`Act.passes` for a pointer based on no parameter**, in a form that reduces by `rfl` on a
literal activation (`Act.basedOn []` does not, with a symbolic id): the right on the other kinds
(`a.mem`) allows the access, no exact `noalias` shadow, no tracked write for a write. It reads no
block: the exemption of the activation's own `alloca`s and of constants read is
`Act.passesStack`'s and `St.passesAt_const`'s. -/
def Act.passesNone (w : Bool) (a : Act) : Bool :=
  a.mem.allows w && a.params.all (!·.noalias) && (!w || !a.tracksWrites)

end

section
variable {w : Who}

theorem Act.passes_nil (a : Act) (w : Bool) : a.passes [] w = a.passesNone w := by
  have h : ParamShadow.passes a.id [] w = fun pr => !pr.noalias :=
    funext fun pr => by simp [ParamShadow.passes]
  simp [Act.passes, Act.passesNone, Act.basedOn, Act.right, h]

end

/-! ### Own `alloca`s and constants read: `EffectOK` by the exemption

Under `memory(none)` or `memory(argmem: …)` no right lets an access through a pointer based on no
parameter pass, but "It is always valid to read and write allocas, and to read global constants,
even if `memory(none)` is used" (`LangRef c46feed:2341-2344`, `Act.exempt`). A function's own
`alloca` is a stack block made after its activation began (`Logic.alloca_stack`: the next block
id, at or after its mark), and after every outer activation's too; a constant is exempt for a read
whatever its age. -/

section
variable [Who]

/-- **Activation `a` lets an access through a pointer with no root to stack block `b` pass**: it
restricts nothing such (`Act.lax`), or `b` was made while it runs (`a.mark ≤ b`: its own `alloca`
or a callee's, `Act.exempt`) and it keeps no exact `noalias` shadow. -/
def Act.passesStack (b : BlockId) (a : Act) : Bool :=
  a.lax || (decide (a.mark ≤ b) && a.params.all (!·.noalias))

end

section
variable {w : Who}

theorem ParamShadow.passes_nil (aid : Nat) (w : Bool) :
    ParamShadow.passes aid [] w = fun pr => !pr.noalias :=
  funext fun pr => by simp [ParamShadow.passes]

/-- **An access with no root to a stack block that every live activation lets pass**
(`Act.passesStack`: the block is the function's own `alloca`, or a callee's, for each activation
that restricts it): `StG.passesAt`, whatever the rights (`LangRef c46feed:2341-2344`). -/
theorem St.passesAt_stack {s : St} {b : BlockId} {k : BlockMeta} (hk : k.kind = .stack)
    (h : s.acts.all (Act.passesStack b) = true) (w : Bool) : s.passesAt [] b k w = true := by
  simp only [StG.passesAt, List.all_nil, Bool.true_and]
  refine List.all_eq_true.mpr fun a ha => ?_
  have h1 := List.all_eq_true.mp h a ha
  simp only [Act.passesStack, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hl | ⟨hm, hna⟩
  · exact Act.passesAt_of_passes (Act.passes_of_laxFor (T := []) (by simp [Act.laxFor, hl])) b k
  · exact Act.passesAt_of_exempt (Act.exempt_alloca (since := Mem.since) (decide_eq_true hm) hk w)
      (by rw [ParamShadow.passes_nil]; exact hna)

/-- **A read with no root of a constant (or code)**: every live activation exempts it
(`Act.exempt_const_read`, `LangRef c46feed:2341-2344`), given no exact `noalias` shadow. -/
theorem St.passesAt_const {s : St} {b : BlockId} {k : BlockMeta}
    (hk : k.kind = .const ∨ k.kind = .func)
    (hna : s.acts.all (fun a => a.params.all (!·.noalias)) = true) :
    s.passesAt [] b k false = true := by
  simp only [StG.passesAt, List.all_nil, Bool.true_and]
  exact List.all_eq_true.mpr fun a ha => Act.passesAt_of_exempt (Act.exempt_const_read a _ b hk)
    (by rw [ParamShadow.passes_nil]; exact List.all_eq_true.mp hna a ha)

/-- **`EffectOK` for an access to the function's own `alloca`** (`keep`, `local_arr`: a store and
a load into it under `memory(none)`): a pointer with no root, its block of kind `stack` and made
while each restricting activation runs (`Act.passesStack`; `Logic.alloca_stack` gives the block
and its kind). -/
theorem EffectOK.stack {ρ : Env} {lvl : Nat} {s : St} {q : Ptr}
    (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = []) {k : BlockMeta}
    (hk : s.mem.meta? q.blk = some k) (hst : k.kind = .stack)
    (h : s.acts.all (Act.passesStack q.blk) = true) (w : Bool) (hen : s.errnoAt q.blk = false := by
        errno_free) :
    EffectOK ρ lvl s w :=
  Or.inr ⟨_, hρ, fun _ _ r hr => by
    cases hr
    rw [St.passesPtr_of_meta hk _ hen, hq]
    exact St.passesAt_stack hst h w, fun _ _ => rfl⟩

end

section
variable {w : Who}

/-- **`EffectOK` for a read of a constant** (`lookup`: a load from a constant table under
`memory(none)`): a pointer with no root into a block of kind `const` (or `func`). -/
theorem EffectOK.const {ρ : Env} {lvl : Nat} {s : St} {q : Ptr}
    (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = []) {k : BlockMeta}
    (hk : s.mem.meta? q.blk = some k) (hc : k.kind = .const ∨ k.kind = .func)
    (hna : s.acts.all (fun a => a.params.all (!·.noalias)) = true) (hen : s.errnoAt q.blk = false :=
        by errno_free) :
    EffectOK ρ lvl s false :=
  Or.inr ⟨_, hρ, fun _ _ r hr => by
    cases hr
    rw [St.passesPtr_of_meta hk _ hen, hq]
    exact St.passesAt_const hc hna, fun _ _ => rfl⟩

end

/-! ### Pointers with roots of several activations (nested calls) -/

section
variable [Who]

/-- Root `r` names no activation id from `n` on: the ids are taken in increasing order
(`St.nextAct`), so the roots of a reachable state's pointers name ids below `s.nextAct`, and none is
the id the next activation gets. -/
def Root.below (n : Nat) : Root → Bool
  | .arg x _ _ => decide (x < n)
  | .inr .. | .env | .mask .. => true

end

section
variable {w : Who}

theorem Root.ofAct_eq_false_of_below {n : Nat} {r : Root} (h : r.below n = true) :
    r.ofAct n = false := by
  cases r with
  | arg x i k =>
    simp only [Root.below, decide_eq_true_eq] at h
    simp [Root.ofAct, Nat.ne_of_lt h]
  | inr lo hi => rfl
  | env => rfl
  | mask o g => rfl

theorem Root.live_mono {acts acts' : List Act} (h : ∀ c ∈ acts, c ∈ acts') {r : Root}
    (hr : r.live acts = true) : r.live acts' = true := by
  cases r with
  | arg x i k =>
    simp only [Root.live, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hr ⊢
    rcases hr with hr | ⟨c, hc, hx⟩
    · exact Or.inl hr
    · exact Or.inr ⟨c, h c hc, hx⟩
  | inr lo hi => simp [Root.live] at hr
  | env => simp [Root.live] at hr
  | mask o g => simp [Root.live] at hr

/-- A filter keeping every element on which `f` holds keeps `any f`. -/
theorem any_filter_of_imp {α : Type} {l : List α} {p f : α → Bool}
    (h : ∀ x ∈ l, f x = true → p x = true) : (l.filter p).any f = l.any f := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_filter]
  exact ⟨fun ⟨x, ⟨hx, _⟩, hf⟩ => ⟨x, hx, hf⟩,
    fun ⟨x, hx, hf⟩ => ⟨x, ⟨hx, h x hx hf⟩, hf⟩⟩

/-- **Dropping roots that are not activation `a`'s** changes nothing in its judgement. -/
theorem Act.passes_filter {a : Act} {T : List Root} {p : Root → Bool}
    (hp : ∀ r ∈ T, r.ofAct a.id = true → p r = true) (w : Bool) :
    a.passes (T.filter p) w = a.passes T w := by
  have hb : a.basedOn (T.filter p) = a.basedOn T := by
    simp only [Act.basedOn, any_filter_of_imp hp]
  have hs : ParamShadow.passes a.id (T.filter p) w = ParamShadow.passes a.id T w :=
    funext fun pr => by
      simp only [ParamShadow.passes,
        any_filter_of_imp fun r hr hi => hp r hr (Root.ofAct_of_isArg hi)]
  simp only [Act.passes, hb, hs]

/-- **A root of another activation** changes nothing in activation `a`'s judgement. -/
theorem Act.passes_cons_foreign {a : Act} {x : Nat} (hne : a.id ≠ x) (j : Nat) (k : Keep)
    (T : List Root) (w : Bool) : a.passes (.arg x j k :: T) w = a.passes T w := by
  have hx : (x == a.id) = false := by simp [Ne.symm hne]
  have hb : a.basedOn (.arg x j k :: T) = a.basedOn T := by
    simp [Act.basedOn, Root.ofAct, hx]
  have hs : ParamShadow.passes a.id (.arg x j k :: T) w = ParamShadow.passes a.id T w :=
    funext fun pr => by simp [ParamShadow.passes, Root.isArg, hx]
  simp only [Act.passes, hb, hs]

/-- **Activation `a` judging through its own parameter `i`'s root**, whatever roots of other
activations the pointer carries: `Act.passesArg`. -/
theorem Act.passes_of_own {a : Act} {T : List Root} (ha : a.id ≠ 0) {i : Nat}
    (hin : T.any (Root.isArg a.id i) = true)
    (honly : T.all (fun r => !r.ofAct a.id || r.isArg a.id i) = true) (w : Bool) :
    a.passes T w = a.passesArg i w := by
  have hb : a.basedOn T = true := by
    obtain ⟨r, hr, hri⟩ := List.any_eq_true.mp hin
    have h0 : (a.id != 0) = true := by simp [ha]
    simp only [Act.basedOn, h0, Bool.true_and]
    exact List.any_eq_true.mpr ⟨r, hr, Root.ofAct_of_isArg hri⟩
  have hidx : ∀ j, T.any (Root.isArg a.id j) = (i == j) := fun j => by
    by_cases hj : i = j
    · subst hj; simp [hin]
    · rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, beq_iff_eq, hj, iff_false, not_exists, not_and]
      intro r hr hrj
      have h1 := List.all_eq_true.mp honly r hr
      rw [Root.ofAct_of_isArg hrj] at h1
      cases r with
      | arg x j' k =>
        simp only [Root.isArg, Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or] at hrj h1
        exact hj (h1.2.symm.trans hrj.2)
      | inr lo hi => simp [Root.isArg] at hrj
      | env => simp [Root.isArg] at hrj
      | mask o g => simp [Root.isArg] at hrj
  have hs : ParamShadow.passes a.id T w = fun pr => !pr.noalias && !(i == pr.idx &&
      (pr.readnone || (pr.readonly && w) || (pr.writeonly && !w) || !pr.inits.isEmpty ||
        (pr.dead && w))) :=
    funext fun pr => by simp only [ParamShadow.passes, hidx]
  simp only [Act.passes, Act.passesArg, hb, Act.right, ↓reduceIte, hs]

/-- **Activation `a` judging a pointer with none of its roots**: `Act.passesNone`. -/
theorem Act.passes_of_foreign {a : Act} {T : List Root} (hT : T.any (Root.ofAct a.id) = false)
    (w : Bool) : a.passes T w = a.passesNone w := by
  have hb : a.basedOn T = false := by simp [Act.basedOn, hT]
  have hs : ParamShadow.passes a.id T w = fun pr => !pr.noalias := funext fun pr => by
    have : T.any (Root.isArg a.id pr.idx) = false :=
      List.any_eq_false.mpr fun r hr hi => by
        have := List.any_eq_false.mp hT r hr; exact this (Root.ofAct_of_isArg hi)
    simp [ParamShadow.passes, this]
  simp only [Act.passes, Act.passesNone, hb, Act.right, Bool.false_eq_true, ↓reduceIte, hs]

/-- **Entering a rooted activation `a` above `s₀`**: an access through `s₀`'s pointer with roots
`T`, given `a`'s root of parameter `i` (`bindRoots`), passes the new state when it passes `s₀`,
`a` lets it pass through its parameter (`Act.passesArg`), and `a`'s id is fresh (no root of `T`, no
activation of `s₀`, has it). The callee's access is judged by every activation it runs under:
the caller's by `T`, unchanged by the new root (`Act.passes_cons_foreign`). -/
theorem St.passes_enter {s₀ s : St} {a : Act} (hs : s.acts = a :: s₀.acts) {T : List Root}
    {w : Bool} (h₀ : s₀.passes T w = true) (hT : T.any (Root.ofAct a.id) = false)
    (ha : a.id ≠ 0) (hfresh : s₀.acts.all (·.id != a.id) = true) {i : Nat} {keep : Keep}
    (hp : a.passesArg i w = true) : s.passes (.arg a.id i keep :: T) w = true := by
  simp only [StG.passes, Bool.and_eq_true] at h₀
  have hsub : ∀ c ∈ s₀.acts, c ∈ s.acts := fun c hc => hs ▸ List.mem_cons_of_mem a hc
  have hown : a.passes (.arg a.id i keep :: T) w = a.passesArg i w := by
    refine Act.passes_of_own ha (by simp [Root.isArg]) (List.all_eq_true.mpr fun r hr => ?_) w
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [Root.isArg]
    · have := List.any_eq_false.mp hT r hr
      simp [this]
  simp only [StG.passes, List.all_cons, Bool.and_eq_true]
  refine ⟨⟨?_, List.all_eq_true.mpr fun r hr =>
      Root.live_mono hsub (List.all_eq_true.mp h₀.1 r hr)⟩, ?_⟩
  · simp only [Root.live, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    exact Or.inr ⟨a, hs ▸ List.mem_cons_self, rfl⟩
  · rw [hs]
    simp only [List.all_cons, Bool.and_eq_true, hown, hp, true_and]
    exact List.all_eq_true.mpr fun c hc => by
      have hne : c.id ≠ a.id := by simpa using List.all_eq_true.mp hfresh c hc
      rw [Act.passes_cons_foreign hne]
      exact List.all_eq_true.mp h₀.2 c hc

/-! #### The same with the exemption (`StG.passesPtr`) -/

/-- **A root of another activation** changes nothing in activation `a`'s judgement, exemption
included. -/
theorem Act.passesAt_cons_foreign {a : Act} {x : Nat} (hne : a.id ≠ x) (j : Nat) (kp : Keep)
    (T : List Root) (b : BlockId) (k : BlockMeta) (w : Bool) :
    a.passesAt (.arg x j kp :: T) b k w = a.passesAt T b k w := by
  have hx : (x == a.id) = false := by simp [Ne.symm hne]
  have hs : ParamShadow.passes a.id (.arg x j kp :: T) w = ParamShadow.passes a.id T w :=
    funext fun pr => by simp [ParamShadow.passes, Root.isArg, hx]
  simp only [Act.passesAt, Act.passes_cons_foreign hne, hs]

theorem Act.admitsWriteAt_cons_foreign {a : Act} {x : Nat} (hne : a.id ≠ x) (j : Nat) (kp : Keep)
    (T : List Root) (b : BlockId) (k : BlockMeta) :
    a.admitsWriteAt (.arg x j kp :: T) b k = a.admitsWriteAt T b k := by
  have hx : (x == a.id) = false := by simp [Ne.symm hne]
  have hb : a.basedOn (.arg x j kp :: T) = a.basedOn T := by
    simp [Act.basedOn, Root.ofAct, hx]
  have hs : ParamShadow.passes a.id (.arg x j kp :: T) true = ParamShadow.passes a.id T true :=
    funext fun pr => by simp [ParamShadow.passes, Root.isArg, hx]
  simp only [Act.admitsWriteAt, Act.admitsWrite, hb, hs]

/-- `StG.passesPtr` reads the pointer's block and roots only. -/
theorem St.passesPtr_of_blk_tags (s : St) {q q' : Ptr} (hb : q'.blk = q.blk) (ht : q'.tags = q.tags)
    (w : Bool) : s.passesPtr q' w = s.passesPtr q w := by
  simp only [StG.passesPtr, hb, ht]

theorem St.admitsWritePtr_of_blk_tags (s : St) {q q' : Ptr} (hb : q'.blk = q.blk)
    (ht : q'.tags = q.tags) : s.admitsWritePtr q' = s.admitsWritePtr q := by
  simp only [StG.admitsWritePtr, hb, ht]

/-- **Dropping roots that are not activation `a`'s** changes nothing in its judgement, exemption
included. -/
theorem Act.passesAt_filter {a : Act} {T : List Root} {p : Root → Bool}
    (hp : ∀ r ∈ T, r.ofAct a.id = true → p r = true) (b : BlockId) (k : BlockMeta) (w : Bool) :
    a.passesAt (T.filter p) b k w = a.passesAt T b k w := by
  have hs : ParamShadow.passes a.id (T.filter p) w = ParamShadow.passes a.id T w :=
    funext fun pr => by
      simp only [ParamShadow.passes,
        any_filter_of_imp fun r hr hi => hp r hr (Root.ofAct_of_isArg hi)]
  simp only [Act.passesAt, Act.passes_filter hp, hs]

/-- Pruning the roots of ended activations (`Ptr.pruneRoots`, at entry) keeps an access passing
(`StG.passesPtr`), the live activations among `acts`. -/
theorem St.passesPtr_pruneRoots {s : St} {q : Ptr} {w : Bool} (h : s.passesPtr q w = true)
    {acts : List Act} (hacts : ∀ c ∈ s.acts, c ∈ acts) :
    s.passesPtr (q.pruneRoots acts) w = true := by
  have hl := St.live_of_passesPtr h
  have hen := St.notErrno_of_passesPtr h
  cases hk : s.mem.meta? q.blk with
  | none =>
    simp only [StG.passesPtr, Ptr.pruneRoots, hk, hen, Bool.not_false, Bool.true_and]
    exact List.all_eq_true.mpr fun r hr => List.all_eq_true.mp hl r (List.mem_filter.mp hr).1
  | some k =>
    rw [St.passesPtr_of_meta hk _ hen] at h
    rw [St.passesPtr_of_meta (q := q.pruneRoots acts) (k := k) (by exact hk) _ hen]
    simp only [StG.passesAt, Bool.and_eq_true] at h ⊢
    refine ⟨List.all_eq_true.mpr fun r hr => List.all_eq_true.mp h.1 r (List.mem_filter.mp hr).1,
      List.all_eq_true.mpr fun c hc => ?_⟩
    simp only [Ptr.pruneRoots]
    rw [Act.passesAt_filter (fun r _ hr => ?_)]
    · exact List.all_eq_true.mp h.2 c hc
    · cases r with
      | arg x j k' =>
        simp only [Root.ofAct, beq_iff_eq] at hr
        subst hr
        cases k' <;> simp [List.any_eq_true]
        exact ⟨c, hacts c hc, rfl⟩
      | inr lo hi => simp [Root.ofAct] at hr
      | env => simp [Root.ofAct] at hr
      | mask o g => simp [Root.ofAct] at hr

/-- From a kind equation on block `b` between two memories, its metadata in the second, of the
same kind. -/
theorem Mem.meta?_some_of_kind {m m' : Mem} {b : BlockId} {k₀ : BlockMeta}
    (h₀ : m.meta? b = some k₀)
    (hm : (m'.meta? b).map (·.kind) = (m.meta? b).map (·.kind)) :
    ∃ k, m'.meta? b = some k ∧ k.kind = k₀.kind := by
  rw [h₀] at hm
  cases h : m'.meta? b with
  | none => rw [h] at hm; cases hm
  | some k => rw [h] at hm; exact ⟨k, rfl, by simpa using hm⟩

theorem Mem.meta?_none_of_kind {m m' : Mem} {b : BlockId} (h₀ : m.meta? b = none)
    (hm : (m'.meta? b).map (·.kind) = (m.meta? b).map (·.kind)) : m'.meta? b = none := by
  rw [h₀] at hm
  cases h : m'.meta? b with
  | none => rfl
  | some _ => rw [h] at hm; cases hm

/-- **Entering a rooted activation `a` above `s₀`**, with the exemption (`St.passes_enter`): an
access through the body's pointer `p` (the block of the caller's `q`, `q`'s roots under `a`'s root
of parameter `i`, `bindRoots`) passes the new state when the access through `q` passes `s₀`
(`StG.passesPtr`: by the rights, or by an exemption, `LangRef c46feed:2341-2344`), `a` lets it pass
through its parameter (`Act.passesArg`), `a`'s id is fresh, and `q`'s block has the same kind in
both states (entering adds no block). -/
theorem St.passesPtr_enter {s₀ s : St} {a : Act} (hs : s.acts = a :: s₀.acts) {q : Ptr}
    {w : Bool} (h₀ : s₀.passesPtr q w = true) (hT : q.tags.any (Root.ofAct a.id) = false)
    (ha : a.id ≠ 0) (hfresh : s₀.acts.all (·.id != a.id) = true) {i : Nat} {keep : Keep}
    (hp : a.passesArg i w = true) {p : Ptr} (hpb : p.blk = q.blk)
    (hpt : p.tags = .arg a.id i keep :: q.tags)
    (hm : (s.mem.meta? q.blk).map (·.kind) = (s₀.mem.meta? q.blk).map (·.kind))
    (hen : s.addrs.errno = s₀.addrs.errno := by errno_free) :
    s.passesPtr p w = true := by
  have hen₀ := St.notErrno_of_passesPtr h₀
  have hen' : s.errnoAt p.blk = false := by
    rw [hpb, StG.errnoAt_congr hen q.blk hm]; exact hen₀
  have hsub : ∀ c ∈ s₀.acts, c ∈ s.acts := fun c hc => hs ▸ List.mem_cons_of_mem a hc
  have hl₀ := St.live_of_passesPtr h₀
  have hlive : p.tags.all (Root.live s.acts) = true := by
    rw [hpt]
    simp only [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, List.all_eq_true.mpr fun r hr => Root.live_mono hsub (List.all_eq_true.mp hl₀ r hr)⟩
    simp only [Root.live, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    exact Or.inr ⟨a, hs ▸ List.mem_cons_self, rfl⟩
  have hown : a.passes p.tags w = a.passesArg i w := by
    rw [hpt]
    refine Act.passes_of_own ha (by simp [Root.isArg]) (List.all_eq_true.mpr fun r hr => ?_) w
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [Root.isArg]
    · have := List.any_eq_false.mp hT r hr
      simp [this]
  cases hk₀ : s₀.mem.meta? q.blk with
  | none =>
    have hk : s.mem.meta? p.blk = none := by rw [hpb]; exact Mem.meta?_none_of_kind hk₀ hm
    simp [StG.passesPtr, hk, hlive, hen']
  | some k₀ =>
    obtain ⟨k, hk, hkk⟩ := Mem.meta?_some_of_kind hk₀ hm
    rw [St.passesPtr_of_meta hk₀ _ hen₀] at h₀
    rw [St.passesPtr_of_meta (k := k) (by rw [hpb]; exact hk) _ hen']
    simp only [StG.passesAt, Bool.and_eq_true] at h₀ ⊢
    refine ⟨hlive, ?_⟩
    rw [hs, List.all_cons, Bool.and_eq_true, hpb]
    refine ⟨Act.passesAt_of_passes (hown.trans hp) _ _, List.all_eq_true.mpr fun c hc => ?_⟩
    have hne : c.id ≠ a.id := by simpa using List.all_eq_true.mp hfresh c hc
    rw [hpt, Act.passesAt_cons_foreign hne, Act.passesAt_congr hkk]
    exact List.all_eq_true.mp h₀.2 c hc

/-- `EffectOK` from `StG.passesPtr` of the local's pointer (its block possibly exempt). -/
theorem EffectOK.of_passesPtr {ρ : Env} {lvl : Nat} {s : St} {q : Ptr}
    (hρ : ρ[lvl]? = some (.ptr (.val q))) {w : Bool} (h : s.passesPtr q w = true) :
    EffectOK ρ lvl s w :=
  Or.inr ⟨_, hρ, fun _ _ r hr => by cases hr; exact h, fun _ _ => rfl⟩

/-- `EffectOK` from `StG.passes` of the local's pointer. -/
theorem EffectOK.of_passes {ρ : Env} {lvl : Nat} {s : St} {q : Ptr}
    (hρ : ρ[lvl]? = some (.ptr (.val q))) {w : Bool} (h : s.passes q.tags w = true)
    (hen : s.errnoAt q.blk = false := by errno_free) : EffectOK ρ lvl s w :=
  EffectOK.of_passesPtr hρ (St.passesPtr_of_passes h hen)

/-- **The common nested case: a callee `a` called by an `-O1` caller `b`** (`twice` calling `sum`),
the pointer based on a parameter of each (`[arg a.id i ka, arg b.id j kb]`, what entering `a` with
`b`'s rooted pointer makes), above activations that restrict nothing: the access passes when each
of `a`, `b` lets it through its parameter (`Act.passesArg`, by `rfl` on literal activations). -/
theorem EffectOK.nested {ρ : Env} {lvl : Nat} {s : St} {a b : Act} {rest : List Act}
    (hs : s.acts = a :: b :: rest) {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) {i j : Nat}
    {ka kb : Keep} (hq : q.tags = [.arg a.id i ka, .arg b.id j kb]) (ha : a.id ≠ 0)
    (hb : b.id ≠ 0) (hab : a.id ≠ b.id) (hu : (s.setActs rest).untaggedFree = true)
    (hid : rest.all (fun c => c.id != a.id && c.id != b.id) = true) {w : Bool}
    (hpa : a.passesArg i w = true) (hpb : b.passesArg j w = true)
    (hen : s.errnoAt q.blk = false := by errno_free) : EffectOK ρ lvl s w := by
  have hT : [Root.arg b.id j kb].all (Root.ofAct b.id) = true := by simp [Root.ofAct]
  have hrb : rest.all (fun c => c.lax && c.id != b.id) = true :=
    List.all_eq_true.mpr fun c hc => by
      have h1 := List.all_eq_true.mp hu c hc
      have h2 := List.all_eq_true.mp hid c hc
      simp only [Bool.and_eq_true] at h2 ⊢
      exact ⟨h1, h2.2⟩
  have h₀ : (s.setActs (b :: rest)).passes [.arg b.id j kb] w = true :=
    St.passes_top rfl hT (Act.all_laxFor_of_ne hT hrb) (by rw [Act.passes_arg hb]; exact hpb)
  refine EffectOK.of_passes hρ (hq ▸ St.passes_enter (s₀ := s.setActs (b :: rest)) hs h₀
    (by simp [Root.ofAct, Ne.symm hab]) ha ?_ hpa) hen
  simp only [St.acts_setActs, List.all_cons, bne_iff_ne, ne_eq, Bool.and_eq_true]
  exact ⟨Ne.symm hab, List.all_eq_true.mpr fun c hc => by
    have := List.all_eq_true.mp hid c hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    simpa using this.1⟩

theorem wp_checkEffect_passesPtrP {q : PPtr} {s : St} {w : Bool}
    (hq : ∀ r, q = .val r → s.passesPtr r w = true) (n : Nat)
    (Q : List Nat → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc)
    (h : List Event) (hQ : Q [] o s h) : wp (checkEffect q n w) Q E o s h := by
  cases q with
  | val r => exact (M.wp_of_run (checkEffect_passesPtr_run n w o s (hq r rfl)) Q E h).symm ▸ hQ
  | noprov a =>
    unfold checkEffect; rw [M.wp_get_bind]
    split <;> simp [M.wp_pure, hQ]
  | poison =>
    unfold checkEffect; rw [M.wp_get_bind]
    split <;> simp [M.wp_pure, hQ]

/-- `checkEffect` through a pointer every live activation lets pass or exempts, or without
provenance: nothing, no byte masked. -/
theorem checkEffect_passesPtrP_run {q : PPtr} {s : St} {w : Bool}
    (hq : ∀ r, q = .val r → s.passesPtr r w = true) (n : Nat) (o : Orc) :
    (checkEffect q n w).run o s = .ret [] (.ok [], s) := by
  cases q with
  | val r => exact checkEffect_passesPtr_run n w o s (hq r rfl)
  | noprov a => unfold checkEffect; rw [M.run_get_bind]; split <;> rfl
  | poison => unfold checkEffect; rw [M.run_get_bind]; split <;> rfl

theorem wp_checkInstEffect_ok_read {vol : Bool} {ρ : Env} {lvl : Nat} {n al : Nat}
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc)
    (s : St) (h : List Event) (hf : EffectOK ρ lvl s false) (hQ : Q ([], none) o s h) :
    wp (do if (← get).accessFree then pure ([], none) else
        let q := (← (← (← (Opd.loc lvl).eval ρ).asPtr).resolveR n al).1
        if vol then
          if (← get).volatileReaches q n then checkRead q n else pure ([], none)
        else checkRead q n : M (List Nat × Option InitPz)) Q E o s h :=
  wp_readBody_nil Q E o s h (fun hA => by
    rcases hf with hf | ⟨q, hρ, hq, hx⟩
    · simp [hA] at hf
    · exact ⟨q, by simp only [Opd.eval, hρ]; rfl, hx n al, checkEffect_passesPtrP_run (hq n al) n o⟩) hQ

theorem wp_checkInstEffect_ok_write {ρ : Env} {lvl : Nat} {n al : Nat}
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc)
    (s : St) (h : List Event) (hf : EffectOK ρ lvl s true) (hQ : Q ([], none) o s h) :
    wp (do if (← get).accessFree then pure ([], none) else
        checkWrite (← (← (← (Opd.loc lvl).eval ρ).asPtr).resolveR n al).1 n :
        M (List Nat × Option InitPz)) Q E o s h :=
  wp_writeBody_nil Q E o s h (fun hA => by
    rcases hf with hf | ⟨q, hρ, hq, hx⟩
    · simp [hA] at hf
    · exact ⟨q, by simp only [Opd.eval, hρ]; rfl, hx n al, checkEffect_passesPtrP_run (hq n al) n o⟩) hQ

/-- **The effect check of a `load` through a local that changes nothing** (`EffectOK`), a VC; no
byte masked. Ranks above `Spec.checkInstEffect_load_loc` (`EffectFree`, a special case). -/
@[spec high + 2] theorem Spec.checkInstEffect_load_ok (ρ : Env) (t : Ty) (lvl al : Nat)
    (vol : Bool) (md : ValMd) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.load t (.loc lvl) al vol md))
      ((fun _ s _ => EffectOK ρ lvl s false) ⊓ Q ([], none)) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact wp_checkInstEffect_ok_read Q E o s h hp.1 hp.2⟩

/-- **The effect check of a `store` through a local that changes nothing** (`EffectOK`), as for a
`load`. Ranks above `Spec.checkInstEffect_store_noted`, which a store that is noted selects by
erasing this one. -/
@[spec high + 2] theorem Spec.checkInstEffect_store_ok (ρ : Env) (t : Ty) (v : Opd)
    (lvl al : Nat) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.store t v (.loc lvl) al false))
      ((fun _ s _ => EffectOK ρ lvl s true) ⊓ Q ([], none)) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact wp_checkInstEffect_ok_write Q E o s h hp.1 hp.2⟩

end

section
variable {w : Who}

/-! ### Accesses through a constant pointer operand (`@g`, a constant `getelementptr`)

Clang's default `-O1` loads and stores through a global directly (`load i32, ptr @gp`) or through a
constant `getelementptr` into one (`gp.data[3]`). The specs above are keyed on a local (`.loc`);
for any other operand `Spec.checkInstEffect_load` asks for `StG.accessFree`, which fails under any
`memory(...)` other than `readwrite` and once any root exists in the run.
The effect check evaluates the constant itself (`checkInstEffect`); `EffectConst` asks that this
evaluation give a pointer, leaving the state as it is, whose access passes (`StG.passesPtr`). Its run
is a VC of its own: `Const.run_global`, `Const.run_gep_global` for the shapes Clang emits, or
`M.run_of_wp` from a `wp` of the constant (what its specs give). -/

/-- A computation whose `wp` with the postcondition "result `a`, same state, no event" holds, and
no error or divergence, runs to `a` at the same state. -/
theorem M.run_of_wp {α : Type} {x : M α} {o : Orc} {s : St} {a : α}
    (h : wp x (fun v _ s' h' => v = a ∧ s' = s ∧ h' = []) ((fun _ _ _ => False), (fun _ => False))
      o s []) : x.run o s = .ret [] (.ok a, s) := by
  rw [SemM.wp_eq] at h
  revert h
  cases x.run o s with
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    cases r with
    | ok v =>
      intro h
      obtain ⟨rfl, rfl, hl⟩ := h
      simp only [List.nil_append] at hl
      subst hl; rfl
    | error e => intro h; exact h.elim
  | div t => intro h; exact h.elim

end

section
variable [Who]

/-- **What suffices for the effect check of an access through a constant pointer operand `c` to do
nothing** (a write when `w`): the fast path (`StG.accessFree`), or the constant evaluates, leaving
the state as it is, to a pointer whose access every live activation lets pass or exempts
(`StG.passesPtr`): a load of a global under `memory(read)`, after a call that made roots. -/
def EffectConst (c : Const) (o : Orc) (s : St) (w : Bool) : Prop :=
  s.accessFree = true ∨
    ∃ r : Ptr, c.eval.run o s = .ret [] (.ok (.ptr (.val r)), s) ∧ s.passesPtr r w = true

end

section
variable {w : Who}

theorem wp_checkInstEffect_const_read {vol : Bool} {ρ : Env} {c : Const} {n al : Nat}
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc)
    (s : St) (h : List Event) (hf : EffectConst c o s false) (hQ : Q ([], none) o s h) :
    wp (do if (← get).accessFree then pure ([], none) else
        let q := (← (← (← (Opd.const c).eval ρ).asPtr).resolveR n al).1
        if vol then
          if (← get).volatileReaches q n then checkRead q n else pure ([], none)
        else checkRead q n : M (List Nat × Option InitPz)) Q E o s h :=
  wp_readBody_nil Q E o s h (fun hA => by
    rcases hf with hf | ⟨r, hr, hp⟩
    · simp [hA] at hf
    · exact ⟨.val r, hr, rfl, checkEffect_passesPtr_run n false o s hp⟩) hQ

theorem wp_checkInstEffect_const_write {ρ : Env} {c : Const} {n al : Nat}
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc)
    (s : St) (h : List Event) (hf : EffectConst c o s true) (hQ : Q ([], none) o s h) :
    wp (do if (← get).accessFree then pure ([], none) else
        checkWrite (← (← (← (Opd.const c).eval ρ).asPtr).resolveR n al).1 n :
        M (List Nat × Option InitPz)) Q E o s h :=
  wp_writeBody_nil Q E o s h (fun hA => by
    rcases hf with hf | ⟨r, hr, hp⟩
    · simp [hA] at hf
    · exact ⟨.val r, hr, rfl, checkEffect_passesPtr_run n true o s hp⟩) hQ

/-- **The effect check of a `load` through a constant pointer operand** (`EffectConst`), a VC; no
byte masked. Keyed on `.const`, above `Spec.checkInstEffect_load`, whose VC `StG.accessFree` is one
case of `EffectConst`. -/
@[spec high + 2] theorem Spec.checkInstEffect_load_const (ρ : Env) (t : Ty) (c : Const)
    (al : Nat) (vol : Bool) (md : ValMd) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.load t (.const c) al vol md))
      ((fun o s _ => EffectConst c o s false) ⊓ Q ([], none)) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact wp_checkInstEffect_const_read Q E o s h hp.1 hp.2⟩

/-- **The effect check of a `store` through a constant pointer operand** (`EffectConst`), as for a
`load`: a store to a global under `memory(readwrite)` once the run has roots. -/
@[spec high + 2] theorem Spec.checkInstEffect_store_const (ρ : Env) (t : Ty) (v : Opd)
    (c : Const) (al : Nat) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.store t v (.const c) al false))
      ((fun o s _ => EffectConst c o s true) ⊓ Q ([], none)) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact wp_checkInstEffect_const_write Q E o s h hp.1 hp.2⟩

end

section
variable {w : Who}

/-- **A global's address** (`@g`): the evaluation reads the module's address table and changes
nothing. -/
theorem Const.run_global {g : Nat} {o : Orc} {s : St} {p : Ptr}
    (hg : s.addrs.globals[g]? = some p) :
    (Const.eval (.global g)).run o s = .ret [] (.ok (.ptr (.val p)), s) := by
  apply M.run_of_wp
  refine (Spec.const_global (fun v _ s' h' => v = .ptr (.val p) ∧ s' = s ∧ h' = [])
    ((fun _ _ _ => False), (fun _ => False)) g).le_wp o s [] ?_
  simp only [meet_apply_3]
  exact ⟨fun p' hp' => by rw [hg] at hp'; cases hp'; simp, fun hn => by rw [hg] at hn; cases hn⟩

/-- `getelementptr` with one defined 64-bit index on a pointer with provenance, under `Room`
(`Logic.wp_gep_val64`): it runs to `p.add (i · allocSize)` and changes nothing. -/
theorem gep_run_val64 (fl : GepFlags) (t : Ty) {p : Ptr} {i : BitVec 64} {as : AddrSpace}
    {o : Orc} {s : St} (hr : Room s.mem p (i.toNat * t.allocSize)) :
    (gep fl t (.val p) [⟨64, .val i⟩] as).run o s =
      .ret [] (.ok (.val (p.add (i.toNat * t.allocSize))), s) :=
  M.run_of_wp (Logic.wp_gep_val64 fl t p i _ _ o s [] hr ⟨rfl, rfl, rfl⟩)

/-- **A constant `getelementptr` with one 64-bit index into a global** (`getelementptr inbounds
nuw (i8, ptr @g, i64 k)`, Clang's form of a field or element at a fixed offset), without
`inrange`: `p.add (k · allocSize)`, under `Room` for those bytes, the state unchanged. -/
theorem Const.run_gep_global {fl : ConstGepFlags} (hfl : fl.inrange = none) {t : Ty} {g : Nat}
    {k : BitVec 64} {o : Orc} {s : St} {p : Ptr} (hg : s.addrs.globals[g]? = some p)
    (hr : Room s.mem p (k.toNat * t.allocSize)) :
    (Const.eval (.gep fl t (.global g) [.int 64 k])).run o s =
      .ret [] (.ok (.ptr (.val (p.add (k.toNat * t.allocSize)))), s) := by
  apply M.run_of_wp
  rw [Const.eval.eq_def, M.wp_bind_of_run (Const.run_global hg)]
  simp only [Val.asPtr_ptr, pure_bind, Const.evalList, Const.eval_int, List.mapM_cons,
    List.mapM_nil, Val.asIdx]
  rw [M.wp_bind_of_run (gep_run_val64 fl.toGepFlags t hr)]
  simp only [hfl]
  rw [M.wp_pure]
  exact ⟨rfl, rfl, rfl⟩

/-- `EffectConst` of a global whose address `r` the access passes through. -/
theorem EffectConst.global {g : Nat} {o : Orc} {s : St} {r : Ptr} {w : Bool}
    (hg : s.addrs.globals[g]? = some r) (hp : s.passesPtr r w = true) :
    EffectConst (.global g) o s w :=
  Or.inr ⟨r, Const.run_global hg, hp⟩

/-- **An access through a pointer with no root** (a global's address) **passes**, judged by the
top activation's right on the other kinds (`Act.passesNone`, which `rfl` closes on a literal
activation), the outer activations restricting nothing (`StG.untaggedFree`). -/
theorem St.passesPtr_untaggedTop {s : St} {a : Act} {rest : List Act} (hs : s.acts = a :: rest)
    {r : Ptr} (hr : r.tags = []) (hu : (s.setActs rest).untaggedFree = true) {w : Bool}
    (ha : a.passesNone w = true) (hen : s.errnoAt r.blk = false := by errno_free) : s.passesPtr r w
        = true :=
  St.passesPtr_of_passes (hen := hen) (by
    rw [hr]
    exact St.passes_top hs (by simp) (List.all_eq_true.mpr fun a' ha' => by
      have := List.all_eq_true.mp hu a' ha'
      simp only [Act.laxFor, List.any_nil, Bool.not_false, Bool.and_true]
      exact this) (by rw [Act.passes_nil]; exact ha))

end

section
variable [Who]

/-- **What suffices for the effect check of a store through local `lvl` to pass and only note
it**: the check runs (no fast path), and every live activation admits the write or exempts its
block (`StG.admitsWritePtr`); those that track their writes and do not exempt the block note it
(`StG.noteWriteVia`). A store through a `writeonly` parameter, from a caller that restricts nothing
or one whose own `alloca` it is (`LangRef c46feed:2341-2344`). -/
def EffectNoted (ρ : Env) (lvl : Nat) (s : St) : Prop :=
  s.accessFree = false ∧
    ∃ q : Ptr, ρ[lvl]? = some (.ptr (.val q)) ∧ s.admitsWritePtr q = true

end

section
variable {w : Who}

/-- **The effect check of a `store` that an activation notes** (`EffectNoted`): a VC, and the
continuation at the state where the activations that track their writes recorded the bytes
(`StG.noteWriteVia`). Both match a `store` through a local and `vcgen` does not fall back, so this
ranks below `Spec.checkInstEffect_store_ok` (a store that changes nothing keeps its plain
continuation) and above `Spec.checkInstEffect_store_loc`: erase the first to use it,
`vcgen [-Spec.checkInstEffect_store_ok]`. -/
@[spec high + 1] theorem Spec.checkInstEffect_store_noted (ρ : Env) (t : Ty) (v : Opd)
    (lvl al : Nat) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.store t v (.loc lvl) al false))
      ((fun _ s _ => EffectNoted ρ lvl s) ⊓
        fun o s h => Q ([], none) o (s.noteWriteVia ρ lvl t.storeSize) h) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    obtain ⟨⟨hA, q, hρ, hw⟩, hQ⟩ := hp
    simp only [checkInstEffect]
    rw [M.wp_get_bind]
    simp only [hA, Bool.false_eq_true, ↓reduceIte, Opd.eval, hρ, pure_bind, Val.asPtr_ptr,
      PPtr.resolveR_val]
    rw [M.wp_of_run (checkWrite_run_ok (checkEffect_notedPtr_run hA hw t.storeSize o)) Q E h]
    simpa [StG.noteWriteVia, hρ] using hQ⟩

end

section
variable [Who]

/-- `Act.admitsWrite` for a pointer based on parameter `i`, in a form `rfl` evaluates (as
`Act.passesArg`). -/
def Act.admitsArg (i : Nat) (a : Act) : Bool :=
  a.argmem.allows true &&
    a.params.all (fun pr => !pr.noalias && !(i == pr.idx &&
      (pr.readnone || pr.readonly || !pr.inits.isEmpty || pr.dead)))

end

section
variable {w : Who}

theorem Act.admitsWrite_arg {a : Act} (ha : a.id ≠ 0) (i : Nat) (keep : Keep) :
    a.admitsWrite [.arg a.id i keep] = a.admitsArg i := by
  have hb : a.basedOn [.arg a.id i keep] = true := by simp [Act.basedOn, ha, Root.ofAct]
  simp only [Act.admitsWrite, Act.admitsArg, hb, Act.right, ↓reduceIte]
  congr 1
  exact congrArg _ (funext fun pr => by simp [ParamShadow.passes, Root.isArg])

theorem Act.admitsWrite_of_passes {T : List Root} {a : Act} (h : a.passes T true = true) :
    a.admitsWrite T = true := by
  simp only [Act.passes, Bool.and_eq_true] at h
  simp [Act.admitsWrite, h.1.1, h.1.2]

/-- **Activation `a` admitting a write through its own parameter `i`'s root**, whatever roots of
other activations the pointer carries: `Act.admitsArg` (as `Act.passes_of_own`). -/
theorem Act.admitsWrite_of_own {a : Act} {T : List Root} (ha : a.id ≠ 0) {i : Nat}
    (hin : T.any (Root.isArg a.id i) = true)
    (honly : T.all (fun r => !r.ofAct a.id || r.isArg a.id i) = true) :
    a.admitsWrite T = a.admitsArg i := by
  have hb : a.basedOn T = true := by
    obtain ⟨r, hr, hri⟩ := List.any_eq_true.mp hin
    have h0 : (a.id != 0) = true := by simp [ha]
    simp only [Act.basedOn, h0, Bool.true_and]
    exact List.any_eq_true.mpr ⟨r, hr, Root.ofAct_of_isArg hri⟩
  have hidx : ∀ j, T.any (Root.isArg a.id j) = (i == j) := fun j => by
    by_cases hj : i = j
    · subst hj; simp [hin]
    · rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, beq_iff_eq, hj, iff_false, not_exists, not_and]
      intro r hr hrj
      have h1 := List.all_eq_true.mp honly r hr
      rw [Root.ofAct_of_isArg hrj] at h1
      cases r with
      | arg x j' k =>
        simp only [Root.isArg, Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or] at hrj h1
        exact hj (h1.2.symm.trans hrj.2)
      | inr lo hi => simp [Root.isArg] at hrj
      | env => simp [Root.isArg] at hrj
      | mask o g => simp [Root.isArg] at hrj
  have hs : ParamShadow.passes a.id T true = fun pr => !pr.noalias && !(i == pr.idx &&
      (pr.readnone || pr.readonly || !pr.inits.isEmpty || pr.dead)) :=
    funext fun pr => by simp [ParamShadow.passes, hidx]
  simp only [Act.admitsWrite, Act.admitsArg, hb, Act.right, ↓reduceIte, hs]

/-- **Entering a rooted activation `a` above `s₀`, for a write that `a` notes** (a `writeonly`
parameter, `Act.admitsArg`): the write through the body's pointer `p` passes the new state, noted,
when the write through `q` passes `s₀` admitted (`StG.admitsWritePtr`), as `St.passesPtr_enter`. -/
theorem St.admitsWritePtr_enter {s₀ s : St} {a : Act} (hs : s.acts = a :: s₀.acts) {q : Ptr}
    (h₀ : s₀.admitsWritePtr q = true) (hT : q.tags.any (Root.ofAct a.id) = false)
    (ha : a.id ≠ 0) (hfresh : s₀.acts.all (·.id != a.id) = true) {i : Nat} {keep : Keep}
    (hp : a.admitsArg i = true) {p : Ptr} (hpb : p.blk = q.blk)
    (hpt : p.tags = .arg a.id i keep :: q.tags)
    (hm : (s.mem.meta? q.blk).map (·.kind) = (s₀.mem.meta? q.blk).map (·.kind))
    (hen : s.addrs.errno = s₀.addrs.errno := by errno_free) :
    s.admitsWritePtr p = true := by
  have hen₀ := St.notErrno_of_admitsWritePtr h₀
  have hen' : s.errnoAt p.blk = false := by
    rw [hpb, StG.errnoAt_congr hen q.blk hm]; exact hen₀
  have hsub : ∀ c ∈ s₀.acts, c ∈ s.acts := fun c hc => hs ▸ List.mem_cons_of_mem a hc
  have hl₀ := St.live_of_admitsWritePtr h₀
  have hlive : p.tags.all (Root.live s.acts) = true := by
    rw [hpt]
    simp only [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, List.all_eq_true.mpr fun r hr => Root.live_mono hsub (List.all_eq_true.mp hl₀ r hr)⟩
    simp only [Root.live, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    exact Or.inr ⟨a, hs ▸ List.mem_cons_self, rfl⟩
  have hown : a.admitsWrite p.tags = a.admitsArg i := by
    rw [hpt]
    refine Act.admitsWrite_of_own ha (by simp [Root.isArg]) (List.all_eq_true.mpr fun r hr => ?_)
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [Root.isArg]
    · have := List.any_eq_false.mp hT r hr
      simp [this]
  cases hk₀ : s₀.mem.meta? q.blk with
  | none =>
    have hk : s.mem.meta? p.blk = none := by rw [hpb]; exact Mem.meta?_none_of_kind hk₀ hm
    simp [StG.admitsWritePtr, hk, hlive, hen']
  | some k₀ =>
    obtain ⟨k, hk, hkk⟩ := Mem.meta?_some_of_kind hk₀ hm
    rw [St.admitsWritePtr_of_meta hk₀ hen₀] at h₀
    rw [St.admitsWritePtr_of_meta (k := k) (by rw [hpb]; exact hk) hen']
    simp only [StG.admitsWriteAt, Bool.and_eq_true] at h₀ ⊢
    refine ⟨hlive, ?_⟩
    rw [hs, List.all_cons, Bool.and_eq_true, hpb]
    refine ⟨by simp [Act.admitsWriteAt, hown.trans hp], List.all_eq_true.mpr fun c hc => ?_⟩
    have hne : c.id ≠ a.id := by simpa using List.all_eq_true.mp hfresh c hc
    rw [hpt, Act.admitsWriteAt_cons_foreign hne, Act.admitsWriteAt_congr hkk]
    exact List.all_eq_true.mp h₀.2 c hc

/-- **One VC per store through parameter `i`'s pointer that the activation notes** (a `writeonly`
parameter): `EffectNoted` from the entry's facts and `Act.admitsArg`. -/
theorem EffectNoted.arg {ρ : Env} {lvl : Nat} {s : St} {a : Act} {rest : List Act}
    (hs : s.acts = a :: rest) (ht : s.tagged = true) {q : Ptr}
    (hρ : ρ[lvl]? = some (.ptr (.val q))) {i : Nat} {keep : Keep}
    (hq : q.tags = [.arg a.id i keep]) (ha : a.id ≠ 0) (hu : (s.setActs rest).untaggedFree = true)
    (hid : rest.all (·.id != a.id) = true) (hp : a.admitsArg i = true)
    (hen : s.errnoAt q.blk = false := by errno_free) : EffectNoted ρ lvl s := by
  have hT : q.tags.all (Root.ofAct a.id) = true := by simp [hq, Root.ofAct]
  have hr := Act.all_laxFor_of_ne hT (Act.all_lax_ne_of_untaggedFree hu hid)
  refine ⟨St.accessFree_of_tagged ht, q, hρ, St.admitsWritePtr_of_admitsWrite ?_ hen⟩
  have hlive : q.tags.all (Root.live s.acts) = true := List.all_eq_true.mpr fun r hr' =>
    Root.live_of_ofAct (hs ▸ List.mem_cons_self) (List.all_eq_true.mp hT r hr')
  rw [hs] at hlive
  simp only [StG.admitsWrite, hs, hlive, Bool.true_and, List.all_cons, Bool.and_eq_true]
  refine ⟨by rw [hq, Act.admitsWrite_arg ha]; exact hp, List.all_eq_true.mpr fun a' ha' => ?_⟩
  exact Act.admitsWrite_of_passes (Act.passes_of_laxFor (List.all_eq_true.mp hr a' ha'))

/-- A noted write changes only the bytes the activation records. -/
theorem Act.noteWrite_written (a : Act) (since : Nat → BlockId → Bool) (b : BlockId)
    (k : BlockMeta) (x n : Nat) : ∃ w, a.noteWrite since b k x n = { a with written := w } := by
  unfold Act.noteWrite; split
  · exact ⟨_, rfl⟩
  · exact ⟨a.written, rfl⟩

/-- **The shape a noted write keeps** (for the cut maps of a loop that stores through a `writeonly`
parameter): from `s.acts = { a with written := w } :: rest`, whose outer activations restrict
nothing (`Act.lax`; `(s.setActs rest).untaggedFree` is that by definition), the state after the
write has `{ a with written := w' } :: rest`, the rest unchanged. -/
theorem St.noteWriteVia_acts {s : St} {a : Act} {w : List (BlockId × List (Nat × Nat))}
    {rest : List Act} (hs : s.acts = { a with written := w } :: rest)
    (hr : rest.all Act.lax = true) (ρ : Env) (lvl n : Nat) :
    ∃ w', (s.noteWriteVia ρ lvl n).acts = { a with written := w' } :: rest := by
  unfold StG.noteWriteVia
  split
  · rename_i q _
    unfold StG.noteWriteAt
    split
    · rename_i k _
      obtain ⟨w', hw'⟩ := Act.noteWrite_written { a with written := w } Mem.since q.blk k q.off.toNat n
      refine ⟨w', ?_⟩
      have hrest : rest.map (Act.noteWrite Mem.since q.blk k q.off.toNat n) = rest :=
        (List.map_congr_left fun a' ha' => Act.noteWrite_of_not_tracks (by
          have := List.all_eq_true.mp hr a' ha'
          simp only [Act.lax, Bool.and_eq_true, Bool.not_eq_true'] at this
          exact this.1.2) _ _ _ _ _).trans (List.map_id _)
      simp only [St.acts_setActs, hs, List.map_cons, hw', hrest]
    · exact ⟨w, hs⟩
  · exact ⟨w, hs⟩

end

/-! ### One fact per rooted parameter, for cut maps

The facts the effect checks of accesses through a rooted parameter take, about the state's
activations only, packed into one proposition a body's cut map carries from block to block:
`ArgPass` for the accesses through
parameter `i`'s pointer that change nothing, `ArgNote` for a store through a `writeonly` one that
the top activation notes. Entering with roots gives them (`ArgPass.ofEntered`, `ArgNote.ofEntered`,
`Spec/Call.lean`); a store keeps them (they read no memory) and so does a noted write
(`ArgPass.noteWriteVia`). -/

section
variable [Who]

/-- **An access through parameter `i`'s pointer `p` passes the effect check** in state `s` (a write
when `w`): the top activation `a` roots `p` (`p.tags = [.arg a.id i keep]`), its id is fresh, the
outer activations restrict nothing, and `a` lets the access pass (`Act.passesArg`, which reads
neither `written` nor the state). -/
def ArgPass (i : Nat) (w : Bool) (p : Ptr) (s : St) : Prop :=
  ∃ a rest keep, s.acts = a :: rest ∧ p.tags = [.arg a.id i keep] ∧ a.id ≠ 0 ∧
    (s.setActs rest).untaggedFree = true ∧ rest.all (·.id != a.id) = true ∧
    a.passesArg i w = true

end

section
variable {w : Who}

/-- `ArgPass` reads the state's activations only. -/
theorem ArgPass.of_acts {i : Nat} {w : Bool} {p : Ptr} {s s' : St} (h : ArgPass i w p s)
    (he : s'.acts = s.acts) : ArgPass i w p s' := by
  obtain ⟨a, rest, keep, hs, hp, ha, hu, hid, hpa⟩ := h
  refine ⟨a, rest, keep, he.trans hs, hp, ha, ?_, hid, hpa⟩
  simpa [StG.untaggedFree] using hu

/-- **A noted write keeps `ArgPass`**: it changes only the top activation's record of written bytes
(`St.noteWriteVia_acts`; the outer activations restrict nothing, so they track no write), which
neither the id nor `Act.passesArg` reads. -/
theorem ArgPass.noteWriteVia {i : Nat} {w : Bool} {p : Ptr} {s : St} (h : ArgPass i w p s)
    (ρ : Env) (lvl n : Nat) : ArgPass i w p (s.noteWriteVia ρ lvl n) := by
  obtain ⟨a, rest, keep, hs, hp, ha, hu, hid, hpa⟩ := h
  obtain ⟨w', hw'⟩ := St.noteWriteVia_acts (a := a) (w := a.written) (rest := rest)
    (hs.trans (by cases a; rfl)) hu ρ lvl n
  exact ⟨{ a with written := w' }, rest, keep, hw', hp, ha, hu, hid, hpa⟩

end

section
variable [Who]

/-- **A store through parameter `i`'s pointer `p` that the top activation notes** (a `writeonly`
parameter): `ArgPass` with `Act.admitsArg` for `Act.passesArg`, and the root flag set (the check
then runs). What `EffectNoted.arg` takes. The top activation may have noted earlier writes
(`written`). -/
def ArgNote (i : Nat) (p : Ptr) (s : St) : Prop :=
  s.tagged = true ∧ ∃ a rest keep, s.acts = a :: rest ∧ p.tags = [.arg a.id i keep] ∧ a.id ≠ 0 ∧
    (s.setActs rest).untaggedFree = true ∧ rest.all (·.id != a.id) = true ∧
    a.admitsArg i = true

end

section
variable {w : Who}

theorem ArgNote.effectNoted {i : Nat} {p : Ptr} {s : St} (h : ArgNote i p s) {ρ : Env}
    {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p.tags)
    (hen : s.errnoAt q.blk = false := by errno_free) : EffectNoted ρ lvl s :=
  let ⟨ht, _, _, _, hs, hp, ha, hu, hid, hpa⟩ := h
  EffectNoted.arg hs ht hρ (hq.trans hp) ha hu hid hpa hen

/-- `ArgNote` reads the state's activations and root flag only. -/
theorem ArgNote.of_acts {i : Nat} {p : Ptr} {s s' : St} (h : ArgNote i p s)
    (he : s'.acts = s.acts) (ht : s'.tagged = s.tagged) : ArgNote i p s' := by
  obtain ⟨htg, a, rest, keep, hs, hp, ha, hu, hid, hpa⟩ := h
  refine ⟨ht.trans htg, a, rest, keep, he.trans hs, hp, ha, ?_, hid, hpa⟩
  simpa [StG.untaggedFree] using hu

/-- A noted write keeps `ArgNote` (as `ArgPass.noteWriteVia`; `Act.admitsArg` reads no record). -/
theorem ArgNote.noteWriteVia {i : Nat} {p : Ptr} {s : St} (h : ArgNote i p s) (ρ : Env)
    (lvl n : Nat) : ArgNote i p (s.noteWriteVia ρ lvl n) := by
  obtain ⟨ht, a, rest, keep, hs, hp, ha, hu, hid, hpa⟩ := h
  obtain ⟨w', hw'⟩ := St.noteWriteVia_acts (a := a) (w := a.written) (rest := rest)
    (hs.trans (by cases a; rfl)) hu ρ lvl n
  exact ⟨by simpa using ht, { a with written := w' }, rest, keep, hw', hp, ha, hu, hid, hpa⟩

end

/-! ### The same from a caller whose activations restrict (`ArgPassR`, `ArgNoteR`)

`ArgPass` and `ArgNote` ask the outer activations to restrict nothing (`StG.untaggedFree`): a body
entered from an unattributed caller with a pointer without roots. A body entered from a caller that
restricts (an `-O1` caller: `memory(none)` passing its own `alloca` or a constant, `memory(argmem:
…)` passing its own parameter's pointer) receives a pointer with the caller's roots `T` under its
own, and the outer activations judge its accesses as they judged the caller's pointer: by their
rights and shadows, or by exempting the block (`StG.passesPtr`, `LangRef c46feed:2341-2344`). Those
facts read the kind of the pointer's block, which a store and an `alloca` of another block keep
(`ArgPassR.congr`). Entering gives them (`ArgPassR.ofEntered`, `ArgNoteR.ofEntered`,
`Spec/Call.lean`, from `StG.CallerPasses`). -/

section
variable [Who]

/-- **An access through parameter `i`'s pointer `p` passes the effect check in state `s`, under any
caller** (a write when `w`): the top activation `a` roots `p` (`p.tags = arg a.id i keep :: T`, `T`
the caller's roots), judges the access through that parameter (`Act.passesArg`), and its id is
fresh (no root of `T`, no outer activation has it); the outer activations let the access through
`p`'s block with the roots `T` pass, or exempt the block (`StG.passesPtr` of the state without `a`).
`ArgPass` is the case `T = []` under outer activations that restrict nothing (`ArgPass.toR`). -/
def ArgPassR (i : Nat) (w : Bool) (p : Ptr) (s : St) : Prop :=
  ∃ a rest keep T, s.acts = a :: rest ∧ p.tags = .arg a.id i keep :: T ∧ a.id ≠ 0 ∧
    T.any (Root.ofAct a.id) = false ∧ rest.all (·.id != a.id) = true ∧ a.passesArg i w = true ∧
    (s.setActs rest).passesPtr { p with tags := T } w = true

end

section
variable {w : Who}

/-- An access through a pointer with `p`'s block and roots (a local holding `p` moved by an offset)
passes. -/
theorem ArgPassR.passesPtr {i : Nat} {w : Bool} {p : Ptr} {s : St} (h : ArgPassR i w p s) {q : Ptr}
    (hq : q.tags = p.tags) (hb : q.blk = p.blk) : s.passesPtr q w = true := by
  obtain ⟨a, rest, keep, T, hs, hp, ha, hT, hid, hpa, hr⟩ := h
  exact St.passesPtr_enter (s₀ := s.setActs rest) (q := { p with tags := T }) hs hr hT ha hid hpa
    hb (hq.trans hp) rfl rfl

/-- **The VC of an access through a local holding `p` moved by an offset** (same block and roots,
`Ptr.add_tags`): its `EffectOK`, under any caller. -/
theorem ArgPassR.effectOK {i : Nat} {w : Bool} {p : Ptr} {s : St} (h : ArgPassR i w p s) {ρ : Env}
    {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p.tags)
    (hb : q.blk = p.blk) : EffectOK ρ lvl s w :=
  EffectOK.of_passesPtr hρ (h.passesPtr hq hb)

/-- `ArgPassR` reads the activations and the kind of `p`'s block: a store, an `alloca` (of another
block), a callee that keeps the stack and the block's kind keep it. -/
theorem ArgPassR.congr {i : Nat} {w : Bool} {p : Ptr} {s s' : St} (h : ArgPassR i w p s)
    (he : s'.acts = s.acts)
    (hk : (s'.mem.meta? p.blk).map (·.kind) = (s.mem.meta? p.blk).map (·.kind))
    (hen : s'.addrs.errno = s.addrs.errno := by errno_free) :
    ArgPassR i w p s' := by
  obtain ⟨a, rest, keep, T, hs, hp, ha, hT, hid, hpa, hr⟩ := h
  refine ⟨a, rest, keep, T, he.trans hs, hp, ha, hT, hid, hpa, ?_⟩
  rw [St.passesPtr_congr (s := s.setActs rest) (s' := s'.setActs rest) (q := { p with tags := T })
    rfl (by exact hk) _ hen]
  exact hr

/-- `ArgPass` (outer activations restricting nothing, no caller root) is the case `T = []`. -/
theorem ArgPass.toR {i : Nat} {w : Bool} {p : Ptr} {s : St} (h : ArgPass i w p s)
    (hen : s.errnoAt p.blk = false := by errno_free) : ArgPassR i w p s := by
  obtain ⟨a, rest, keep, hs, hp, ha, hu, hid, hpa⟩ := h
  exact ⟨a, rest, keep, [], hs, hp, ha, rfl, hid, hpa,
    St.passesPtr_of_passes (St.passes_nil_of_untaggedFree hu w) hen⟩

end

section
variable [Who]

/-- **A store through parameter `i`'s pointer `p` that the top activation notes, under any caller**
(a `writeonly` parameter: `fill` called from `reset`): `ArgPassR`
with `Act.admitsArg` for the top activation, the outer ones letting the write through `T` pass or
exempting the block (so they do not note it: they keep their state), and the root flag set. -/
def ArgNoteR (i : Nat) (p : Ptr) (s : St) : Prop :=
  s.tagged = true ∧ ∃ a rest keep T, s.acts = a :: rest ∧ p.tags = .arg a.id i keep :: T ∧
    a.id ≠ 0 ∧ T.any (Root.ofAct a.id) = false ∧ rest.all (·.id != a.id) = true ∧
    a.admitsArg i = true ∧ (s.setActs rest).passesPtr { p with tags := T } true = true

end

section
variable {w : Who}

theorem ArgNoteR.effectNoted {i : Nat} {p : Ptr} {s : St} (h : ArgNoteR i p s) {ρ : Env}
    {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p.tags)
    (hb : q.blk = p.blk) : EffectNoted ρ lvl s := by
  obtain ⟨ht, a, rest, keep, T, hs, hp, ha, hT, hid, hpa, hr⟩ := h
  exact ⟨St.accessFree_of_tagged ht, q, hρ,
    St.admitsWritePtr_enter (s₀ := s.setActs rest) (q := { p with tags := T }) hs
      (St.admitsWritePtr_of_passesPtr hr) hT ha hid hpa hb (hq.trans hp) rfl rfl⟩

theorem ArgNoteR.congr {i : Nat} {p : Ptr} {s s' : St} (h : ArgNoteR i p s)
    (he : s'.acts = s.acts) (ht : s'.tagged = s.tagged)
    (hk : (s'.mem.meta? p.blk).map (·.kind) = (s.mem.meta? p.blk).map (·.kind))
    (hen : s'.addrs.errno = s.addrs.errno := by errno_free) :
    ArgNoteR i p s' := by
  obtain ⟨htg, a, rest, keep, T, hs, hp, ha, hT, hid, hpa, hr⟩ := h
  refine ⟨ht.trans htg, a, rest, keep, T, he.trans hs, hp, ha, hT, hid, hpa, ?_⟩
  rw [St.passesPtr_congr (s := s.setActs rest) (s' := s'.setActs rest) (q := { p with tags := T })
    rfl (by exact hk) _ hen]
  exact hr

theorem ArgNote.toR {i : Nat} {p : Ptr} {s : St} (h : ArgNote i p s)
    (hen : s.errnoAt p.blk = false := by errno_free) : ArgNoteR i p s := by
  obtain ⟨ht, a, rest, keep, hs, hp, ha, hu, hid, hpa⟩ := h
  exact ⟨ht, a, rest, keep, [], hs, hp, ha, rfl, hid, hpa,
    St.passesPtr_of_passes (St.passes_nil_of_untaggedFree hu true) hen⟩

/-- **The shape a noted write keeps under outer activations that let it pass or exempt its block**
(`St.noteWriteVia_acts` without `StG.untaggedFree`): from `s.acts = a :: rest`, each of `rest`
letting the write through `q`'s block pass (`StG.passesPtr`, any roots `T`), the state after the
write has `{ a with written := w' } :: rest`. -/
theorem St.noteWriteVia_rest {s : St} {a : Act} {rest : List Act} (hs : s.acts = a :: rest)
    {ρ : Env} {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) {T : List Root}
    (hr : (s.setActs rest).passesPtr { q with tags := T } true = true) (n : Nat) :
    ∃ w', (s.noteWriteVia ρ lvl n).acts = { a with written := w' } :: rest := by
  cases hk : s.mem.meta? q.blk with
  | none =>
    refine ⟨a.written, ?_⟩
    simp only [StG.noteWriteVia, hρ, StG.noteWriteAt, hk]
    rw [hs]
  | some k =>
    obtain ⟨w', hw'⟩ := Act.noteWrite_written a Mem.since q.blk k q.off.toNat n
    refine ⟨w', ?_⟩
    rw [St.passesPtr_of_meta (s := s.setActs rest) (q := { q with tags := T }) (k := k)
      (by exact hk) _ (St.notErrno_of_passesPtr hr)] at hr
    simp only [StG.passesAt, Bool.and_eq_true, St.acts_setActs] at hr
    have hrest : rest.map (Act.noteWrite Mem.since q.blk k q.off.toNat n) = rest :=
      (List.map_congr_left fun a' ha' =>
        Act.noteWrite_of_passesAt (List.all_eq_true.mp hr.2 a' ha') _ _).trans (List.map_id _)
    simp only [StG.noteWriteVia, hρ, StG.noteWriteAt, hk, St.acts_setActs, hs, List.map_cons, hw',
      hrest]

/-- **A noted write keeps `ArgNoteR`**: only the top activation's record changes
(`St.noteWriteVia_rest`), which neither the id nor `Act.admitsArg` reads. -/
theorem ArgNoteR.noteWriteVia {i : Nat} {p : Ptr} {s : St} (h : ArgNoteR i p s) {ρ : Env}
    {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (hb : q.blk = p.blk) (n : Nat) :
    ArgNoteR i p (s.noteWriteVia ρ lvl n) := by
  obtain ⟨ht, a, rest, keep, T, hs, hp, ha, hT, hid, hpa, hr⟩ := h
  have hr' : (s.setActs rest).passesPtr { q with tags := T } true = true := by
    rw [St.passesPtr_of_blk_tags _ (q' := { q with tags := T }) (q := { p with tags := T }) hb rfl]
    exact hr
  obtain ⟨w', hw'⟩ := St.noteWriteVia_rest hs hρ hr' n
  refine ⟨by simpa using ht, { a with written := w' }, rest, keep, T, hw', hp, ha, hT, hid, hpa, ?_⟩
  rw [St.passesPtr_congr (s := s.setActs rest) (s' := (s.noteWriteVia ρ lvl n).setActs rest)
    (q := { p with tags := T }) rfl (by simp) _
    (congrArg (·.errno) (St.addrs_noteWriteVia s ρ lvl n))]
  exact hr

/-- **A noted write keeps `ArgPassR`** of any parameter, the write's own `ArgNoteR` telling that the
outer activations do not note it. -/
theorem ArgPassR.noteWriteVia {j : Nat} {w : Bool} {p' : Ptr} {s : St} (h : ArgPassR j w p' s)
    {i : Nat} {p : Ptr} (hn : ArgNoteR i p s) {ρ : Env} {lvl : Nat} {q : Ptr}
    (hρ : ρ[lvl]? = some (.ptr (.val q))) (hb : q.blk = p.blk) (n : Nat) :
    ArgPassR j w p' (s.noteWriteVia ρ lvl n) := by
  obtain ⟨a, rest, keep, T, hs, hp, ha, hT, hid, hpa, hr⟩ := h
  obtain ⟨-, a₁, rest₁, -, T₁, hs₁, -, -, -, -, -, hr₁⟩ := hn
  rw [hs] at hs₁
  cases hs₁
  have hr₁' : (s.setActs rest).passesPtr { q with tags := T₁ } true = true := by
    rw [St.passesPtr_of_blk_tags _ (q' := { q with tags := T₁ }) (q := { p with tags := T₁ }) hb
      rfl]
    exact hr₁
  obtain ⟨w', hw'⟩ := St.noteWriteVia_rest hs hρ hr₁' n
  refine ⟨{ a with written := w' }, rest, keep, T, hw', hp, ha, hT, hid, hpa, ?_⟩
  rw [St.passesPtr_congr (s := s.setActs rest) (s' := (s.noteWriteVia ρ lvl n).setActs rest)
    (q := { p' with tags := T }) rfl (by simp) _
    (congrArg (·.errno) (St.addrs_noteWriteVia s ρ lvl n))]
  exact hr

end

/-! ### `initializes` parameters: stores that mark (default `-O1` out-parameters)

Clang's default `-O1` gives an out-parameter `writeonly … initializes((0, n))` (`get2`, `setpt`,
C++ `setref`, an `sret`): a store based on it marks its bytes "initialized" in the activation's
shadow (`ParamShadow.access`; `LangRef c46feed:1867-1886`: "If the byte is stored with a
non-volatile, non-atomic write, mark it as initialized"), which the return reads
(`ParamShadow.finalize`: the unmarked bytes of the ranges become poison). `EffectOK` and
`EffectNoted` exclude such a shadow (`ParamShadow.passes`: the store changes it). `EffectMarked`
admits it, and its continuation has the shadows marked and the write noted (`StG.markWriteVia`).
A load of the marked bytes is `EffectRead`, and `ArgMarked` keeps which bytes are marked, for the
load and for the return, also when the marks make several intervals (`initializes((0, 4),
(8, 12))`, a struct out-parameter whose middle field is not written). -/

section
variable [Who]

/-- **Shadow `pr` of activation `aid` after a write of `[x, x + n)` of block `b` through a pointer
carrying `T`**: the bytes join `marked` when the pointer is based on its parameter, the block is
its argument's and the parameter has `initializes` ranges (`ParamShadow.access` for a module's
store, which marks). -/
def ParamShadow.markWrite (aid : Nat) (T : List Root) (b : BlockId) (x n : Nat)
    (pr : ParamShadow) : ParamShadow :=
  if T.any (Root.isArg aid pr.idx) && b == pr.blk && !pr.inits.isEmpty then
    { pr with marked := ivInsert x (x + n) pr.marked } else pr

/-- Shadow `pr` lets a write through a pointer carrying `T` pass, marking it if its parameter has
`initializes` ranges: no exact `noalias`, and if the pointer is based on its parameter, neither
`readnone` nor `readonly` (`LangRef c46feed:1817-1831`), nor `dead_on_*` (whose record the write
changes otherwise, `ParamShadow.deadMark`). `ParamShadow.passes` for a write, but for the ranges. -/
def ParamShadow.admitsMark (aid : Nat) (T : List Root) (pr : ParamShadow) : Bool :=
  !pr.noalias && !(T.any (Root.isArg aid pr.idx) && (pr.readnone || pr.readonly)) &&
    !(T.any (Root.isArg aid pr.idx) && pr.dead)

/-- Activation `a` after a write of `[x, x + n)` of block `b` through a pointer carrying `T`: its
shadows marked (`ParamShadow.markWrite`). -/
def Act.markWrite (T : List Root) (b : BlockId) (x n : Nat) (a : Act) : Act :=
  { a with params := a.params.map (ParamShadow.markWrite a.id T b x n) }

/-- **Activation `a` lets a write through a pointer carrying `T` to block `b` (metadata `k`) pass,
marking and noting it**: its right of the access's kind allows a write or the block is exempt
(`Act.exempt`), and its shadows admit it (`ParamShadow.admitsMark`). -/
def Act.admitsMarkAt (T : List Root) (b : BlockId) (k : BlockMeta) (a : Act) : Bool :=
  ((a.right (a.basedOn T)).allows true || a.exempt Mem.since b k true) &&
    a.params.all (ParamShadow.admitsMark a.id T)

/-- `StG.admitsWriteAt` with the marks of `initializes` shadows. -/
def StG.admitsMarkAt (s : StG Mem) (T : List Root) (b : BlockId) (k : BlockMeta) : Bool :=
  T.all (Root.live s.acts) && s.acts.all (Act.admitsMarkAt T b k)

/-- `StG.admitsWritePtr` with the marks: at the metadata of `q`'s block; not the `errno` object's
(`StG.errnoAt`). -/
def StG.admitsMarkPtr (s : StG Mem) (q : Ptr) : Bool :=
  !s.errnoAt q.blk && match s.mem.meta? q.blk with
  | some k => s.admitsMarkAt q.tags q.blk k
  | none => q.tags.all (Root.live s.acts)

/-- **The state after a write of `n` bytes through `q` that the effect check let pass, marked**:
each activation's shadows marked (`Act.markWrite`), then the write noted by those that track their
writes (`Act.noteWrite`), as `accessCheck` computes them; `s` when `q`'s block does not exist. -/
def StG.markWriteAt (s : StG Mem) (q : Ptr) (n : Nat) : St :=
  match s.mem.meta? q.blk with
  | some k => s.setActs (s.acts.map fun a =>
      (a.markWrite q.tags q.blk q.off.toNat n).noteWrite Mem.since q.blk k q.off.toNat n)
  | none => s

/-- `StG.markWriteAt` through the pointer local `lvl` of `ρ` holds. -/
def StG.markWriteVia (s : StG Mem) (ρ : Env) (lvl n : Nat) : St :=
  match ρ[lvl]? with
  | some (.ptr (.val q)) => s.markWriteAt q n
  | _ => s

omit [Who] in
@[simp] theorem St.addrs_markWriteAt (s : St) (q : Ptr) (n : Nat) :
    (s.markWriteAt q n).addrs = s.addrs := by
  unfold StG.markWriteAt
  split <;> rfl

omit [Who] in
@[simp] theorem St.addrs_markWriteVia (s : St) (ρ : Env) (lvl n : Nat) :
    (s.markWriteVia ρ lvl n).addrs = s.addrs := by
  unfold StG.markWriteVia StG.markWriteAt
  split
  · split <;> rfl
  · rfl

end

section
variable {w : Who}

@[simp] theorem St.mem_markWriteVia (s : St) (ρ : Env) (lvl n : Nat) :
    (s.markWriteVia ρ lvl n).mem = s.mem := by
  unfold StG.markWriteVia StG.markWriteAt; split
  · split <;> rfl
  · rfl

@[simp] theorem St.tagged_markWriteVia (s : St) (ρ : Env) (lvl n : Nat) :
    (s.markWriteVia ρ lvl n).tagged = s.tagged := by
  unfold StG.markWriteVia StG.markWriteAt; split
  · split <;> rfl
  · rfl

theorem ParamShadow.access_mark {aid : Nat} {T : List Root} {pr : ParamShadow}
    (h : pr.admitsMark aid T = true) (blk x n : Nat) :
    pr.access (T.any (Root.isArg aid pr.idx)) (!T.any (Root.isArg aid pr.idx)) blk x n true true =
      .ok (pr.markWrite aid T blk x n, []) := by
  simp only [ParamShadow.admitsMark, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.or_eq_false_iff] at h
  obtain ⟨⟨hna, hb⟩, hd⟩ := h
  cases hr : T.any (Root.isArg aid pr.idx)
  · simp [ParamShadow.access, ParamShadow.deadMark, ParamShadow.markWrite, hna, hr]; rfl
  · simp only [hr, Bool.true_eq_false, false_or] at hb hd
    cases hs : (blk == pr.blk) <;> cases hi : pr.inits.isEmpty <;>
      simp [ParamShadow.access, ParamShadow.deadMark, ParamShadow.markWrite, hna, hr, hb.1, hb.2,
        hs, hi, hd] <;> rfl

theorem ParamShadow.accessAll_mark (aid : Nat) (blk : BlockId) (T : List Root) (x n : Nat) :
    ∀ prs : List ParamShadow, prs.all (ParamShadow.admitsMark aid T) = true →
      ParamShadow.accessAll aid blk [T] x n true true prs =
        .ok (prs.map (ParamShadow.markWrite aid T blk x n), [])
  | [], _ => rfl
  | pr :: prs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := ParamShadow.accessAll_mark aid blk T x n prs h.2
    simp only [ParamShadow.accessAll, List.any_cons, List.any_nil, Bool.or_false,
      ParamShadow.access_mark h.1, ih, List.map_cons]
    rfl

theorem Act.accessAll_mark (blk : BlockId) (T : List Root) (x n : Nat) :
    ∀ as : List Act, as.all (fun a => a.params.all (ParamShadow.admitsMark a.id T)) = true →
      Act.accessAll blk [T] x n true true as = .ok (as.map (Act.markWrite T blk x n), [])
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := Act.accessAll_mark blk T x n as h.2
    have hp := ParamShadow.accessAll_mark a.id blk T x n a.params h.1
    rcases a with ⟨mem, argmem, nofree, nocb, mark, id, params, written, ia, er, ns⟩
    simp only [Act.accessAll, ih] at hp ⊢
    cases params with
    | nil => rfl
    | cons pr prs => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hp]; rfl

theorem Act.not_forbids_of_admitsMarkAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta}
    (h : a.admitsMarkAt T b k = true) : a.forbids Mem.since (a.basedOn T) b k true = false := by
  simp only [Act.admitsMarkAt, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.1 with h1 | h1
  · simp [Act.forbids, h1]
  · simp [Act.forbids, h1]

/-- A quiet activation (no shadow, no tracked write) is left as it is by a write. -/
theorem Act.markWrite_noteWrite_of_quiet {a : Act} (h : a.quiet = true) (T : List Root)
    (since : Nat → BlockId → Bool) (b : BlockId) (k : BlockMeta) (x n : Nat) :
    (a.markWrite T b x n).noteWrite since b k x n = a := by
  simp only [Act.quiet, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at h
  have hm : a.markWrite T b x n = a := by
    rcases a with ⟨mem, argmem, nofree, nocb, mark, id, params, written, ia, er, ns⟩
    simp only at h
    simp [Act.markWrite, h.1]
  rw [hm]
  exact Act.noteWrite_of_not_tracks h.2 since b k x n

/-- **The effect check of a write that every live activation admits, marking it**
(`StG.admitsMarkPtr`): the `initializes` shadows of the parameters the pointer is based on mark the
bytes, the activations that track their writes note it (`StG.markWriteAt`), nothing else changes.
A store through an out-parameter (`LangRef c46feed:1867-1886`). -/
theorem checkEffect_marked_run {s : St} {q : Ptr} (hA : s.accessFree = false)
    (h : s.admitsMarkPtr q = true) (n : Nat) (o : Orc) :
    (checkEffect (.val q) n true).run o s = .ret [] (.ok [], s.markWriteAt q n) := by
  have hen : s.errnoAt q.blk = false := by
    have h' := h
    simp only [StG.admitsMarkPtr, Bool.and_eq_true, Bool.not_eq_true'] at h'
    exact h'.1
  simp only [StG.admitsMarkPtr, hen, Bool.not_false, Bool.true_and] at h
  have hl : q.tags.all (Root.live s.acts) = true := by
    split at h
    · simp only [StG.admitsMarkAt, Bool.and_eq_true] at h; exact h.1
    · exact h
  cases hk : s.mem.meta? q.blk with
  | none =>
    rw [checkEffect_run_none hA (accessVerdict_noBlock hl hk n true true)]
    simp only [StG.markWriteAt, hk]
  | some k =>
    have ha : s.acts.all (Act.admitsMarkAt q.tags q.blk k) = true := by
      simp only [hk, StG.admitsMarkAt, Bool.and_eq_true] at h
      exact h.2
    have hf : (s.acts.any fun a => a.forbids Mem.since (a.basedOn q.tags) q.blk k true) = false :=
      List.any_eq_false.mpr fun a ha' => by
        simp [Act.not_forbids_of_admitsMarkAt (List.all_eq_true.mp ha a ha')]
    cases hall : s.acts.all (·.quiet)
    · have hsh : s.acts.all (fun a => a.params.all (ParamShadow.admitsMark a.id q.tags)) = true :=
        List.all_eq_true.mpr fun a ha' => by
          have := List.all_eq_true.mp ha a ha'
          simp only [Act.admitsMarkAt, Bool.and_eq_true] at this
          exact this.2
      rw [checkEffect_run_some hA (accessVerdict_accessAll hl hen hk hf hall
        (Act.accessAll_mark q.blk q.tags q.off.toNat n s.acts hsh))]
      simp only [StG.markWriteAt, hk, ↓reduceIte, List.map_map]; rfl
    · rw [checkEffect_run_none hA (accessVerdict_quiet hl hen hk hf hall n true)]
      have hw : (s.acts.map fun a =>
          (a.markWrite q.tags q.blk q.off.toNat n).noteWrite Mem.since q.blk k q.off.toNat n) = s.acts :=
        (List.map_congr_left fun a ha' => Act.markWrite_noteWrite_of_quiet
          (List.all_eq_true.mp hall a ha') _ _ _ _ _ _).trans (List.map_id _)
      simp only [StG.markWriteAt, hk, hw, St.setActs_of_eq rfl]

end

section
variable [Who]

/-- **What suffices for the effect check of a store through local `lvl` to pass, marking and
noting it**: the check runs, and every live activation admits the write with its `initializes`
marks (`StG.admitsMarkPtr`). A store through an out-parameter. -/
def EffectMarked (ρ : Env) (lvl : Nat) (s : St) : Prop :=
  s.accessFree = false ∧
    ∃ q : Ptr, ρ[lvl]? = some (.ptr (.val q)) ∧ s.admitsMarkPtr q = true

end

section
variable {w : Who}

/-- **The effect check of a `store` that an `initializes` shadow marks** (`EffectMarked`): a VC,
and the continuation at the state where the shadows marked the bytes and the activations that
track their writes noted them (`StG.markWriteVia`). It matches every store through a local and ranks
below `Spec.checkInstEffect_store_ok`, `Spec.checkInstEffect_store_noted` and
`Spec.checkInstEffect_store_loc` (`vcgen` does not fall back): erase those three to use it,
`vcgen [-Spec.checkInstEffect_store_ok, -Spec.checkInstEffect_store_noted,
-Spec.checkInstEffect_store_loc]`. -/
@[spec high - 1] theorem Spec.checkInstEffect_store_marked (ρ : Env) (t : Ty) (v : Opd)
    (lvl al : Nat) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.store t v (.loc lvl) al false))
      ((fun _ s _ => EffectMarked ρ lvl s) ⊓
        fun o s h => Q ([], none) o (s.markWriteVia ρ lvl t.storeSize) h) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    obtain ⟨⟨hA, q, hρ, hw⟩, hQ⟩ := hp
    simp only [checkInstEffect]
    rw [M.wp_get_bind]
    simp only [hA, Bool.false_eq_true, ↓reduceIte, Opd.eval, hρ, pure_bind, Val.asPtr_ptr,
      PPtr.resolveR_val]
    rw [M.wp_of_run (checkWrite_run_ok (checkEffect_marked_run hA hw t.storeSize o)) Q E h]
    simpa [StG.markWriteVia, hρ] using hQ⟩

end

/-! #### Out-parameters in a cut map: `ArgMark` -/

section
variable [Who]

/-- `Act.admitsMarkAt` for a pointer based on parameter `i`, in a form `rfl` evaluates on the
activation entering builds (as `Act.admitsArg`): the right `argmem` allows a write, no exact
`noalias` shadow, and parameter `i` is neither `readnone` nor `readonly`. Its `initializes` ranges
are allowed: the write marks them. -/
def Act.marksArg (i : Nat) (a : Act) : Bool :=
  a.argmem.allows true &&
    a.params.all (fun pr => !pr.noalias && !(i == pr.idx && (pr.readnone || pr.readonly)) &&
      !(i == pr.idx && pr.dead))

end

section
variable {w : Who}

/-- A pointer carrying activation `aid`'s root of parameter `i` and roots of other activations only
is based on its parameter `j` exactly when `j = i`. -/
theorem Root.any_isArg_of_own {aid : Nat} {T : List Root} {i : Nat}
    (hin : T.any (Root.isArg aid i) = true)
    (honly : T.all (fun r => !r.ofAct aid || r.isArg aid i) = true) (j : Nat) :
    T.any (Root.isArg aid j) = (i == j) := by
  by_cases hj : i = j
  · subst hj; simp [hin]
  · rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, beq_iff_eq, hj, iff_false, not_exists, not_and]
    intro r hr hrj
    have h1 := List.all_eq_true.mp honly r hr
    rw [Root.ofAct_of_isArg hrj] at h1
    cases r with
    | arg x j' k =>
      simp only [Root.isArg, Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or] at hrj h1
      exact hj (h1.2.symm.trans hrj.2)
    | inr lo hi => simp [Root.isArg] at hrj
    | env => simp [Root.isArg] at hrj
    | mask o g => simp [Root.isArg] at hrj

theorem Act.admitsMarkAt_of_own {a : Act} {T : List Root} (ha : a.id ≠ 0) {i : Nat}
    (hin : T.any (Root.isArg a.id i) = true)
    (honly : T.all (fun r => !r.ofAct a.id || r.isArg a.id i) = true) (hp : a.marksArg i = true)
    (b : BlockId) (k : BlockMeta) : a.admitsMarkAt T b k = true := by
  have hb : a.basedOn T = true := by
    obtain ⟨r, hr, hri⟩ := List.any_eq_true.mp hin
    have h0 : (a.id != 0) = true := by simp [ha]
    simp only [Act.basedOn, h0, Bool.true_and]
    exact List.any_eq_true.mpr ⟨r, hr, Root.ofAct_of_isArg hri⟩
  have hs : ParamShadow.admitsMark a.id T = fun pr => !pr.noalias && !(i == pr.idx &&
      (pr.readnone || pr.readonly)) && !(i == pr.idx && pr.dead) :=
    funext fun pr => by simp [ParamShadow.admitsMark, Root.any_isArg_of_own hin honly]
  simp only [Act.marksArg, Bool.and_eq_true] at hp
  simp only [Act.admitsMarkAt, Act.right, hb, ↓reduceIte, hs, hp.1, Bool.true_or, Bool.true_and]
  exact hp.2

theorem ParamShadow.admitsMark_of_passes {aid : Nat} {T : List Root} {pr : ParamShadow}
    (h : pr.passes aid T true = true) : pr.admitsMark aid T = true := by
  simp only [ParamShadow.passes, ParamShadow.admitsMark, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  rcases h.2 with h2 | h2
  · exact ⟨⟨h.1, Or.inl h2⟩, Or.inl h2⟩
  · exact ⟨⟨h.1, Or.inr ⟨h2.1.1.1.1, by simpa using h2.1.1.1.2⟩⟩, Or.inr (by simpa using h2.2)⟩

theorem Act.admitsMarkAt_of_passesAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta}
    (h : a.passesAt T b k true = true) : a.admitsMarkAt T b k = true := by
  have hsh := Act.shadows_of_passesAt h
  have hm : a.params.all (ParamShadow.admitsMark a.id T) = true :=
    List.all_eq_true.mpr fun pr hpr =>
      ParamShadow.admitsMark_of_passes (List.all_eq_true.mp hsh pr hpr)
  simp only [Act.passesAt, Act.passes, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [Act.admitsMarkAt, hm, Bool.and_true, Bool.or_eq_true]
  rcases h with ⟨⟨h1, -⟩, -⟩ | ⟨he, -⟩
  · exact Or.inl h1
  · exact Or.inr he

theorem Act.admitsMarkAt_cons_foreign {a : Act} {x : Nat} (hne : a.id ≠ x) (j : Nat) (kp : Keep)
    (T : List Root) (b : BlockId) (k : BlockMeta) :
    a.admitsMarkAt (.arg x j kp :: T) b k = a.admitsMarkAt T b k := by
  have hx : (x == a.id) = false := by simp [Ne.symm hne]
  have hb : a.basedOn (.arg x j kp :: T) = a.basedOn T := by
    simp [Act.basedOn, Root.ofAct, hx]
  have hs : ParamShadow.admitsMark a.id (.arg x j kp :: T) = ParamShadow.admitsMark a.id T :=
    funext fun pr => by simp [ParamShadow.admitsMark, Root.isArg, hx]
  simp only [Act.admitsMarkAt, hb, hs]

/-- A shadow that lets a write through `T` pass (`ParamShadow.passes`: no `initializes` ranges if
based on it) is not marked by it. -/
theorem ParamShadow.markWrite_of_passes {aid : Nat} {T : List Root} {pr : ParamShadow}
    (h : pr.passes aid T true = true) (b : BlockId) (x n : Nat) :
    pr.markWrite aid T b x n = pr := by
  simp only [ParamShadow.passes, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.or_eq_false_iff] at h
  unfold ParamShadow.markWrite
  rcases h.2 with h2 | h2
  · simp [h2]
  · simp [h2.1.2]

theorem Act.markWrite_of_passesAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta}
    (h : a.passesAt T b k true = true) (b' : BlockId) (x n : Nat) : a.markWrite T b' x n = a := by
  have hsh := Act.shadows_of_passesAt h
  have hm : a.params.map (ParamShadow.markWrite a.id T b' x n) = a.params :=
    (List.map_congr_left fun pr hpr =>
      ParamShadow.markWrite_of_passes (List.all_eq_true.mp hsh pr hpr) b' x n).trans
      (List.map_id _)
  simp only [Act.markWrite, hm]

theorem Act.markWrite_cons_foreign {a : Act} {x : Nat} (hne : a.id ≠ x) (j : Nat) (kp : Keep)
    (T : List Root) (b : BlockId) (y n : Nat) :
    a.markWrite (.arg x j kp :: T) b y n = a.markWrite T b y n := by
  have hx : (x == a.id) = false := by simp [Ne.symm hne]
  have hs : ParamShadow.markWrite a.id (.arg x j kp :: T) b y n =
      ParamShadow.markWrite a.id T b y n :=
    funext fun pr => by simp [ParamShadow.markWrite, Root.isArg, hx]
  simp only [Act.markWrite, hs]

@[simp] theorem Act.id_markWrite (a : Act) (T : List Root) (b : BlockId) (x n : Nat) :
    (a.markWrite T b x n).id = a.id := rfl

@[simp] theorem Act.id_noteWrite (a : Act) (since : Nat → BlockId → Bool)
    (b : BlockId) (k : BlockMeta) (x n : Nat) :
    (a.noteWrite since b k x n).id = a.id := by
  unfold Act.noteWrite; split <;> rfl

/-- A mark changes only `marked`, which none of the per-parameter forms reads. -/
theorem ParamShadow.markWrite_fields (aid : Nat) (T : List Root) (b : BlockId) (x n : Nat)
    (pr : ParamShadow) :
    ∃ m, pr.markWrite aid T b x n = { pr with marked := m } := by
  unfold ParamShadow.markWrite; split
  · exact ⟨_, rfl⟩
  · exact ⟨pr.marked, rfl⟩

/-- A predicate that does not read `marked` sees the shadows after a mark as before. -/
theorem ParamShadow.all_map_markWrite (aid : Nat) (T : List Root) (b : BlockId) (x n : Nat)
    (P : ParamShadow → Bool) (hP : ∀ pr m, P { pr with marked := m } = P pr) :
    ∀ l : List ParamShadow, (l.map (ParamShadow.markWrite aid T b x n)).all P = l.all P
  | [] => rfl
  | pr :: l => by
    obtain ⟨m, hm⟩ := ParamShadow.markWrite_fields aid T b x n pr
    simp only [List.map_cons, List.all_cons, hm, hP,
      ParamShadow.all_map_markWrite aid T b x n P hP l]

theorem ParamShadow.any_map_markWrite (aid : Nat) (T : List Root) (b : BlockId) (x n : Nat)
    (P : ParamShadow → Bool) (hP : ∀ pr m, P { pr with marked := m } = P pr) :
    ∀ l : List ParamShadow, (l.map (ParamShadow.markWrite aid T b x n)).any P = l.any P
  | [] => rfl
  | pr :: l => by
    obtain ⟨m, hm⟩ := ParamShadow.markWrite_fields aid T b x n pr
    simp only [List.map_cons, List.any_cons, hm, hP,
      ParamShadow.any_map_markWrite aid T b x n P hP l]

@[simp] theorem Act.marksArg_markWrite (a : Act) (T : List Root) (b : BlockId) (x n i : Nat) :
    (a.markWrite T b x n).marksArg i = a.marksArg i := by
  simp only [Act.marksArg, Act.markWrite]
  rw [ParamShadow.all_map_markWrite _ _ _ _ _ _ (fun _ _ => rfl)]

@[simp] theorem Act.passesArg_markWrite (a : Act) (T : List Root) (b : BlockId) (x n i : Nat)
    (w : Bool) : (a.markWrite T b x n).passesArg i w = a.passesArg i w := by
  simp only [Act.passesArg, Act.markWrite, Act.tracksWrites]
  rw [ParamShadow.all_map_markWrite _ _ _ _ _ _ (fun _ _ => rfl),
    ParamShadow.any_map_markWrite _ _ _ _ _ _ (fun _ _ => rfl)]

@[simp] theorem Act.admitsArg_markWrite (a : Act) (T : List Root) (b : BlockId) (x n i : Nat) :
    (a.markWrite T b x n).admitsArg i = a.admitsArg i := by
  simp only [Act.admitsArg, Act.markWrite]
  rw [ParamShadow.all_map_markWrite _ _ _ _ _ _ (fun _ _ => rfl)]

/-- A noted write changes only `written`, which none of the per-parameter forms reads. -/
@[simp] theorem Act.marksArg_noteWrite (a : Act) (since : Nat → BlockId → Bool)
    (b : BlockId) (k : BlockMeta) (x n i : Nat) :
    (a.noteWrite since b k x n).marksArg i = a.marksArg i := by
  unfold Act.noteWrite; split <;> rfl

@[simp] theorem Act.passesArg_noteWrite (a : Act) (since : Nat → BlockId → Bool)
    (b : BlockId) (k : BlockMeta) (x n i : Nat)
    (w : Bool) : (a.noteWrite since b k x n).passesArg i w = a.passesArg i w := by
  unfold Act.noteWrite; split <;> rfl

@[simp] theorem Act.admitsArg_noteWrite (a : Act) (since : Nat → BlockId → Bool)
    (b : BlockId) (k : BlockMeta) (x n i : Nat) :
    (a.noteWrite since b k x n).admitsArg i = a.admitsArg i := by
  unfold Act.noteWrite; split <;> rfl

end

section
variable [Who]

/-- **A store through parameter `i`'s pointer `p` that the top activation marks**, under any caller
(an `initializes` out-parameter, possibly `writeonly`): `ArgNoteR` with `Act.marksArg`, which
allows the ranges. What `EffectMarked` takes (`ArgMark.effectMarked`); entering gives it
(`ArgMark.ofEntered`, `Spec/Call.lean`). -/
def ArgMark (i : Nat) (p : Ptr) (s : St) : Prop :=
  s.tagged = true ∧ ∃ a rest keep T, s.acts = a :: rest ∧ p.tags = .arg a.id i keep :: T ∧
    a.id ≠ 0 ∧ T.any (Root.ofAct a.id) = false ∧ rest.all (·.id != a.id) = true ∧
    a.marksArg i = true ∧ (s.setActs rest).passesPtr { p with tags := T } true = true

end

section
variable {w : Who}

theorem ArgMark.effectMarked {i : Nat} {p : Ptr} {s : St} (h : ArgMark i p s) {ρ : Env}
    {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p.tags)
    (hb : q.blk = p.blk) : EffectMarked ρ lvl s := by
  obtain ⟨ht, a, rest, keep, T, hs, hp, ha, hT, hid, hpa, hr⟩ := h
  refine ⟨St.accessFree_of_tagged ht, q, hρ, ?_⟩
  have hr' : (s.setActs rest).passesPtr { q with tags := T } true = true := by
    rw [St.passesPtr_of_blk_tags _ (q' := { q with tags := T }) (q := { p with tags := T }) hb rfl]
    exact hr
  have hl₀ := St.live_of_passesPtr hr'
  have hqt : q.tags = .arg a.id i keep :: T := hq.trans hp
  have hlive : q.tags.all (Root.live s.acts) = true := by
    rw [hqt]
    simp only [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, List.all_eq_true.mpr fun r hr => Root.live_mono (fun c hc => by
      rw [hs]; exact List.mem_cons_of_mem a hc) (List.all_eq_true.mp hl₀ r hr)⟩
    simp only [Root.live, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    exact Or.inr ⟨a, hs ▸ List.mem_cons_self, rfl⟩
  have hen : s.errnoAt q.blk = false := by have := St.notErrno_of_passesPtr hr'; exact this
  simp only [StG.admitsMarkPtr, hen, Bool.not_false, Bool.true_and]
  split
  · rename_i k hk
    simp only [StG.admitsMarkAt, Bool.and_eq_true]
    refine ⟨hlive, ?_⟩
    rw [hs, List.all_cons, Bool.and_eq_true]
    refine ⟨Act.admitsMarkAt_of_own (T := q.tags) ha (by rw [hqt]; simp [Root.isArg])
      (List.all_eq_true.mpr fun r hr => ?_) hpa _ _, List.all_eq_true.mpr fun c hc => ?_⟩
    · rw [hqt] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · simp [Root.isArg]
      · simp [List.any_eq_false.mp hT r hr]
    · rw [St.passesPtr_of_meta (s := s.setActs rest) (q := { q with tags := T }) (k := k)
        (by exact hk) _ (St.notErrno_of_passesPtr hr')] at hr'
      simp only [StG.passesAt, Bool.and_eq_true, St.acts_setActs] at hr'
      have hne : c.id ≠ a.id := by simpa using List.all_eq_true.mp hid c hc
      rw [hqt, Act.admitsMarkAt_cons_foreign hne]
      exact Act.admitsMarkAt_of_passesAt (List.all_eq_true.mp hr'.2 c hc)
  · exact hlive

/-- **The top activation after a write through `q` into a block that exists** (`StG.markWriteVia`):
its shadows marked (`Act.markWrite`) and the write noted (`Act.noteWrite`), whatever the outer
activations do. -/
theorem St.markWriteVia_head {s : St} {a : Act} {rest : List Act} (hs : s.acts = a :: rest)
    {ρ : Env} {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) {k : BlockMeta}
    (hk : s.mem.meta? q.blk = some k) (n : Nat) :
    (s.markWriteVia ρ lvl n).acts.head? =
      some ((a.markWrite q.tags q.blk q.off.toNat n).noteWrite Mem.since q.blk k q.off.toNat n) := by
  simp only [StG.markWriteVia, hρ, StG.markWriteAt, hk, St.acts_setActs, hs, List.map_cons,
    List.head?_cons]

/-- **The state after a marked write through an out-parameter**: from `s.acts = a :: rest`, the
pointer based on `a`'s parameter `i` and roots `T` of the outer activations, which let the write
pass or exempt its block, into a block that exists, the top activation has its shadows marked
(`Act.markWrite`) and the write noted (`Act.noteWrite`), the rest is unchanged. -/
theorem St.markWriteVia_top {s : St} {a : Act} {rest : List Act} (hs : s.acts = a :: rest)
    {ρ : Env} {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) {i : Nat} {keep : Keep}
    {T : List Root} (hq : q.tags = .arg a.id i keep :: T) (hid : rest.all (·.id != a.id) = true)
    (hr : (s.setActs rest).passesPtr { q with tags := T } true = true) {k : BlockMeta}
    (hk : s.mem.meta? q.blk = some k) (n : Nat) :
    (s.markWriteVia ρ lvl n).acts =
      (a.markWrite q.tags q.blk q.off.toNat n).noteWrite Mem.since q.blk k q.off.toNat n :: rest := by
  rw [St.passesPtr_of_meta (s := s.setActs rest) (q := { q with tags := T }) (k := k)
    (by exact hk) _ (St.notErrno_of_passesPtr hr)] at hr
  simp only [StG.passesAt, Bool.and_eq_true, St.acts_setActs] at hr
  have hrest : (rest.map fun c =>
      (c.markWrite q.tags q.blk q.off.toNat n).noteWrite Mem.since q.blk k q.off.toNat n) = rest :=
    (List.map_congr_left fun c hc => by
      have hp := List.all_eq_true.mp hr.2 c hc
      have hne : c.id ≠ a.id := by simpa using List.all_eq_true.mp hid c hc
      rw [hq, Act.markWrite_cons_foreign hne, Act.markWrite_of_passesAt hp,
        Act.noteWrite_of_passesAt hp]
      rfl).trans (List.map_id _)
  simp only [StG.markWriteVia, hρ, StG.markWriteAt, hk, St.acts_setActs, hs, List.map_cons, hrest]

/-- **The shape a marked write keeps**: from `s.acts = a :: rest`, the pointer based on `a`'s
parameter `i` and roots `T` of the outer activations, which let the write pass or exempt its
block, the state after the write has the top activation marked and noted, the rest unchanged
(`St.markWriteVia_top` gives the top activation itself). -/
theorem St.markWriteVia_rest {s : St} {a : Act} {rest : List Act} (hs : s.acts = a :: rest)
    {ρ : Env} {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) {i : Nat} {keep : Keep}
    {T : List Root} (hq : q.tags = .arg a.id i keep :: T) (hid : rest.all (·.id != a.id) = true)
    (hr : (s.setActs rest).passesPtr { q with tags := T } true = true) (n : Nat) :
    ∃ a', (s.markWriteVia ρ lvl n).acts = a' :: rest ∧ a'.id = a.id ∧
      (∀ j, a'.marksArg j = a.marksArg j) ∧ (∀ j w, a'.passesArg j w = a.passesArg j w) ∧
      (∀ j, a'.admitsArg j = a.admitsArg j) := by
  cases hk : s.mem.meta? q.blk with
  | none =>
    refine ⟨a, ?_, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
    simp only [StG.markWriteVia, hρ, StG.markWriteAt, hk]
    exact hs
  | some k =>
    exact ⟨_, St.markWriteVia_top hs hρ hq hid hr hk n, by simp, fun j => by simp,
      fun j w => by simp, fun j => by simp⟩

/-- **A marked write keeps `ArgMark`** of every out-parameter, the write's own `ArgMark` telling
that the outer activations do not change (`get2`: two out-parameters, stored in turn). -/
theorem ArgMark.markWriteVia {j : Nat} {p' : Ptr} {s : St} (h' : ArgMark j p' s) {i : Nat}
    {p : Ptr} (h : ArgMark i p s) {ρ : Env} {lvl : Nat} {q : Ptr}
    (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p.tags) (hb : q.blk = p.blk) (n : Nat) :
    ArgMark j p' (s.markWriteVia ρ lvl n) := by
  obtain ⟨ht, a, rest, keep, T, hs, hp, ha, hT, hid, hpa, hr⟩ := h
  obtain ⟨-, a₁, rest₁, keep₁, T₁, hs₁, hp₁, -, hT₁, hid₁, hpa₁, hr₁⟩ := h'
  rw [hs] at hs₁
  cases hs₁
  have hr' : (s.setActs rest).passesPtr { q with tags := T } true = true := by
    rw [St.passesPtr_of_blk_tags _ (q' := { q with tags := T }) (q := { p with tags := T }) hb rfl]
    exact hr
  obtain ⟨a', ha', hid', hm, -, -⟩ := St.markWriteVia_rest hs hρ (hq.trans hp) hid hr' n
  refine ⟨by simpa using ht, a', rest, keep₁, T₁, ha', by rw [hid']; exact hp₁,
    by rw [hid']; exact ha, by rw [hid']; exact hT₁, by rw [hid']; exact hid₁,
    by rw [hm]; exact hpa₁, ?_⟩
  rw [St.passesPtr_congr (s := s.setActs rest) (s' := (s.markWriteVia ρ lvl n).setActs rest)
    (q := { p' with tags := T₁ }) rfl (by simp) _
    (congrArg (·.errno) (St.addrs_markWriteVia s ρ lvl n))]
  exact hr₁

/-- A marked write keeps `ArgPassR` (`cp1`'s source read after its destination's store). -/
theorem ArgPassR.markWriteVia {j : Nat} {w : Bool} {p' : Ptr} {s : St} (h' : ArgPassR j w p' s)
    {i : Nat} {p : Ptr} (h : ArgMark i p s) {ρ : Env} {lvl : Nat} {q : Ptr}
    (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p.tags) (hb : q.blk = p.blk) (n : Nat) :
    ArgPassR j w p' (s.markWriteVia ρ lvl n) := by
  obtain ⟨-, a, rest, keep, T, hs, hp, ha, hT, hid, hpa, hr⟩ := h
  obtain ⟨a₁, rest₁, keep₁, T₁, hs₁, hp₁, -, hT₁, hid₁, hpa₁, hr₁⟩ := h'
  rw [hs] at hs₁
  cases hs₁
  have hr' : (s.setActs rest).passesPtr { q with tags := T } true = true := by
    rw [St.passesPtr_of_blk_tags _ (q' := { q with tags := T }) (q := { p with tags := T }) hb rfl]
    exact hr
  obtain ⟨a', ha', hid', -, hm, -⟩ := St.markWriteVia_rest hs hρ (hq.trans hp) hid hr' n
  refine ⟨a', rest, keep₁, T₁, ha', by rw [hid']; exact hp₁,
    by rw [hid']; exact ha, by rw [hid']; exact hT₁, by rw [hid']; exact hid₁,
    by rw [hm]; exact hpa₁, ?_⟩
  rw [St.passesPtr_congr (s := s.setActs rest) (s' := (s.markWriteVia ρ lvl n).setActs rest)
    (q := { p' with tags := T₁ }) rfl (by simp) _
    (congrArg (·.errno) (St.addrs_markWriteVia s ρ lvl n))]
  exact hr₁

/-- `ArgMark` reads the activations, the root flag and the kind of `p`'s block. -/
theorem ArgMark.congr {i : Nat} {p : Ptr} {s s' : St} (h : ArgMark i p s)
    (he : s'.acts = s.acts) (ht : s'.tagged = s.tagged)
    (hk : (s'.mem.meta? p.blk).map (·.kind) = (s.mem.meta? p.blk).map (·.kind))
    (hen : s'.addrs.errno = s.addrs.errno := by errno_free) :
    ArgMark i p s' := by
  obtain ⟨htg, a, rest, keep, T, hs, hp, ha, hT, hid, hpa, hr⟩ := h
  refine ⟨ht.trans htg, a, rest, keep, T, he.trans hs, hp, ha, hT, hid, hpa, ?_⟩
  rw [St.passesPtr_congr (s := s.setActs rest) (s' := s'.setActs rest) (q := { p with tags := T })
    rfl (by exact hk) _ hen]
  exact hr

end

/-! #### Loads through an out-parameter -/

section
variable [Who]

/-- **Shadow `pr` of activation `aid` lets a read of `[x, x + n)` of block `b` through a pointer
carrying `T` pass unchanged, poisoning nothing**: no exact `noalias`, not `readnone` if the pointer
is based on its parameter, and if it is based on it, into its argument's block, with `initializes`
ranges, every byte of the read that lies in a range is marked (`LangRef c46feed:1867-1886`: a load
of a byte not yet marked "initialized" returns poison, which `ParamShadow.access` writes). -/
def ParamShadow.readsMarked (aid : Nat) (T : List Root) (b : BlockId) (x n : Nat)
    (pr : ParamShadow) : Bool :=
  !pr.noalias && !(T.any (Root.isArg aid pr.idx) && pr.readnone) &&
    (!(T.any (Root.isArg aid pr.idx) && b == pr.blk && !pr.inits.isEmpty) ||
      (List.range n).all fun i => !inInits pr.inits (x + i) || ivMem (x + i) pr.marked)

end

section
variable {w : Who}

theorem ParamShadow.access_readsMarked {aid : Nat} {T : List Root} {b : BlockId} {x n : Nat}
    {pr : ParamShadow} (h : pr.readsMarked aid T b x n = true) (mk : Bool) :
    pr.access (T.any (Root.isArg aid pr.idx)) (!T.any (Root.isArg aid pr.idx)) b x n false mk =
      .ok (pr, []) := by
  simp only [ParamShadow.readsMarked, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hna, hrn⟩, hm⟩ := h
  cases hr : T.any (Root.isArg aid pr.idx)
  · simp [ParamShadow.access, ParamShadow.deadMark, hna]; rfl
  · rw [hr] at hrn hm
    simp at hrn
    cases hs : (b == pr.blk) <;> cases hi : pr.inits.isEmpty
    · simp [ParamShadow.access, ParamShadow.deadMark, hna, hrn, hs, hi]; rfl
    · simp [ParamShadow.access, ParamShadow.deadMark, hna, hrn, hs, hi]; rfl
    · rw [hs, hi] at hm
      simp only [Bool.and_self, Bool.not_false, Bool.not_true, Bool.false_or] at hm
      have hfm : List.filterMap (fun i => if inInits pr.inits (x + i) = true ∧
          ivMem (x + i) pr.marked = false then some (x + i) else none) (List.range n) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro i hi'
        have := List.all_eq_true.mp hm i hi'
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
        rcases this with h1 | h1 <;> simp [h1]
      simp [ParamShadow.access, ParamShadow.deadMark, hna, hrn, hs, hi, hfm]; rfl
    · simp [ParamShadow.access, ParamShadow.deadMark, hna, hrn, hs, hi]; rfl

theorem ParamShadow.accessAll_readsMarked (aid : Nat) (blk : BlockId) (T : List Root) (x n : Nat)
    (mk : Bool) : ∀ prs : List ParamShadow, prs.all (ParamShadow.readsMarked aid T blk x n) = true →
      ParamShadow.accessAll aid blk [T] x n false mk prs = .ok (prs, [])
  | [], _ => rfl
  | pr :: prs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := ParamShadow.accessAll_readsMarked aid blk T x n mk prs h.2
    simp only [ParamShadow.accessAll, List.any_cons, List.any_nil, Bool.or_false,
      ParamShadow.access_readsMarked h.1, ih]
    rfl

theorem Act.accessAll_readsMarked (blk : BlockId) (T : List Root) (x n : Nat) (mk : Bool) :
    ∀ as : List Act, as.all (fun a => a.params.all (ParamShadow.readsMarked a.id T blk x n)) = true →
      Act.accessAll blk [T] x n false mk as = .ok (as, [])
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := Act.accessAll_readsMarked blk T x n mk as h.2
    have hp := ParamShadow.accessAll_readsMarked a.id blk T x n mk a.params h.1
    rcases a with ⟨mem, argmem, nofree, nocb, mark, id, params, written, ia, er, ns⟩
    simp only [Act.accessAll, ih] at hp ⊢
    cases params with
    | nil => rfl
    | cons pr prs => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hp]; rfl

end

section
variable [Who]

/-- **Activation `a` lets a read of `[x, x + n)` of block `b` (metadata `k`) through a pointer
carrying `T` pass, changing nothing**: its right of the access's kind allows a read (`write` too:
it masks, `Act.unreadAt`) or the block is exempt, and its shadows let it pass
(`ParamShadow.readsMarked`: an out-parameter's bytes read after their mark). -/
def Act.readsMarkedAt (T : List Root) (b : BlockId) (k : BlockMeta) (x n : Nat) (a : Act) : Bool :=
  ((a.right (a.basedOn T)).allows false || a.right (a.basedOn T) == .write || a.exempt Mem.since b k false) &&
    a.params.all (ParamShadow.readsMarked a.id T b x n)

/-- **In state `s`, a read of `n` bytes through `q` passes the effect check, changing nothing**,
`initializes` shadows included (`Act.readsMarkedAt` at the metadata of `q`'s block); the bytes it
reads before an activation that restricts the read wrote them are masked (`StG.readMask`). The block
is not the running thread's `errno` object (`StG.errnoAt`), whose accesses the
activations judge under `errnomem`, and `argmem` through a parameter (`Act.errnoView`). -/
def StG.readsMarkedPtr (s : StG Mem) (q : Ptr) (n : Nat) : Bool :=
  !s.errnoAt q.blk && q.tags.all (Root.live s.acts) && match s.mem.meta? q.blk with
  | some k => s.acts.all (Act.readsMarkedAt q.tags q.blk k q.off.toNat n)
  | none => true

/-- The bytes a read of `n` bytes through `q` reads as poison for itself (`unreadBytes`, at the
metadata of `q`'s block): under `writeonly` or a right `write`, those the activation has not
written. -/
def StG.readMask (s : StG Mem) (q : Ptr) (n : Nat) : List Nat :=
  match s.mem.meta? q.blk with
  | some k => unreadBytes Mem.since q k q.off.toNat n s.acts
  | none => []

end

section
variable {w : Who}

/-- **The effect check of a read through an out-parameter's marked bytes** (and of any read
`StG.readsMarkedPtr` lets pass): nothing changes, the mask is `StG.readMask`. -/
theorem checkEffect_readsMarked_run {s : St} {q : Ptr} {n : Nat} (hA : s.accessFree = false)
    (h : s.readsMarkedPtr q n = true) (o : Orc) :
    (checkEffect (.val q) n false).run o s = .ret [] (.ok (s.readMask q n), s) := by
  simp only [StG.readsMarkedPtr, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hen, hl⟩, h⟩ := h
  cases hk : s.mem.meta? q.blk with
  | none =>
    rw [checkEffect_run_none hA (accessVerdict_noBlock hl hk n false true)]
    simp only [StG.readMask, hk]
  | some k =>
    rw [hk] at h
    have hf : (s.acts.any fun a => a.forbids Mem.since (a.basedOn q.tags) q.blk k false) = false :=
      List.any_eq_false.mpr fun a ha' => by
        have := List.all_eq_true.mp h a ha'
        simp only [Act.readsMarkedAt, Bool.and_eq_true, Bool.or_eq_true] at this
        simp only [Act.forbids, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
          not_and, Bool.not_eq_false]
        rcases this.1 with (h1 | h1) | h1
        · simp [h1]
        · simp [h1]
        · intro _; simp [h1]
    cases hall : s.acts.all (·.quiet)
    · have hsh : s.acts.all (fun a => a.params.all
          (ParamShadow.readsMarked a.id q.tags q.blk q.off.toNat n)) = true :=
        List.all_eq_true.mpr fun a ha' => by
          have := List.all_eq_true.mp h a ha'
          simp only [Act.readsMarkedAt, Bool.and_eq_true] at this
          exact this.2
      rw [checkEffect_run_some hA (accessVerdict_accessAll hl hen hk hf hall
        (Act.accessAll_readsMarked q.blk q.tags q.off.toNat n true s.acts hsh))]
      simp only [StG.readMask, hk, Bool.false_eq_true, ↓reduceIte, St.setActs_of_eq rfl]
    · rw [checkEffect_run_none hA (accessVerdict_quiet hl hen hk hf hall n true)]
      simp only [StG.readMask, hk, unreadBytes_of_none Mem.since q k _ _ fun a ha =>
        Act.restrictsRead_of_quiet (List.all_eq_true.mp hall a ha) q k]

/-- **A read through an out-parameter's marked bytes reads no unmarked `initializes` byte** (and
no read `StG.readsMarkedPtr` lets pass does). -/
theorem unmarkedInits_of_readsMarked {s : St} {q : Ptr} {n : Nat} (hA : s.accessFree = false)
    (h : s.readsMarkedPtr q n = true) : s.unmarkedInits (.val q) n = none := by
  simp only [StG.readsMarkedPtr, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hen, hl⟩, h⟩ := h
  unfold StG.unmarkedInits
  simp only [hA, Bool.false_eq_true, ↓reduceIte]
  cases hk : s.mem.meta? q.blk with
  | none =>
    simp [accessVerdict_noBlock hl hk n false true]
  | some k =>
    rw [hk] at h
    have hf : (s.acts.any fun a => a.forbids Mem.since (a.basedOn q.tags) q.blk k false) = false :=
      List.any_eq_false.mpr fun a ha' => by
        have := List.all_eq_true.mp h a ha'
        simp only [Act.readsMarkedAt, Bool.and_eq_true, Bool.or_eq_true] at this
        simp only [Act.forbids, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
          not_and, Bool.not_eq_false]
        rcases this.1 with (h1 | h1) | h1
        · simp [h1]
        · simp [h1]
        · intro _; simp [h1]
    cases hall : s.acts.all (·.quiet)
    · have hsh : s.acts.all (fun a => a.params.all
          (ParamShadow.readsMarked a.id q.tags q.blk q.off.toNat n)) = true :=
        List.all_eq_true.mpr fun a ha' => by
          have := List.all_eq_true.mp h a ha'
          simp only [Act.readsMarkedAt, Bool.and_eq_true] at this
          exact this.2
      simp [accessVerdict_accessAll hl hen hk hf hall
        (Act.accessAll_readsMarked q.blk q.tags q.off.toNat n true s.acts hsh)]
    · simp [accessVerdict_quiet hl hen hk hf hall n true]

end

section
variable [Who]

/-- **What suffices for the effect check of a load through local `lvl` through an out-parameter**
(`StG.readsMarkedPtr`; the mask, `StG.readMask`, goes to the continuation). -/
def EffectRead (ρ : Env) (lvl n : Nat) (s : St) : Prop :=
  s.accessFree = false ∧ ∃ q : Ptr, ρ[lvl]? = some (.ptr (.val q)) ∧ s.readsMarkedPtr q n = true

/-- `StG.readMask` through the pointer local `lvl` of `ρ` holds. -/
def StG.readMaskVia (s : StG Mem) (ρ : Env) (lvl n : Nat) : List Nat :=
  match ρ[lvl]? with
  | some (.ptr (.val q)) => s.readMask q n
  | _ => []

end

section
variable {w : Who}

/-- **The effect check of a `load` through an out-parameter's marked bytes** (`EffectRead`): a VC,
and the continuation at the mask (`StG.readMaskVia`: under `writeonly`, the bytes the activation
has not written), which the load then takes (`Spec.exec_load_int_ur`, `Spec.exec_load_ptr_ur`).
Below `Spec.checkInstEffect_load_ok` and `Spec.checkInstEffect_load_loc` (both match the same
load): erase them to use it, `vcgen [-Spec.checkInstEffect_load_ok,
-Spec.checkInstEffect_load_loc]`; it then judges every load through a local of that run. The VC:
`ArgMarked.effectRead` through the out-parameter (its mask: `ArgMark.readMaskVia_eq_nil`),
`EffectRead.of_passesPtr` through any other pointer (`St.readMaskVia_eq_nil_of_passesPtr`). -/
@[spec high - 1] theorem Spec.checkInstEffect_load_marked (ρ : Env) (t : Ty) (lvl al : Nat)
    (md : ValMd) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.load t (.loc lvl) al false md))
      ((fun _ s _ => EffectRead ρ lvl t.storeSize s) ⊓
        fun o s h => Q (s.readMaskVia ρ lvl t.storeSize, none) o s h) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    obtain ⟨⟨hA, q, hρ, hr⟩, hQ⟩ := hp
    simp only [checkInstEffect]
    rw [M.wp_get_bind]
    simp only [hA, Bool.false_eq_true, ↓reduceIte, Opd.eval, hρ, pure_bind, Val.asPtr_ptr,
      PPtr.resolveR_val]
    rw [M.wp_of_run (checkRead_run_ok (checkEffect_readsMarked_run hA hr o)) Q E h,
      unmarkedInits_of_readsMarked hA hr]
    simpa [StG.readMaskVia, hρ] using hQ⟩

end

/-! #### Loads under a mask

The load specs of `Spec/Inst.lean` (`Spec.exec_load`, `Spec.exec_load_int`) and
`Spec.exec_load_ptr` are keyed on `Inst.exec`'s default mask `[]`, the one the other effect specs
give. `Spec.checkInstEffect_load_marked` and `Spec.checkInstEffect_load_top` continue at a mask that
depends on the state (`StG.readMaskVia`), so the load after them needs a spec for any mask: the load
reads memory with the masked bytes poison (`Mem.maskUnread`). They rank below the others, which
`vcgen` still selects at the mask `[]`; at any other mask only these match. A VC on the masked
memory reduces to the plain one where the mask is empty (`St.readMaskVia_eq_nil`). -/

section
variable [Who]

/-- An integer load under the mask `ur`, named so that `vcgen` keys its spec on it
(`Spec.loadIntUM`). -/
def loadIntU (w : Nat) (q : PPtr) (a : Nat) (ur : List Nat) : M Val := do
  let s ← get
  memRead fun mm => (mm.maskUnread q ur).loadUB s.addrBarSet (.int w) q a

end

section
variable {w : Who}

/-- **`IntReadOK` on the masked memory** (`Mem.maskUnread`): the integer load under the mask `ur`
reads no address a live `captures` keeps private, so the step's `Mem.loadUB` is `Mem.loadU`.
Discharged as `IntReadOK` is (`IntReadOKU.of_nil`, or the bytes read: `Mem.loadUB_of_unbarred`). -/
def IntReadOKU (s : St) (t : Ty) (q : PPtr) (a : Nat) (ur : List Nat) : Prop :=
  (s.mem.maskUnread q ur).loadUB s.addrBarSet t q a = (s.mem.maskUnread q ur).loadU t q a

/-- No live parameter keeps an address private: every masked integer load is `IntReadOKU`. -/
theorem IntReadOKU.of_nil {s : St} {t : Ty} {q : PPtr} {a : Nat} {ur : List Nat}
    (h : s.addrBarSet = []) : IntReadOKU s t q a ur := by
  simp only [IntReadOKU, h, Mem.loadUB_nil]

/-- **An integer load under a mask**: as `Spec.loadIntM`, on the memory with the masked bytes
poison. -/
@[spec] theorem Spec.loadIntUM {Q : Val → SemM.Assn St Event} {E : SemM.EPost Outcome St Event}
    (w : Nat) (q : PPtr) (a : Nat) (ur : List Nat) :
    Triple (loadIntU w q a ur)
      ((fun o s h => IntReadOKU s (.int w) q a ur ∧
          ∀ x, (s.mem.maskUnread q ur).loadU (.int w) q a = .ok (.int w x) → Q (.int w x) o s h) ⊓
        (fun _ s h => IntReadOKU s (.int w) q a ur →
          ∀ e, (s.mem.maskUnread q ur).loadU (.int w) q a = .error e → E.1 e s h))
      Q E := by
  refine ⟨fun o s h hp => ?_⟩
  simp only [meet_apply_3] at hp
  obtain ⟨⟨hr, hok⟩, herr⟩ := hp
  have hT : Triple (loadIntU w q a ur)
      (fun o s h => wp (memRead fun mm => (mm.maskUnread q ur).loadUB s.addrBarSet (.int w) q a :
        M Val) Q E o s h) Q E :=
    Triple.bind (get : M St) _ _
      ⟨fun o s h hq => (M.wp_of_run (x := (get : M St)) (o := o) (s := s) rfl _ E h).symm ▸ hq⟩
      fun _ => ⟨PartialOrder.rel_refl⟩
  refine hT.le_wp o s h ?_
  refine (Spec.memReadM E _ Q).le_wp o s h ?_
  show wp (liftExcept ((s.mem.maskUnread q ur).loadUB s.addrBarSet (.int w) q a)) Q E o s h
  rw [show (s.mem.maskUnread q ur).loadUB s.addrBarSet (.int w) q a =
    (s.mem.maskUnread q ur).loadU (.int w) q a from hr]
  cases hl : (s.mem.maskUnread q ur).loadU (.int w) q a with
  | ok v =>
    obtain ⟨x, rfl⟩ := loadU_int_ok hl
    rw [liftExcept_ok, M.wp_pure]; exact hok x hl
  | error e =>
    rw [liftExcept_error, M.wp_throw]; exact herr hr e hl

/-- **`load iN` under any mask** (`Inst.exec`'s `ur`, from the effect check): the integer load of
the masked memory, then the value metadata. Ranks below `Spec.exec_load_int`, which takes the mask
`[]`. -/
@[spec low] theorem Spec.exec_load_int_ur {tgt : Target} {ρ : Env} {Q : Val → SemM.Assn St Event}
    {E : SemM.EPost Outcome St Event} (w : Nat) (p : Opd) (al : Nat) (md : ValMd)
    (ur : List Nat) {fp : FpCfg} :
    Triple (Inst.exec ρ (.load (.int w) p al false md) ur fp (tgt := tgt))
      (wp (do
        let r ← (← (← p.eval ρ).asPtr).resolveR (Ty.int w).storeSize (alignOr (.int w) al)
        let v ← loadIntU w r.1 r.2 ur
        md.apply v) Q E) Q E :=
  triple_of_eq (by simp [Inst.exec, loadIntU]) Q E

end

section
variable [Who]

/-- A pointer load under the mask `ur`, named so that `vcgen` keys its spec on it
(`Spec.loadPtrUM`). -/
def loadPtrU (q : PPtr) (a : Nat) (ur : List Nat) : M Val :=
  memRead fun mm => (mm.maskUnread q ur).loadU .ptr q a

end

section
variable {w : Who}

/-- **A pointer load under a mask**: as `Spec.loadPtrM`, on the memory with the masked bytes
poison. -/
@[spec] theorem Spec.loadPtrUM {Q : Val → SemM.Assn St Event} {E : SemM.EPost Outcome St Event}
    (q : PPtr) (a : Nat) (ur : List Nat) :
    Triple (loadPtrU q a ur)
      ((fun o s h => ∀ p, (s.mem.maskUnread q ur).loadU .ptr q a = .ok (.ptr p) → Q (.ptr p) o s h) ⊓
        (fun _ s h => ∀ e, (s.mem.maskUnread q ur).loadU .ptr q a = .error e → E.1 e s h)) Q E := by
  refine ⟨fun o s h hp => ?_⟩
  simp only [meet_apply_3] at hp
  refine (Spec.memReadM E _ Q).le_wp o s h ?_
  show wp (liftExcept ((s.mem.maskUnread q ur).loadU .ptr q a)) Q E o s h
  cases hl : (s.mem.maskUnread q ur).loadU .ptr q a with
  | ok v =>
    obtain ⟨p, rfl⟩ := loadU_ptr_ok hl
    rw [liftExcept_ok, M.wp_pure]; exact hp.1 p hl
  | error e =>
    rw [liftExcept_error, M.wp_throw]; exact hp.2 e hl

/-- **`load ptr` under any mask**: the pointer load of the masked memory, then the value
metadata. Ranks below `Spec.exec_load_ptr`, which takes the mask `[]`. -/
@[spec low] theorem Spec.exec_load_ptr_ur {tgt : Target} {ρ : Env} {Q : Val → SemM.Assn St Event}
    {E : SemM.EPost Outcome St Event} (p : Opd) (al : Nat) (md : ValMd) (ur : List Nat)
    {fp : FpCfg} :
    Triple (Inst.exec ρ (.load .ptr p al false md) ur fp (tgt := tgt))
      (wp (do
        let r ← (← (← p.eval ρ).asPtr).resolveR Ty.ptr.storeSize (alignOr .ptr al)
        let v ← loadPtrU r.1 r.2 ur
        md.apply v) Q E) Q E :=
  triple_of_eq (by simp [Inst.exec, loadPtrU, show Ty.ptr.readsAddrBits = false from rfl]) Q E

/-! #### Marked intervals (`ivInsert`, `ivMem`, `ivGaps`)

What the out-parameter lemmas need of a shadow's `marked`, which the semantics builds with
`ivInsert` and reads with `ivMem` (a load) and `ivGaps` (the return): the bytes of an inserted
interval are in, the bytes already in stay in, and the order by start that `ivGaps` relies on is
kept (`IvSorted`). -/

@[simp] theorem ivMem_nil (y : Nat) : ivMem y [] = false := rfl

theorem ivMem_cons (y a b : Nat) (l : List (Nat × Nat)) :
    ivMem y ((a, b) :: l) = (decide (a ≤ y) && decide (y < b) || ivMem y l) := rfl

theorem ivMem_iff {y : Nat} {l : List (Nat × Nat)} :
    ivMem y l = true ↔ ∃ u ∈ l, u.1 ≤ y ∧ y < u.2 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    obtain ⟨a, b⟩ := u
    simp only [ivMem_cons, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih,
      List.mem_cons, exists_eq_or_imp]

/-- The bytes of an inserted interval are in. -/
theorem ivMem_ivInsert_new {y : Nat} (l : List (Nat × Nat)) {lo hi : Nat} (h1 : lo ≤ y)
    (h2 : y < hi) : ivMem y (ivInsert lo hi l) = true := by
  induction l generalizing lo hi with
  | nil => simp [ivInsert, ivMem_cons, h1, h2]
  | cons u rest ih =>
    obtain ⟨a, b⟩ := u
    simp only [ivInsert]
    split
    · simp [ivMem_cons, ih h1 h2]
    · split
      · simp [ivMem_cons, h1, h2]
      · exact ih (Nat.le_trans (Nat.min_le_right a lo) h1)
          (Nat.lt_of_lt_of_le h2 (Nat.le_max_right b hi))

/-- The bytes already in stay in. -/
theorem ivMem_ivInsert_of_mem {y : Nat} (l : List (Nat × Nat)) {lo hi : Nat}
    (h : ivMem y l = true) : ivMem y (ivInsert lo hi l) = true := by
  induction l generalizing lo hi with
  | nil => simp at h
  | cons u rest ih =>
    obtain ⟨a, b⟩ := u
    rw [ivMem_cons] at h
    simp only [ivInsert]
    split
    · rw [ivMem_cons]
      simp only [Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (ih h)
    · split
      · simp only [ivMem_cons, h, Bool.or_true]
      · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨h1, h2⟩ | h
        · exact ivMem_ivInsert_new rest (by omega) (by omega)
        · exact ih h

end

section
variable [Who]

/-- **Intervals in the order `ivInsert` keeps**: sorted by start, each `(lo, hi)` with `lo ≤ hi`.
The order is what `ivGaps` needs (`ivGaps_eq_nil`); the semantics also keeps them disjoint and
non-adjacent, which no lemma here uses. -/
def IvSorted (l : List (Nat × Nat)) : Prop :=
  l.Pairwise (fun u v => u.1 ≤ v.1) ∧ ∀ u ∈ l, u.1 ≤ u.2

end

section
variable {w : Who}

theorem IvSorted.nil : IvSorted [] := ⟨List.Pairwise.nil, fun _ h => by cases h⟩

/-- Every start in `ivInsert lo hi l` is at least a bound of `lo` and of the starts in `l`. -/
theorem ivInsert_starts {c : Nat} (l : List (Nat × Nat)) {lo hi : Nat} (h1 : c ≤ lo)
    (h2 : ∀ u ∈ l, c ≤ u.1) : ∀ u ∈ ivInsert lo hi l, c ≤ u.1 := by
  induction l generalizing lo hi with
  | nil => simpa [ivInsert] using h1
  | cons u rest ih =>
    obtain ⟨a, b⟩ := u
    have ha : c ≤ a := h2 (a, b) List.mem_cons_self
    have hr : ∀ u ∈ rest, c ≤ u.1 := fun u hu => h2 u (List.mem_cons_of_mem _ hu)
    simp only [ivInsert]
    split
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ha
      · exact ih h1 hr u hu
    · split
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact h1
        · exact h2 u hu
      · exact ih (Nat.le_min.mpr ⟨ha, h1⟩) hr

/-- **`ivInsert` keeps the order** (`IvSorted`) when the inserted interval has `lo ≤ hi` (a store
of `[x, x + n)`). -/
theorem IvSorted.insert {l : List (Nat × Nat)} (hl : IvSorted l) {lo hi : Nat} (h : lo ≤ hi) :
    IvSorted (ivInsert lo hi l) := by
  induction l generalizing lo hi with
  | nil => exact ⟨List.pairwise_singleton _ _, by simpa [ivInsert] using h⟩
  | cons u rest ih =>
    obtain ⟨a, b⟩ := u
    obtain ⟨hp, hw⟩ := hl
    rw [List.pairwise_cons] at hp
    have hab : a ≤ b := hw (a, b) List.mem_cons_self
    have hrest : IvSorted rest := ⟨hp.2, fun u hu => hw u (List.mem_cons_of_mem _ hu)⟩
    simp only [LLVM2Lean.IR.ivInsert]
    split
    · rename_i hb
      obtain ⟨ihp, ihw⟩ := ih hrest h
      refine ⟨List.pairwise_cons.mpr ⟨ivInsert_starts rest (by omega) hp.1, ihp⟩, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hab
      · exact ihw u hu
    · split
      · rename_i hlt
        refine ⟨List.pairwise_cons.mpr ⟨fun u hu => ?_, List.pairwise_cons.mpr hp⟩, fun u hu => ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hu
          · simp only; omega
          · have := hp.1 u hu; simp only at this ⊢; omega
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact h
          · exact hw u hu
      · exact ih hrest (by omega)

/-- **No gap in a run the intervals cover** (`ivGaps`), the intervals sorted by start. -/
theorem ivGaps_eq_nil {o n : Nat} {l : List (Nat × Nat)} (hs : l.Pairwise (fun u v => u.1 ≤ v.1))
    (h : ∀ y, o ≤ y → y < o + n → ivMem y l = true) : ivGaps o n l = [] := by
  have key : ∀ (l : List (Nat × Nat)) (cur : Nat), l.Pairwise (fun u v => u.1 ≤ v.1) →
      (∀ y, cur ≤ y → y < o + n → ivMem y l = true) →
      ∃ c, o + n ≤ c ∧ l.foldl (init := (cur, ([] : List (Nat × Nat)))) (fun (cur, acc) (a, b) =>
        if b ≤ cur || o + n ≤ a then (cur, acc)
        else (max cur b, if cur < a then (cur, a - cur) :: acc else acc)) = (c, []) := by
    intro l
    induction l with
    | nil =>
      intro cur _ hc
      refine ⟨cur, Nat.not_lt.mp fun hlt => ?_, rfl⟩
      simpa using hc cur (Nat.le_refl _) hlt
    | cons u rest ih =>
      intro cur hs hc
      obtain ⟨a, b⟩ := u
      rw [List.pairwise_cons] at hs
      rw [List.foldl_cons]
      by_cases hskip : (b ≤ cur || o + n ≤ a) = true
      · simp only [hskip, ↓reduceIte]
        refine ih cur hs.2 fun y h1 h2 => ?_
        have := hc y h1 h2
        rw [ivMem_cons] at this
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this hskip
        rcases this with ⟨h3, h4⟩ | h3
        · omega
        · exact h3
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hskip
        have hna : ¬ cur < a := by
          intro hlt
          obtain ⟨u, hu, h3, -⟩ := ivMem_iff.mp (hc cur (Nat.le_refl _) (by omega))
          rcases List.mem_cons.mp hu with rfl | hu
          · simp only at h3; omega
          · have := hs.1 u hu; simp only at this; omega
        have hf : (decide (b ≤ cur) || decide (o + n ≤ a)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]; omega
        simp only [hf, Bool.false_eq_true, ↓reduceIte, hna]
        refine ih (max cur b) hs.2 fun y h1 h2 => ?_
        have := hc y (by omega) h2
        rw [ivMem_cons] at this
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
        rcases this with ⟨h3, h4⟩ | h3
        · omega
        · exact h3
  obtain ⟨c, hc, hf⟩ := key l o hs h
  unfold ivGaps
  rw [hf]
  simp [Nat.not_lt.mpr hc]

/-! #### The return of an out-parameter's activation -/

/-- `List.foldl` with a step that leaves its accumulator as it is, on every element. -/
theorem foldl_of_fixed {α β : Type} {l : List α} {f : β → α → β}
    (h : ∀ a ∈ l, ∀ b, f b a = b)
    (b : β) : l.foldl f b = b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [h a List.mem_cons_self b]
    exact ih (fun a' ha' => h a' (List.mem_cons_of_mem a ha')) b

/-- A run of a range that does not wrap lies inside it, and is not empty. -/
theorem mem_initializesRuns {size st len o n : Nat} (hl : st + len ≤ 2 ^ 64)
    (h : (o, n) ∈ initializesRuns size st len) : st ≤ o ∧ o + n ≤ st + len ∧ 0 < n := by
  rw [initializesRuns, List.mem_filterMap] at h
  obtain ⟨sh, hsh, hf⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
  rcases hsh with rfl | rfl <;> simp only at hf <;> split at hf <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hf <;> omega

/-- **`initializes` at the return, every byte of every range marked** (`LangRef c46feed:1885-1886`):
the return writes nothing (`ParamShadow.finalize` is the identity). The marks need not make one
interval: for `initializes((0, 4), (8, 12))` (`setac`, a struct out-parameter whose middle field is
not written), two stores mark `[0, 4)` and `[8, 12)`. Ranges that do not wrap modulo `2^64`;
`marked` sorted by start, as `ivInsert` keeps it (`IvSorted`). -/
theorem ParamShadow.finalize_of_covered {pr : ParamShadow}
    (hs : pr.marked.Pairwise (fun u v => u.1 ≤ v.1))
    (h : ∀ r ∈ pr.inits, r.1 + r.2 ≤ 2 ^ 64 ∧
      ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y pr.marked = true) (mm : Mem) :
    pr.finalize mm = mm := by
  unfold ParamShadow.finalize
  split
  · split
    · rfl
    · refine foldl_of_fixed (fun r hr mm' => ?_) mm
      obtain ⟨st, len⟩ := r
      obtain ⟨h3, hc⟩ := h _ hr
      refine foldl_of_fixed (fun on hon mm'' => ?_) mm'
      obtain ⟨o, n⟩ := on
      obtain ⟨g1, g2, -⟩ := mem_initializesRuns h3 hon
      simp only at hc g1 g2
      dsimp only
      rw [ivGaps_eq_nil hs (fun y h1 h2 => hc y (by omega) (by omega))]
      rfl
  · rfl

/-- **`initializes` at the return, each range inside one marked interval**: the case of
`ParamShadow.finalize_of_covered` that a concrete `marked` decides (`setac`'s ranges `(0, 4)` and
`(8, 4)` in its marks `[(0, 4), (8, 12)]`). -/
theorem ParamShadow.finalize_of_each {pr : ParamShadow}
    (hs : pr.marked.Pairwise (fun u v => u.1 ≤ v.1))
    (h : ∀ r ∈ pr.inits, r.1 + r.2 ≤ 2 ^ 64 ∧ ∃ u ∈ pr.marked, u.1 ≤ r.1 ∧ r.1 + r.2 ≤ u.2)
    (mm : Mem) : pr.finalize mm = mm :=
  ParamShadow.finalize_of_covered hs (fun r hr => by
    obtain ⟨h1, u, hu, h2, h3⟩ := h r hr
    exact ⟨h1, fun y hy1 hy2 => ivMem_iff.mpr ⟨u, hu, by omega, by omega⟩⟩) mm

/-- **`initializes` at the return, one marked interval containing every range**
(`ParamShadow.finalize_of_each` with `marked` a single interval): `setpt`'s two stores mark
`[0, 8)`. -/
theorem ParamShadow.finalize_of_marked {pr : ParamShadow} {lo hi : Nat}
    (hm : pr.marked = [(lo, hi)])
    (h : ∀ r ∈ pr.inits, lo ≤ r.1 ∧ r.1 + r.2 ≤ hi ∧ r.1 + r.2 ≤ 2 ^ 64) (mm : Mem) :
    pr.finalize mm = mm :=
  ParamShadow.finalize_of_each (by rw [hm]; exact List.pairwise_singleton _ _) (fun r hr => by
    obtain ⟨h1, h2, h3⟩ := h r hr
    exact ⟨h3, (lo, hi), by rw [hm]; exact List.mem_singleton_self _, h1, h2⟩) mm

/-! #### Out-parameters read back and returned: `ArgMarked`

`ArgMark` lets a store through an out-parameter mark its bytes but does not say which bytes are
marked; a load of them (`EffectRead`: `ParamShadow.readsMarked`) and the return
(`ParamShadow.finalize`) need it. `ArgMarked` keeps it in a cut map: the bytes `iv` (read with
`ivMem`) that the parameter's `initializes` shadow on its argument's block has marked, in the order
`ivGaps` needs. A store through the parameter adds its bytes (`ArgMarked.markWriteVia`); the fact
gives the load (`ArgMarked.effectRead`, and `ArgMark.readMaskVia_eq_nil` for its mask) and the
return (`ArgMarked.finalize`). A load through another pointer in the same `vcgen` run, where
`Spec.checkInstEffect_load_marked` replaces `Spec.checkInstEffect_load_ok`, is
`EffectRead.of_passesPtr` and `St.readMaskVia_eq_nil_of_passesPtr`. -/

@[simp] theorem Act.params_noteWrite (a : Act) (since : Nat → BlockId → Bool)
    (b : BlockId) (k : BlockMeta) (x n : Nat) :
    (a.noteWrite since b k x n).params = a.params := by
  unfold Act.noteWrite; split <;> rfl

/-- The roots of a pointer based on activation `aid`'s parameter `i` and on other activations only
(`ArgMark`'s pointers), in the forms `Root.any_isArg_of_own` takes. -/
theorem Root.own_cons {aid i : Nat} {keep : Keep} {T : List Root}
    (hT : T.any (Root.ofAct aid) = false) :
    (Root.arg aid i keep :: T).any (Root.isArg aid i) = true ∧
      (Root.arg aid i keep :: T).all (fun r => !r.ofAct aid || r.isArg aid i) = true := by
  refine ⟨by simp [Root.isArg], ?_⟩
  simp only [List.all_cons, Root.isArg, beq_self_eq_true, Bool.and_self, Bool.or_true,
    Bool.true_and]
  exact List.all_eq_true.mpr fun r hr => by simp [List.any_eq_false.mp hT r hr]

/-- **The shadows of parameter `i` after a write through its pointer** (based on `i` alone among
`aid`'s parameters): the one on the write's block with `initializes` ranges marks the bytes
(`ParamShadow.markWrite`), the others are unchanged. -/
theorem ParamShadow.markWrite_own {aid i : Nat} {T : List Root}
    (hin : T.any (Root.isArg aid i) = true)
    (honly : T.all (fun r => !r.ofAct aid || r.isArg aid i) = true) (b : BlockId) (x n : Nat)
    (pr : ParamShadow) :
    pr.markWrite aid T b x n = if pr.idx = i ∧ b = pr.blk ∧ pr.inits.isEmpty = false then
      { pr with marked := ivInsert x (x + n) pr.marked } else pr := by
  unfold ParamShadow.markWrite
  rw [Root.any_isArg_of_own hin honly pr.idx]
  by_cases h1 : pr.idx = i
  · subst h1
    by_cases h2 : b = pr.blk <;> cases pr.inits.isEmpty <;> simp [h2]
  · have h1' : (i == pr.idx) = false := by simpa using Ne.symm h1
    simp [h1', h1]

end

section
variable [Who]

/-- **Parameter `i`'s pointer `p`, an out-parameter with `initializes` ranges `R` whose bytes `iv`
are marked**: `ArgMark`, and in the top activation every shadow of parameter `i` is on `p`'s block
with the ranges `R` and has marked at least the bytes of `iv` (`ivMem`), its marks in the order
`ivInsert` keeps (`IvSorted`). Entering gives it with `iv = []` (`ArgMarked.ofArgMark`); a store
through the parameter adds the stored bytes (`ArgMarked.markWriteVia`), one through another
out-parameter keeps it (`ArgMarked.markWriteVia_other`). -/
def ArgMarked (i : Nat) (p : Ptr) (R iv : List (Nat × Nat)) (s : St) : Prop :=
  ArgMark i p s ∧ ∀ a ∈ s.acts.head?, ∀ pr ∈ a.params, pr.idx = i →
    pr.blk = p.blk ∧ pr.inits = R ∧ IvSorted pr.marked ∧
      ∀ y, ivMem y iv = true → ivMem y pr.marked = true

end

section
variable {w : Who}

/-- **`ArgMarked` with nothing marked**, from `ArgMark` and the top activation's shadows of
parameter `i` (on `p`'s block, ranges `R`, no marks: `simp` on the activation entering builds). -/
theorem ArgMarked.ofArgMark {i : Nat} {p : Ptr} {R : List (Nat × Nat)} {s : St} (h : ArgMark i p s)
    (h0 : ∀ a ∈ s.acts.head?, ∀ pr ∈ a.params, pr.idx = i →
      pr.blk = p.blk ∧ pr.inits = R ∧ pr.marked = []) : ArgMarked i p R [] s :=
  ⟨h, fun a ha pr hpr hi => by
    obtain ⟨h1, h2, h3⟩ := h0 a ha pr hpr hi
    rw [h3]
    exact ⟨h1, h2, IvSorted.nil, fun y hy => by simp at hy⟩⟩

/-- `ArgMarked` reads the activations, the root flag and the kind of `p`'s block (as
`ArgMark.congr`): a store's new memory keeps it. -/
theorem ArgMarked.congr {i : Nat} {p : Ptr} {R iv : List (Nat × Nat)} {s s' : St}
    (h : ArgMarked i p R iv s) (he : s'.acts = s.acts) (ht : s'.tagged = s.tagged)
    (hk : (s'.mem.meta? p.blk).map (·.kind) = (s.mem.meta? p.blk).map (·.kind))
    (hen : s'.addrs.errno = s.addrs.errno := by errno_free) :
    ArgMarked i p R iv s' :=
  ⟨h.1.congr he ht hk hen, by rw [he]; exact h.2⟩

/-- `ArgMarked` with fewer marked bytes. -/
theorem ArgMarked.mono {i : Nat} {p : Ptr} {R iv iv' : List (Nat × Nat)} {s : St}
    (h : ArgMarked i p R iv s) (hiv : ∀ y, ivMem y iv' = true → ivMem y iv = true) :
    ArgMarked i p R iv' s :=
  ⟨h.1, fun a ha pr hpr hi => by
    obtain ⟨h1, h2, h3, h4⟩ := h.2 a ha pr hpr hi
    exact ⟨h1, h2, h3, fun y hy => h4 y (hiv y hy)⟩⟩

/-- `ArgMark` across a memory that keeps the blocks (a store's, `Mem.store_meta`). -/
theorem ArgMark.setMem {i : Nat} {p : Ptr} {s : St} (h : ArgMark i p s) {m : Mem}
    (hb : m.blocks = s.mem.blocks) : ArgMark i p (s.setMem m) :=
  h.congr rfl rfl (by simp [Mem.meta?, hb]) rfl

/-- `ArgMarked` across a memory that keeps the blocks (a store's, `Mem.store_meta`). -/
theorem ArgMarked.setMem {i : Nat} {p : Ptr} {R iv : List (Nat × Nat)} {s : St}
    (h : ArgMarked i p R iv s) {m : Mem} (hb : m.blocks = s.mem.blocks) :
    ArgMarked i p R iv (s.setMem m) :=
  h.congr rfl rfl (by simp [Mem.meta?, hb]) rfl

/-- **A marked write leaves the outer activations as they are.** -/
theorem ArgMark.markWriteVia_tail {i : Nat} {p : Ptr} {s : St} (h : ArgMark i p s) {ρ : Env}
    {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p.tags)
    (hb : q.blk = p.blk) (n : Nat) : (s.markWriteVia ρ lvl n).acts.tail = s.acts.tail := by
  obtain ⟨-, a, rest, keep, T, hs, hp, -, -, hid, -, hr⟩ := h
  have hr' : (s.setActs rest).passesPtr { q with tags := T } true = true := by
    rw [St.passesPtr_of_blk_tags _ (q' := { q with tags := T }) (q := { p with tags := T }) hb rfl]
    exact hr
  obtain ⟨a', h', -⟩ := St.markWriteVia_rest hs hρ (hq.trans hp) hid hr' n
  rw [h', hs]; rfl

/-- The top activation after a marked write through `ArgMark`'s pointer of parameter `j`, into a
block that exists: its shadows are those before through `ParamShadow.markWrite_own`. -/
theorem ArgMark.markWriteVia_params {j : Nat} {p' : Ptr} {s : St} (h : ArgMark j p' s) {ρ : Env}
    {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p'.tags)
    (hk : (s.mem.meta? q.blk).isSome = true) (n : Nat) :
    ∃ a ∈ s.acts.head?, ∀ a' ∈ (s.markWriteVia ρ lvl n).acts.head?, ∀ pr ∈ a'.params,
      ∃ pr₀ ∈ a.params, pr = if pr₀.idx = j ∧ q.blk = pr₀.blk ∧ pr₀.inits.isEmpty = false then
        { pr₀ with marked := ivInsert q.off.toNat (q.off.toNat + n) pr₀.marked } else pr₀ := by
  obtain ⟨-, a, rest, keep, T, hs, hp, -, hT, -, -, -⟩ := h
  refine ⟨a, by rw [hs]; rfl, ?_⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨hin, honly⟩ := Root.own_cons (i := j) (keep := keep) hT
  rw [← hq.trans hp] at hin honly
  rw [St.markWriteVia_head hs hρ hk n]
  intro a' ha' pr hpr
  simp only [Option.mem_def, Option.some.injEq] at ha'
  subst ha'
  simp only [Act.params_noteWrite, Act.markWrite, List.mem_map] at hpr
  obtain ⟨pr₀, hpr₀, rfl⟩ := hpr
  exact ⟨pr₀, hpr₀, ParamShadow.markWrite_own hin honly _ _ _ pr₀⟩

/-- **A store through the out-parameter adds its bytes** `[x, x + n)` to `ArgMarked`, when the
parameter has ranges (`R ≠ []`). -/
theorem ArgMarked.markWriteVia {i : Nat} {p : Ptr} {R iv : List (Nat × Nat)} {s : St}
    (h : ArgMarked i p R iv s) (hR : R ≠ []) {ρ : Env} {lvl : Nat} {q : Ptr}
    (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p.tags) (hb : q.blk = p.blk)
    (hk : (s.mem.meta? p.blk).isSome = true) (n : Nat) :
    ArgMarked i p R ((q.off.toNat, q.off.toNat + n) :: iv) (s.markWriteVia ρ lvl n) := by
  refine ⟨h.1.markWriteVia h.1 hρ hq hb n, ?_⟩
  obtain ⟨a, ha, hall⟩ := h.1.markWriteVia_params hρ hq (by rw [hb]; exact hk) n
  intro a' ha' pr hpr hi
  obtain ⟨pr₀, hpr₀, rfl⟩ := hall a' ha' pr hpr
  have hi₀ : pr₀.idx = i := by split at hi <;> exact hi
  obtain ⟨h1, h2, h3, h4⟩ := h.2 a ha pr₀ hpr₀ hi₀
  have hc : pr₀.idx = i ∧ q.blk = pr₀.blk ∧ pr₀.inits.isEmpty = false :=
    ⟨hi₀, hb.trans h1.symm, by rw [h2]; cases R <;> simp_all⟩
  rw [ite_eq_left hc]
  refine ⟨h1, h2, h3.insert (Nat.le_add_right _ _), fun y hy => ?_⟩
  rw [ivMem_cons] at hy
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hy
  rcases hy with ⟨hy1, hy2⟩ | hy
  · exact ivMem_ivInsert_new _ hy1 hy2
  · exact ivMem_ivInsert_of_mem _ (h4 y hy)

/-- **A store through another out-parameter `j ≠ i` keeps `ArgMarked`** of parameter `i` (`get2`,
`inc2`: two out-parameters stored in turn). -/
theorem ArgMarked.markWriteVia_other {i : Nat} {p : Ptr} {R iv : List (Nat × Nat)} {s : St}
    (h : ArgMarked i p R iv s) {j : Nat} {p' : Ptr} (h' : ArgMark j p' s) (hji : j ≠ i)
    {ρ : Env} {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p'.tags)
    (hb : q.blk = p'.blk) (hk : (s.mem.meta? p'.blk).isSome = true) (n : Nat) :
    ArgMarked i p R iv (s.markWriteVia ρ lvl n) := by
  refine ⟨h.1.markWriteVia h' hρ hq hb n, ?_⟩
  obtain ⟨a, ha, hall⟩ := h'.markWriteVia_params hρ hq (by rw [hb]; exact hk) n
  intro a' ha' pr hpr hi
  obtain ⟨pr₀, hpr₀, rfl⟩ := hall a' ha' pr hpr
  have hi₀ : pr₀.idx = i := by split at hi <;> exact hi
  have hc : ¬ (pr₀.idx = j ∧ q.blk = pr₀.blk ∧ pr₀.inits.isEmpty = false) :=
    fun hc => hji (hc.1.symm.trans hi₀)
  rw [ite_eq_right_iff.mpr (fun hc' => absurd hc' hc)]
  exact h.2 a ha pr₀ hpr₀ hi₀

/-- **The return of the out-parameter's activation** (`ParamShadow.finalize_of_covered`): when the
ranges `R` (not wrapping modulo `2^64`) lie in the marked bytes `iv`, every shadow of parameter `i`
writes nothing. -/
theorem ArgMarked.finalize {i : Nat} {p : Ptr} {R iv : List (Nat × Nat)} {s : St}
    (h : ArgMarked i p R iv s)
    (hR : ∀ r ∈ R, r.1 + r.2 ≤ 2 ^ 64 ∧ ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y iv = true) :
    ∀ a ∈ s.acts.head?, ∀ pr ∈ a.params, pr.idx = i → ∀ mm, pr.finalize mm = mm := by
  intro a ha pr hpr hi mm
  obtain ⟨-, h2, h3, h4⟩ := h.2 a ha pr hpr hi
  exact ParamShadow.finalize_of_covered h3.1 (fun r hr => by
    rw [h2] at hr
    exact ⟨(hR r hr).1, fun y h1 h2 => h4 y ((hR r hr).2 y h1 h2)⟩) mm

/-- The roots of `ArgMark`'s pointer are live. -/
theorem ArgMark.live {i : Nat} {p : Ptr} {s : St} (h : ArgMark i p s) :
    p.tags.all (Root.live s.acts) = true := by
  obtain ⟨-, a, rest, keep, T, hs, hp, -, -, -, -, hr⟩ := h
  have hl₀ := St.live_of_passesPtr hr
  rw [hp]
  simp only [List.all_cons, Bool.and_eq_true]
  refine ⟨?_, List.all_eq_true.mpr fun r hr => Root.live_mono (fun c hc => by
    rw [hs]; exact List.mem_cons_of_mem a hc) (List.all_eq_true.mp hl₀ r hr)⟩
  simp only [Root.live, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  exact Or.inr ⟨a, hs ▸ List.mem_cons_self, rfl⟩

/-- An exempt write is an exempt read (`Act.exempt`: the activation's own `alloca`s). -/
theorem Act.exempt_read_of_write {a : Act} {since : Nat → BlockId → Bool} {b : BlockId}
    {k : BlockMeta} (h : a.exempt since b k true = true) : a.exempt since b k false = true := by
  revert h; simp only [Act.exempt, Bool.not_true, Bool.false_and, Bool.or_false]
  intro h; simp [h]

theorem Act.readsMarkedAt_cons_foreign {a : Act} {x : Nat} (hne : a.id ≠ x) (j : Nat) (kp : Keep)
    (T : List Root) (b : BlockId) (k : BlockMeta) (y n : Nat) :
    a.readsMarkedAt (.arg x j kp :: T) b k y n = a.readsMarkedAt T b k y n := by
  have hx : (x == a.id) = false := by simp [Ne.symm hne]
  have hb : a.basedOn (.arg x j kp :: T) = a.basedOn T := by
    simp [Act.basedOn, Root.ofAct, hx]
  have hs : ParamShadow.readsMarked a.id (.arg x j kp :: T) b y n =
      ParamShadow.readsMarked a.id T b y n :=
    funext fun pr => by simp [ParamShadow.readsMarked, Root.isArg, hx]
  simp only [Act.readsMarkedAt, hb, hs]

/-- **An access that passes unchanged passes as a read, marks read** (`Act.readsMarkedAt`): a right
that allows the access allows the read or masks it, an exempt block is exempt for a read, and a
shadow that lets the access pass has no ranges when the pointer is based on it. -/
theorem Act.readsMarkedAt_of_passesAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta}
    {w : Bool} (h : a.passesAt T b k w = true) (x n : Nat) : a.readsMarkedAt T b k x n = true := by
  have hsh := Act.shadows_of_passesAt h
  have hr : ((a.right (a.basedOn T)).allows false || a.right (a.basedOn T) == .write ||
      a.exempt Mem.since b k false) = true := by
    simp only [Act.passesAt, Act.passes, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨h1, -⟩, -⟩ | ⟨he, -⟩
    · revert h1; cases a.right (a.basedOn T) <;> cases w <;> simp [Access.allows]
    · cases w
      · simp [he]
      · simp [Act.exempt_read_of_write he]
  simp only [Act.readsMarkedAt, hr, Bool.true_and]
  refine List.all_eq_true.mpr fun pr hpr => ?_
  have := List.all_eq_true.mp hsh pr hpr
  cases hbased : T.any (Root.isArg a.id pr.idx) <;>
    simp_all [ParamShadow.readsMarked, ParamShadow.passes]

/-- `Act.readsMarkedAt` for a pointer based on parameter `i` alone among `a`'s parameters:
`Act.marksArg` (the right `argmem` allows a write, so a read is allowed or masked; no exact
`noalias`; the parameter is not `readnone`), and the read's bytes marked in the parameter's
shadows with ranges on the read's block. -/
theorem Act.readsMarkedAt_of_own {a : Act} {T : List Root} (ha : a.id ≠ 0) {i : Nat}
    (hin : T.any (Root.isArg a.id i) = true)
    (honly : T.all (fun r => !r.ofAct a.id || r.isArg a.id i) = true) (hp : a.marksArg i = true)
    {b : BlockId} (k : BlockMeta) {x n : Nat}
    (hm : ∀ pr ∈ a.params, pr.idx = i → pr.blk = b → pr.inits.isEmpty = false →
      ∀ j < n, ivMem (x + j) pr.marked = true) :
    a.readsMarkedAt T b k x n = true := by
  have hb : a.basedOn T = true := by
    obtain ⟨r, hr, hri⟩ := List.any_eq_true.mp hin
    have h0 : (a.id != 0) = true := by simp [ha]
    simp only [Act.basedOn, h0, Bool.true_and]
    exact List.any_eq_true.mpr ⟨r, hr, Root.ofAct_of_isArg hri⟩
  simp only [Act.marksArg, Bool.and_eq_true] at hp
  obtain ⟨hw, hps⟩ := hp
  have hright : ((a.right (a.basedOn T)).allows false ||
      a.right (a.basedOn T) == .write) = true := by
    simp only [Act.right, hb, ↓reduceIte]
    revert hw; cases a.argmem <;> simp [Access.allows]
  simp only [Act.readsMarkedAt, hright, Bool.true_or, Bool.true_and]
  refine List.all_eq_true.mpr fun pr hpr => ?_
  have h1 := List.all_eq_true.mp hps pr hpr
  simp only [ParamShadow.readsMarked, Root.any_isArg_of_own hin honly pr.idx]
  by_cases hi : pr.idx = i
  · subst hi
    simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff] at h1 ⊢
    refine ⟨⟨h1.1.1, h1.1.2.1⟩, ?_⟩
    by_cases hc : (b == pr.blk && !pr.inits.isEmpty) = true
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      have hall := hm pr hpr rfl hc.1.symm hc.2
      simp only [hc.1, hc.2, beq_self_eq_true, Bool.not_false, Bool.and_self, Bool.not_true,
        Bool.false_or]
      exact List.all_eq_true.mpr fun j hj => by
        simp [hall j (List.mem_range.mp hj)]
    · simp [hc]
  · have hi' : (i == pr.idx) = false := by simpa using Ne.symm hi
    simp only [hi', Bool.false_and, Bool.not_false, Bool.and_true, Bool.true_or]
    simp only [hi', Bool.false_and, Bool.not_false, Bool.and_true] at h1
    exact h1

/-- **A load of marked bytes through the out-parameter** (`EffectRead`, the VC of
`Spec.checkInstEffect_load_marked`): every byte of the read is in `iv`. -/
theorem ArgMarked.effectRead {i : Nat} {p : Ptr} {R iv : List (Nat × Nat)} {s : St}
    (h : ArgMarked i p R iv s) {ρ : Env} {lvl : Nat} {q : Ptr}
    (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p.tags) (hb : q.blk = p.blk) {n : Nat}
    (hc : ∀ j < n, ivMem (q.off.toNat + j) iv = true) : EffectRead ρ lvl n s := by
  have hlive : q.tags.all (Root.live s.acts) = true := hq ▸ h.1.live
  obtain ⟨⟨ht, a, rest, keep, T, hs, hp, ha, hT, hid, hpa, hr⟩, hiv⟩ := h
  refine ⟨St.accessFree_of_tagged ht, q, hρ, ?_⟩
  have hqt : q.tags = .arg a.id i keep :: T := hq.trans hp
  obtain ⟨hin, honly⟩ := Root.own_cons (i := i) (keep := keep) hT
  rw [← hqt] at hin honly
  have hen : s.errnoAt q.blk = false := by
    rw [hb]; have := St.notErrno_of_passesPtr hr; exact this
  unfold StG.readsMarkedPtr
  simp only [hen, hlive, Bool.not_false, Bool.true_and]
  split
  · rename_i k hk
    rw [hs, List.all_cons, Bool.and_eq_true]
    refine ⟨Act.readsMarkedAt_of_own ha hin honly hpa k fun pr hpr hi _ _ j hj => ?_, ?_⟩
    · exact (hiv a (by rw [hs]; rfl) pr hpr hi).2.2.2 _ (hc j hj)
    · have hr' : (s.setActs rest).passesPtr { q with tags := T } true = true := by
        rw [St.passesPtr_of_blk_tags _ (q' := { q with tags := T }) (q := { p with tags := T })
          hb rfl]
        exact hr
      rw [St.passesPtr_of_meta (s := s.setActs rest) (q := { q with tags := T }) (k := k)
        (by exact hk) _ (St.notErrno_of_passesPtr hr')] at hr'
      simp only [StG.passesAt, Bool.and_eq_true, St.acts_setActs] at hr'
      refine List.all_eq_true.mpr fun c hc' => ?_
      have hne : c.id ≠ a.id := by simpa using List.all_eq_true.mp hid c hc'
      rw [hqt, Act.readsMarkedAt_cons_foreign hne]
      exact Act.readsMarkedAt_of_passesAt (List.all_eq_true.mp hr'.2 c hc') _ _
  · rfl

end

section
variable [Who]

/-- **Activation `a` reads parameter `i`'s bytes as they are** (`Act.restrictsRead` is false for a
pointer based on parameter `i` alone): its right `argmem` is not `write` and the parameter is not
`writeonly`; in a form `rfl` evaluates on the activation entering builds. Clang infers neither
for a parameter its function reads through. -/
def Act.readsArg (i : Nat) (a : Act) : Bool :=
  a.argmem != .write && a.params.all fun pr => !(pr.idx == i && pr.writeonly)

end

section
variable {w : Who}

@[simp] theorem Act.readsArg_markWrite (a : Act) (T : List Root) (b : BlockId) (x n i : Nat) :
    (a.markWrite T b x n).readsArg i = a.readsArg i := by
  simp only [Act.readsArg, Act.markWrite]
  rw [ParamShadow.all_map_markWrite _ _ _ _ _ _ (fun _ _ => rfl)]

@[simp] theorem Act.readsArg_noteWrite (a : Act) (since : Nat → BlockId → Bool)
    (b : BlockId) (k : BlockMeta) (x n i : Nat) :
    (a.noteWrite since b k x n).readsArg i = a.readsArg i := by
  unfold Act.noteWrite; split <;> rfl

/-- **A write keeps `Act.readsArg`** of the top activation: `StG.markWriteVia` changes only the
shadows' marks and the noted bytes. -/
theorem St.readsArg_markWriteVia {s : St} {j : Nat} (hr : ∀ a ∈ s.acts.head?, a.readsArg j = true)
    (ρ : Env) (lvl n : Nat) : ∀ a ∈ (s.markWriteVia ρ lvl n).acts.head?, a.readsArg j = true := by
  unfold StG.markWriteVia
  split
  · unfold StG.markWriteAt
    split
    · intro a' ha'
      cases hs : s.acts with
      | nil => simp [hs] at ha'
      | cons a rest =>
        simp only [St.acts_setActs, hs, List.map_cons, List.head?_cons, Option.mem_def,
          Option.some.injEq] at ha'
        subst ha'
        simpa using hr a (by rw [hs]; rfl)
    · exact hr
  · exact hr

/-- An activation that tracks no write (`Act.tracksWrites`) restricts no read. -/
theorem Act.restrictsRead_of_not_tracks {a : Act} (h : a.tracksWrites = false) (q : Ptr)
    (k : BlockMeta) : a.restrictsRead Mem.since q k = false := by
  simp only [Act.tracksWrites, Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_false] at h
  have hw : (a.right (a.argOf q) == .write) = false := by
    simp only [Act.right]; split <;> simp [h.1.1]
  have hwo : (a.params.any fun pr => pr.writeonly && q.tags.any (Root.isArg a.id pr.idx)) =
      false := List.any_eq_false.mpr fun pr hpr => by simp [h.2 pr hpr]
  simp [Act.restrictsRead, hw, hwo]

/-- Another activation's root does not change whether `c` restricts a read. -/
theorem Act.restrictsRead_cons_foreign {c : Act} {q : Ptr} {x j : Nat} {kp : Keep}
    {T : List Root} (hne : c.id ≠ x) (hq : q.tags = .arg x j kp :: T) (k : BlockMeta) :
    c.restrictsRead Mem.since q k = c.restrictsRead Mem.since { q with tags := T } k := by
  have hx : (x == c.id) = false := by simp [Ne.symm hne]
  simp [Act.restrictsRead, Act.argOf, Act.basedOn, hq, Root.ofAct, Root.isArg, hx]

/-- An outer activation that lets an access through `T` pass, or exempts the block, does not
restrict a read through `q` (roots `T` plus another activation's root) to the bytes it wrote. -/
theorem Act.restrictsRead_of_passesAt_cons {c : Act} {T : List Root} {q : Ptr} {k : BlockMeta}
    {x j : Nat} {kp : Keep} (hne : c.id ≠ x) (hq : q.tags = .arg x j kp :: T) {w : Bool}
    (h : c.passesAt T q.blk k w = true) : c.restrictsRead Mem.since q k = false := by
  rw [Act.restrictsRead_cons_foreign hne hq]
  cases w
  · exact Act.restrictsRead_of_passesAt (q := { q with tags := T }) h
  · simp only [Act.passesAt, Act.passes, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨-, h3⟩ | ⟨he, -⟩
    · exact Act.restrictsRead_of_not_tracks (by simpa using h3) _ _
    · simp [Act.restrictsRead, Act.exempt_read_of_write he]

/-- **The mask of a load through the out-parameter is empty** when the top activation reads the
parameter's bytes as they are (`Act.readsArg`): the outer activations let a write through the
pointer pass (`ArgMark`), so they restrict no read either. -/
theorem ArgMark.readMaskVia_eq_nil {i : Nat} {p : Ptr} {s : St} (h : ArgMark i p s)
    (hr : ∀ a ∈ s.acts.head?, a.readsArg i = true) {ρ : Env} {lvl : Nat} {q : Ptr}
    (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p.tags) (hb : q.blk = p.blk) (n : Nat) :
    s.readMaskVia ρ lvl n = [] := by
  obtain ⟨-, a, rest, keep, T, hs, hp, ha0, hT, hid, -, hr'⟩ := h
  have hqt : q.tags = .arg a.id i keep :: T := hq.trans hp
  obtain ⟨hin, honly⟩ := Root.own_cons (i := i) (keep := keep) hT
  rw [← hqt] at hin honly
  have ha : a.readsArg i = true := hr a (by rw [hs]; rfl)
  have hbased : a.basedOn q.tags = true := by
    obtain ⟨r, hr, hri⟩ := List.any_eq_true.mp hin
    have h0 : (a.id != 0) = true := by simp [ha0]
    simp only [Act.basedOn, h0, Bool.true_and]
    exact List.any_eq_true.mpr ⟨r, hr, Root.ofAct_of_isArg hri⟩
  simp only [Act.readsArg, Bool.and_eq_true] at ha
  have hw : (a.right (a.argOf q) == .write) = false := by
    simp only [Act.argOf, hbased, Act.right, ↓reduceIte]
    have h1 := ha.1
    revert h1; cases a.argmem <;> simp
  have hwo : (a.params.any fun pr => pr.writeonly && q.tags.any (Root.isArg a.id pr.idx)) =
      false := by
    rw [List.any_eq_false]
    intro pr hpr
    have h2 := List.all_eq_true.mp ha.2 pr hpr
    rw [Root.any_isArg_of_own hin honly pr.idx]
    by_cases hi : pr.idx = i
    · subst hi; simp_all
    · have h3 : (i == pr.idx) = false := by simpa using Ne.symm hi
      simp [h3]
  have htop : ∀ k, a.restrictsRead Mem.since q k = false := fun k => by
    simp [Act.restrictsRead, hw, hwo]
  simp only [StG.readMaskVia, hρ, StG.readMask]
  split
  · rename_i k hk
    refine unreadBytes_of_none Mem.since q k _ _ fun c hc => ?_
    rw [hs] at hc
    rcases List.mem_cons.mp hc with hca | hc
    · rw [hca]; exact htop k
    · have hne : c.id ≠ a.id := by simpa using List.all_eq_true.mp hid c hc
      have hr'' : (s.setActs rest).passesPtr { q with tags := T } true = true := by
        rw [St.passesPtr_of_blk_tags _ (q' := { q with tags := T }) (q := { p with tags := T })
          hb rfl]
        exact hr'
      rw [St.passesPtr_of_meta (s := s.setActs rest) (q := { q with tags := T }) (k := k)
        (by exact hk) _ (St.notErrno_of_passesPtr hr'')] at hr''
      simp only [StG.passesAt, Bool.and_eq_true, St.acts_setActs] at hr''
      exact Act.restrictsRead_of_passesAt_cons hne hqt (List.all_eq_true.mp hr''.2 c hc)
  · rfl

/-- **A load through any other pointer, in a run where `Spec.checkInstEffect_load_marked` replaces
`Spec.checkInstEffect_load_ok`**: an access that passes unchanged (`StG.passesPtr`, what `EffectOK`
asks off the fast path; `ArgPassR.passesPtr`) passes as a read of marked bytes. -/
theorem EffectRead.of_passesPtr {ρ : Env} {lvl : Nat} {s : St} (hA : s.accessFree = false)
    {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) {w : Bool} (h : s.passesPtr q w = true)
    (n : Nat) : EffectRead ρ lvl n s := by
  refine ⟨hA, q, hρ, ?_⟩
  have hen := St.notErrno_of_passesPtr h
  simp only [StG.passesPtr, hen, Bool.not_false, Bool.true_and] at h
  simp only [StG.readsMarkedPtr, hen, Bool.not_false, Bool.true_and]
  split at h
  · rename_i k hk
    simp only [StG.passesAt, Bool.and_eq_true] at h
    simp only [h.1, Bool.true_and]
    exact List.all_eq_true.mpr fun a ha =>
      Act.readsMarkedAt_of_passesAt (List.all_eq_true.mp h.2 a ha) _ _
  · simp [h]

/-- The mask of a load through a pointer whose read passes unchanged (`StG.passesPtr q false`) is
empty. -/
theorem St.readMaskVia_eq_nil_of_passesPtr {ρ : Env} {lvl : Nat} {s : St} {q : Ptr}
    (hρ : ρ[lvl]? = some (.ptr (.val q))) (h : s.passesPtr q false = true) (n : Nat) :
    s.readMaskVia ρ lvl n = [] := by
  simp only [StG.readMaskVia, hρ, StG.readMask]
  have hen := St.notErrno_of_passesPtr h
  simp only [StG.passesPtr, hen, Bool.not_false, Bool.true_and] at h
  split
  · rename_i k hk
    simp only [hk, StG.passesAt, Bool.and_eq_true] at h
    exact unreadBytes_of_none Mem.since q k _ _ fun a ha =>
      Act.restrictsRead_of_passesAt (List.all_eq_true.mp h.2 a ha)
  · rfl

/-! ### Retagged pointers and hidden empty frames -/

/-- **Hiding the top frame's blocks** (a `tail` call, `hideFrame`) changes nothing when the frame
owns none. -/
theorem Mem.setFrameHidden_of_empty {m : Mem} (h : TopFrameEmpty m) (b : Bool) :
    m.setFrameHidden b = m := by
  obtain ⟨fr, frs, hf, he⟩ := h
  simp [Mem.setFrameHidden, hf, he]

/-- A function without `byval` parameter hides no copy around a `tail` call. -/
theorem hideByval_of_none {fn : Func} (hb : fn.paramAttrs.all (·.byval.isNone) = true) (ρ : Env)
    (h : Bool) : hideByval fn ρ h = pure () := by
  unfold hideByval
  have hl : ∀ x ∈ fn.paramAttrs.zip (List.range fn.paramAttrs.length), x.1.byval = none :=
    fun x hx => by
      have := (List.of_mem_zip hx).1
      simpa using List.all_eq_true.mp hb x.1 this
  generalize fn.paramAttrs.zip (List.range fn.paramAttrs.length) = l at hl ⊢
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a, i⟩ := x
    have ha : a.byval = none := hl (a, i) List.mem_cons_self
    rw [List.forIn_cons]
    simp only [ha, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))

/-- **The memory after a `tail` call's hide (`h`) or reveal of a function without `byval`
parameter** from state `s` (`hideFrame`): the frame's flags (`Mem.setFrameHidden`), then the marks of
the hide LLVM exploits (`markNoModRef`: the frame's `alloca`s LLVM reads the call as not accessing
at a hide, every block of the frame at a reveal). -/
def St.hideMem (s : St) (h : Bool) : Mem :=
  let m₁ := s.mem.setFrameHidden h
  m₁.setNoModRef (if h then m₁.stack.tailAllocas s.acts else m₁.stack.topBlks) h

/-- A frame that owns no block is left as it is by a hide or a reveal (`Mem.setFrameHidden_of_empty`,
and no block to mark). -/
theorem St.hideMem_of_empty {s : St} (ht : TopFrameEmpty s.mem) (h : Bool) : s.hideMem h = s.mem := by
  obtain ⟨fr, frs, hf, he⟩ := ht
  have hm : s.mem.setFrameHidden h = s.mem := Mem.setFrameHidden_of_empty ⟨fr, frs, hf, he⟩ h
  have hk : (s.mem.setFrameHidden h).stack.frames = fr :: frs := by rw [hm]; exact hf
  unfold St.hideMem
  simp only [Stack.tailAllocas, Stack.topBlks, hk, he, List.filter_nil, ite_self]
  rw [hm]; rfl

/-- **Hiding (`true`) or revealing (`false`) the caller's frame around a `tail` call**
(`hideFrame`; `LangRef c46feed:14193-14200`) of a function without `byval` parameter (a VC, closed
by `rfl` on a literal function): the memory's frame flags and the marks of the hide LLVM exploits
(`St.hideMem`, which leaves a frame without blocks unchanged, `St.hideMem_of_empty`). -/
@[spec] theorem Spec.hideFrameM (fn : Func) (ρ : Env) (h : Bool) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (hideFrame fn ρ h)
      ((fun _ _ _ => fn.paramAttrs.all (·.byval.isNone) = true) ⊓
        fun o s hist => Q () o (s.setMem (s.hideMem h)) hist) Q E :=
  ⟨fun o s hist hp => by
    simp only [meet_apply_3] at hp
    unfold hideFrame
    rw [hideByval_of_none hp.1, pure_bind]
    exact (M.wp_of_run (x := (LHeap.access (H := Mem) w (.setFrameHidden h) >>= fun _ =>
      markNoModRef h : M Unit)) (a := ()) (s' := s.setMem (s.hideMem h)) (o := o) (s := s) rfl
      Q E hist).symm ▸ hp.2⟩

end

/-! ## Exact `noalias`: accesses a `noalias` ledger judges (`SemCfg.noaliasExact`)

Under `SemCfg.noaliasExact`, entering a definition gives each rooted `noalias` parameter a ledger
(`ParamShadow.na`): for each byte of the argument's block that the activation, its callees
included, accessed, whether through a pointer based on the parameter (`viaR`), through one not
based on it (`viaO`), and whether it modified the byte (`mod`). An access that leaves a byte with
all three is UB (LangRef `noalias`, `LangRef c46feed:1511-1520`; `naAccess`). The specs above
assume no such ledger (`ParamShadow.passes` refuses every `noalias` shadow); the ones here carry
it:

* **the ledger** as a function of the byte (`naLook`), what an access does to it
  (`naAccess_eq_some`, `naAccess_isSome_iff`), and a pattern its bytes stay within (`naWithin`): a
  ledger within a pattern that is not "all three" admits every access of the pattern's kinds and
  stays within it (`naAccess_within`). The common pattern is `NoAliasBits.based`, a block accessed
  only through the parameter;
* **one shadow**: whether it admits an access (`ParamShadow.admits`: the checks of
  `ParamShadow.passes` but the `noalias` one, and the ledger's), and the shadow after it
  (`ParamShadow.naStep`). An access to another block leaves it as it is
  (`ParamShadow.naStep_of_ne`, `ParamShadow.admits_of_ne`): the common discharge is a block
  inequality;
* **the state**: `StG.admitsPtr`, the state after the access (`StG.accessAt`: the ledgers updated,
  a write noted), the run lemma `checkEffect_admitsPtr_run`, and the `vcgen` specs
  `Spec.checkInstEffect_load_na` and `Spec.checkInstEffect_store_na` (`EffectNA`), which take
  `EffectOK`'s and `EffectNoted`'s accesses too (`St.admitsPtr_of_passesPtr`,
  `St.admitsPtr_of_admitsWritePtr`);
* **the cut-map fact** for the accesses through a rooted parameter (`ArgNA`, entered by
  `St.admitsPtr_enter`, or `St.admitsPtr_top` for any verdict of the top activation; at a body's
  entry `ArgNA.ofEntered`, `Spec/Call.lean`), which an access through another parameter keeps
  (`ArgNA.accessVia`), and which changes the top activation alone (`ArgNA.accessVia_tail`);
* **the UB side**, for refutations: an access a ledger refuses (`ParamShadow.naRefuses`,
  `checkEffect_ub_of_naRefuses`, `Spec.checkInstEffect_store_naUB`).

`EffectNA` judges every activation's ledgers, and `StG.accessAt` updates them all. The cut-map fact
asks more of the outer activations: `ArgNA`'s outer conjunct (`StG.passesOnPtr`, where an exact
`noalias` shadow of another block passes) has them let the access pass unchanged. A callee that
changes an outer ledger is out of reach, since the call relations keep the activations equal
(`St.GlobKept.acts`). The entry facts reach less still: `ArgNA.ofEntered`, like
`ArgPassR.ofEntered` and `EnteredR.passes` (`Spec/Call.lean`), takes the caller's
`StG.CallerPasses`, that is `StG.passesPtr`, which refuses every exact `noalias` shadow whatever its
block (`ParamShadow.passes`), and weakens it (`St.passesOnPtr_of_passesPtr`). So a caller with a live
exact `noalias` shadow, on any block, enters no rooted callee through these rules, and inside any
callee `EffectOK` refuses its accesses for the same reason. Clang puts `noalias` on every `sret`
parameter, even at `-O0`: under `SemCfg.exact` this covers every C++ function that returns a class
by value and calls a rooted callee. Only an `ArgNA` built by hand reaches a callee that touches none
of the outer `noalias` blocks. The ownership logic over LLVM's access policy (docs: what LLVM2Lean
takes from FVM, "The access policy"), whose state holds the shadows, is where this is to be
lifted. -/

section

/-- **The ledger's bits for byte `y`**: its entry's, or none (`naAccess`'s `old`). -/
def naLook (na : List (Nat × NoAliasBits)) (y : Nat) : NoAliasBits :=
  ((na.find? (·.1 == y)).map (·.2)).getD {}

/-- Bits `b` after an access possibly based on the parameter (`r`), possibly not (`o`), a store
when `w` (`naAccess`'s `nw`). -/
def NoAliasBits.join (b : NoAliasBits) (r o w : Bool) : NoAliasBits :=
  ⟨b.viaR || r, b.viaO || o, b.mod || w⟩

/-- The bits `naAccess` refuses: accessed through the parameter and not, and modified. -/
def NoAliasBits.bad (b : NoAliasBits) : Bool := b.viaR && b.viaO && b.mod

/-- Every bit of `a` is one of `b`'s. -/
def NoAliasBits.le (a b : NoAliasBits) : Bool :=
  (!a.viaR || b.viaR) && (!a.viaO || b.viaO) && (!a.mod || b.mod)

/-- **Every byte of ledger `na` stays within the pattern `B`** (`NoAliasBits.le`): the invariant a
body carries for a `noalias` parameter's block (`naAccess_within`). -/
def naWithin (B : NoAliasBits) (na : List (Nat × NoAliasBits)) : Bool := na.all (·.2.le B)

/-- The pattern of a block accessed only through the parameter, read and written: no byte is
accessed otherwise, so no access through the parameter is UB (`Act.admitsArgNA`). -/
def NoAliasBits.based : NoAliasBits := ⟨true, false, true⟩

/-- The pattern of a block only read, through the parameter and otherwise: no access that only
reads is UB. -/
def NoAliasBits.reads : NoAliasBits := ⟨true, true, false⟩

/-- `naAccess` on `n + 1` bytes: the last byte first, judged by its bits (`naLook`,
`NoAliasBits.join`, `NoAliasBits.bad`). -/
theorem naAccess_succ (r o w : Bool) (x n : Nat) (na : List (Nat × NoAliasBits)) :
    naAccess r o w x (n + 1) na =
      if ((naLook na (x + n)).join r o w).bad then none
      else naAccess r o w x n
        ((x + n, (naLook na (x + n)).join r o w) :: na.filter (·.1 != x + n)) := rfl

theorem naLook_cons_self (y : Nat) (b : NoAliasBits) (na : List (Nat × NoAliasBits)) :
    naLook ((y, b) :: na) y = b := by simp [naLook]

theorem naFind_filter_ne {y z : Nat} (h : z ≠ y) :
    ∀ na : List (Nat × NoAliasBits),
      (na.filter (·.1 != y)).find? (·.1 == z) = na.find? (·.1 == z)
  | [] => rfl
  | e :: na => by
    by_cases he : e.1 = y
    · have hz : (y == z) = false := by simp; exact fun h' => h h'.symm
      simp [he, hz, naFind_filter_ne h na]
    · simp [he, List.find?_cons, naFind_filter_ne h na]

theorem naLook_cons_ne {y z : Nat} (h : z ≠ y) (b : NoAliasBits)
    (na : List (Nat × NoAliasBits)) :
    naLook ((y, b) :: na.filter (·.1 != y)) z = naLook na z := by
  have hz : (y == z) = false := by simp; exact fun h' => h h'.symm
  simp [naLook, hz, naFind_filter_ne h na]

/-- **What an access the ledger admits does to it**: no byte of `[x, x + n)` ends with all three
bits, and those bytes get the access's bits, the others keep theirs. -/
theorem naAccess_eq_some {r o w : Bool} {x : Nat} :
    ∀ {n : Nat} {na na' : List (Nat × NoAliasBits)}, naAccess r o w x n na = some na' →
      (∀ i < n, ((naLook na (x + i)).join r o w).bad = false) ∧
        ∀ y, naLook na' y =
          if x ≤ y ∧ y < x + n then (naLook na y).join r o w else naLook na y
  | 0, na, na', h => by
    simp only [naAccess, Option.some.injEq] at h
    subst h
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun y => ?_⟩
    rw [ite_eq_right (by omega)]
  | n + 1, na, na', h => by
    rw [naAccess_succ] at h
    split at h
    · cases h
    · rename_i hb
      have ih := naAccess_eq_some h
      refine ⟨fun i hi => ?_, fun y => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · have := ih.1 i hi
          rwa [naLook_cons_ne (by omega)] at this
        · simpa using hb
      · rw [ih.2 y]
        by_cases hy : y = x + n
        · subst hy
          rw [ite_eq_right (by omega), ite_eq_left (by omega), naLook_cons_self]
        · rw [naLook_cons_ne hy]
          by_cases h1 : x ≤ y ∧ y < x + n
          · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
          · rw [ite_eq_right h1, ite_eq_right (by omega)]

/-- **The ledger admits an access exactly when no byte of `[x, x + n)` would end with all three
bits** (LangRef `noalias`, `LangRef c46feed:1511-1520`). -/
theorem naAccess_isSome_iff {r o w : Bool} {x : Nat} :
    ∀ {n : Nat} {na : List (Nat × NoAliasBits)},
      (naAccess r o w x n na).isSome = true ↔
        ∀ i < n, ((naLook na (x + i)).join r o w).bad = false
  | 0, na => by simp [naAccess]
  | n + 1, na => by
    rw [naAccess_succ]
    split
    · rename_i hb
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro h
      have := h n (Nat.lt_succ_self n)
      rw [hb] at this; cases this
    · rename_i hb
      rw [naAccess_isSome_iff]
      constructor
      · intro h i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · have := h i hi; rwa [naLook_cons_ne (by omega)] at this
        · simpa using hb
      · intro h i hi
        rw [naLook_cons_ne (by omega)]; exact h i (by omega)

theorem NoAliasBits.le_join {b B : NoAliasBits} (hb : b.le B = true) {r o w : Bool}
    (hk : (NoAliasBits.mk r o w).le B = true) : (b.join r o w).le B = true := by
  obtain ⟨a1, a2, a3⟩ := b; obtain ⟨b1, b2, b3⟩ := B
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases r <;>
    cases o <;> cases w <;> simp_all [NoAliasBits.le, NoAliasBits.join]

theorem NoAliasBits.bad_of_le {b B : NoAliasBits} (h : b.le B = true) (hB : B.bad = false) :
    b.bad = false := by
  obtain ⟨a1, a2, a3⟩ := b; obtain ⟨b1, b2, b3⟩ := B
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp_all [NoAliasBits.le, NoAliasBits.bad]

theorem naLook_le {B : NoAliasBits} {na : List (Nat × NoAliasBits)} (h : naWithin B na = true)
    (y : Nat) : (naLook na y).le B = true := by
  unfold naLook
  cases hf : na.find? (·.1 == y) with
  | none => rfl
  | some e => exact List.all_eq_true.mp h e (List.mem_of_find?_eq_some hf)

theorem naWithin_cons_filter {B : NoAliasBits} {na : List (Nat × NoAliasBits)}
    (h : naWithin B na = true) {y : Nat} {b : NoAliasBits} (hb : b.le B = true) :
    naWithin B ((y, b) :: na.filter (·.1 != y)) = true := by
  simp only [naWithin, List.all_cons, hb, Bool.true_and]
  exact List.all_eq_true.mpr fun e he => List.all_eq_true.mp h e (List.mem_filter.mp he).1

/-- **A ledger within a pattern admits the pattern's accesses and stays within it**: for a pattern
`B` that is not "all three" (`NoAliasBits.bad`) and an access whose kinds are `B`'s, whatever its
bytes. -/
theorem naAccess_within {B : NoAliasBits} (hB : B.bad = false) {r o w : Bool}
    (hk : (NoAliasBits.mk r o w).le B = true) (x : Nat) :
    ∀ (n : Nat) {na : List (Nat × NoAliasBits)}, naWithin B na = true →
      ∃ na', naAccess r o w x n na = some na' ∧ naWithin B na' = true
  | 0, na, h => ⟨na, rfl, h⟩
  | n + 1, na, h => by
    have hj := NoAliasBits.le_join (naLook_le h (x + n)) hk
    obtain ⟨na', h1, h2⟩ := naAccess_within hB hk x n (naWithin_cons_filter h hj)
    refine ⟨na', ?_, h2⟩
    rw [naAccess_succ, ite_eq_right (by simp [NoAliasBits.bad_of_le hj hB])]
    exact h1

/-- **A byte of `[x, x + n)` whose bits the access would make "all three"**: the ledger refuses the
access (`naAccess_isSome_iff`). -/
theorem naAccess_none_of_bad {r o w : Bool} {x n : Nat} {na : List (Nat × NoAliasBits)} {i : Nat}
    (hi : i < n) (hb : ((naLook na (x + i)).join r o w).bad = true) :
    naAccess r o w x n na = none := by
  cases h : naAccess r o w x n na with
  | none => rfl
  | some _ =>
    have := (naAccess_isSome_iff (r := r) (o := o) (w := w) (x := x) (n := n) (na := na)).mp
      (by rw [h]; rfl) i hi
    rw [hb] at this; cases this

/-- A byte the access reaches gets the access's bits (`naAccess_eq_some`). -/
theorem naLook_of_naAccess {r o w : Bool} {x n : Nat} {na na' : List (Nat × NoAliasBits)}
    (h : naAccess r o w x n na = some na') {y : Nat} (hy : x ≤ y ∧ y < x + n) :
    naLook na' y = (naLook na y).join r o w := by
  rw [(naAccess_eq_some h).2 y, ite_eq_left hy]

theorem NoAliasBits.reads_bad : NoAliasBits.reads.bad = false := rfl

end

section
variable [Who]

/-- **Shadow `pr` of activation `aid` after an access** of the bytes `[x, x + n)` of block `b`
through a pointer carrying `T` (a write when `w`): a `noalias` shadow of that block has its ledger
updated (`naAccess`, the access based on its parameter or not, `ParamShadow.access`); any other
shadow is unchanged. When the ledger refuses the access it is kept: the access is UB then, and
`ParamShadow.admits` excludes it. -/
def ParamShadow.naStep (aid : Nat) (T : List Root) (b : BlockId) (x n : Nat) (w : Bool)
    (pr : ParamShadow) : ParamShadow :=
  if pr.noalias && b == pr.blk then
    { pr with na := (naAccess (T.any (Root.isArg aid pr.idx)) (!T.any (Root.isArg aid pr.idx)) w
      x n pr.na).getD pr.na }
  else pr

/-- **Shadow `pr` of activation `aid` admits an access** of the bytes `[x, x + n)` of block `b`
through a pointer carrying `T` (a write when `w`), changing at most its ledger: the checks of
`ParamShadow.passes` but its `noalias` one (if the pointer is based on its parameter, no `readnone`,
no `readonly` for a write, no `writeonly` for a read, which masks it, no `initializes` ranges, no
`dead_on_*` for a write), and,
for a `noalias` shadow of block `b`, a ledger that admits the access (`naAccess`). -/
def ParamShadow.admits (aid : Nat) (T : List Root) (b : BlockId) (x n : Nat) (w : Bool)
    (pr : ParamShadow) : Bool :=
  !(T.any (Root.isArg aid pr.idx) &&
      (pr.readnone || (pr.readonly && w) || (pr.writeonly && !w) || !pr.inits.isEmpty ||
        (pr.dead && w))) &&
    (!(pr.noalias && b == pr.blk) ||
      (naAccess (T.any (Root.isArg aid pr.idx)) (!T.any (Root.isArg aid pr.idx)) w x n
        pr.na).isSome)

/-- **Activation `a` after an access** (`ParamShadow.naStep` on each of its shadows). -/
def Act.naStep (T : List Root) (b : BlockId) (x n : Nat) (w : Bool) (a : Act) : Act :=
  { a with params := a.params.map (ParamShadow.naStep a.id T b x n w) }

/-- **Activation `a` admits an access** of the bytes `[x, x + n)` of block `b` (metadata `k`)
through a pointer carrying `T` (a write when `w`), updating at most its `noalias` ledgers
(`Act.naStep`) and its record of written bytes (`Act.noteWrite`): its right of the access's kind
allows it (a read under `write`, which is masked, does not count) or the block is exempt for it
(`Act.exempt`, `LangRef c46feed:2341-2344`), and its shadows admit it (`ParamShadow.admits`).
`Act.passesAt` and `Act.admitsWriteAt` imply it (`Act.admitsAt_of_passesAt`,
`Act.admitsAt_of_admitsWriteAt`). -/
def Act.admitsAt (T : List Root) (b : BlockId) (k : BlockMeta) (x n : Nat) (w : Bool) (a : Act) :
    Bool :=
  ((a.right (a.basedOn T)).allows w || a.exempt Mem.since b k w) &&
    a.params.all (ParamShadow.admits a.id T b x n w)

/-- **In state `s`, the effect check admits an access of `n` bytes through `q`** (a write when `w`),
with no byte masked: no root forbids it (`Root.live`) and every live activation admits it
(`Act.admitsAt`) at the metadata of `q`'s block. A block that does not exist is judged by the roots
alone (the access itself is UB). What `EffectNA` asks; `StG.passesPtr` and `StG.admitsWritePtr`
imply it (`St.admitsPtr_of_passesPtr`, `St.admitsPtr_of_admitsWritePtr`). The block is not the
running thread's `errno` object (`StG.errnoAt`), whose accesses the
activations judge under `errnomem`, and `argmem` through a parameter (`Act.errnoView`). -/
def StG.admitsPtr (s : StG Mem) (q : Ptr) (n : Nat) (w : Bool) : Bool :=
  !s.errnoAt q.blk && match s.mem.meta? q.blk with
  | some k => q.tags.all (Root.live s.acts) &&
      s.acts.all (Act.admitsAt q.tags q.blk k q.off.toNat n w)
  | none => q.tags.all (Root.live s.acts)

/-- **The state after an access of `n` bytes through `q` that the effect check admits**
(`StG.admitsPtr`): each activation's `noalias` ledgers updated (`Act.naStep`), then, for a write,
the bytes noted by the activations that track their writes (`Act.noteWrite`); `s` when `q`'s block
does not exist. -/
def StG.accessAt (s : StG Mem) (q : Ptr) (n : Nat) (w : Bool) : St :=
  match s.mem.meta? q.blk with
  | some k =>
    s.setActs (if w then
      (s.acts.map (Act.naStep q.tags q.blk q.off.toNat n w)).map
        (Act.noteWrite Mem.since q.blk k q.off.toNat n)
      else s.acts.map (Act.naStep q.tags q.blk q.off.toNat n w))
  | none => s

/-- `StG.accessAt` through the pointer that local `lvl` of `ρ` holds (`s` if it holds no pointer
with provenance). -/
def StG.accessVia (s : StG Mem) (ρ : Env) (lvl n : Nat) (w : Bool) : St :=
  match ρ[lvl]? with
  | some (.ptr (.val q)) => s.accessAt q n w
  | _ => s

/-- **What suffices for the effect check of an access of `n` bytes through local `lvl` to pass,
under exact `noalias`** (a write when `w`): the check runs (no fast path), and the access is
admitted (`StG.admitsPtr`); the state after it is `StG.accessVia`. It takes `EffectOK`'s and
`EffectNoted`'s accesses off the fast path too (`EffectNA.of_passesPtr`,
`EffectNA.of_admitsWritePtr`). -/
def EffectNA (ρ : Env) (lvl n : Nat) (s : St) (w : Bool) : Prop :=
  s.accessFree = false ∧ ∃ q : Ptr, ρ[lvl]? = some (.ptr (.val q)) ∧ s.admitsPtr q n w = true

end

section
variable {w : Who}

/-- An access changes a shadow's ledger only. -/
theorem ParamShadow.naStep_fields (aid : Nat) (T : List Root) (b : BlockId) (x n : Nat) (w : Bool)
    (pr : ParamShadow) : ∃ na, pr.naStep aid T b x n w = { pr with na } := by
  unfold ParamShadow.naStep; split
  · exact ⟨_, rfl⟩
  · exact ⟨pr.na, rfl⟩

/-- **An access to another block leaves a shadow as it is**: the common discharge, a block
inequality. -/
theorem ParamShadow.naStep_of_ne {aid : Nat} {T : List Root} {b : BlockId} {pr : ParamShadow}
    (h : b ≠ pr.blk) (x n : Nat) (w : Bool) : pr.naStep aid T b x n w = pr := by
  simp [ParamShadow.naStep, h]

/-- A shadow that admits the access (`ParamShadow.admits`) takes its ledger step and poisons
nothing. -/
theorem ParamShadow.access_admits {aid : Nat} {T : List Root} {b : BlockId} {x n : Nat}
    {w : Bool} {pr : ParamShadow} (h : pr.admits aid T b x n w = true) (mk : Bool) :
    pr.access (T.any (Root.isArg aid pr.idx)) (!T.any (Root.isArg aid pr.idx)) b x n w mk =
      .ok (pr.naStep aid T b x n w, []) := by
  unfold ParamShadow.admits at h
  unfold ParamShadow.naStep
  generalize T.any (Root.isArg aid pr.idx) = r at h ⊢
  cases hacc : naAccess r (!r) w x n pr.na <;> cases r <;> cases hna : pr.noalias <;>
    by_cases hb : b = pr.blk <;> cases hro : pr.readonly <;> cases w <;>
    simp_all [ParamShadow.access, ParamShadow.deadMark] <;> rfl

/-- Shadows that admit the access take their ledger steps (`ParamShadow.naStep`) and poison
nothing. -/
theorem ParamShadow.accessAll_admits (aid : Nat) (b : BlockId) (T : List Root) (x n : Nat)
    (w mk : Bool) :
    ∀ prs : List ParamShadow, prs.all (ParamShadow.admits aid T b x n w) = true →
      ParamShadow.accessAll aid b [T] x n w mk prs =
        .ok (prs.map (ParamShadow.naStep aid T b x n w), [])
  | [], _ => rfl
  | pr :: prs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := ParamShadow.accessAll_admits aid b T x n w mk prs h.2
    simp only [ParamShadow.accessAll, List.any_cons, List.any_nil, Bool.or_false,
      ParamShadow.access_admits h.1, ih, List.map_cons]
    rfl

/-- Activations whose shadows admit the access take their ledger steps (`Act.naStep`). -/
theorem Act.accessAll_admits (b : BlockId) (T : List Root) (x n : Nat) (w mk : Bool) :
    ∀ as : List Act, as.all (fun a => a.params.all (ParamShadow.admits a.id T b x n w)) = true →
      Act.accessAll b [T] x n w mk as = .ok (as.map (Act.naStep T b x n w), [])
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := Act.accessAll_admits b T x n w mk as h.2
    have hp := ParamShadow.accessAll_admits a.id b T x n w mk a.params h.1
    rcases a with ⟨mem, argmem, nofree, nocb, mark, id, params, written, ia, er, ns⟩
    simp only [Act.accessAll, ih] at hp ⊢
    cases params with
    | nil => rfl
    | cons pr prs => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hp]; rfl

@[simp] theorem Act.id_naStep (a : Act) (T : List Root) (b : BlockId) (x n : Nat) (w : Bool) :
    (a.naStep T b x n w).id = a.id := rfl

@[simp] theorem Act.written_naStep (a : Act) (T : List Root) (b : BlockId) (x n : Nat) (w : Bool) :
    (a.naStep T b x n w).written = a.written := rfl

theorem Act.naStep_of_params_nil {a : Act} (h : a.params = []) (T : List Root) (b : BlockId)
    (x n : Nat) (w : Bool) : a.naStep T b x n w = a := by
  rcases a with ⟨mem, argmem, nofree, nocb, mark, id, params, written, ia, er, ns⟩
  simp only at h; subst h; rfl

/-- An access's ledger step changes nothing a read's mask reads (`Act.restrictsRead`). -/
theorem Act.restrictsRead_naStep (a : Act) (T : List Root) (b : BlockId) (x n : Nat) (w : Bool)
    (since : Nat → BlockId → Bool) (q : Ptr) (k : BlockMeta) :
    (a.naStep T b x n w).restrictsRead since q k = a.restrictsRead since q k := by
  have hf : ∀ pr : ParamShadow, (pr.naStep a.id T b x n w).writeonly = pr.writeonly ∧
      (pr.naStep a.id T b x n w).idx = pr.idx := fun pr => by
    obtain ⟨na, h⟩ := ParamShadow.naStep_fields a.id T b x n w pr; rw [h]; exact ⟨rfl, rfl⟩
  simp only [Act.restrictsRead, Act.naStep, List.any_map, Function.comp_def, (hf _).1, (hf _).2]
  rfl

/-- An access's ledger step changes nothing `Act.tracksWrites` reads. -/
theorem Act.tracksWrites_naStep (a : Act) (T : List Root) (b : BlockId) (x n : Nat) (w : Bool) :
    (a.naStep T b x n w).tracksWrites = a.tracksWrites := by
  have hf : ∀ pr : ParamShadow, (pr.naStep a.id T b x n w).writeonly = pr.writeonly :=
    fun pr => by
    obtain ⟨na, h⟩ := ParamShadow.naStep_fields a.id T b x n w pr; rw [h]
  simp only [Act.tracksWrites, Act.naStep, List.any_map, Function.comp_def, hf]

theorem Act.not_forbids_of_admitsAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta}
    {x n : Nat} {w : Bool} (h : a.admitsAt T b k x n w = true) :
    a.forbids Mem.since (a.basedOn T) b k w = false := by
  simp only [Act.admitsAt, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.1 with h1 | h1 <;> simp [Act.forbids, h1]

theorem Act.restrictsRead_of_admitsAt {a : Act} {q : Ptr} {k : BlockMeta} {x n : Nat}
    (h : a.admitsAt q.tags q.blk k x n false = true) : a.restrictsRead Mem.since q k = false := by
  simp only [Act.admitsAt, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, hp⟩ := h
  rcases h1 with hr | he
  · have hw : (a.right (a.argOf q) == .write) = false := by
      simp only [Act.argOf]
      revert hr; cases a.right (a.basedOn q.tags) <;> simp [Access.allows]
    have hwo : (a.params.any fun pr => pr.writeonly && q.tags.any (Root.isArg a.id pr.idx)) =
        false := by
      rw [List.any_eq_false]
      intro pr hpr
      have := List.all_eq_true.mp hp pr hpr
      simp only [ParamShadow.admits, Bool.and_eq_true] at this
      cases hb : q.tags.any (Root.isArg a.id pr.idx) <;> cases hwo : pr.writeonly <;> simp_all
    simp [Act.restrictsRead, hw, hwo]
  · simp [Act.restrictsRead, he]

theorem St.live_of_admitsPtr {s : St} {q : Ptr} {n : Nat} {w : Bool}
    (h : s.admitsPtr q n w = true) : q.tags.all (Root.live s.acts) = true := by
  simp only [StG.admitsPtr, Bool.and_eq_true] at h
  replace h := h.2
  split at h
  · simp only [Bool.and_eq_true] at h; exact h.1
  · exact h

/-- **The effect check of an access the activations admit** (`StG.admitsPtr`): the ledgers updated
and a write noted (`StG.accessAt`), no byte masked. -/
theorem checkEffect_admitsPtr_run {s : St} {q : Ptr} (hA : s.accessFree = false) {n : Nat}
    {w : Bool} (h : s.admitsPtr q n w = true) (o : Orc) :
    (checkEffect (.val q) n w).run o s = .ret [] (.ok [], s.accessAt q n w) := by
  have hen : s.errnoAt q.blk = false := by
    have h' := h
    simp only [StG.admitsPtr, Bool.and_eq_true, Bool.not_eq_true'] at h'
    exact h'.1
  have hl := St.live_of_admitsPtr h
  cases hk : s.mem.meta? q.blk with
  | none =>
    rw [checkEffect_run_none hA (accessVerdict_noBlock hl hk n w true)]
    simp only [StG.accessAt, hk]
  | some k =>
    have ha : s.acts.all (Act.admitsAt q.tags q.blk k q.off.toNat n w) = true := by
      simp only [StG.admitsPtr, hk, hen, Bool.not_false, Bool.true_and, Bool.and_eq_true] at h
      exact h.2
    have hf : (s.acts.any fun a => a.forbids Mem.since (a.basedOn q.tags) q.blk k w) = false :=
      List.any_eq_false.mpr fun a ha' => by
        simp [Act.not_forbids_of_admitsAt (List.all_eq_true.mp ha a ha')]
    cases hall : s.acts.all (·.quiet)
    · have hacc := Act.accessAll_admits q.blk q.tags q.off.toNat n w true s.acts
        (List.all_eq_true.mpr fun a ha' => by
          have := List.all_eq_true.mp ha a ha'
          simp only [Act.admitsAt, Bool.and_eq_true] at this; exact this.2)
      rw [checkEffect_run_some hA (accessVerdict_accessAll hl hen hk hf hall hacc)]
      cases w
      · have hu : unreadBytes Mem.since q k q.off.toNat n
            (s.acts.map (Act.naStep q.tags q.blk q.off.toNat n false)) = [] :=
          unreadBytes_of_none Mem.since q k _ _ fun a ha' => by
            obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha'
            rw [Act.restrictsRead_naStep]
            exact Act.restrictsRead_of_admitsAt (List.all_eq_true.mp ha a₀ ha₀)
        simp only [Bool.false_eq_true, ↓reduceIte, StG.accessAt, hk, hu]
      · simp only [↓reduceIte, StG.accessAt, hk]
    · rw [checkEffect_run_none hA (accessVerdict_quiet hl hen hk hf hall n true)]
      have hq : ∀ a ∈ s.acts, a.quiet = true := fun a ha' => List.all_eq_true.mp hall a ha'
      have h1 : s.acts.map (Act.naStep q.tags q.blk q.off.toNat n w) = s.acts :=
        (List.map_congr_left fun a ha' => Act.naStep_of_params_nil (by
          have := hq a ha'
          simp only [Act.quiet, Bool.and_eq_true, List.isEmpty_iff] at this
          exact this.1) _ _ _ _ _).trans (List.map_id _)
      have h2 : s.acts.map (Act.noteWrite Mem.since q.blk k q.off.toNat n) = s.acts :=
        (List.map_congr_left fun a ha' => Act.noteWrite_of_not_tracks (by
          have := hq a ha'
          simp only [Act.quiet, Bool.and_eq_true, Bool.not_eq_true'] at this
          exact this.2) _ _ _ _ _).trans (List.map_id _)
      cases w <;> simp only [StG.accessAt, hk, h1, h2, Bool.false_eq_true, ↓reduceIte,
        St.setActs_of_eq rfl]

@[simp] theorem St.mem_accessAt (s : St) (q : Ptr) (n : Nat) (w : Bool) :
    (s.accessAt q n w).mem = s.mem := by
  unfold StG.accessAt; split <;> rfl

@[simp] theorem St.addrs_accessAt (s : St) (q : Ptr) (n : Nat) (w : Bool) :
    (s.accessAt q n w).addrs = s.addrs := by
  unfold StG.accessAt; split <;> rfl

@[simp] theorem St.tagged_accessAt (s : St) (q : Ptr) (n : Nat) (w : Bool) :
    (s.accessAt q n w).tagged = s.tagged := by
  unfold StG.accessAt; split <;> rfl

@[simp] theorem St.active_accessAt (s : St) (q : Ptr) (n : Nat) (w : Bool) :
    (s.accessAt q n w).active = s.active := by
  unfold StG.accessAt; split <;> rfl

@[simp] theorem St.nextAct_accessAt (s : St) (q : Ptr) (n : Nat) (w : Bool) :
    (s.accessAt q n w).nextAct = s.nextAct := by
  unfold StG.accessAt; split <;> rfl

@[simp] theorem St.mem_accessVia (s : St) (ρ : Env) (lvl n : Nat) (w : Bool) :
    (s.accessVia ρ lvl n w).mem = s.mem := by
  unfold StG.accessVia; split <;> simp

/-- **The effect check of a `load` through a local under exact `noalias`** (`EffectNA`): a VC, and
the continuation at the state with the ledgers updated (`StG.accessVia`); no byte masked. It matches
the loads `Spec.checkInstEffect_load_ok`, `_loc` and `_marked` match, which rank above it: erase
them to use it, `vcgen [-Spec.checkInstEffect_load_ok, -Spec.checkInstEffect_load_loc,
-Spec.checkInstEffect_load_marked]`. The VC: `ArgNA.effectNA` through a rooted parameter; through
another pointer, `StG.admitsPtr` proved directly, for instance with `ParamShadow.admits_of_ne` and
the blocks' inequalities. `EffectNA.of_passesPtr` applies only when no exact `noalias` shadow is
live (`StG.passesPtr` refuses every one). -/
@[spec high - 2] theorem Spec.checkInstEffect_load_na (ρ : Env) (t : Ty) (lvl al : Nat)
    (md : ValMd) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.load t (.loc lvl) al false md))
      ((fun _ s _ => EffectNA ρ lvl t.storeSize s false) ⊓
        fun o s h => Q ([], none) o (s.accessVia ρ lvl t.storeSize false) h) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    obtain ⟨⟨hA, q, hρ, ha⟩, hQ⟩ := hp
    simp only [checkInstEffect]
    rw [M.wp_get_bind]
    simp only [hA, Bool.false_eq_true, ↓reduceIte, Opd.eval, hρ, pure_bind, Val.asPtr_ptr,
      PPtr.resolveR_val]
    have hr := checkEffect_admitsPtr_run hA ha o
    rw [M.wp_of_run (checkRead_run_ok hr) Q E h, unmarkedInits_of_run_nil hr]
    simpa [StG.accessVia, hρ] using hQ⟩

/-- **The effect check of a `store` through a local under exact `noalias`** (`EffectNA`), as for a
`load`, the write noted as well (`StG.accessVia`). Erase `Spec.checkInstEffect_store_ok`, `_noted`,
`_loc` and `_marked` to use it. -/
@[spec high - 2] theorem Spec.checkInstEffect_store_na (ρ : Env) (t : Ty) (v : Opd)
    (lvl al : Nat) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.store t v (.loc lvl) al false))
      ((fun _ s _ => EffectNA ρ lvl t.storeSize s true) ⊓
        fun o s h => Q ([], none) o (s.accessVia ρ lvl t.storeSize true) h) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    obtain ⟨⟨hA, q, hρ, ha⟩, hQ⟩ := hp
    simp only [checkInstEffect]
    rw [M.wp_get_bind]
    simp only [hA, Bool.false_eq_true, ↓reduceIte, Opd.eval, hρ, pure_bind, Val.asPtr_ptr,
      PPtr.resolveR_val]
    rw [M.wp_of_run (checkWrite_run_ok (checkEffect_admitsPtr_run hA ha o)) Q E h]
    simpa [StG.accessVia, hρ] using hQ⟩

/-- A shadow without exact `noalias` has no ledger to update. -/
theorem ParamShadow.naStep_of_noalias {aid : Nat} {T : List Root} {b : BlockId} {pr : ParamShadow}
    (h : pr.noalias = false) (x n : Nat) (w : Bool) : pr.naStep aid T b x n w = pr := by
  simp [ParamShadow.naStep, h]

/-- A shadow that lets an access pass unchanged (`ParamShadow.passes`) admits it. -/
theorem ParamShadow.admits_of_passes {aid : Nat} {T : List Root} {w : Bool} {pr : ParamShadow}
    (h : pr.passes aid T w = true) (b : BlockId) (x n : Nat) : pr.admits aid T b x n w = true := by
  simp only [ParamShadow.passes, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp [ParamShadow.admits, h.1, h.2]

/-- **An access to another block**: shadow `pr` admits it when its parameter's checks do. -/
theorem ParamShadow.admits_of_ne {aid : Nat} {T : List Root} {b : BlockId} {pr : ParamShadow}
    (hb : b ≠ pr.blk) {w : Bool}
    (hr : (T.any (Root.isArg aid pr.idx) &&
      (pr.readnone || (pr.readonly && w) || (pr.writeonly && !w) || !pr.inits.isEmpty ||
        (pr.dead && w))) = false)
    (x n : Nat) : pr.admits aid T b x n w = true := by
  simp [ParamShadow.admits, hr, hb]

/-- **A ledger within a pattern admits the pattern's accesses**: an access of kinds `r`, `o`, `w`
within `B`, which is not "all three". -/
theorem ParamShadow.admits_of_within {aid : Nat} {T : List Root} {b : BlockId} {pr : ParamShadow}
    {w : Bool}
    (hr : (T.any (Root.isArg aid pr.idx) &&
      (pr.readnone || (pr.readonly && w) || (pr.writeonly && !w) || !pr.inits.isEmpty ||
        (pr.dead && w))) = false)
    {B : NoAliasBits} (hB : B.bad = false) (hin : naWithin B pr.na = true)
    (hk : (NoAliasBits.mk (T.any (Root.isArg aid pr.idx)) (!T.any (Root.isArg aid pr.idx)) w).le B =
      true) (x n : Nat) : pr.admits aid T b x n w = true := by
  obtain ⟨na', h1, -⟩ := naAccess_within hB hk x n hin
  simp [ParamShadow.admits, hr, h1]

/-- Shadows that let an access pass have no `noalias` ledger to update. -/
theorem Act.naStep_of_shadows {a : Act} {T : List Root} {w : Bool}
    (h : a.params.all (ParamShadow.passes a.id T w) = true) (T' : List Root) (b : BlockId)
    (x n : Nat) (w' : Bool) : a.naStep T' b x n w' = a := by
  have : a.params.map (ParamShadow.naStep a.id T' b x n w') = a.params :=
    (List.map_congr_left fun pr hpr => ParamShadow.naStep_of_noalias (by
      have := List.all_eq_true.mp h pr hpr
      simp only [ParamShadow.passes, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1) _ _ _).trans (List.map_id _)
  simp only [Act.naStep, this]

/-- An access an activation lets pass unchanged (`Act.passesAt`), it admits. -/
theorem Act.admitsAt_of_passesAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta} {w : Bool}
    (h : a.passesAt T b k w = true) (x n : Nat) : a.admitsAt T b k x n w = true := by
  have hs := Act.shadows_of_passesAt h
  have hp : a.params.all (ParamShadow.admits a.id T b x n w) = true :=
    List.all_eq_true.mpr fun pr hpr =>
      ParamShadow.admits_of_passes (List.all_eq_true.mp hs pr hpr) b x n
  simp only [Act.passesAt, Act.passes, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [Act.admitsAt, hp, Bool.and_true, Bool.or_eq_true]
  rcases h with ⟨⟨h, -⟩, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- A write an activation admits, noting it (`Act.admitsWriteAt`), it admits. -/
theorem Act.admitsAt_of_admitsWriteAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta}
    (h : a.admitsWriteAt T b k = true) (x n : Nat) : a.admitsAt T b k x n true = true := by
  have hs := Act.shadows_of_admitsWriteAt h
  have hp : a.params.all (ParamShadow.admits a.id T b x n true) = true :=
    List.all_eq_true.mpr fun pr hpr =>
      ParamShadow.admits_of_passes (List.all_eq_true.mp hs pr hpr) b x n
  simp only [Act.admitsWriteAt, Act.admitsWrite, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [Act.admitsAt, hp, Bool.and_true, Bool.or_eq_true]
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- **`EffectOK`'s accesses, off the fast path**: an access every activation lets pass or exempts
(`StG.passesPtr`) is admitted, and changes nothing. -/
theorem St.admitsPtr_of_passesPtr {s : St} {q : Ptr} {w : Bool} (h : s.passesPtr q w = true)
    (n : Nat) : s.admitsPtr q n w = true ∧ s.accessAt q n w = s := by
  have hen := St.notErrno_of_passesPtr h
  simp only [StG.passesPtr, hen, Bool.not_false, Bool.true_and] at h
  simp only [StG.admitsPtr, hen, Bool.not_false, Bool.true_and]
  unfold StG.accessAt
  split
  · rename_i k hk
    rw [hk] at h
    simp only [StG.passesAt, Bool.and_eq_true] at h
    refine ⟨by simp only [h.1, Bool.true_and]; exact List.all_eq_true.mpr fun a ha =>
      Act.admitsAt_of_passesAt (List.all_eq_true.mp h.2 a ha) _ _, ?_⟩
    have h1 : s.acts.map (Act.naStep q.tags q.blk q.off.toNat n w) = s.acts :=
      (List.map_congr_left fun a ha => Act.naStep_of_shadows
        (Act.shadows_of_passesAt (List.all_eq_true.mp h.2 a ha)) _ _ _ _ _).trans (List.map_id _)
    cases w
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, St.setActs_of_eq rfl]
    · have h2 : s.acts.map (Act.noteWrite Mem.since q.blk k q.off.toNat n) = s.acts :=
        (List.map_congr_left fun a ha =>
          Act.noteWrite_of_passesAt (List.all_eq_true.mp h.2 a ha) _ _).trans (List.map_id _)
      simp only [h1, h2, ↓reduceIte, St.setActs_of_eq rfl]
  · rename_i hk
    rw [hk] at h
    exact ⟨h, rfl⟩

/-- **`EffectNoted`'s writes**: a write every activation admits or exempts (`StG.admitsWritePtr`)
is admitted, and only noted. -/
theorem St.admitsPtr_of_admitsWritePtr {s : St} {q : Ptr} (h : s.admitsWritePtr q = true)
    (n : Nat) : s.admitsPtr q n true = true ∧ s.accessAt q n true = s.noteWriteAt q n := by
  have hen := St.notErrno_of_admitsWritePtr h
  simp only [StG.admitsWritePtr, hen, Bool.not_false, Bool.true_and] at h
  simp only [StG.admitsPtr, hen, Bool.not_false, Bool.true_and]
  unfold StG.accessAt StG.noteWriteAt
  split
  · rename_i k hk
    rw [hk] at h
    simp only [StG.admitsWriteAt, Bool.and_eq_true] at h
    refine ⟨by simp only [h.1, Bool.true_and]; exact List.all_eq_true.mpr fun a ha =>
      Act.admitsAt_of_admitsWriteAt (List.all_eq_true.mp h.2 a ha) _ _, ?_⟩
    have h1 : s.acts.map (Act.naStep q.tags q.blk q.off.toNat n true) = s.acts :=
      (List.map_congr_left fun a ha => Act.naStep_of_shadows
        (Act.shadows_of_admitsWriteAt (List.all_eq_true.mp h.2 a ha)) _ _ _ _ _).trans
        (List.map_id _)
    simp only [h1, ↓reduceIte]
  · rename_i hk
    rw [hk] at h
    exact ⟨h, by simp⟩

theorem EffectNA.of_passesPtr {ρ : Env} {lvl n : Nat} {s : St} (hA : s.accessFree = false)
    {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) {w : Bool} (h : s.passesPtr q w = true) :
    EffectNA ρ lvl n s w :=
  ⟨hA, q, hρ, (St.admitsPtr_of_passesPtr h n).1⟩

theorem EffectNA.of_admitsWritePtr {ρ : Env} {lvl n : Nat} {s : St} (hA : s.accessFree = false)
    {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (h : s.admitsWritePtr q = true) :
    EffectNA ρ lvl n s true :=
  ⟨hA, q, hρ, (St.admitsPtr_of_admitsWritePtr h n).1⟩

end

/-! ### Outer activations with `noalias` shadows of other blocks

The cut-map fact `ArgNA` asks the activations outside the one an access goes through to let the
access pass unchanged. `StG.passesPtr` refuses every exact `noalias` shadow, wherever its block; an
access to another block leaves such a shadow as it is, so `StG.passesOnPtr` lets it through. The
entry facts do not give this weaker form: `ArgNA.ofEntered` takes the caller's `StG.CallerPasses`,
that is `StG.passesPtr`, and weakens it (`St.passesOnPtr_of_passesPtr`). So a caller with a live
exact `noalias` shadow, on any block, enters no rooted callee through the provided rules, even one
that touches none of its `noalias` blocks: a C++ function that returns a class by value has a
`noalias` `sret` parameter, even at `-O0`. Only an `ArgNA` built by hand reaches such a callee. A
callee that accesses an outer `noalias` block changes that activation's ledger and stays out of
reach of these specs (the call relations keep the outer activations equal, `St.GlobKept.acts`). The
ownership logic over LLVM's access policy (docs: what LLVM2Lean takes from FVM, "The access policy")
is where both are to be lifted. -/

section
variable [Who]

/-- **Shadow `pr` of activation `aid` lets an access through a pointer carrying `T` to block `b`
pass unchanged** (a write when `w`): `ParamShadow.passes`, but an exact `noalias` shadow of another
block passes too (`ParamShadow.access`: the ledger is judged on its own block only). -/
def ParamShadow.passesOn (aid : Nat) (T : List Root) (b : BlockId) (w : Bool) (pr : ParamShadow) :
    Bool :=
  (!pr.noalias || b != pr.blk) && !(T.any (Root.isArg aid pr.idx) &&
    (pr.readnone || (pr.readonly && w) || (pr.writeonly && !w) || !pr.inits.isEmpty ||
      (pr.dead && w)))

/-- **Activation `a` lets an access through `T` to block `b` (metadata `k`) pass unchanged**:
`Act.passesAt` with `ParamShadow.passesOn` for its shadows. -/
def Act.passesOnAt (T : List Root) (b : BlockId) (k : BlockMeta) (w : Bool) (a : Act) : Bool :=
  ((a.right (a.basedOn T)).allows w && (!w || !a.tracksWrites) || a.exempt Mem.since b k w) &&
    a.params.all (ParamShadow.passesOn a.id T b w)

/-- **In state `s`, an access through `q` passes the effect check unchanged**, exact `noalias`
shadows of other blocks included: `StG.passesPtr` with `Act.passesOnAt`
(`St.passesOnPtr_of_passesPtr`). -/
def StG.passesOnPtr (s : StG Mem) (q : Ptr) (w : Bool) : Bool :=
  match s.mem.meta? q.blk with
  | some k => q.tags.all (Root.live s.acts) && s.acts.all (Act.passesOnAt q.tags q.blk k w)
  | none => q.tags.all (Root.live s.acts)

end

section
variable {w : Who}

theorem ParamShadow.passesOn_of_passes {aid : Nat} {T : List Root} {w : Bool} {pr : ParamShadow}
    (h : pr.passes aid T w = true) (b : BlockId) : pr.passesOn aid T b w = true := by
  simp only [ParamShadow.passes, Bool.and_eq_true] at h
  simp [ParamShadow.passesOn, h.1, h.2]

theorem Act.passesOnAt_of_passesAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta}
    {w : Bool} (h : a.passesAt T b k w = true) : a.passesOnAt T b k w = true := by
  have hs : a.params.all (ParamShadow.passesOn a.id T b w) = true :=
    List.all_eq_true.mpr fun pr hpr =>
      ParamShadow.passesOn_of_passes (List.all_eq_true.mp (Act.shadows_of_passesAt h) pr hpr) b
  simp only [Act.passesAt, Act.passes, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [Act.passesOnAt, hs, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true]
  rcases h with ⟨⟨h1, -⟩, h3⟩ | ⟨he, -⟩
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inr he

theorem St.passesOnPtr_of_passesPtr {s : St} {q : Ptr} {w : Bool} (h : s.passesPtr q w = true) :
    s.passesOnPtr q w = true := by
  have hen := St.notErrno_of_passesPtr h
  simp only [StG.passesPtr, hen, Bool.not_false, Bool.true_and] at h
  unfold StG.passesOnPtr
  split
  · rename_i k hk
    rw [hk] at h
    simp only [StG.passesAt, Bool.and_eq_true] at h
    simp only [h.1, Bool.true_and]
    exact List.all_eq_true.mpr fun a ha => Act.passesOnAt_of_passesAt (List.all_eq_true.mp h.2 a ha)
  · rename_i hk
    rw [hk] at h
    exact h

theorem Act.admitsAt_of_passesOnAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta}
    {w : Bool} (h : a.passesOnAt T b k w = true) (x n : Nat) : a.admitsAt T b k x n w = true := by
  simp only [Act.passesOnAt, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, hs⟩ := h
  simp only [Act.admitsAt, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨h1.imp (fun h => h.1) (fun h => h), List.all_eq_true.mpr fun pr hpr => ?_⟩
  have := List.all_eq_true.mp hs pr hpr
  simp only [ParamShadow.passesOn, Bool.and_eq_true] at this
  simp only [ParamShadow.admits, this.2, Bool.true_and]
  cases hn : pr.noalias <;> simp_all

theorem Act.naStep_of_passesOnAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta}
    {w : Bool} (h : a.passesOnAt T b k w = true) (T' : List Root) (x n : Nat) (w' : Bool) :
    a.naStep T' b x n w' = a := by
  simp only [Act.passesOnAt, Bool.and_eq_true] at h
  have : a.params.map (ParamShadow.naStep a.id T' b x n w') = a.params :=
    (List.map_congr_left fun pr hpr => by
      have := List.all_eq_true.mp h.2 pr hpr
      simp only [ParamShadow.passesOn, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        bne_iff_ne, ne_eq] at this
      rcases this.1 with hn | hb
      · exact ParamShadow.naStep_of_noalias hn _ _ _
      · exact ParamShadow.naStep_of_ne hb _ _ _).trans (List.map_id _)
  simp only [Act.naStep, this]

theorem Act.noteWrite_of_passesOnAt {a : Act} {T : List Root} {b : BlockId} {k : BlockMeta}
    (h : a.passesOnAt T b k true = true) (x n : Nat) : a.noteWrite Mem.since b k x n = a := by
  simp only [Act.passesOnAt, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.1 with ⟨-, h3⟩ | he
  · exact Act.noteWrite_of_not_tracks (by simpa using h3) _ b k x n
  · simp [Act.noteWrite, he]

theorem Act.passesOnAt_congr {a : Act} {T : List Root} {b : BlockId} {k k' : BlockMeta}
    (hk : k'.kind = k.kind) (w : Bool) : a.passesOnAt T b k' w = a.passesOnAt T b k w := by
  simp only [Act.passesOnAt, Act.exempt_congr a _ b hk]

/-- A root of another activation changes nothing in `Act.passesOnAt`. -/
theorem Act.passesOnAt_cons_foreign {a : Act} {x : Nat} (hne : a.id ≠ x) (j : Nat) (kp : Keep)
    (T : List Root) (b : BlockId) (k : BlockMeta) (w : Bool) :
    a.passesOnAt (.arg x j kp :: T) b k w = a.passesOnAt T b k w := by
  have hx : (x == a.id) = false := by simp [Ne.symm hne]
  have hb : a.basedOn (.arg x j kp :: T) = a.basedOn T := by
    simp [Act.basedOn, Root.ofAct, hx]
  have hs : ParamShadow.passesOn a.id (.arg x j kp :: T) b w = ParamShadow.passesOn a.id T b w :=
    funext fun pr => by simp [ParamShadow.passesOn, Root.isArg, hx]
  simp only [Act.passesOnAt, hb, hs]

theorem St.passesOnPtr_of_meta {s : St} {q : Ptr} {k : BlockMeta}
    (hk : s.mem.meta? q.blk = some k) (w : Bool) :
    s.passesOnPtr q w =
      (q.tags.all (Root.live s.acts) && s.acts.all (Act.passesOnAt q.tags q.blk k w)) := by
  simp [StG.passesOnPtr, hk]

theorem St.live_of_passesOnPtr {s : St} {q : Ptr} {w : Bool} (h : s.passesOnPtr q w = true) :
    q.tags.all (Root.live s.acts) = true := by
  unfold StG.passesOnPtr at h
  split at h
  · simp only [Bool.and_eq_true] at h; exact h.1
  · exact h

theorem St.passesOnPtr_of_blk_tags (s : St) {q q' : Ptr} (hb : q'.blk = q.blk)
    (ht : q'.tags = q.tags) (w : Bool) : s.passesOnPtr q' w = s.passesOnPtr q w := by
  simp only [StG.passesOnPtr, hb, ht]

/-- `StG.passesOnPtr` reads the activations and the kind of the pointer's block. -/
theorem St.passesOnPtr_congr {s s' : St} {q : Ptr} (he : s'.acts = s.acts)
    (hk : (s'.mem.meta? q.blk).map (·.kind) = (s.mem.meta? q.blk).map (·.kind)) (w : Bool) :
    s'.passesOnPtr q w = s.passesOnPtr q w := by
  cases h' : s'.mem.meta? q.blk with
  | none =>
    cases h : s.mem.meta? q.blk with
    | none => simp [StG.passesOnPtr, h, h', he]
    | some k => rw [h', h] at hk; cases hk
  | some k' =>
    cases h : s.mem.meta? q.blk with
    | none => rw [h', h] at hk; cases hk
    | some k =>
      rw [h', h] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      rw [St.passesOnPtr_of_meta h', St.passesOnPtr_of_meta h, he]
      simp only [show Act.passesOnAt q.tags q.blk k' w = Act.passesOnAt q.tags q.blk k w from
        funext fun _ => Act.passesOnAt_congr hk w]

end

section
variable [Who]

/-- **`Act.admitsAt` for a pointer based on parameter `i` into block `b`**, in a form `simp` closes
on the activation entering builds (with the blocks' inequalities): the right `argmem` allows the
access, each shadow lets the access through its parameter pass as `Act.passesArg` asks, and each
`noalias` shadow is of another block, or parameter `i`'s with its ledger within
`NoAliasBits.based` (its block accessed only through the parameter: so far, and by this access).
It reads neither `written` nor the other ledgers. -/
def Act.admitsArgNA (i : Nat) (b : BlockId) (w : Bool) (a : Act) : Bool :=
  a.argmem.allows w &&
    a.params.all fun pr => !(i == pr.idx &&
      (pr.readnone || (pr.readonly && w) || (pr.writeonly && !w) || !pr.inits.isEmpty ||
        (pr.dead && w))) &&
      (!pr.noalias || b != pr.blk || (i == pr.idx && naWithin .based pr.na))

/-- **An access through parameter `i`'s pointer `p` passes the effect check in state `s` under exact
`noalias`** (a write when `w`), updating the top activation's ledgers (and noting a write): the
root flag is set (the check runs), the top activation `a` roots `p` (`p.tags = arg a.id i keep ::
T`, `T` the caller's roots), admits the access through that parameter (`Act.admitsArgNA`), and its
id is fresh; the outer activations let the access through `p`'s block with the roots `T` pass
unchanged or exempt the block (`StG.passesOnPtr` of the state without `a`: a `noalias` shadow of
another block passes). `ArgPassR` and `ArgNoteR`
with `noalias` parameters; an access through another parameter keeps it (`ArgNA.accessVia`). -/
def ArgNA (i : Nat) (w : Bool) (p : Ptr) (s : St) : Prop :=
  s.tagged = true ∧ ∃ a rest keep T, s.acts = a :: rest ∧ p.tags = .arg a.id i keep :: T ∧
    a.id ≠ 0 ∧ T.any (Root.ofAct a.id) = false ∧ rest.all (·.id != a.id) = true ∧
    a.admitsArgNA i p.blk w = true ∧ (s.setActs rest).passesOnPtr { p with tags := T } w = true

end

section
variable {w : Who}

/-- `NoAliasBits.based` is not "all three". -/
theorem NoAliasBits.based_bad : NoAliasBits.based.bad = false := rfl

/-- **Activation `a` admits an access through its own parameter `i`'s root**, whatever roots of
other activations the pointer carries: `Act.admitsArgNA` (as `Act.admitsWrite_of_own`). -/
theorem Act.admitsAt_of_own {a : Act} {T : List Root} (ha : a.id ≠ 0) {i : Nat}
    (hin : T.any (Root.isArg a.id i) = true)
    (honly : T.all (fun r => !r.ofAct a.id || r.isArg a.id i) = true) {b : BlockId} {w : Bool}
    (hp : a.admitsArgNA i b w = true) (k : BlockMeta) (x n : Nat) :
    a.admitsAt T b k x n w = true := by
  have hb : a.basedOn T = true := by
    obtain ⟨r, hr, hri⟩ := List.any_eq_true.mp hin
    have h0 : (a.id != 0) = true := by simp [ha]
    simp only [Act.basedOn, h0, Bool.true_and]
    exact List.any_eq_true.mpr ⟨r, hr, Root.ofAct_of_isArg hri⟩
  have hidx := Root.any_isArg_of_own hin honly
  simp only [Act.admitsArgNA, Bool.and_eq_true] at hp
  simp only [Act.admitsAt, Act.right, hb, ↓reduceIte, hp.1, Bool.true_or, Bool.true_and]
  refine List.all_eq_true.mpr fun pr hpr => ?_
  have h1 := List.all_eq_true.mp hp.2 pr hpr
  simp only [Bool.and_eq_true] at h1
  obtain ⟨h1, h2⟩ := h1
  by_cases hna : pr.noalias = true ∧ b = pr.blk
  · obtain ⟨hna, hb'⟩ := hna
    have h2' : (i == pr.idx) = true ∧ naWithin .based pr.na = true := by
      simpa [hna, hb'] using h2
    have h1' : ((i == pr.idx) && (pr.readnone || (pr.readonly && w) || (pr.writeonly && !w) ||
        !pr.inits.isEmpty || (pr.dead && w))) = false := by
      revert h1
      cases ((i == pr.idx) && (pr.readnone || (pr.readonly && w) || (pr.writeonly && !w) ||
        !pr.inits.isEmpty || (pr.dead && w))) <;> simp
    refine ParamShadow.admits_of_within (by rw [hidx]; exact h1') NoAliasBits.based_bad h2'.2
      ?_ x n
    rw [hidx, h2'.1]
    cases w <;> rfl
  · have : (pr.noalias && b == pr.blk) = false := by
      cases h : pr.noalias <;> simp_all
    simp only [ParamShadow.admits, this, Bool.not_false, Bool.true_or, Bool.and_true, hidx]
    simpa using h1

/-- A noted write changes nothing `Act.admitsArgNA` reads. -/
theorem Act.admitsArgNA_noteWrite (a : Act) (since : Nat → BlockId → Bool) (b' : BlockId)
    (k : BlockMeta) (x n i : Nat) (b : BlockId) (w : Bool) :
    (a.noteWrite since b' k x n).admitsArgNA i b w = a.admitsArgNA i b w := by
  unfold Act.noteWrite; split <;> rfl

/-- **An access through parameter `j` keeps the activation's verdict on parameter `i`**: the
ledgers it updates are those of parameter `j`'s block, whose `noalias` shadow is parameter `j`'s
(`Act.admitsArgNA j`); an access through the parameter keeps its ledger within
`NoAliasBits.based`. -/
theorem Act.admitsArgNA_naStep {a : Act} {T : List Root} {j : Nat}
    (hidx : ∀ k, T.any (Root.isArg a.id k) = (j == k)) {b' : BlockId} {w' : Bool}
    (h' : a.admitsArgNA j b' w' = true) {i : Nat} {b : BlockId} {w : Bool}
    (h : a.admitsArgNA i b w = true) (x n : Nat) :
    (a.naStep T b' x n w').admitsArgNA i b w = true := by
  simp only [Act.admitsArgNA, Bool.and_eq_true] at h h' ⊢
  refine ⟨h.1, ?_⟩
  simp only [Act.naStep, List.all_map]
  refine List.all_eq_true.mpr fun pr hpr => ?_
  have hi := List.all_eq_true.mp h.2 pr hpr
  have hj := List.all_eq_true.mp h'.2 pr hpr
  simp only [Function.comp_apply]
  by_cases hs : pr.noalias = true ∧ b' = pr.blk
  · obtain ⟨hna, hb'⟩ := hs
    have hj' : (j == pr.idx) = true ∧ naWithin .based pr.na = true := by
      simp only [Bool.and_eq_true] at hj; simpa [hna, hb'] using hj.2
    obtain ⟨na', h1, h2⟩ := naAccess_within (B := .based) NoAliasBits.based_bad
      (r := true) (o := false) (w := w') (by cases w' <;> rfl) x n hj'.2
    have hstep : pr.naStep a.id T b' x n w' = { pr with na := na' } := by
      simp [ParamShadow.naStep, hna, hb', hidx, hj'.1, h1]
    rw [hstep]
    simp only [Bool.and_eq_true] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have := hi.2
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, Bool.and_eq_true] at this ⊢
    rcases this with (h3 | h3) | h3
    · exact Or.inl (Or.inl h3)
    · exact Or.inl (Or.inr h3)
    · exact Or.inr ⟨h3.1, h2⟩
  · have : pr.naStep a.id T b' x n w' = pr := by
      unfold ParamShadow.naStep
      have : (pr.noalias && b' == pr.blk) = false := by cases h : pr.noalias <;> simp_all
      simp [this]
    rw [this]; exact hi

@[simp] theorem St.active_accessVia (s : St) (ρ : Env) (lvl n : Nat) (w : Bool) :
    (s.accessVia ρ lvl n w).active = s.active := by
  unfold StG.accessVia StG.accessAt; split
  · split <;> rfl
  · rfl

@[simp] theorem St.tagged_accessVia (s : St) (ρ : Env) (lvl n : Nat) (w : Bool) :
    (s.accessVia ρ lvl n w).tagged = s.tagged := by
  unfold StG.accessVia StG.accessAt; split
  · split <;> rfl
  · rfl

@[simp] theorem St.nextAct_accessVia (s : St) (ρ : Env) (lvl n : Nat) (w : Bool) :
    (s.accessVia ρ lvl n w).nextAct = s.nextAct := by
  unfold StG.accessVia StG.accessAt; split
  · split <;> rfl
  · rfl

/-- **An access through the top activation `a`'s root of parameter `i`, which `a` admits**
(`Act.admitsAt`, at every block metadata), the outer activations `s₀.acts` letting the access with
the caller's roots `q.tags` pass unchanged (`StG.passesOnPtr`), their ids not `a`'s, and `q`'s block
of the same kind in both states: admitted. The form for a top activation `Act.admitsArgNA` does not
describe, such as two `noalias` parameters on one block. -/
theorem St.admitsPtr_top {s₀ s : St} {a : Act} (hs : s.acts = a :: s₀.acts) {q : Ptr}
    {w : Bool} (h₀ : s₀.passesOnPtr q w = true) (hfresh : s₀.acts.all (·.id != a.id) = true)
    {i : Nat} {keep : Keep} {p : Ptr} {n : Nat}
    (hp : ∀ k, a.admitsAt p.tags p.blk k p.off.toNat n w = true) (hpb : p.blk = q.blk)
    (hpt : p.tags = .arg a.id i keep :: q.tags)
    (hm : (s.mem.meta? q.blk).map (·.kind) = (s₀.mem.meta? q.blk).map (·.kind))
    (hen : s.errnoAt p.blk = false := by errno_free) :
    s.admitsPtr p n w = true := by
  have hsub : ∀ c ∈ s₀.acts, c ∈ s.acts := fun c hc => hs ▸ List.mem_cons_of_mem a hc
  have hl₀ := St.live_of_passesOnPtr h₀
  have hlive : p.tags.all (Root.live s.acts) = true := by
    rw [hpt]
    simp only [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, List.all_eq_true.mpr fun r hr =>
      Root.live_mono hsub (List.all_eq_true.mp hl₀ r hr)⟩
    simp only [Root.live, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    exact Or.inr ⟨a, hs ▸ List.mem_cons_self, rfl⟩
  cases hk₀ : s₀.mem.meta? q.blk with
  | none =>
    have hk : s.mem.meta? p.blk = none := by rw [hpb]; exact Mem.meta?_none_of_kind hk₀ hm
    simp [StG.admitsPtr, hk, hlive, hen]
  | some k₀ =>
    obtain ⟨k, hk, hkk⟩ := Mem.meta?_some_of_kind hk₀ hm
    rw [St.passesOnPtr_of_meta hk₀] at h₀
    simp only [Bool.and_eq_true] at h₀
    have hk' : s.mem.meta? p.blk = some k := by rw [hpb]; exact hk
    simp only [StG.admitsPtr, hk', hlive, hen, Bool.not_false, Bool.true_and]
    rw [hs, List.all_cons, Bool.and_eq_true]
    refine ⟨hp k, List.all_eq_true.mpr fun c hc => ?_⟩
    have hne : c.id ≠ a.id := by simpa using List.all_eq_true.mp hfresh c hc
    have hc' := List.all_eq_true.mp h₀.2 c hc
    rw [← Act.passesOnAt_cons_foreign hne i keep, ← hpt, ← Act.passesOnAt_congr hkk, ← hpb]
      at hc'
    exact Act.admitsAt_of_passesOnAt hc' _ _

/-- **Entering a rooted activation `a` above `s₀`, under exact `noalias`**: the access through the
body's pointer `p` (parameter `i`'s root on `q`'s) is admitted in the new state when `a` admits it
through its parameter (`Act.admitsArgNA`) and the access through `q` passes `s₀`
(`StG.passesOnPtr`), as `St.passesPtr_enter`. -/
theorem St.admitsPtr_enter {s₀ s : St} {a : Act} (hs : s.acts = a :: s₀.acts) {q : Ptr}
    {w : Bool} (h₀ : s₀.passesOnPtr q w = true) (hT : q.tags.any (Root.ofAct a.id) = false)
    (ha : a.id ≠ 0) (hfresh : s₀.acts.all (·.id != a.id) = true) {i : Nat} {keep : Keep}
    {p : Ptr} (hp : a.admitsArgNA i p.blk w = true) (hpb : p.blk = q.blk)
    (hpt : p.tags = .arg a.id i keep :: q.tags)
    (hm : (s.mem.meta? q.blk).map (·.kind) = (s₀.mem.meta? q.blk).map (·.kind)) (n : Nat)
    (hen : s.errnoAt p.blk = false := by errno_free) :
    s.admitsPtr p n w = true := by
  have hin : p.tags.any (Root.isArg a.id i) = true := by rw [hpt]; simp [Root.isArg]
  have honly : p.tags.all (fun r => !r.ofAct a.id || r.isArg a.id i) = true := by
    rw [hpt]
    refine List.all_eq_true.mpr fun r hr => ?_
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [Root.isArg]
    · have := List.any_eq_false.mp hT r hr
      simp [this]
  exact St.admitsPtr_top hs h₀ hfresh (fun k => Act.admitsAt_of_own ha hin honly hp k _ _) hpb
    hpt hm hen

/-- An access through a pointer with `p`'s block and roots is admitted. -/
theorem ArgNA.admitsPtr {i : Nat} {w : Bool} {p : Ptr} {s : St} (h : ArgNA i w p s) {q : Ptr}
    (hq : q.tags = p.tags) (hb : q.blk = p.blk) (n : Nat) (hen : s.errnoAt q.blk = false := by
        errno_free) :
    s.admitsPtr q n w = true := by
  obtain ⟨-, a, rest, keep, T, hs, hp, ha, hT, hid, hpa, hr⟩ := h
  exact St.admitsPtr_enter (s₀ := s.setActs rest) (q := { p with tags := T }) hs hr hT ha hid
    (p := q) (by rw [hb]; exact hpa) hb (hq.trans hp) rfl n hen

/-- **The VC of an access through a local holding `p` moved by an offset** (same block and roots):
`EffectNA`, for any size. -/
theorem ArgNA.effectNA {i : Nat} {w : Bool} {p : Ptr} {s : St} (h : ArgNA i w p s) {ρ : Env}
    {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p.tags)
    (hb : q.blk = p.blk) (n : Nat) (hen : s.errnoAt q.blk = false := by errno_free) : EffectNA ρ lvl
        n s w :=
  ⟨St.accessFree_of_tagged h.1, q, hρ, h.admitsPtr hq hb n hen⟩

/-- **The activations after an access that the outer ones let pass** (`StG.passesOnPtr` of the state
without the top activation, any roots `T`): only the top activation changes, its ledgers updated
(`Act.naStep`) and, for a write, the bytes noted. -/
theorem St.accessAt_rest {s : St} {a : Act} {rest : List Act} (hs : s.acts = a :: rest)
    {q : Ptr} {T : List Root} {w : Bool}
    (hr : (s.setActs rest).passesOnPtr { q with tags := T } w = true) (n : Nat) :
    (s.accessAt q n w).acts = (match s.mem.meta? q.blk with
      | some k =>
        if w then (a.naStep q.tags q.blk q.off.toNat n w).noteWrite Mem.since q.blk k q.off.toNat n
        else a.naStep q.tags q.blk q.off.toNat n w
      | none => a) :: rest := by
  unfold StG.accessAt
  cases hk : s.mem.meta? q.blk with
  | none => simp only [hs]
  | some k =>
    rw [St.passesOnPtr_of_meta (s := s.setActs rest) (q := { q with tags := T }) (k := k)
      (by exact hk)] at hr
    simp only [Bool.and_eq_true, St.acts_setActs] at hr
    have h1 : rest.map (Act.naStep q.tags q.blk q.off.toNat n w) = rest :=
      (List.map_congr_left fun c hc =>
        Act.naStep_of_passesOnAt (List.all_eq_true.mp hr.2 c hc) _ _ _ _).trans (List.map_id _)
    cases w
    · simp only [St.acts_setActs, hs, List.map_cons, h1, Bool.false_eq_true, ↓reduceIte]
    · have h2 : rest.map (Act.noteWrite Mem.since q.blk k q.off.toNat n) = rest :=
        (List.map_congr_left fun c hc =>
          Act.noteWrite_of_passesOnAt (List.all_eq_true.mp hr.2 c hc) _ _).trans (List.map_id _)
      simp only [St.acts_setActs, hs, List.map_cons, h1, h2, ↓reduceIte]

/-- **An access through parameter `j`'s pointer changes the top activation alone**, for the
facts the body carries about the outer ones (`InCallWR.of_acts_tail`). -/
theorem ArgNA.accessVia_tail {j : Nat} {w : Bool} {p : Ptr} {s : St} (h : ArgNA j w p s)
    {ρ : Env} {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (hb : q.blk = p.blk)
    (n : Nat) : (s.accessVia ρ lvl n w).acts.tail = s.acts.tail := by
  obtain ⟨-, a, rest, keep, T, hs, -, -, -, -, -, hr⟩ := h
  have hr' : (s.setActs rest).passesOnPtr { q with tags := T } w = true := by
    rw [St.passesOnPtr_of_blk_tags _ (q' := { q with tags := T }) (q := { p with tags := T }) hb
      rfl]
    exact hr
  simp only [StG.accessVia, hρ, St.accessAt_rest hs hr' n, hs, List.tail_cons]

/-- **An access through parameter `j`'s pointer keeps `ArgNA` of every parameter**: it updates the
ledger of `j`'s block only, which stays within `NoAliasBits.based` (`Act.admitsArgNA_naStep`), and
notes a write (`Act.admitsArgNA_noteWrite`); the outer activations let it pass unchanged. -/
theorem ArgNA.accessVia {i : Nat} {w : Bool} {p : Ptr} {s : St} (h : ArgNA i w p s)
    {j : Nat} {w' : Bool} {p' : Ptr} (h' : ArgNA j w' p' s) {ρ : Env} {lvl : Nat} {q : Ptr}
    (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p'.tags) (hb : q.blk = p'.blk)
    (n : Nat) : ArgNA i w p (s.accessVia ρ lvl n w') := by
  obtain ⟨ht, a, rest, keep, T, hs, hp, ha, hT, hid, hpa, hr⟩ := h
  obtain ⟨-, a₁, rest₁, keep₁, T₁, hs₁, hp₁, -, hT₁, -, hpa₁, hr₁⟩ := h'
  rw [hs] at hs₁
  injection hs₁ with ha₁ hrest₁
  subst ha₁ hrest₁
  have hr₁' : (s.setActs rest).passesOnPtr { q with tags := T₁ } w' = true := by
    rw [St.passesOnPtr_of_blk_tags _ (q' := { q with tags := T₁ }) (q := { p' with tags := T₁ })
      hb rfl]
    exact hr₁
  have hacts := St.accessAt_rest hs hr₁' n
  have hidx : ∀ k, q.tags.any (Root.isArg a.id k) = (j == k) := by
    rw [hq, hp₁]
    refine Root.any_isArg_of_own (by simp [Root.isArg]) (List.all_eq_true.mpr fun r hr => ?_)
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [Root.isArg]
    · have := List.any_eq_false.mp hT₁ r hr
      simp [this]
  have hpa' : (a.naStep q.tags q.blk q.off.toNat n w').admitsArgNA i p.blk w = true :=
    Act.admitsArgNA_naStep hidx (by rw [hb]; exact hpa₁) hpa _ _
  obtain ⟨a', hacts', hid', hpa''⟩ : ∃ a', (s.accessAt q n w').acts = a' :: rest ∧
      a'.id = a.id ∧ a'.admitsArgNA i p.blk w = true := by
    rw [hacts]
    refine ⟨_, rfl, ?_, ?_⟩
    · split
      · split <;> simp
      · rfl
    · split
      · split
        · rw [Act.admitsArgNA_noteWrite]; exact hpa'
        · exact hpa'
      · exact hpa
  refine ⟨by simpa using ht, ?_⟩
  simp only [StG.accessVia, hρ]
  refine ⟨a', rest, keep, T, hacts', by rw [hid']; exact hp, by rw [hid']; exact ha,
    by rw [hid']; exact hT, by rw [hid']; exact hid, hpa'', ?_⟩
  rw [St.passesOnPtr_congr (s := s.setActs rest) (s' := (s.accessAt q n w').setActs rest)
    (q := { p with tags := T }) rfl (by simp)]
  exact hr

/-- `ArgNA` reads the activations, the root flag and the kind of `p`'s block: a store keeps it. -/
theorem ArgNA.congr {i : Nat} {w : Bool} {p : Ptr} {s s' : St} (h : ArgNA i w p s)
    (he : s'.acts = s.acts) (ht : s'.tagged = s.tagged)
    (hk : (s'.mem.meta? p.blk).map (·.kind) = (s.mem.meta? p.blk).map (·.kind)) :
    ArgNA i w p s' := by
  obtain ⟨htg, a, rest, keep, T, hs, hp, ha, hT, hid, hpa, hr⟩ := h
  refine ⟨ht.trans htg, a, rest, keep, T, he.trans hs, hp, ha, hT, hid, hpa, ?_⟩
  rw [St.passesOnPtr_congr (s := s.setActs rest) (s' := s'.setActs rest) (q := { p with tags := T })
    rfl (by exact hk)]
  exact hr

end

/-! ### Accesses a ledger refuses: UB

The UB side of the ledger, for refutations (a call that breaks a `noalias` parameter): an access
that leaves a byte of a live `noalias` parameter's block modified and accessed both through the
parameter and not is UB, whatever the other checks (`checkEffect_ub_of_naRefuses`). -/

section
variable [Who]

/-- **Shadow `pr` of activation `aid` refuses an access by its ledger**: a `noalias` shadow of
block `b` whose ledger would leave a byte of `[x, x + n)` modified and accessed both through the
parameter and not (`naAccess` is `none`; `naAccess_isSome_iff`). The access is UB
(`checkEffect_ub_of_naRefuses`), LangRef's `noalias` (`LangRef c46feed:1511-1520`). -/
def ParamShadow.naRefuses (aid : Nat) (T : List Root) (b : BlockId) (x n : Nat) (w : Bool)
    (pr : ParamShadow) : Bool :=
  pr.noalias && b == pr.blk &&
    (naAccess (T.any (Root.isArg aid pr.idx)) (!T.any (Root.isArg aid pr.idx)) w x n pr.na).isNone

end

section
variable {w : Who}

/-- A shadow whose ledger refuses the access makes it fail, whatever its other checks say. -/
theorem ParamShadow.access_error_of_naRefuses {aid : Nat} {T : List Root} {b : BlockId}
    {x n : Nat} {w : Bool} {pr : ParamShadow} (h : pr.naRefuses aid T b x n w = true) (mk : Bool) :
    ∃ e, pr.access (T.any (Root.isArg aid pr.idx)) (!T.any (Root.isArg aid pr.idx)) b x n w mk =
      .error e := by
  unfold ParamShadow.naRefuses at h
  generalize T.any (Root.isArg aid pr.idx) = r at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨hna, hb⟩, hacc⟩ := h
  cases r <;> cases hrn : pr.readnone <;> cases hro : pr.readonly <;> cases w <;> cases mk <;>
    rcases hin : pr.inits with _ | ⟨_, _⟩ <;>
    simp_all [ParamShadow.access, ParamShadow.deadMark] <;> exact ⟨_, rfl⟩

/-- Shadows one of which refuses the access by its ledger: the access fails. -/
theorem ParamShadow.accessAll_error_of_naRefuses (aid : Nat) (blk : BlockId) (T : List Root)
    (x n : Nat) (w mk : Bool) : ∀ prs : List ParamShadow,
      prs.any (ParamShadow.naRefuses aid T blk x n w) = true →
      ∃ e, ParamShadow.accessAll aid blk [T] x n w mk prs = .error e
  | [], hb => by simp at hb
  | pr :: prs, hb => by
    by_cases hpr : pr.naRefuses aid T blk x n w = true
    · obtain ⟨e, he⟩ := ParamShadow.access_error_of_naRefuses hpr mk
      refine ⟨e, ?_⟩
      simp only [ParamShadow.accessAll, List.any_cons, List.any_nil, Bool.or_false, he]; rfl
    · have hb' : prs.any (ParamShadow.naRefuses aid T blk x n w) = true := by
        simp only [List.any_cons, Bool.or_eq_true] at hb; simp_all
      obtain ⟨e, he⟩ := ParamShadow.accessAll_error_of_naRefuses aid blk T x n w mk prs hb'
      cases hacc : pr.access (T.any (Root.isArg aid pr.idx)) (!T.any (Root.isArg aid pr.idx)) blk x
          n w mk with
      | error e' =>
        refine ⟨e', ?_⟩
        simp only [ParamShadow.accessAll, List.any_cons, List.any_nil, Bool.or_false, hacc]; rfl
      | ok r =>
        obtain ⟨pr', p1⟩ := r
        refine ⟨e, ?_⟩
        simp only [ParamShadow.accessAll, List.any_cons, List.any_nil, Bool.or_false, hacc, he]; rfl

/-- An activation one of whose ledgers refuses the access makes `Act.accessAll` fail, wherever it
is among the live activations. -/
theorem Act.accessAll_error_of_naRefuses (blk : BlockId) (T : List Root) (x n : Nat)
    (w mk : Bool) : ∀ as : List Act, ∀ c ∈ as,
      c.params.any (ParamShadow.naRefuses c.id T blk x n w) = true →
      ∃ e, Act.accessAll blk [T] x n w mk as = .error e
  | [], c, hc, _ => by simp at hc
  | a :: as, c, hc, hb => by
    rcases List.mem_cons.mp hc with rfl | hc'
    · obtain ⟨e, he⟩ :=
        ParamShadow.accessAll_error_of_naRefuses c.id blk T x n w mk c.params hb
      refine ⟨e, ?_⟩
      rcases c with ⟨mem, argmem, nofree, nocb, mark, id, params, written, ia, er, ns⟩
      simp only at he hb
      cases params with
      | nil => simp at hb
      | cons pr prs =>
        simp only [Act.accessAll, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, he]; rfl
    · obtain ⟨e, he⟩ := Act.accessAll_error_of_naRefuses blk T x n w mk as c hc' hb
      rcases a with ⟨mem, argmem, nofree, nocb, mark, id, params, written, ia, er, ns⟩
      cases params with
      | nil => exact ⟨e, by simp only [Act.accessAll, List.isEmpty_nil, ↓reduceIte, he]; rfl⟩
      | cons pr prs =>
        cases hpa : ParamShadow.accessAll id blk [T] x n w mk (pr :: prs) with
        | error e' =>
          exact ⟨e', by
            simp only [Act.accessAll, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hpa]
            rfl⟩
        | ok r =>
          obtain ⟨ps, p1⟩ := r
          exact ⟨e, by
            simp only [Act.accessAll, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hpa, he]
            rfl⟩

/-- **An access a live activation's `noalias` ledger refuses is UB**, the pointer's roots forbidding
nothing themselves; whatever the other checks say, the check fails. -/
theorem checkEffect_ub_of_naRefuses {s : St} (hA : s.accessFree = false) {q : Ptr}
    (hlive : q.tags.all (Root.live s.acts) = true) {k : BlockMeta}
    (hk : s.mem.meta? q.blk = some k) (hen : s.errnoAt q.blk = false) (n : Nat) (w : Bool) (o : Orc)
        {c : Act} (hc : c ∈ s.acts)
    (hb : c.params.any (ParamShadow.naRefuses c.id q.tags q.blk q.off.toNat n w) = true) :
    ∃ why, (checkEffect (.val q) n w).run o s = .ret [] (.error (.ub why), s) := by
  have hroots : [q.tags].findSome? (rootsForbid s.acts · q.off.toNat n w) = none := by
    simp [rootsForbid_of_live hlive]
  have hcheck : ∃ e, accessCheck s q.blk q.off.toNat [q.tags] n w true = .error e := by
    rw [accessCheck_of_not_errno hen]
    unfold accessCheckIn
    simp only [St.liveActsFor_eq, hroots, hk, HeapReg.recsOf_mem, HeapReg.since_mem]
    by_cases hf : (s.acts.any fun a' => [q.tags].any fun T =>
        a'.forbids Mem.since (a'.basedOn T) q.blk k w) = true
    · simp only [hf, ↓reduceIte]; exact ⟨_, rfl⟩
    · have hq : s.acts.all (·.quiet) = false := by
        have : c.quiet = false := by
          cases hpa : c.params with
          | nil => simp [hpa] at hb
          | cons _ _ => simp [Act.quiet, hpa]
        exact List.all_eq_false.mpr ⟨c, hc, by simp [this]⟩
      simp only [hf, hq, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨e, he⟩ :=
        Act.accessAll_error_of_naRefuses q.blk q.tags q.off.toNat n w true s.acts c hc hb
      rw [he]
      exact ⟨e, rfl⟩
  obtain ⟨e, he⟩ := hcheck
  have hv : accessVerdict s q n w true = .error e := by
    unfold accessVerdict accessVerdictIn; rw [St.rootSets_of_live hlive]; simp [he, bind, Except.bind]
  refine ⟨e, ?_⟩
  unfold checkEffect
  rw [M.run_get_bind]
  simp only [hA, Bool.false_eq_true, ↓reduceIte, hv]
  rfl

/-- **What makes the effect check of an access of `n` bytes through local `lvl` UB by a ledger**
(a write when `w`): the check runs, the pointer's roots forbid nothing themselves, its block exists,
and a live activation's `noalias` ledger refuses the access (`ParamShadow.naRefuses`). -/
def EffectNAUB (ρ : Env) (lvl n : Nat) (s : St) (w : Bool) : Prop :=
  s.accessFree = false ∧ ∃ q : Ptr, ρ[lvl]? = some (.ptr (.val q)) ∧
    q.tags.all (Root.live s.acts) = true ∧ (s.mem.meta? q.blk).isSome = true ∧
    s.errnoAt q.blk = false ∧
    ∃ c ∈ s.acts, c.params.any (ParamShadow.naRefuses c.id q.tags q.blk q.off.toNat n w) = true

/-- **The effect check of a `store` that a `noalias` ledger refuses** (`EffectNAUB`; a volatile one
in the module's memory, `StG.volatileReaches`): UB, the outcome postcondition at some reason and the
state unchanged. Not a `vcgen` spec: a refutation
applies it at the store that breaks the parameter. -/
theorem Spec.checkInstEffect_store_naUB (ρ : Env) (t : Ty) (v : Opd) (lvl al : Nat) (vol : Bool)
    (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.store t v (.loc lvl) al vol))
      (fun _ s h => EffectNAUB ρ lvl t.storeSize s true ∧
        (vol = true → ∀ q, ρ[lvl]? = some (.ptr (.val q)) →
          s.volatileReaches (.val q) t.storeSize = true) ∧ ∀ why, E.1 (.ub why) s h) Q E :=
  ⟨fun o s h hp => by
    obtain ⟨⟨hA, q, hρ, hl, hk, hen, c, hc, hb⟩, hv, hE⟩ := hp
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨why, hr⟩ := checkEffect_ub_of_naRefuses hA hl hk hen t.storeSize true o hc hb
    cases vol
    · simp only [checkInstEffect]
      rw [M.wp_get_bind]
      simp only [hA, Bool.false_eq_true, ↓reduceIte, Opd.eval, hρ, pure_bind, Val.asPtr_ptr,
        PPtr.resolveR_val]
      exact (M.wp_of_run_error (checkWrite_run_error hr) Q E h).symm ▸ hE why
    · -- A volatile store in the module's memory: UB on an unmarked `initializes` byte, else the
      -- plain store's UB.
      simp only [checkInstEffect]
      rw [M.wp_get_bind]
      simp only [hA, Bool.false_eq_true, ↓reduceIte, Opd.eval, hρ, pure_bind, Val.asPtr_ptr,
        PPtr.resolveR_val]
      rw [M.wp_get_bind]
      simp only [hv rfl q hρ, ↓reduceIte]
      cases hz : s.unmarkedInits (.val q) t.storeSize with
      | none =>
        exact (M.wp_of_run_error ((checkAtomicWrite_run_of_none hz).trans
          (checkWrite_run_error hr)) Q E h).symm ▸ hE why
      | some _ =>
        exact (M.wp_of_run_error (checkAtomicWrite_run_of_some hz) Q E h).symm ▸ hE _⟩

end

end LLVM2Lean.IR
