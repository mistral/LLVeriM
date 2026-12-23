import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Own.Ret
import LLVM2Lean.IR.Own.Call
import LLVM2Lean.IR.Own.BodyAlloca
import LLVM2Lean.IR.Own.WriterPair
import LLVM2Lean.IR.Own.InitGlobals

/-!
# Global operands and call-site attribute checks, for the walk

**A global's address** (`@g`, `Const.eval (.global g)`): the pointer the address table holds for
`g` (`Spec.const_global`), reading the state and keeping it. Its whole-state specification is a
`∀` over the table's entry, with the `none` branch an `illFormed` error, so `llvm_lvcgen` takes it
through a local specification at the caller's state fact (`ltripleL_const_global`, passed in
`specs […]`): a fact `Φ` on the state that names the entry (`Φ s → s.addrs.globals[g]? = some p`)
gives the pointer `p`, keeps `Φ` and any owned frame, and never fails. `initModule` fills the table
once and no instruction changes it; which block `p` points into, and what that block holds, are the
caller's facts (for a constant, its kind `.const` and its bytes owned, read-only:
`Mem.allocGlobal` marks the block so).

**A constant `getelementptr`** (`getelementptr inbounds nuw (i8, ptr @g, i64 16)`, Clang's `-O1`
form of a fixed offset into a global): `Spec.const_gep` is the `wp` of the base's evaluation, the
indices' and the `gep`, which the walk takes apart (`Spec.constEvalList_nil`, `_cons`,
`Spec.asIdx_int`), the `gep` itself by `Spec.gep_val64` (`IR/Own/Arr.lean`) with its `Room` VC.

**The checks at a call site and at a return**, beyond the ones `IR/Own/CallBody.lean` lifts (the
`plain` and `range` integer checks, the arguments that end nothing after the call):
* a pointer result under `ptrChecked` sources (a callee's `nonnull` return, the call site's):
  `Spec.checkAttrsAll_ptrArgs`, with `PtrArgsOK` the VC, as a pointer argument's
  `Spec.checkArg_ptrArgs`;
* a function's own pointer result under `ptrOK` attributes (`nonnull`): `Spec.checkAttrs_ptr`,
  with `PtrArgOK` the VC;
* a defined integer result under `range` sources whose condition the walk should not decide
  itself (a source that is a lookup in a large module, the value symbolic): the local
  specification `ltripleL_checkAttrsAll_int_val`, its condition given whole (`ha`), keeping a fact
  `Φ` on the state.

The call-level lifts of a callee's specification are in `IR/Own/Call.lean`
(`ltripleL_call_of_spec`) and `IR/Own/CallBody.lean` (`ltripleL_call_keepTo`).

These lifts sit in this module, not in `IR/Own/VCGen.lean`'s list, so that only the proofs that
import it try them.

**What a program owns of its globals at the start** (`InitGlobals`, `IR/Own/InitGlobals.lean`):
the state `initModule` leaves gives the access guards of each global's block
(`InitGlobals.accessOK_read`, `InitGlobals.accessOK_write`), its initial bytes owned in full
(`InitGlobals.ownArr`, `InitGlobals.ownSlotI` for an integer) or its cells whatever they hold
(`InitGlobals.ownOut`), and two globals' bytes owned apart (`own_sep_globalArr`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

attribute [lspec_pres] Spec.const_gep Spec.constEvalList_nil Spec.constEvalList_cons
  Spec.asIdx_int Spec.checkAttrsAll_ptrArgs Spec.checkAttrs_ptr

section
variable {w : Who}

/-- A global's address leaves the memory alone. -/
theorem memPres_const_global (g : Nat) : MemPres stL (Const.eval (.global g) : M Val) := by
  rw [Const.eval_global]
  mem_pres
  · exact Fixes.bind Fixes.get' fun _ => Fixes.pure' _
  · exact Fixes.throw' _

/-- **A global's address, as a whole-state triple at a fact naming it**: from a state of `Φ`, whose
table holds `p` for `g`, `@g` evaluates to `p`, the state unchanged; never an error. -/
theorem triple_const_global (g : Nat) (p : Ptr) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → s.addrs.globals[g]? = some p) (D : DivPost Event) :
    Triple (Const.eval (.global g) : M Val) (fun _ s _ => Φ s)
      (fun v _ s _ => v = .ptr (.val p) ∧ Φ s) (fun _ _ _ => False, D) :=
  ⟨fun o s h hs => (Spec.const_global (g := g)
    (Q := fun (v : Val) (_ : Orc) (s' : St) (_ : List Event) => v = .ptr (.val p) ∧ Φ s')
    (E := ((fun _ _ _ => False), D))).le_wp o s h (by
      rw [meet_apply_3]
      exact ⟨fun q hq => ⟨by rw [hΦ s hs] at hq; cases hq; rfl, hs⟩,
        fun hn => by rw [hΦ s hs] at hn; cases hn⟩)⟩

/-- **A global's address, for the walk** (`llvm_lvcgen … specs [ltripleL_const_global g p Φ hΦ]`):
from a fact `Φ` on the state that names the table's entry of `g`, `@g` evaluates to `p`, `Φ` and
any owned frame `F` kept; never fails. -/
theorem ltripleL_const_global (g : Nat) (p : Ptr) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → s.addrs.globals[g]? = some p) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (Const.eval (.global g) : M Val) (fun _ s _ r => Φ s ∧ F r)
      (fun v _ s _ r => (v = .ptr (.val p) ∧ Φ s) ∧ F r) QE D :=
  (LTriple.ofPres (memPres_const_global g) (triple_const_global g p Φ hΦ D) F).conseq
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h.1.elim)

/-- **A call result under `range` sources, for the walk, its condition given**
(`Spec.checkAttrsAll_int_val` as a local specification, `ha` proved beforehand): a defined integer
in every source's range passes unchanged; a fact `Φ` on the state and any owned frame pass. For a
condition the walk should not decide itself (a source looked up in a large module, a symbolic
value); the table's `Spec.checkAttrsAll_int_val` leaves the same condition as a VC. -/
theorem ltripleL_checkAttrsAll_int_val (what : String) (as : List ParamAttrs) {wd : Nat}
    (x : BitVec wd)
    (ha : as.all (fun a => ({ a with range := none } : ParamAttrs).plain &&
      a.range.all (fun r => inRange x r.1 r.2)) = true) (Φ : St → Prop) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    {pend : Bool} :
    LTriple stL (checkAttrsAll what as {} (.int wd (.val x)) pend : M Val)
      (fun _ s _ r => Φ s ∧ F r)
      (fun v _ s _ r => (v = .int wd (.val x) ∧ Φ s) ∧ F r) QE D := by
  rw [checkAttrsAll_int_val_eq what x ha]
  exact LTriple.ret fun _ _ _ _ h => ⟨⟨rfl, h.1⟩, h.2⟩

end

/-- **Two full owners of distinct global blocks own their separating conjunction**: combines
`own (ownArr (globalPtr i) Perm.full bs₁)` and `own (ownArr (globalPtr j) Perm.full bs₂)` when
`i ≠ j`. -/
theorem own_sep_globalArr {m : Mem} {i j : Nat} {bs₁ bs₂ : List Byte} (hne : i ≠ j)
    (h₁ : own (ownArr (globalPtr i) Perm.full bs₁) m)
    (h₂ : own (ownArr (globalPtr j) Perm.full bs₂) m) :
    own (ownArr (globalPtr i) Perm.full bs₁ ∗ ownArr (globalPtr j) Perm.full bs₂) m := by
  classical
  exact own_sep_blockPt (by show i + 1 ≠ j + 1; omega)
    (fun l hl₁ hl₂ => by
      have h1 : l.1 = i + 1 := hl₁.1
      have h2 : l.1 = j + 1 := hl₂.1
      exact hne (Nat.succ.inj (h1.symm.trans h2))) h₁ h₂

end LLVM2Lean.IR.Own

/-! ## What the state after `initModule` owns of the globals -/

namespace LLVM2Lean.IR.InitGlobals

open LLVM2Lean FVM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

theorem activeOK {m : Module} {s : St} (h : InitGlobals m s) : LLVM2Lean.IR.activeOK m s := by
  simp [LLVM2Lean.IR.activeOK, h.active]

theorem globalPtr_table {m : Module} {s : St} (h : InitGlobals m s) (i : Nat)
    (hi : i < m.globals.size) : s.addrs.globals[i]? = some (globalPtr i) :=
  h.globals_addrs i hi

/-- The read guard of a global's block, for an access within its size and alignment
(`AccessOK.of_meta`). -/
theorem accessOK_read {m : Module} {s : St} (h : InitGlobals m s) (i : Nat)
    (hi : i < m.globals.size) {sz a : Nat}
    (hsz : sz ≤ m.globals[i].ty.allocSize)
    (ha : 0 < m.globals[i].blockAlign ∧ m.globals[i].blockAlign % a = 0) :
    AccessOK (globOf s.mem) (globalPtr i) sz a .read := by
  obtain ⟨k, hk, hgm⟩ := h.global_meta i hi
  exact AccessOK.of_meta (Nat.succ_ne_zero i) hk hgm.hidden (fun hw => nomatch hw)
    (by simp [hgm.size, hsz]) (hgm.align ▸ ha.1) (hgm.align ▸ ha.2) (Nat.zero_mod a)

/-- The write guard of a mutable global's block, for an access within its size and alignment
(`AccessOK.of_meta`). -/
theorem accessOK_write {m : Module} {s : St} (h : InitGlobals m s) (i : Nat)
    (hi : i < m.globals.size) (hmut : m.globals[i].isConst = false) {sz a : Nat}
    (hsz : sz ≤ m.globals[i].ty.allocSize)
    (ha : 0 < m.globals[i].blockAlign ∧ m.globals[i].blockAlign % a = 0) :
    AccessOK (globOf s.mem) (globalPtr i) sz a .write := by
  obtain ⟨k, hk, hgm⟩ := h.global_meta i hi
  exact AccessOK.of_meta (Nat.succ_ne_zero i) hk hgm.hidden
    (fun _ => by simp [BlockMeta.readOnly, hgm.kind, hmut]) (by simp [hgm.size, hsz])
    (hgm.align ▸ ha.1) (hgm.align ▸ ha.2) (Nat.zero_mod a)

/-- **An initialised global's bytes, owned in full as `ownArr`**: from `InitGlobals m s`, any
global `i` whose `globalInitBytes` is `some bs` owns `ownArr (globalPtr i) Perm.full bs`. -/
theorem ownArr {m : Module} {s : St} (h : InitGlobals m s) (i : Nat)
    (hi : i < m.globals.size) {bs : List Byte}
    (hbs : globalInitBytes m m.globals[i] = some bs) :
    own (Own.ownArr (globalPtr i) Perm.full bs) s.mem := by
  obtain ⟨k, hk, hgm⟩ := h.global_meta i hi
  have hlen : bs.length = m.globals[i].ty.allocSize := by
    unfold globalInitBytes at hbs
    cases hinit : m.globals[i].init with
    | none => simp [hinit] at hbs
    | some c =>
      simp only [hinit, Option.map_eq_some_iff] at hbs
      obtain ⟨v, _, rfl⟩ := hbs
      exact length_encodeInit v (Ty.storeSize_le_allocSize _)
  refine own_ownArr (q := globalPtr i) (k := k) hk hgm.live
    (by simp [hlen, hgm.size]) fun j hj => ?_
  simpa [globalPtr] using h.global_bytes i hi bs hbs j hj

/-- **An initialised integer global, owned as `slotI`**: when global `i` has initial bytes
`intBytes wd [x]` (for example `@x = global i32 0`), `InitGlobals m s` owns
`slotI wd (globalPtr i) x`. -/
theorem ownSlotI {m : Module} {s : St} (h : InitGlobals m s) (i : Nat)
    (hi : i < m.globals.size) {wd : Nat} {x : BitVec wd}
    (hbs : globalInitBytes m m.globals[i] = some (intBytes wd [x])) :
    own (slotI wd (globalPtr i) x) s.mem :=
  own_mono (fun _ hr => ⟨rfl, hr⟩) (h.ownArr i hi hbs)

/-- **Any global's cells, owned whatever they hold (`ownOut`)**: works even for uninitialised
globals (`g.init = none`). -/
theorem ownOut {m : Module} {s : St} (h : InitGlobals m s) (i : Nat)
    (hi : i < m.globals.size) :
    own (Own.ownOut (globalPtr i) m.globals[i].ty.allocSize
      fun l => s.mem.contents[l]?) s.mem := by
  obtain ⟨k, hk, hgm⟩ := h.global_meta i hi
  exact own_ownOut hk hgm.live (by simp [hgm.size])

end LLVM2Lean.IR.InitGlobals
