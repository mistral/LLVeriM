import LLVM2Lean.IR.Own.BodyAlloca
import LLVM2Lean.IR.Own.BodySlots
import LLVM2Lean.IR.Memory.Model.Sep
import LLVM2Lean.IR.Spec.MemModel.Ops

/-!
# Atomic accesses over owned memory

On one thread an atomic `load` or `store` reads and writes as the plain access (`Inst.exec` ignores
its ordering, docs: memory model and atomic orderings, "Atomic accesses on one thread"), so its
memory step is the plain one's and the plain local specifications apply to it. What differs is its
effect check, and `cmpxchg` and `atomicrmw` are one memory operation, `Mem.rmw`. This module gives
both over owned memory, as local triples:

* **the effect checks** (`checkInstEffect` at an atomic `load`, `store`, `cmpxchg`, `atomicrmw` or
  `fence`): first the `nosync` hook (`syncCheck`, which judges nothing: `nosync` is judged at the
  end of the step, `nosyncLate`, and the verdict asks its condition, `SyncOK`; a `cmpxchg` at both
  its orderings, `cmpxchgSync`), then off the fast path the access policy: an atomic load as a read; an atomic store as an atomic write, UB on an
  unmarked `initializes` byte (`checkAtomicWrite`, the policy's `atomicWrite` request); an
  `atomicrmw` as its read (nothing masked, no unmarked `initializes` byte) then its write
  (`checkAtomicRmw`); a `cmpxchg` as its read alone (`checkRmw`), its write judged after its memory
  operation when it succeeded (`checkCasWrite`: nothing on the fast path, `checkCasWrite_run_free`,
  `body_checkCasWriteKeep`). The verdict is `AtomAt Ψ s ρ i` (`SyncOK`, `AtomPass`; any other
  instruction has the plain access's verdict `PolAt`, so one specification keyed on any check
  serves plain accesses too), the step `ltripleL_checkInstEffect_atom`
  (`lspec_checkInstEffect_atom` for `llvm_lvcgen`), whose run answers `([], none)` and leaves the
  policy state the verdict gives; never UB under it.
  Verdicts: on the fast path every one is the state unchanged (`atomPass_fast`, `atomAt_fast`,
  `atomAt_plain_fast`); off it, an access every live activation lets pass has each
  (`atomPass_of_passesPtr`, `atomAt_of_passesPtr`, through `atomPass_store_of`, `atomPass_rmw_of`
  and `atomPass_cas_of`); an atomic store or read-modify-write on an unmarked `initializes` byte
  has none (`atomPass_store_unmarked`, `atomPass_rmw_unmarked`, `atomPass_cas_unmarked`), so no
  proof can step over that UB or that refusal;
* **the read-modify-write** (`liftMem (·.rmw t q a u)`, what `Spec.exec_cmpxchg` and
  `Spec.exec_atomicrmw_int` leave): its guarded locality over the cells of a larger owner
  (`rmw_localG_sub`: the load's answer of the owned bytes, the update's answer on it and the block
  records (`Glob.fixedOf`) pinned by the guard, the written value's bytes after, or the cells as they
  were when the update writes nothing), inside an owned array (`ltripleL_rmw_ownArr`) and on element
  `i` of an owned `iw` array (`ltripleL_rmwInt_ownInts`, the element set when the update writes,
  `setOpt`);
* **the updates on integers**: `rmwIntUpd_int`, and a compare-exchange with its spurious failure
  `sp` (`cmpxchgUpd_int`: result `{ x, x = c ∧ ¬sp }`, `n` written exactly then), its cases
  `cmpxchgUpd_int_eq`, `cmpxchgUpd_int_ne`;
* **the body view's forms**: `body_checkInstEffect_atom`, `body_checkInstEffect_atomKeep` (no atom
  touched); on an `alloca` slot holding an integer (`slotI`), `body_rmwInt_slot`,
  `body_cmpxchgInt_slot` (a `weak` one's `sp` unified from the program when the walk matches the
  step) and, under the slots' facts off the fast path, `body_rmwInt32_slot_u`.

A `fence`'s memory step is nothing (`Spec.exec_fence`), an atomic load's and store's the plain
ones (`Spec.exec_load_atomic`, `Spec.exec_store_atomic`), all whole-state rewrites of the program
the body walk takes (`@[bwalk_spec]`, below). Not covered: `atomicrmw fadd`/`fsub` (their NaN
candidate's draw) and volatile atomics.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

/-! ## The read-modify-write over owned cells -/

/-- The cells after a read-modify-write at `r` that wrote `w`: the written value's bytes on the
accessed cells, `f` elsewhere; `f` when it wrote nothing. -/
def rmwCellsIn (t : Ty) (r : Ptr) (f : BlockId × Nat → Option Byte) :
    Option Val → BlockId × Nat → Option Byte
  | none => f
  | some x => fun l => if cellsIn r.blk r.off.toNat t.storeSize l then
      (encode t x)[l.2 - r.off.toNat]? else f l

section
variable {w : Who}

/-- **`rmw` over an owner of more cells**: the cells `S` of `r`'s block in full (values `f`),
`S` containing the accessed cells, and the block's record (alive) at any permission `q`. The
guard: the write's access rule (`AccessOK`), the read's bytes needing no refusal (`LoadOK`), and the
update's answer `(res, wv)` on the value read (`loadAns` of the owned bytes) and the block records. The result is `res`; the cells after hold
`rmwCellsIn`; `glob` is unchanged; no failure. The same operation's locality over exactly the
accessed cells is `MemInst.rmw_localG` (`IR/Concurrency/Rmw.lean`, at any permission when nothing
is written). -/
theorem rmw_localG_sub (t : Ty) (r : Ptr) (a : Nat) (u : Mem.RmwUpd) (ht : t.storable = true)
    (res : Val) (wv : Option Val) (hw : ∀ x, wv = some x → t.admits x = true)
    (S : BlockId × Nat → Prop) (hS : ∀ l, cellsIn r.blk r.off.toNat t.storeSize l → S l)
    (q : Perm) (f : BlockId × Nat → Option Byte) :
    LocalG Mem (Op.rmw t (.val r) a u)
      (fun g => AccessOK g r t.storeSize a .write ∧ LoadOK g t r f .alive ∧
        u g.fixedOf (loadAns g t r f .alive) = .ok (res, wv))
      (blockPt S Perm.full f r.blk q .alive)
      (fun _ => blockPt S Perm.full (rmwCellsIn t r f wv) r.blk q .alive)
      (fun v g g' => g' = g ∧ v = res) (fun _ => False) := by
  intro m b c hwf ⟨hG, hR, hu⟩ hj hb
  have hl := load_localG_sub t r a ht S hS Perm.full q f .alive (by decide) m b c hwf
    ⟨hG.toRead, hR⟩ hj hb
  have hloadU : m.loadU t (.val r) a = .ok (loadAns (globOf m) t r f .alive) := by
    have e : MemModel.run (μ := Mem) (Op.load {} t (.val r) a) m =
        withMem m (m.loadU t (.val r) a) := rfl
    rw [e] at hl
    cases h : m.loadU t (.val r) a with
    | error e' => rw [h] at hl; exact hl.elim
    | ok v => rw [h] at hl; exact congrArg Except.ok hl.1.2
  have hload := Mem.load_of_loadU hloadU
  have hi : infoOf m r.blk = some .alive := Res.info_of_join hj hb.2.2.1
  obtain ⟨k, -, -, hck⟩ := check_of_guard hG hi (by decide) (fun _ => rfl)
  have hu' : u m.fixedOf (loadAns (globOf m) t r f .alive) = .ok (res, wv) := by
    rw [show m.fixedOf = (globOf m).fixedOf from funext fun b => (glob_fixedOf m b).symm]
    exact hu
  have hrun : MemModel.run (μ := Mem) (Op.rmw t (.val r) a u) m = m.rmw t (.val r) a u := rfl
  rw [hrun]
  cases wv with
  | none =>
    have : m.rmw t (.val r) a u = .ok (res, m) := by
      simp only [Mem.rmw, Mem.deref, Mem.hiddenAt_of_check_ok hck, Bool.false_eq_true, ↓reduceIte,
        (Mem.check_read_of_write hck).1, hload, hloadU, hu', bind, Except.bind, pure, Except.pure]
    rw [this]
    exact ⟨⟨rfl, rfl⟩, b, hb, hj⟩
  | some x =>
    have hs := store_localG_sub t r x a ht (hw x rfl) S hS q f m b c hwf hG hj hb
    have e : MemModel.run (μ := Mem) (Op.store {} t (.val r) x a) m =
        unitAns (m.store t (.val r) x a) := rfl
    rw [e] at hs
    cases h : m.store t (.val r) x a with
    | error e' => rw [h] at hs; exact hs.elim
    | ok m' =>
      rw [h] at hs
      have : m.rmw t (.val r) a u = .ok (res, m') := by
        simp only [Mem.rmw, Mem.deref, Mem.hiddenAt_of_check_ok hck, Bool.false_eq_true,
          ↓reduceIte, (Mem.check_read_of_write hck).1, hload, hloadU, hu', h, bind, Except.bind,
          pure, Except.pure]
      rw [this]
      exact ⟨⟨hs.1, rfl⟩, hs.2⟩

/-- The bytes of an owned array after a read-modify-write at offset `d` that wrote `wv`: the
written value's encoding in place, or the bytes as they were. -/
def rmwBytes (t : Ty) (bs : List Byte) (d : Nat) : Option Val → List Byte
  | none => bs
  | some x => bs.take d ++ encode t x ++ bs.drop (d + t.storeSize)

/-- **A read-modify-write inside an owned array**, through the lens: from a fact `Φ` on the state
that gives the write guard and that a write keeping the global part keeps, the array
`ownArr q Perm.full bs` and any framed `F`, the read-modify-write of `t` at `q + d` whose update
answers `(res, wv)` on the value the owned bytes hold (`hu`) answers `res` and leaves the array
holding `rmwBytes`; `Φ` and `F` are kept; no error. -/
theorem ltripleL_rmw_ownArr {q : Ptr} {bs : List Byte} {t : Ty} {d a : Nat} {u : Mem.RmwUpd}
    (ht : t.storable = true) (hd : d + t.storeSize ≤ bs.length)
    (hnw : q.off.toNat + bs.length < 2 ^ 64) (res : Val) (wv : Option Val)
    (hw : ∀ x, wv = some x → t.admits x = true)
    (hu : ∀ g, u g.fixedOf (loadAns g t (q.add d) (arrCells q bs) .alive) = .ok (res, wv))
    (hR : ∀ g, LoadOK g t (q.add d) (arrCells q bs) .alive) (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (glob (stL.get s)) (q.add d) t.storeSize a .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s)) (F : LProp)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (liftMem (·.rmw t (.val (q.add d)) a u) : M Val)
      (fun _ s _ r => Φ s ∧ (ownArr q Perm.full bs ∗ F) r)
      (fun v _ s _ r => (v = res ∧ Φ s) ∧ (ownArr q Perm.full (rmwBytes t bs d wv) ∗ F) r)
      QE D := by
  have ho : (q.add d).off.toNat = q.off.toNat + d := Ptr.add_off_toNat q (by omega)
  have hL : (rmwBytes t bs d wv).length = bs.length := by
    cases wv with
    | none => rfl
    | some x =>
      simp only [rmwBytes, List.length_append, List.length_take, length_encode,
        List.length_drop]
      omega
  have e : (liftMem (·.rmw t (.val (q.add d)) a u) : M Val) =
      memOp stL id (Op.rmw t (.val (q.add d)) a u) :=
    liftMem_eq (Op.rmw t (.val (q.add d)) a u)
  rw [e]
  refine ((LTriple.memOp (QE := fun _ _ _ _ => False)
    (rmw_localG_sub t (q.add d) a u ht res wv hw (cellsIn q.blk q.off.toNat bs.length) ?_
      Perm.full (arrCells q bs))
    (fun _ s _ => Φ s) (fun v _ s _ => v = res ∧ Φ s) (fun _ s _ h => ⟨hG s h, hR _, hu _⟩)
    (fun _ _ s _ m' h hg => ⟨hg.2, hkeep s m' h hg.1⟩) (fun _ he => he.elim)).frame F).conseq
    ?_ ?_ ?_
  · rintro l ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [ho] at h2; omega, by rw [ho] at h3; omega⟩
  · rintro o s hi res ⟨hg, a, b, hj, ha, hb⟩
    exact ⟨b, a, hj.comm, hb, hg, ha⟩
  · rintro _ o s hi res ⟨a, b, hj, ha, hg, hb⟩
    refine ⟨hg, b, a, hj.comm, ?_, ha⟩
    unfold ownArr; rw [hL]
    refine blockPt_congr hb fun l ⟨h1, h2, h3⟩ => ?_
    cases wv with
    | none => rfl
    | some x =>
      have hsp := getElem?_splice bs (encode t x) (by rw [length_encode]; exact hd)
        (l.2 - q.off.toNat)
      rw [length_encode] at hsp
      simp only [rmwCellsIn, rmwBytes, arrCells, hsp, ho]
      by_cases hc : d ≤ l.2 - q.off.toNat ∧ l.2 - q.off.toNat < d + t.storeSize
      · have hc' : cellsIn (q.add d).blk (q.off.toNat + d) t.storeSize l :=
          ⟨h1, by omega, by omega⟩
        rw [ite_eq_left hc, ite_eq_left hc']
        congr 1; omega
      · have hc' : ¬ cellsIn (q.add d).blk (q.off.toNat + d) t.storeSize l :=
          fun ⟨_, h4, h5⟩ => hc ⟨by omega, by omega⟩
        rw [ite_eq_right hc, ite_eq_right hc']
  · rintro e s hi res h
    exact (sep_elim_right h fun _ h => h).elim

/-- `xs` with element `i` set to `y` when there is one. -/
def setOpt {α : Type} (xs : List α) (i : Nat) : Option α → List α
  | none => xs
  | some y => xs.set i y

theorem setOpt_single {α : Type} (x : α) (y : Option α) : setOpt [x] 0 y = [y.getD x] := by
  cases y <;> rfl

/-- **A read-modify-write of element `i` of an owned array of `iw` integers** (full permission):
its update, on the element `xs[i]` (whatever the block records), answers `res` and writes the
integer `y` if any; the array holds `setOpt xs i y` after it; the fact `Φ` on the state, which
gives the write guard and which a write keeping the global part keeps, and the framed `F` are
kept; no error. -/
theorem ltripleL_rmwInt_ownInts {wd : Nat} (hw : 0 < wd) {q : Ptr} {xs : List (BitVec wd)}
    {i a : Nat} {u : Mem.RmwUpd} (hi : i < xs.length)
    (hnw : q.off.toNat + xs.length * (Ty.int wd).storeSize < 2 ^ 64) (res : Val)
    (y : Option (BitVec wd))
    (hu : ∀ rs, u rs (.int wd (.val xs[i])) = .ok (res, y.map fun y => .int wd (.val y)))
    (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (glob (stL.get s)) (q.add (i * (Ty.int wd).storeSize))
      (Ty.int wd).storeSize a .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s)) (F : LProp)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (liftMem (·.rmw (.int wd) (.val (q.add (i * (Ty.int wd).storeSize))) a u) :
        M Val)
      (fun _ s _ r => Φ s ∧ (ownInts wd q Perm.full xs ∗ F) r)
      (fun v _ s _ r => (v = res ∧ Φ s) ∧ (ownInts wd q Perm.full (setOpt xs i y) ∗ F) r)
      QE D := by
  have hl := length_intBytes wd xs
  have hd : i * (Ty.int wd).storeSize + (Ty.int wd).storeSize ≤ (intBytes wd xs).length := by
    rw [hl, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  have hst : (Ty.int wd).storable = true := by simp [Ty.storable, hw]
  have h := ltripleL_rmw_ownArr (u := u) (a := a) hst hd (by rw [hl]; exact hnw) res
    (y.map fun y => .int wd (.val y))
    (fun x hx => by
      cases y with
      | none => cases hx
      | some y => cases hx; simp [Ty.admits])
    (fun g => by
      rw [loadAns_arr g hst (by simp [Ty.admits]) hd (by rw [hl]; exact hnw)
        (take_drop_intBytes xs hi)]
      exact hu _)
    (fun g => LoadOK.of_int_val (loadAns_arr g hst (by simp [Ty.admits]) hd (by rw [hl]; exact hnw)
        (take_drop_intBytes xs hi))) Φ hG hkeep F QE D
  have hb : rmwBytes (.int wd) (intBytes wd xs) (i * (Ty.int wd).storeSize)
      (y.map fun y => .int wd (.val y)) = intBytes wd (setOpt xs i y) := by
    cases y with
    | none => rfl
    | some y => exact (intBytes_set y xs hi).symm
  rw [hb] at h
  exact h

/-! ## The updates on integers -/

/-- **An integer `atomicrmw`** other than `xchg`, on integers: it answers the value read and writes
`op` on it and the operand. -/
theorem rmwIntUpd_int {op : RmwOp} (hop : op ≠ .xchg) (wd : Nat) (x y : BitVec wd) (rs : Recs) :
    rmwIntUpd op (.int wd) (.int wd (.val y)) rs (.int wd (.val x)) =
      .ok (.int wd (.val x), some (.int wd (.val (op.intOp x y)))) := by
  cases op <;> first
    | exact absurd rfl hop
    | simp [rmwIntUpd, Val.asInt_int, bind, Except.bind, pure, Except.pure]

/-- **An `iN` compare-exchange**, `sp` its spurious failure (a `weak` one's draw, `false` for a
strong one): the result is `{ x, x = c ∧ ¬sp }`, and it writes `n` exactly when `x = c` and it
does not fail spuriously. -/
theorem cmpxchgUpd_int (wd : Nat) (rs : Recs) (x c n : BitVec wd) (sp : Bool) :
    cmpxchgUpd (.int wd) (.int wd (.val c)) (.int wd (.val n)) sp rs (.int wd (.val x)) =
      .ok (.agg [.int wd (.val x), .int 1 (.val (if (x == c && !sp) then 1 else 0))],
        if (x == c && !sp) then some (.int wd (.val n)) else none) := by
  simp [cmpxchgUpd, cmpxchgEq, Val.asInt, bind, Except.bind, pure, Except.pure]

/-- **An `iN` compare-exchange that succeeds** (the value read is `c`, no spurious failure): it
writes `n`; the result is `{ c, true }`. -/
theorem cmpxchgUpd_int_eq (wd : Nat) (rs : Recs) (c n : BitVec wd) :
    cmpxchgUpd (.int wd) (.int wd (.val c)) (.int wd (.val n)) false rs (.int wd (.val c)) =
      .ok (.agg [.int wd (.val c), .int 1 (.val 1)], some (.int wd (.val n))) := by
  simp [cmpxchgUpd, cmpxchgEq, Val.asInt, bind, Except.bind, pure, Except.pure]

/-- **An `iN` compare-exchange that fails** (the value read `x` is not `c`): it writes nothing; the
result is `{ x, false }`. -/
theorem cmpxchgUpd_int_ne (wd : Nat) (rs : Recs) {x c : BitVec wd} (h : x ≠ c) (n : BitVec wd)
    (sp : Bool) :
    cmpxchgUpd (.int wd) (.int wd (.val c)) (.int wd (.val n)) sp rs (.int wd (.val x)) =
      .ok (.agg [.int wd (.val x), .int 1 (.val 0)], none) := by
  simp [cmpxchgUpd, cmpxchgEq, Val.asInt, bind, Except.bind, pure, Except.pure, h]

end

/-! ## The effect checks of atomic accesses -/

section
variable [Who]

/-- **The `nosync` check passes** at `s`: the ordering `a` may not synchronise, or no live
activation is `nosync` (`nosyncLate`, at the end of the step; the effect check's hook, `syncCheck`,
judges nothing). -/
def SyncOK (a : Atomic) (s : St) : Prop := (a.maySync && s.acts.any (·.nosync)) = false

end

/-- The effect check an atomic access runs after its `nosync` check: a read (an atomic `load`), an
atomic write (an atomic `store`), a read then a write (an `atomicrmw`), or a `cmpxchg`'s read, its
write judged after it when it succeeded (`checkCasWrite`). -/
inductive AtomKind where
  | load | store | rmw | cas
  deriving DecidableEq

/-- **The access of an atomic instruction**: its pointer operand, the bytes it accesses, the kind
of its check, and the ordering its `nosync` check reads (a `cmpxchg`'s `cmpxchgSync`). `none` for a
plain access, a volatile one (a volatile access outside the module's memory skips the check,
`checkInstEffect`), a `fence` and any other instruction. -/
@[lvcgen_unfold] def atomAcc : Inst → Option (Opd × Nat × AtomKind × Atomic)
  | .load t p _ false _ (some a) _ => some (p, t.storeSize, .load, a)
  | .store t _ p _ false (some a) _ => some (p, t.storeSize, .store, a)
  | .cmpxchg t p _ _ _ _ false s f sc _ => some (p, t.storeSize, .cas, cmpxchgSync s f sc)
  | .atomicrmw _ t p _ _ false a _ => some (p, t.storeSize, .rmw, a)
  | _ => none

section
variable [Who]

/-- **The policy lets an atomic access of `n` bytes through `q` pass**, to a state where `Ψ`
holds: an atomic load as a plain read (`PolPass`: nothing masked, no unmarked `initializes`
byte read); an atomic store as the policy's atomic write (UB on an unmarked `initializes` byte,
`checkAtomicWrite`); an `atomicrmw` as its read, nothing masked and no unmarked `initializes`
byte, then its write from the policy state the read left (`checkAtomicRmw`); a `cmpxchg` as that
read alone (`checkRmw`; its write is judged after its memory operation, `checkCasWrite`). -/
def AtomPass (Ψ : St → Prop) (s : St) (q : Ptr) (n : Nat) : AtomKind → Prop
  | .load => PolPass Ψ s q n false
  | .store => ∃ p', pol (polA.get s) (s.mem.fixedOf q.blk) (.atomicWrite (.val q) n) =
      .ok (p', ([], none)) ∧ Ψ (polA.set p' s)
  | .rmw => ∃ p₁ p₂ d,
      pol (polA.get s) (s.mem.fixedOf q.blk) (.read (.val q) n) = .ok (p₁, ([], none)) ∧
      pol p₁ (s.mem.fixedOf q.blk) (.access (.val q) n true) = .ok (p₂, d) ∧ Ψ (polA.set p₂ s)
  | .cas => ∃ p₁,
      pol (polA.get s) (s.mem.fixedOf q.blk) (.read (.val q) n) = .ok (p₁, ([], none)) ∧
      Ψ (polA.set p₁ s)

/-- **The verdict on an instruction's effect check**, to a state where `Ψ` holds: a `fence`
passes its `nosync` check and `Ψ` holds; an atomic access through the local at level `lvl`, which
holds `.ptr (.val q)`, passes its `nosync` check and the policy (`AtomPass`); any other
instruction has the plain access's verdict (`PolAt`: a plain `load` or `store` through a local,
`False` otherwise), so a specification keyed on any `checkInstEffect ρ i` serves plain accesses
too. The walk unfolds it at a literal instruction. -/
@[lvcgen_unfold] def AtomAt (Ψ : St → Prop) (s : St) (ρ : Env) : Inst → Prop
  | .fence a => SyncOK a s ∧ Ψ s
  | i => match atomAcc i with
    | some (.loc lvl, n, k, a) =>
      SyncOK a s ∧ ∃ q, ρ[lvl]? = some (.ptr (.val q)) ∧ AtomPass Ψ s q n k
    | _ => PolAt Ψ s ρ i

end

section
variable {w : Who}

/-- The `nosync` check, passed, keeps the state. -/
theorem syncCheck_run {a : Atomic} {s : St} (_h : SyncOK a s) (o : Orc) :
    (syncCheck a : M Unit).run o s = .ret [] (.ok (), s) := by
  unfold syncCheck
  rfl

theorem run_syncCheck_bind {β : Type} {a : Atomic} {s : St} (h : SyncOK a s) (f : Unit → M β)
    (o : Orc) : (syncCheck a >>= f).run o s = (f ()).run o s := by
  rw [run_bind, syncCheck_run h]
  simp

/-- On the fast path the policy reads nothing and marks nothing. -/
theorem pol_read_free {p : PolSt} (h : p.accessFree = true) (k? : Option Fixed) (ptr : PPtr)
    (n : Nat) : pol p k? (.read ptr n) = .ok (p, ([], none)) := by
  simp [pol, readAccessAt, readInitsAt, unmarkedAt, h, Except.map]
  split <;> simp

theorem pol_atomicWrite_free {p : PolSt} (h : p.accessFree = true) (k? : Option Fixed)
    (ptr : PPtr) (n : Nat) : pol p k? (.atomicWrite ptr n) = .ok (p, ([], none)) := by
  simp [pol, accessAt, unmarkedAt, h, Except.map]

/-- **The fast path passes every atomic access**, the state unchanged. -/
theorem atomPass_fast {Ψ : St → Prop} {s : St} (hΨ : Ψ s) (h : s.accessFree = true) (q : Ptr)
    (n : Nat) : ∀ k, AtomPass Ψ s q n k
  | .load => polPass_fast hΨ h q n false
  | .store => ⟨polA.get s, pol_atomicWrite_free (by rw [← St.accessFree_eq]; exact h) _ _ _,
      by rw [polA.set_get]; exact hΨ⟩
  | .rmw => ⟨polA.get s, polA.get s, [], pol_read_free (by rw [← St.accessFree_eq]; exact h) _ _ _,
      pol_access_free (by rw [← St.accessFree_eq]; exact h) _ _ _ _,
      by rw [polA.set_get]; exact hΨ⟩
  | .cas => ⟨polA.get s, pol_read_free (by rw [← St.accessFree_eq]; exact h) _ _ _,
      by rw [polA.set_get]; exact hΨ⟩

/-- **An atomic store to an unmarked `initializes` byte has no verdict**: the policy answers UB
(LangRef `initializes`: "If the byte is stored with a volatile or atomic write, the behavior is
undefined"). -/
theorem atomPass_store_unmarked {Ψ : St → Prop} {s : St} {q : Ptr} {n : Nat}
    (h : (unmarkedAt (polA.get s) (s.mem.fixedOf q.blk) (.val q) n).isSome = true) :
    ¬ AtomPass Ψ s q n .store := by
  rintro ⟨p', hp, -⟩
  simp [pol, h] at hp

/-- **An `atomicrmw` on an unmarked `initializes` byte has no verdict** either (`checkAtomicRmw`:
UB). -/
theorem atomPass_rmw_unmarked {Ψ : St → Prop} {s : St} {q : Ptr} {n : Nat}
    (h : (unmarkedAt (polA.get s) (s.mem.fixedOf q.blk) (.val q) n).isSome = true) :
    ¬ AtomPass Ψ s q n .rmw := by
  rintro ⟨p₁, p₂, d, hp, -, -⟩
  obtain ⟨-, hn⟩ := accessAt_of_readNone (p := polA.get s) (k? := s.mem.fixedOf q.blk)
    (ptr := .val q) (n := n) hp
  rw [hn] at h; cases h

/-- **Nor has a `cmpxchg`** (`checkRmw`'s mask: `unsupported` in `Inst.exec`, whether it succeeds
not being modelled). -/
theorem atomPass_cas_unmarked {Ψ : St → Prop} {s : St} {q : Ptr} {n : Nat}
    (h : (unmarkedAt (polA.get s) (s.mem.fixedOf q.blk) (.val q) n).isSome = true) :
    ¬ AtomPass Ψ s q n .cas := by
  rintro ⟨p₁, hp, -⟩
  obtain ⟨-, hn⟩ := accessAt_of_readNone (p := polA.get s) (k? := s.mem.fixedOf q.blk)
    (ptr := .val q) (n := n) hp
  rw [hn] at h; cases h

/-- **An atomic write's check at its verdict**, run: it answers `([], none)` at the policy state
the verdict gives. -/
theorem checkAtomicWrite_run {s : St} {q : Ptr} {n : Nat} {p' : PolSt}
    (h : pol (polA.get s) (s.mem.fixedOf q.blk) (.atomicWrite (.val q) n) = .ok (p', ([], none)))
    (o : Orc) :
    (checkAtomicWrite (.val q) n : M (List Nat × Option InitPz)).run o s =
      .ret [] (.ok ([], none), polA.set p' s) := by
  rw [checkAtomicWrite_eq_policy, run_policyStepObs]
  dsimp only [LReq.blk, ptrBlk]
  rw [h]

/-- **A `cmpxchg`'s check at its verdict**, run: its read, nothing masked and no unmarked
`initializes` byte; it answers `([], none)`. -/
theorem checkRmw_run {s : St} {q : Ptr} {n : Nat} {p₁ : PolSt}
    (h1 : pol (polA.get s) (s.mem.fixedOf q.blk) (.read (.val q) n) = .ok (p₁, ([], none)))
    (o : Orc) :
    (checkRmw (.val q) n : M (List Nat × Option InitPz)).run o s =
      .ret [] (.ok ([], none), polA.set p₁ s) := by
  unfold checkRmw
  rw [SemM.run_bind, checkRead_eq_policy, run_policyStepObs]
  dsimp only [LReq.blk, ptrBlk]
  rw [h1, T.ret_bind, T.prepend_nil]
  rfl

/-- **An `atomicrmw`'s check at its verdict**, run (`checkAtomicRmw`: `checkRmw`'s steps, but UB on
an unmarked `initializes` byte, which the verdict's read excludes); it answers `([], none)`. -/
theorem checkAtomicRmw_run {s : St} {q : Ptr} {n : Nat} {p₁ p₂ : PolSt} {d : List Nat}
    (h1 : pol (polA.get s) (s.mem.fixedOf q.blk) (.read (.val q) n) = .ok (p₁, ([], none)))
    (h2 : pol p₁ (s.mem.fixedOf q.blk) (.access (.val q) n true) = .ok (p₂, d)) (o : Orc) :
    (checkAtomicRmw (.val q) n : M (List Nat × Option InitPz)).run o s =
      .ret [] (.ok ([], none), polA.set p₂ s) := by
  unfold checkAtomicRmw
  rw [SemM.run_bind, checkRead_eq_policy, run_policyStepObs]
  dsimp only [LReq.blk, ptrBlk]
  rw [h1, T.ret_bind, T.prepend_nil]
  simp only [InitPz.hasBytes, Bool.false_eq_true, ↓reduceIte]
  rw [SemM.run_bind, checkEffect_eq_policy, run_policyStepObs]
  dsimp only [LReq.blk, ptrBlk]
  rw [show (polA.set p₁ s).mem = s.mem from rfl, polA.get_set, h2]
  rfl

/-- The fast path, or the verdict's run off it, answers `([], none)` at the verdict's state. -/
theorem run_get_free {s : St} {x : M (List Nat × Option InitPz)} {p' : PolSt} {o : Orc}
    (hx : s.accessFree = false → x.run o s = .ret [] (.ok ([], none), polA.set p' s))
    (hfree : s.accessFree = true → p' = polA.get s) :
    ((get >>= fun s => if s.accessFree = true then pure ([], none) else x) :
        M (List Nat × Option InitPz)).run o s =
      .ret [] (.ok ([], none), polA.set p' s) := by
  rw [M.run_get_bind]
  cases hA : s.accessFree with
  | true => rw [hfree hA, polA.set_get]; rfl
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hx hA

theorem pol_atomicWrite_free_eq {s : St} {q : Ptr} {n : Nat} {p' : PolSt} {d}
    (h : pol (polA.get s) (s.mem.fixedOf q.blk) (.atomicWrite (.val q) n) = .ok (p', d))
    (hA : s.accessFree = true) : p' = polA.get s := by
  rw [pol_atomicWrite_free (by rw [← St.accessFree_eq]; exact hA)] at h
  cases h; rfl

theorem pol_read_free_eq {s : St} {q : Ptr} {n : Nat} {p₁ : PolSt} {d₁}
    (h1 : pol (polA.get s) (s.mem.fixedOf q.blk) (.read (.val q) n) = .ok (p₁, d₁))
    (hA : s.accessFree = true) : p₁ = polA.get s := by
  rw [pol_read_free (by rw [← St.accessFree_eq]; exact hA)] at h1
  cases h1; rfl

theorem pol_rmw_free_eq {s : St} {q : Ptr} {n : Nat} {p₁ p₂ : PolSt} {d d₁}
    (h1 : pol (polA.get s) (s.mem.fixedOf q.blk) (.read (.val q) n) = .ok (p₁, d₁))
    (h2 : pol p₁ (s.mem.fixedOf q.blk) (.access (.val q) n true) = .ok (p₂, d))
    (hA : s.accessFree = true) : p₂ = polA.get s := by
  have hA' : (polA.get s).accessFree = true := by rw [← St.accessFree_eq]; exact hA
  rw [pol_read_free hA'] at h1
  cases h1
  rw [pol_access_free hA'] at h2
  cases h2; rfl

/-- **The check of an atomic access, run, at its verdict**: through a local that holds
`.ptr (.val q)`, the `nosync` check passing, the check answers `([], none)` and leaves the policy
state the verdict gives. -/
theorem checkInstEffect_run_atomAcc {ρ : Env} {i : Inst} {lvl n : Nat} {k : AtomKind}
    {a : Atomic} (hi : atomAcc i = some (.loc lvl, n, k, a)) {q : Ptr}
    (hq : ρ[lvl]? = some (.ptr (.val q))) {Ψ : St → Prop} {s : St} (hs : SyncOK a s)
    (h : AtomPass Ψ s q n k) (o : Orc) :
    ∃ p', (checkInstEffect ρ i : M (List Nat × Option InitPz)).run o s =
      .ret [] (.ok ([], none), polA.set p' s) ∧ Ψ (polA.set p' s) := by
  have hq' : ((Opd.loc lvl).eval ρ : M Val) = pure (.ptr (.val q)) := Opd.eval_loc hq
  unfold atomAcc at hi
  split at hi
  · rename_i t _ al md a' sp
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl, ha⟩ := hi
    rw [← ha] at hs
    rw [show (checkInstEffect ρ (.load t (.loc lvl) al false md (some a') sp) :
        M (List Nat × Option InitPz)) =
      (syncCheck a' >>= fun _ => checkInstEffect ρ (.load t (.loc lvl) al false md none sp)) from rfl,
      run_syncCheck_bind hs]
    exact checkInstEffect_run_policed rfl hq' h o
  · rename_i t _ _ _ a' _
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
    obtain ⟨p', hp, hΨ⟩ := h
    refine ⟨p', ?_, hΨ⟩
    simp only [checkInstEffect, hq', pure_bind, Val.asPtr_ptr, Bool.false_eq_true, ↓reduceIte,
      PPtr.resolveR_val]
    rw [run_syncCheck_bind hs]
    exact run_get_free (fun _ => checkAtomicWrite_run hp o)
      (pol_atomicWrite_free_eq hp)
  · rename_i t _ _ _ _ _ so fo sc
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
    obtain ⟨p₁, h1, hΨ⟩ := h
    refine ⟨p₁, ?_, hΨ⟩
    simp only [checkInstEffect, hq', pure_bind, Val.asPtr_ptr, Bool.false_eq_true, ↓reduceIte,
      PPtr.resolveR_val]
    rw [run_syncCheck_bind hs]
    exact run_get_free (fun _ => checkRmw_run h1 o) (pol_read_free_eq h1)
  · rename_i t _ _ _ a' 
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
    obtain ⟨p₁, p₂, d, h1, h2, hΨ⟩ := h
    refine ⟨p₂, ?_, hΨ⟩
    simp only [checkInstEffect, hq', pure_bind, Val.asPtr_ptr, Bool.false_eq_true, ↓reduceIte,
      PPtr.resolveR_val]
    rw [run_syncCheck_bind hs]
    exact run_get_free (fun _ => checkAtomicRmw_run h1 h2 o) (pol_rmw_free_eq h1 h2)
  · cases hi

/-- **The check of an instruction, run, at its verdict** (`AtomAt`; a plain access's by
`checkInstEffect_run_policed`): it answers `([], none)` and leaves the policy state the verdict
gives, where `Ψ` holds. -/
theorem checkInstEffect_run_atom {ρ : Env} {i : Inst} {Ψ : St → Prop} {s : St}
    (h : AtomAt Ψ s ρ i) (o : Orc) :
    ∃ p', (checkInstEffect ρ i : M (List Nat × Option InitPz)).run o s =
      .ret [] (.ok ([], none), polA.set p' s) ∧ Ψ (polA.set p' s) := by
  unfold AtomAt at h
  split at h
  · rename_i a
    obtain ⟨hs, hΨ⟩ := h
    refine ⟨polA.get s, ?_, by rw [polA.set_get]; exact hΨ⟩
    rw [polA.set_get, show (checkInstEffect ρ (.fence a) : M (List Nat × Option InitPz)) =
      (syncCheck a >>= fun _ => pure ([], none)) from rfl, run_syncCheck_bind hs]
    rfl
  · split at h
    · rename_i hi
      obtain ⟨hs, q, hq, hp⟩ := h
      exact checkInstEffect_run_atomAcc hi hq hs hp o
    · unfold PolAt at h
      split at h
      · rename_i hi
        obtain ⟨q, hρ, hq⟩ := h
        exact checkInstEffect_run_policed hi (Opd.eval_loc hρ) hq o
      · exact h.elim

/-- **The effect check of an atomic access or a fence, at its verdict**: from a fact `Φ` and the
verdict to a state of `Ψ` (`AtomAt Ψ`, which the walk unfolds at the literal instruction), the
check answers `([], none)`, `Ψ` holds after it, and the owned frame `F` passes; never UB. The
atomic form of `ltripleL_checkInstEffect_polTo`. -/
theorem ltripleL_checkInstEffect_atom (ρ : Env) (i : Inst) (Φ Ψ : St → Prop) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (checkInstEffect ρ i : M (List Nat × Option InitPz))
      (fun _ s _ r => (Φ s ∧ AtomAt Ψ s ρ i) ∧ F r)
      (fun d _ s _ r => d = ([], none) ∧ Ψ s ∧ F r) QE D :=
  ltripleL_polSet _ Ψ (fun o _ ⟨_, h⟩ => checkInstEffect_run_atom h o) F QE D

/-- **`ltripleL_checkInstEffect_atom` in the body view's shape** (`LTriple.bodySpec0`): no atom
touched, the verdict its side condition. -/
theorem body_checkInstEffect_atom (ρ : Env) (i : Inst) (Φ Ψ : St → Prop) (D : DivPost Event)
    (F : LProp) :
    LTriple stL (checkInstEffect ρ i : M (List Nat × Option InitPz))
      (fun _ s _ r => (Φ s ∧ AtomAt Ψ s ρ i) ∧ F r)
      (fun d _ s _ r => (d = ([], none) ∧ Ψ s) ∧ F r) (fun _ _ _ _ => False) D :=
  (ltripleL_checkInstEffect_atom ρ i Φ Ψ F _ D).conseq (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨hd, hΨ, hF⟩ => ⟨⟨hd, hΨ⟩, hF⟩) (fun _ _ _ _ h => h)

/-- **`body_checkInstEffect_atom` with one fact kept** (`Φ = Ψ`), the body walk's form when the
verdict changes nothing the facts say (the fast path, a `fence`). -/
theorem body_checkInstEffect_atomKeep (ρ : Env) (i : Inst) (Φ : St → Prop) (D : DivPost Event)
    (F : LProp) :
    LTriple stL (checkInstEffect ρ i : M (List Nat × Option InitPz))
      (fun _ s _ r => (Φ s ∧ AtomAt Φ s ρ i) ∧ F r)
      (fun d _ s _ r => (d = ([], none) ∧ Φ s) ∧ F r) (fun _ _ _ _ => False) D :=
  body_checkInstEffect_atom ρ i Φ Φ D F

/-- **A verdict on the fast path**: with `Ψ` holding and no activation restricting memory, every
atomic access and fence through a local holding a pointer passes, its `nosync` check passing. -/
theorem atomAt_fast {Ψ : St → Prop} {s : St} {ρ : Env} {i : Inst} {lvl n : Nat}
    {k : AtomKind} {a : Atomic} (hi : atomAcc i = some (.loc lvl, n, k, a)) {q : Ptr}
    (hq : ρ[lvl]? = some (.ptr (.val q))) (hΨ : Ψ s) (hf : s.accessFree = true)
    (hs : SyncOK a s) : AtomAt Ψ s ρ i := by
  unfold AtomAt
  split
  · simp [atomAcc] at hi
  · rw [hi]; exact ⟨hs, q, hq, atomPass_fast hΨ hf q n k⟩

/-- **An atomic store through marked bytes passes**: a write verdict (`PolPass … true`) at a
state where the bytes hold no unmarked `initializes` byte is the atomic write's verdict. -/
theorem atomPass_store_of {Ψ : St → Prop} {s : St} {q : Ptr} {n : Nat}
    (hu : unmarkedAt (polA.get s) (s.mem.fixedOf q.blk) (.val q) n = none)
    (h : PolPass Ψ s q n true) : AtomPass Ψ s q n .store := by
  obtain ⟨p', d, hp, -, hΨ⟩ := h
  refine ⟨p', ?_, hΨ⟩
  have hp' : accessAt (polA.get s) (s.mem.fixedOf q.blk) (.val q) n true = .ok (p', d) := hp
  simp only [pol, hu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hp']
  rfl

/-- **A read-modify-write passes when its read passes to a state where its write passes**: the
read's verdict (`PolPass … false`: nothing masked, no unmarked `initializes` byte) to a state at
which the write's verdict holds is the read-modify-write's verdict. -/
theorem atomPass_rmw_of {Ψ : St → Prop} {s : St} {q : Ptr} {n : Nat}
    (h : PolPass (fun s' => PolPass Ψ s' q n true) s q n false) : AtomPass Ψ s q n .rmw := by
  obtain ⟨p₁, d₁, h1, hr, p₂, d₂, h2, -, hΨ⟩ := h
  obtain ⟨rfl, hu⟩ := hr rfl
  refine ⟨p₁, p₂, d₂, ?_, h2, ?_⟩
  · have h1' : accessAt (polA.get s) (s.mem.fixedOf q.blk) (.val q) n false = .ok (p₁, []) := h1
    simp only [pol, readAccessAt_of_ok h1', readInitsAt_of_ok h1', hu]
    rfl
  · rw [polA.set_set] at hΨ; exact hΨ

/-- **A `cmpxchg` passes when its read passes**: the read's verdict (`PolPass … false`: nothing
masked, no unmarked `initializes` byte) is the `cmpxchg`'s (its write is judged after it,
`checkCasWrite`). -/
theorem atomPass_cas_of {Ψ : St → Prop} {s : St} {q : Ptr} {n : Nat}
    (h : PolPass Ψ s q n false) : AtomPass Ψ s q n .cas := by
  obtain ⟨p₁, d₁, h1, hr, hΨ⟩ := h
  obtain ⟨rfl, hu⟩ := hr rfl
  refine ⟨p₁, ?_, hΨ⟩
  have h1' : accessAt (polA.get s) (s.mem.fixedOf q.blk) (.val q) n false = .ok (p₁, []) := h1
  simp only [pol, readAccessAt_of_ok h1', readInitsAt_of_ok h1', hu]
  rfl

/-- **A `fence`'s verdict**: its `nosync` check passes and `Ψ` holds. -/
theorem atomAt_fence {Ψ : St → Prop} {s : St} {ρ : Env} {a : Atomic} (hs : SyncOK a s)
    (hΨ : Ψ s) : AtomAt Ψ s ρ (.fence a) := ⟨hs, hΨ⟩

/-- **A plain access's verdict is its `AtomAt`**: on an instruction that is not atomic (`atomAcc i =
none`) and not a `fence`, `AtomAt` is `PolAt`. -/
theorem atomAt_of_polAt {Ψ : St → Prop} {s : St} {ρ : Env} {i : Inst} (hi : atomAcc i = none)
    (hf : ∀ a, i ≠ .fence a) (h : PolAt Ψ s ρ i) : AtomAt Ψ s ρ i := by
  unfold AtomAt
  split
  · rename_i a; exact absurd rfl (hf a)
  · rw [hi]; exact h

/-- **An access every live activation lets pass, both as a read and as a write**
(`StG.passesPtr`: a slot, `SlotsU.passesPtr`; an untagged pointer under `untaggedFree`), has every
atomic verdict, the state unchanged: a read's (`polPass_of_passesPtr`), an atomic write's
(`atomPass_store_of`, no unmarked `initializes` byte read off the read's verdict), an
`atomicrmw`'s (`atomPass_rmw_of`), a `cmpxchg`'s (`atomPass_cas_of`). -/
theorem atomPass_of_passesPtr {Ψ : St → Prop} {s : St} (hΨ : Ψ s) {q : Ptr} (n : Nat)
    (hr : s.passesPtr q false = true) (hw : s.passesPtr q true = true) : ∀ k, AtomPass Ψ s q n k
  | .load => polPass_of_passesPtr hΨ n hr
  | .store => by
    obtain ⟨p', d, hp, hu, -⟩ := polPass_of_passesPtr (Φ := fun _ => True) trivial n hr
    obtain ⟨-, hu⟩ := hu rfl
    exact atomPass_store_of hu (polPass_of_passesPtr hΨ n hw)
  | .rmw => atomPass_rmw_of (polPass_of_passesPtr (polPass_of_passesPtr hΨ n hw) n hr)
  | .cas => atomPass_cas_of (polPass_of_passesPtr hΨ n hr)

/-- **An atomic access's verdict from its kind's**: through a local holding `q`, the `nosync`
check passing, `AtomPass` is `AtomAt`. -/
theorem atomAt_of_atomPass {Ψ : St → Prop} {s : St} {ρ : Env} {i : Inst} {lvl n : Nat}
    {k : AtomKind} {a : Atomic} (hi : atomAcc i = some (.loc lvl, n, k, a)) {q : Ptr}
    (hq : ρ[lvl]? = some (.ptr (.val q))) (hs : SyncOK a s) (h : AtomPass Ψ s q n k) :
    AtomAt Ψ s ρ i := by
  unfold AtomAt
  split
  · simp [atomAcc] at hi
  · rw [hi]; exact ⟨hs, q, hq, h⟩

/-- **`atomPass_of_passesPtr` as the instruction's verdict**: an atomic access through a local
holding a pointer every live activation lets pass, its `nosync` check passing. -/
theorem atomAt_of_passesPtr {Ψ : St → Prop} {s : St} {ρ : Env} {i : Inst} {lvl n : Nat}
    {k : AtomKind} {a : Atomic} (hi : atomAcc i = some (.loc lvl, n, k, a)) {q : Ptr}
    (hq : ρ[lvl]? = some (.ptr (.val q))) (hΨ : Ψ s) (hs : SyncOK a s)
    (hr : s.passesPtr q false = true) (hw : s.passesPtr q true = true) : AtomAt Ψ s ρ i := by
  unfold AtomAt
  split
  · simp [atomAcc] at hi
  · rw [hi]; exact ⟨hs, q, hq, atomPass_of_passesPtr hΨ n hr hw k⟩

/-- **`ltripleL_checkInstEffect_atom` in `llvm_lvcgen`'s shape** (`specs [...]`, keyed on the
literal `ρ` and `i`): one fact `Φ` that gives the verdict and is kept. -/
theorem lspec_checkInstEffect_atom {ρ : Env} {i : Inst} (Φ : St → Prop)
    (hv : ∀ s, Φ s → AtomAt Φ s ρ i) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (checkInstEffect ρ i : M (List Nat × Option InitPz))
      (fun _ s _ r => Φ s ∧ F r) (fun d _ s _ r => d = ([], none) ∧ Φ s ∧ F r) QE D :=
  (ltripleL_checkInstEffect_atom ρ i Φ Φ F QE D).pre fun _ s _ _ ⟨hΦ, hF⟩ => ⟨⟨hΦ, hv s hΦ⟩, hF⟩

/-- **A plain access's verdict on the fast path**: the access through a local holding a pointer,
the state unchanged (`polPass_fast`), as `AtomAt`'s catch-all reads it. -/
theorem atomAt_plain_fast {Ψ : St → Prop} {s : St} {ρ : Env} {i : Inst} {lvl n : Nat}
    {wr : Bool} (hi : plainAcc i = some (.loc lvl, n, wr)) (ha : atomAcc i = none)
    (hfe : ∀ a, i ≠ .fence a) {q : Ptr} (hq : ρ[lvl]? = some (.ptr (.val q))) (hΨ : Ψ s)
    (hf : s.accessFree = true) : AtomAt Ψ s ρ i :=
  atomAt_of_polAt ha hfe (by unfold PolAt; rw [hi]; exact ⟨q, hq, polPass_fast hΨ hf q n wr⟩)

/-! ## The body view's read-modify-write on a slot -/

/-- **A read-modify-write on an `alloca` slot holding an integer** in the body view's shape
(`LTriple.bodySpecAt`): its update on `x` answers `res` and writes `y` if any; the slot then holds
`y.getD x` (`ltripleL_rmwInt_ownInts` at one element). -/
theorem body_rmwInt_slot {wd : Nat} (hw : 0 < wd) {q : Ptr} {a : Nat} {u : Mem.RmwUpd}
    (x : BitVec wd) (hsz : (Ty.int wd).storeSize < 2 ^ 64) (res : Val) (y : Option (BitVec wd))
    (hu : ∀ rs, u rs (.int wd (.val x)) = .ok (res, y.map fun y => .int wd (.val y)))
    (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (glob (stL.get s)) q (Ty.int wd).storeSize a .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (D : DivPost Event) (F : LProp) :
    LTriple stL (liftMem (·.rmw (.int wd) (.val q) a u) : M Val)
      (fun _ s _ r => (Φ s ∧ True) ∧ (slotI wd q x ∗ F) r)
      (fun v _ s _ r => (v = res ∧ Φ s) ∧ (slotI wd q (y.getD x) ∗ F) r)
      (fun _ _ _ _ => False) D := by
  by_cases hq : q.off.toNat = 0
  · have h := ltripleL_rmwInt_ownInts (q := q) (xs := [x]) (i := 0) (a := a) (u := u) hw
      (by simp) (by rw [hq]; simpa using hsz) res y (fun rs => hu rs) Φ
      (fun s h => by rw [Nat.zero_mul, Ptr.add_zero]; exact hG s h) hkeep F
      (fun _ _ _ _ => False) D
    rw [Nat.zero_mul, Ptr.add_zero, setOpt_single] at h
    refine h.conseq ?_ ?_ ?_
    · rintro _ _ _ r ⟨⟨h, -⟩, hr⟩; exact ⟨h, (sep_slot.1 hr).2⟩
    · rintro v _ _ _ r ⟨hv, hr⟩; exact ⟨hv, sep_slot.2 ⟨hq, hr⟩⟩
    · rintro _ _ _ _ h; exact h
  · exact LTriple.of_false fun _ _ _ r ⟨_, hr⟩ => hq (sep_slot.1 hr).1

/-- **A read-modify-write on an `i32` slot under the slots' facts off the fast path** (`SlotsU`,
`q ∈ ps` the step's side condition; `body_rmwInt_slot`). -/
theorem body_rmwInt32_slot_u {f : FnId} {s₀ : St} {ps : List Ptr} {q : Ptr} {u : Mem.RmwUpd}
    (x : BitVec 32) (res : Val) (y : Option (BitVec 32))
    (hu : ∀ rs, u rs (.int 32 (.val x)) = .ok (res, y.map fun y => .int 32 (.val y)))
    (D : DivPost Event) (F : LProp) :
    LTriple stL (liftMem (·.rmw (.int 32) (.val q) 4 u) : M Val)
      (fun _ s _ r => (SlotsU f s₀ ps s ∧ q ∈ ps) ∧ (slotI 32 q x ∗ F) r)
      (fun v _ s _ r => (v = res ∧ SlotsU f s₀ ps s) ∧ (slotI 32 q (y.getD x) ∗ F) r)
      (fun _ _ _ _ => False) D := by
  by_cases hq : q ∈ ps
  · exact (body_rmwInt_slot (wd := 32) (a := 4) (by decide) x (by decide) res y hu (SlotsU f s₀ ps)
      (fun _ h => (h.acc q hq).1) (fun _ _ h hg => h.keep hg) D F).conseq
      (fun _ _ _ _ ⟨⟨h, _⟩, hr⟩ => ⟨⟨h, trivial⟩, hr⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · exact LTriple.of_false fun _ _ _ _ ⟨⟨_, h⟩, _⟩ => hq h

/-- **An `iN` compare-exchange on an `alloca` slot holding `x`** in the body view's shape
(`LTriple.bodySpecAt`), its spurious failure `sp` taken from the program (a `weak` one's draw,
`spuriousOf` of the oracle's answer, unified when the walk matches the step): the result is
`{ x, x = c ∧ ¬sp }`, the slot holds `n` when the exchange happened, `x` otherwise
(`body_rmwInt_slot`, `cmpxchgUpd_int`). -/
theorem body_cmpxchgInt_slot {wd : Nat} (hw : 0 < wd) {q : Ptr} {a : Nat} (x c n : BitVec wd)
    (sp : Bool) (hsz : (Ty.int wd).storeSize < 2 ^ 64) (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (glob (stL.get s)) q (Ty.int wd).storeSize a .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (D : DivPost Event) (F : LProp) :
    LTriple stL (liftMem (·.rmw (.int wd) (.val q) a
        (cmpxchgUpd (.int wd) (.int wd (.val c)) (.int wd (.val n)) sp)) : M Val)
      (fun _ s _ r => (Φ s ∧ True) ∧ (slotI wd q x ∗ F) r)
      (fun v _ s _ r => (v = .agg [.int wd (.val x),
          .int 1 (.val (if (x == c && !sp) then 1 else 0))] ∧ Φ s) ∧
        (slotI wd q (if (x == c && !sp) then n else x) ∗ F) r)
      (fun _ _ _ _ => False) D := by
  have h := body_rmwInt_slot (u := cmpxchgUpd (.int wd) (.int wd (.val c)) (.int wd (.val n)) sp)
    (a := a) hw x hsz (.agg [.int wd (.val x), .int 1 (.val (if (x == c && !sp) then 1 else 0))])
    (if (x == c && !sp) then some n else none)
    (fun rs => by rw [cmpxchgUpd_int]; generalize (x == c && !sp) = b; cases b <;> rfl)
    Φ hG hkeep D F
  have hg : (if (x == c && !sp) then some n else none).getD x =
      if (x == c && !sp) then n else x := by
    generalize (x == c && !sp) = b; cases b <;> rfl
  rw [hg] at h
  exact h

/-- **The module's `nosync` check at the end of an atomic step** (`nosyncLate`), no `nosync`
activation live: nothing, the state as it was. -/
theorem nosyncLate_run {m : Module} {i : Inst} {s : St} (h : s.acts.any (·.nosync) = false)
    (o : Orc) : (nosyncLate m i : M Unit).run o s = .ret [] (.ok (), s) := by
  unfold nosyncLate
  split
  · rfl
  · split
    · rw [M.run_get_bind]
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      rfl
    · rfl

/-- **`nosyncLate` in the body view's shape** (`LTriple.bodySpec0`): `Φ` kept, when it excludes a
live `nosync` activation (`hΦ`); never UB. -/
theorem body_nosyncLateKeep (m : Module) (i : Inst) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → s.acts.any (·.nosync) = false) (D : DivPost Event) (F : LProp) :
    LTriple stL (nosyncLate m i : M Unit) (fun _ s _ r => (Φ s ∧ True) ∧ F r)
      (fun d _ s _ r => (d = () ∧ Φ s) ∧ F r) (fun _ _ _ _ => False) D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, ⟨hΦs, _⟩, hF⟩ => ?_⟩
  rw [wp_eq, nosyncLate_run (hΦ s hΦs) o]
  exact ⟨hwf, b, c, hj, r₁, r₂, hr, hR, ⟨rfl, hΦs⟩, hF⟩

/-- **A `cmpxchg`'s write check on the fast path** (`checkCasWrite`): nothing, the state as it
was, whatever its result; any other instruction's is nothing anywhere. -/
theorem checkCasWrite_run_free {ρ : Env} {i : Inst} {v : Val} {s : St}
    (h : s.accessFree = true) (o : Orc) :
    (checkCasWrite ρ i v : M Unit).run o s = .ret [] (.ok (), s) := by
  cases i <;> simp only [checkCasWrite]
  case cmpxchg =>
    split
    · rw [M.run_get_bind]
      simp only [h, ↓reduceIte]
      rfl
    · rfl
  all_goals rfl

/-- **`checkCasWrite` in the body view's shape** (`LTriple.bodySpec0`): `Φ` kept, when it gives the
fast path (`hΦ`); never UB. -/
theorem body_checkCasWriteKeep (ρ : Env) (i : Inst) (v : Val) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → s.accessFree = true) (D : DivPost Event) (F : LProp) :
    LTriple stL (checkCasWrite ρ i v : M Unit) (fun _ s _ r => (Φ s ∧ True) ∧ F r)
      (fun d _ s _ r => (d = () ∧ Φ s) ∧ F r) (fun _ _ _ _ => False) D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, ⟨hΦs, _⟩, hF⟩ => ?_⟩
  rw [wp_eq, checkCasWrite_run_free (hΦ s hΦs) o]
  exact ⟨hwf, b, c, hj, r₁, r₂, hr, hR, ⟨rfl, hΦs⟩, hF⟩

/-- **`nosyncLate` in `llvm_lvcgen`'s shape** (`specs [...]`, keyed on the literal `m` and `i`):
one fact `Φ` that excludes a live `nosync` activation, kept. -/
theorem lspec_nosyncLate {m : Module} {i : Inst} (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → s.acts.any (·.nosync) = false) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (nosyncLate m i : M Unit) (fun _ s _ r => Φ s ∧ F r)
      (fun d _ s _ r => d = () ∧ Φ s ∧ F r) QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hΦs, hF⟩ => ?_⟩
  rw [wp_eq, nosyncLate_run (hΦ s hΦs) o]
  exact ⟨hwf, b, c, hj, r₁, r₂, hr, hR, rfl, hΦs, hF⟩

/-! A `monotonic` access does not synchronise: the module's `nosync` check after it is nothing
(`nosyncLate`), whatever the state, as the body walk takes it. -/

theorem maySync_monotonic (sc : SyncScope) : Atomic.maySync ⟨.monotonic, sc⟩ = false := by
  simp [Atomic.maySync]

theorem Spec.nosyncLate_load_mono (m : Module) (t : Ty) (p : Opd) (al : Nat) (vol : Bool)
    (md : ValMd) (sc : SyncScope) (sp : AccSpace) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (nosyncLate m (.load t p al vol md (some ⟨.monotonic, sc⟩) sp)) (Q ()) Q E :=
  triple_of_eq_wp (y := (pure () : M Unit))
    (by simp [nosyncLate, Inst.syncAtomic?, maySync_monotonic])
    fun o s h hq => by rw [M.wp_pure]; exact hq

theorem Spec.nosyncLate_store_mono (m : Module) (t : Ty) (v p : Opd) (al : Nat) (vol : Bool)
    (sc : SyncScope) (sp : AccSpace) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (nosyncLate m (.store t v p al vol (some ⟨.monotonic, sc⟩) sp)) (Q ()) Q E :=
  triple_of_eq_wp (y := (pure () : M Unit))
    (by simp [nosyncLate, Inst.syncAtomic?, maySync_monotonic])
    fun o s h hq => by rw [M.wp_pure]; exact hq

theorem Spec.nosyncLate_rmw_mono (m : Module) (op : RmwOp) (t : Ty) (p v : Opd) (al : Nat)
    (vol : Bool) (sc : SyncScope) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (nosyncLate m (.atomicrmw op t p v al vol ⟨.monotonic, sc⟩)) (Q ()) Q E :=
  triple_of_eq_wp (y := (pure () : M Unit))
    (by simp [nosyncLate, Inst.syncAtomic?, maySync_monotonic])
    fun o s h hq => by rw [M.wp_pure]; exact hq

theorem Spec.nosyncLate_cmpxchg_mono (m : Module) (t : Ty) (p c n : Opd) (al : Nat)
    (weak vol : Bool) (sc : SyncScope) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (nosyncLate m (.cmpxchg t p c n al weak vol .monotonic .monotonic sc)) (Q ()) Q E :=
  triple_of_eq_wp (y := (pure () : M Unit))
    (by simp [nosyncLate, Inst.syncAtomic?, cmpxchgSync, maySync_monotonic])
    fun o s h hq => by rw [M.wp_pure]; exact hq

attribute [bwalk_spec] Spec.nosyncLate_load_mono Spec.nosyncLate_store_mono
  Spec.nosyncLate_rmw_mono Spec.nosyncLate_cmpxchg_mono

end

end LLVM2Lean.IR.Own

-- The memory steps of the atomics, as the body walk takes them: an atomic `load` or `store` is the
-- plain access, a `fence` nothing, `cmpxchg` and an integer `atomicrmw` the read-modify-write
-- (`IR/Spec/Inst.lean`).
attribute [bwalk_spec] LLVM2Lean.IR.Spec.exec_load_atomic LLVM2Lean.IR.Spec.exec_store_atomic
  LLVM2Lean.IR.Spec.exec_fence LLVM2Lean.IR.Spec.exec_cmpxchg LLVM2Lean.IR.Spec.exec_atomicrmw_int
