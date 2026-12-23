import Equiv.Whole.ArgvStrStepMemOf
import Equiv.Sim.MemIntrSiteNull

/-!
# The `Intrinsic.exec` half of the memory intrinsics' arm

`MemIntrArmStmt` (`ArgvStrStepMemOf`) is proved in `ArgvStrStepMemIntr` by walking `fnStep` at a
`call` of `memcpy`, `memmove` or `memset`: `beginCall`'s `.intrinsic` prefix (`evalCallArgs`, no
`tail` hide), then `Intrinsic.exec`, then `callResult` at `{}` attributes. This file holds the seam
between the two halves: `IntrExecStmt`, the `Intrinsic.exec` run related by `SS` on evaluated
arguments.

**Premises at the seam** (what the fold supplies at the reached configuration `x`):
* `i` is `memcpy`, `memmove` or `memset`, the interpreter cap is off (`bulk = none`, `cfg = {}`);
* the `isvolatile` argument is the literal `i1 false` (`memIntrCallOk`'s `falseLit`, through
  `MemIntrSim4.volArg`);
* at every state the precondition admits, the state is on the effect checks' fast path
  (`MemStrHyp.free`) and every accessed argument (`intrAccVals`: `memcpy`'s and `memmove`'s
  destination and source, `memset`'s destination) is a pointer off `sb` whose block, if dead, ends
  at or below `sb`'s address (`SbAbove`), or poison (`AccValStr`, from `MemStrHyp.acc`).

**Statements.** `intrAccVals`, `AccValStr`, `IntrExecStmt`.

**Proof** (`intrExec_ss : IntrExecStmt`). On
the fast path (`accessFree`), `Intrinsic.exec` at a non-volatile `memcpy`/`memmove`
(`Equiv.Ops.copyExec_run_pp`) or `memset` (`Equiv.Ops.memsetExec_run`, `memsetExec_run_poison`) is
one memory function (`Mem.memcpy`/`Mem.memmove`/`Mem.memset`) followed by `memsetOut`'s state update
(`ssAt_memsetOut`). The memory functions are `WriteStr sb` at `AccPtr` destinations and sources
(`writeStr_copy`, `writeStr_memset`, through `MemStrEq.memcpy`/`memmove`/`memset`); every other run
(signature, length or argument-count error) is the same error at the same state on both sides
(`copy_sigErr`, `copy_lenErr`, `memset_err`). No new premise; the rule-6 instance is in
`ArgvStrStepMemIntrExecExamples` (`g7w_memcpy.ll`'s first `memcpy`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-- The accessed arguments of a memory intrinsic, among its evaluated arguments: `memcpy`'s and
`memmove`'s destination and source, `memset`'s destination (`accOpds`, on values). -/
def intrAccVals : Intrinsic → List Val → List Val
  | .memcpy, d :: s :: _ | .memmove, d :: s :: _ => [d, s]
  | .memset, d :: _ => [d]
  | _, _ => []

/-- An accessed argument off `sb` (`MemStrHyp.acc`'s conclusion): a pointer with provenance off
`sb`, whose block, if dead, ends at or below `sb`'s address, or poison. -/
def AccValStr (sb : BlockId) (m : Mem) (v : Val) : Prop :=
  (∃ r : Ptr, v = .ptr (.val r) ∧ r.blk ≠ sb ∧ SbAbove sb m r.blk) ∨ v = .ptr .poison

/-- **The `Intrinsic.exec` half** (module docstring): the run of `memcpy`, `memmove` or `memset`
without the cap, on non-volatile evaluated arguments, from related states whose `"todo"` side is on
the fast path with its accessed arguments off `sb`, is related by `SS` with equal results. A `Prop`;
nothing assumes it. -/
def IntrExecStmt : Prop :=
  ∀ (sb : BlockId) (o : Orc) (P : St → Prop) (i : Intrinsic) (args : List Val) (fty : FnTy)
    (fp : FpCfg),
    (i = .memcpy ∨ i = .memmove ∨ i = .memset) →
    args[3]? = some (.int 1 (.val 0)) →
    (∀ s, P s → s.accessFree = true ∧ ∀ v ∈ intrAccVals i args, AccValStr sb s.mem v) →
    SS sb o P Eq
      (haveI : Who := Who.main; (Intrinsic.exec i args fty { bulkLimit := none, fp := fp } : M Val))
      (haveI : Who := Who.main; (Intrinsic.exec i args fty { bulkLimit := none, fp := fp } : M Val))

/-- Rule 6: at `memset(p, 0, 4, false)` with `p` off `sb`, the accessed argument is `p`. -/
example : intrAccVals .memset [.ptr (.val ⟨3, 0, []⟩), .int 8 (.val 0), .int 64 (.val 4),
    .int 1 (.val 0)] = [.ptr (.val ⟨3, 0, []⟩)] := rfl

/-- Mutation: a destination into `sb` is not `AccValStr`. -/
example (sb : BlockId) (m : Mem) : ¬ AccValStr sb m (.ptr (.val ⟨sb, 0, []⟩)) := by
  rintro (⟨r, hr, hb, -⟩ | h)
  · cases hr; exact hb rfl
  · cases h

/-! ## The proof -/

section
variable {sb : BlockId} {o : Orc}

theorem ssAt_memsetOut {x : M Val} {f : Mem → Except Outcome Mem} {s s' : St}
    (hx : x.run o s = Equiv.Ops.memsetOut s ((f s.mem).map ((), ·)))
    (hy : x.run o s' = Equiv.Ops.memsetOut s' ((f s'.mem).map ((), ·)))
    (hw : WriteStr sb f s.mem s'.mem) (hs : ArgvStrEq sb s s') (hB : StrBound sb s'.mem) :
    SSAt sb o Eq x x s s' := by
  obtain ⟨hok, herr⟩ := hw
  refine ⟨fun l r t h => ?_, fun d h => ?_⟩
  · rw [hx] at h
    cases e1 : f s.mem with
    | ok m1 =>
      rw [e1] at h; cases h
      obtain ⟨m1', e2, hm, hb⟩ := hok m1 e1
      exact ⟨_, _, by rw [hy, e2]; rfl, SRes.refl _, hs.setMem hm, hb⟩
    | error e =>
      rw [e1] at h; cases h
      exact ⟨_, _, by rw [hy, herr e e1]; rfl, SRes.refl _, hs, hB⟩
  · rw [hx] at h
    cases e1 : f s.mem <;> rw [e1] at h <;> cases h

end

variable {sb : BlockId} {m m' : Mem}

theorem writeStr_copy (move : Prop) [Decidable move] (h : MemStrEq sb m m') (hB : StrBound sb m')
    {qd qa : PPtr} (hd : AccPtr sb m qd) (ha : AccPtr sb m qa) (n : Nat) :
    WriteStr sb (fun x => if move then x.memmove qd qa n else x.memcpy qd qa n) m m' := by
  by_cases hm : move
  · simp only [hm, ite_true]
    by_cases h0 : n = 0
    · subst h0; exact ⟨fun m1 e => by simp [Mem.memmove] at e; subst e; exact ⟨m', by simp [Mem.memmove], h, hB⟩,
        fun e he => by simp [Mem.memmove] at he⟩
    rcases hd with ⟨d, rfl, hdb, hdl⟩ | rfl <;> rcases ha with ⟨a, rfl, hab, hal⟩ | rfl
    · exact h.memmove hB hdb hab hdl hal n
    all_goals
      exact ⟨fun m1 e => by simp [Mem.memmove, h0, Mem.deref, Mem.bulkRefusal, Mem.firstUB, Mem.ub] at e,
        fun e he => by simp [Mem.memmove, h0, Mem.deref, Mem.bulkRefusal, Mem.firstUB, Mem.ub] at he ⊢; exact he⟩
  · simp only [hm, ite_false]
    by_cases h0 : n = 0
    · subst h0; exact ⟨fun m1 e => by simp [Mem.memcpy] at e; subst e; exact ⟨m', by simp [Mem.memcpy], h, hB⟩,
        fun e he => by simp [Mem.memcpy] at he⟩
    rcases hd with ⟨d, rfl, hdb, hdl⟩ | rfl <;> rcases ha with ⟨a, rfl, hab, hal⟩ | rfl
    · exact h.memcpy hB hdb hab hdl hal n
    all_goals
      exact ⟨fun m1 e => by simp [Mem.memcpy, h0, Mem.deref, Mem.bulkRefusal, Mem.firstUB, Mem.ub] at e,
        fun e he => by simp [Mem.memcpy, h0, Mem.deref, Mem.bulkRefusal, Mem.firstUB, Mem.ub] at he ⊢; exact he⟩

theorem writeStr_memset (h : MemStrEq sb m m') (hB : StrBound sb m') {qd : PPtr}
    (hd : AccPtr sb m qd) (v : PVal 8) (n : Nat) :
    WriteStr sb (fun x => x.memset qd v n) m m' := by
  rcases hd with ⟨d, rfl, hdb, hdl⟩ | rfl
  · exact h.memset hB hdb hdl v n
  by_cases h0 : n = 0
  · subst h0
    refine ⟨fun m1 e => ?_, fun e he => ?_⟩
    · simp [Mem.memset, pure, Except.pure] at e; subst e
      exact ⟨m', by simp [Mem.memset, pure, Except.pure], h, hB⟩
    · simp [Mem.memset, pure, Except.pure] at he
  refine ⟨fun m1 e => ?_, fun e he => ?_⟩
  · simp [Mem.memset, h0, Mem.deref, Mem.ub, bind, Except.bind] at e
  · simp [Mem.memset, h0, Mem.deref, Mem.ub, bind, Except.bind] at he ⊢; exact he

section
variable [Who]
theorem copy_sigErr (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove) (fty : FnTy)
    (h : ∀ a b w c, fty.params ≠ [a, b, .int w, c]) (qd qa : PPtr) (n : Val) (fp : FpCfg) (o : Orc) (s : St) :
    (Intrinsic.exec i [.ptr qd, .ptr qa, n, .int 1 (.val 0)] fty { bulkLimit := none, fp := fp } : M Val).run o s =
      .ret [] (.error (.illFormed "memcpy: signature"), s) := by
  rcases hi with rfl | rfl <;> simp only [Intrinsic.exec, Val.asPtr_ptr, pure_bind] <;> split
  all_goals first | (exfalso; exact h _ _ _ _ ‹_›) | rfl

theorem copy_lenErr (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove) {fty : FnTy} {a b d : Ty}
    {w : Nat} (hp : fty.params = [a, b, .int w, d]) (qd qa : PPtr) (n : Val)
    (hn : ∀ nb : BitVec w, n ≠ .int w (.val nb)) (fp : FpCfg) (o : Orc) :
    ∃ e, ∀ s : St, (Intrinsic.exec i [.ptr qd, .ptr qa, n, .int 1 (.val 0)] fty { bulkLimit := none, fp := fp } : M Val).run o s =
      .ret [] (.error e, s) := by
  rcases hi with rfl | rfl <;> simp only [Intrinsic.exec, Val.asPtr_ptr, pure_bind, hp, memLen] <;>
  all_goals
    unfold Val.asInt
    split
    · rename_i w' y
      split
      · subst_vars
        cases y with
        | val nb => exact absurd rfl (hn nb)
        | poison => exact ⟨_, fun s => rfl⟩
      · exact ⟨_, fun s => rfl⟩
    · exact ⟨_, fun s => rfl⟩

theorem memset_err {fty : FnTy} (qd : PPtr) (v n : Val) (fp : FpCfg)
    (h : ¬ ∃ (a b d : Ty) (w : Nat) (x : PVal 8) (nb : BitVec w), fty.params = [a, b, .int w, d] ∧ v = .int 8 x ∧ n = .int w (.val nb)) (o : Orc) :
    ∃ e, ∀ s : St, (Intrinsic.exec .memset [.ptr qd, v, n, .int 1 (.val 0)] fty { bulkLimit := none, fp := fp } : M Val).run o s =
      .ret [] (.error e, s) := by
  simp only [Intrinsic.exec, Val.asPtr_ptr, pure_bind, memLen]
  unfold Val.asInt
  split
  · rename_i w' x
    split
    · subst_vars
      split
      · rename_i a b w d hp
        simp only [pure_bind]
        split
        · rename_i w'' y
          split
          · subst_vars
            cases y with
            | val nb => exact absurd ⟨a, b, d, w'', x, nb, hp, rfl, rfl⟩ h
            | poison => exact ⟨_, fun s => rfl⟩
          · exact ⟨_, fun s => rfl⟩
        · exact ⟨_, fun s => rfl⟩
      · exact ⟨_, fun s => rfl⟩
    · exact ⟨_, fun s => rfl⟩
  · exact ⟨_, fun s => rfl⟩
end

theorem accPtr_cases {sb : BlockId} {mm : Mem} {q : PPtr} (h : AccPtr sb mm q) :
    q = .poison ∨ ∃ x, q = .val x := by
  rcases h with ⟨r, rfl, -⟩ | rfl
  · exact .inr ⟨r, rfl⟩
  · exact .inl rfl

/-- The `memcpy`/`memmove` arm of `intrExec_ss`, at two access pointers. -/
theorem ssAt_copy {sb : BlockId} {o : Orc} (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove)
    (fty : FnTy) (fp : FpCfg) (qd qa : PPtr) (n : Val) {s s' : St} (hfree : s.accessFree = true)
    (hqd : AccPtr sb s.mem qd) (hqa : AccPtr sb s.mem qa) (hs : ArgvStrEq sb s s')
    (hB : StrBound sb s'.mem) :
    SSAt sb o Eq (haveI : Who := Who.main;
        (Intrinsic.exec i [.ptr qd, .ptr qa, n, .int 1 (.val 0)] fty { bulkLimit := none, fp := fp } : M Val))
      (haveI : Who := Who.main;
        (Intrinsic.exec i [.ptr qd, .ptr qa, n, .int 1 (.val 0)] fty { bulkLimit := none, fp := fp } : M Val)) s s' := by
  letI : Who := Who.main
  have hfree' : s'.accessFree = true := by rw [accessFree_eq hs]; exact hfree
  by_cases hsig : ∃ (a b d : Ty) (w : Nat), fty.params = [a, b, .int w, d]
  · obtain ⟨a, b, d, w, hp⟩ := hsig
    by_cases hn : ∃ nb : BitVec w, n = .int w (.val nb)
    · obtain ⟨nb, rfl⟩ := hn
      exact ssAt_memsetOut
        (Equiv.Ops.copyExec_run_pp i hi fty w a b d hp qd qa (accPtr_cases hqd) (accPtr_cases hqa)
          nb fp o s hfree)
        (Equiv.Ops.copyExec_run_pp i hi fty w a b d hp qd qa (accPtr_cases hqd)
          (accPtr_cases hqa) nb fp o s' hfree')
        (writeStr_copy (i = .memmove) hs.mem hB hqd hqa nb.toNat) hs hB
    · obtain ⟨e, he⟩ := copy_lenErr i hi hp qd qa n (fun nb h => hn ⟨nb, h⟩) fp o
      exact SSAt.of_run (he s) (he s') (SRes.refl _) hs hB
  · have h := fun a b w d => fun hp : fty.params = [a, b, .int w, d] => hsig ⟨a, b, d, w, hp⟩
    exact SSAt.of_run (copy_sigErr i hi fty h qd qa n fp o s) (copy_sigErr i hi fty h qd qa n fp o s')
      (SRes.refl _) hs hB

/-- The `memset` arm of `intrExec_ss`, at an access pointer. -/
theorem ssAt_memset {sb : BlockId} {o : Orc} (fty : FnTy) (fp : FpCfg) (qd : PPtr) (v n : Val)
    {s s' : St} (hfree : s.accessFree = true) (hqd : AccPtr sb s.mem qd) (hs : ArgvStrEq sb s s')
    (hB : StrBound sb s'.mem) :
    SSAt sb o Eq (haveI : Who := Who.main;
        (Intrinsic.exec .memset [.ptr qd, v, n, .int 1 (.val 0)] fty { bulkLimit := none, fp := fp } : M Val))
      (haveI : Who := Who.main;
        (Intrinsic.exec .memset [.ptr qd, v, n, .int 1 (.val 0)] fty { bulkLimit := none, fp := fp } : M Val)) s s' := by
  letI : Who := Who.main
  have hfree' : s'.accessFree = true := by rw [accessFree_eq hs]; exact hfree
  by_cases hok : ∃ (a b d : Ty) (w : Nat) (x : PVal 8) (nb : BitVec w),
      fty.params = [a, b, .int w, d] ∧ v = .int 8 x ∧ n = .int w (.val nb)
  · obtain ⟨a, b, d, w, x, nb, hp, rfl, rfl⟩ := hok
    have hrun : ∀ t : St, t.accessFree = true →
        (Intrinsic.exec .memset [.ptr qd, .int 8 x, .int w (.val nb), .int 1 (.val 0)] fty { bulkLimit := none, fp := fp }
          : M Val).run o t = Equiv.Ops.memsetOut t ((t.mem.memset qd x nb.toNat).map ((), ·)) := by
      intro t ht
      rcases accPtr_cases hqd with rfl | ⟨q, rfl⟩
      · exact Equiv.Ops.memsetExec_run_poison fty w a b d hp x nb fp o t ht
      · rw [Equiv.Ops.memsetExec_run fty w a b d hp q x nb fp o t ht]
        cases t.mem.memset (.val q) x nb.toNat <;> rfl
    exact ssAt_memsetOut (hrun s hfree) (hrun s' hfree') (writeStr_memset hs.mem hB hqd x nb.toNat)
      hs hB
  · obtain ⟨e, he⟩ := memset_err qd v n fp hok o
    exact SSAt.of_run (he s) (he s') (SRes.refl _) hs hB

theorem intrExec_ss : IntrExecStmt := by
  intro sb o P i args fty fp hi h3 hP s s' hPs hs hB
  obtain ⟨hfree, hacc⟩ := hP s hPs
  match args, h3 with
  | d :: a :: n :: vol :: _ :: _, _ =>
    exact SSAt.of_run (r := .error (.illFormed "intrinsic: argument count"))
      (by rcases hi with rfl | rfl | rfl <;> rfl) (by rcases hi with rfl | rfl | rfl <;> rfl)
      (SRes.refl _) hs hB
  | [d, a, n, vol], h3 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h3
    subst h3
    rcases hi with rfl | rfl | rfl
    · obtain ⟨qd, rfl, hqd⟩ := accPtr_of (hacc d (by simp [intrAccVals]))
      obtain ⟨qa, rfl, hqa⟩ := accPtr_of (hacc a (by simp [intrAccVals]))
      exact ssAt_copy _ (.inl rfl) fty fp qd qa n hfree hqd hqa hs hB
    · obtain ⟨qd, rfl, hqd⟩ := accPtr_of (hacc d (by simp [intrAccVals]))
      obtain ⟨qa, rfl, hqa⟩ := accPtr_of (hacc a (by simp [intrAccVals]))
      exact ssAt_copy _ (.inr rfl) fty fp qd qa n hfree hqd hqa hs hB
    · obtain ⟨qd, rfl, hqd⟩ := accPtr_of (hacc d (by simp [intrAccVals]))
      exact ssAt_memset fty fp qd a n hfree hqd hs hB

end Equiv.Whole.ArgvStrEq
