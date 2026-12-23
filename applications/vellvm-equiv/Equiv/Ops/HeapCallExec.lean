import Equiv.Ops.MemInv
import LLVM2Lean.IR.Sem.RunSimp
import LLVM2Lean.IR.Sem.Libc

/-!
# `malloc` and `free` as LLVM2Lean's built-ins (exec layer)

The op layer (`MemInv.malloc`, `MemInv.free`, `Ops/MemInv.lean`) relates Vellvm's handlers to
`Mem.malloc`/`Mem.free`. A call to `@malloc`/`@free` in LLVM2Lean does not run `Mem.malloc`/`Mem.free`
alone: it runs the built-in `Libc.execAlloc` (`Sem/Libc/Stdlib.lean:39`), which wraps them.

* `malloc(n)`: `natArg`, then `heapAlloc` (`allocOk`: the interpreter cap `heapLimit`; the first
  internal choice, failure when it answers 1; the second, the address), then `Mem.malloc`, then
  `errnoSet` (no write for a non-null result). `mallocExec_run` computes the run with
  `heapLimit = none` and the failure choice not taken: it is `Mem.malloc`'s answer (`mallocOut`).
* `free(p)`: `freeChecked` (`Sem/Libc/Base.lean:539`): `resolveP` (nothing for a pointer with
  provenance), `freeGuard` (a `nofree`/`nofreeobj` parameter; `checkFree`, the live activations'
  `nofree`; C++'s family checks, which never fire for `free` of a `malloc` block), `Mem.free`, the
  callback cut (`extFreeCut?`), then `fnNofreeWhy`. `freeExec_run` computes the run under the
  hypotheses that none of those checks fires (`hpa`, `hff`, `hcut`): it is `Mem.free`'s answer
  (`freeOut`).

`mallocExec_agree` and `freeExec_agree` compose these with the op layer: the built-in's result
and `MemInv` after it, related to Vellvm's `handle_malloc`/`handle_free`. `malloc`'s out-of-memory
answer is a no-claim (`.error .oom`, MemBound).

What the hypotheses mean at the call site: `hpa` is the declaration's parameter attributes
(Corr's `heapDeclOk` relates the declaration); `hff` and `hcut` hold when no live
activation forbids frees (no `nofree` function on the stack, no external call's callback), which
the run hypotheses give. The call-site lemmas (`mallocSite_sim`/`freeSite_sim`) consume these.
-/

namespace Equiv.Ops
open LLVM2Lean LLVM2Lean.IR FVM
variable [Who]

/-- The run of `Mem.malloc`'s answer in LLVM2Lean's `malloc` built-in, after its two choices. -/
def mallocOut (s : St) : Except Outcome (Ptr × Mem) → T Event (Except Outcome Libc.Res × St)
  | .ok (q, m) => .ret [] (.ok (.ret (.ptr (.val q))), s.setMem m)
  | .error e => .ret [] (.error e, s)

theorem mallocExec_run (cfg : SemCfg) (hl : cfg.heapLimit = none) (e : EnvFrame) (dc : Decl)
    (nb : BitVec 64) (o : Orc) (s : St)
    (hok : o.int (HasTicks.tick s .int) ≠ 1) (hmax : nb.toNat < Mem.maxAlloc)
    (hb : 0 < s.mem.blocks.size) :
    (Libc.execAlloc cfg .malloc e dc [.int 64 (.val nb)] : M Libc.Res).run o s =
      mallocOut (HasTicks.bump (HasTicks.bump s .int) .int)
        (s.mem.malloc .malloc nb.toNat 16 true
          (o.int (HasTicks.tick (HasTicks.bump s .int) .int))) := by
  unfold Libc.execAlloc Libc.natArg Libc.heapAlloc Libc.allocOk Libc.allocSucceeds Libc.heapFits
  simp only [hl, Val.asInt_int, bind_assoc, pure_bind, access_mem, memAccess_malloc]
  rw [SemM.run_bind, SemM.run_choose]
  simp only [T.ret_bind, T.prepend_nil]
  rw [SemM.run_bind, SemM.run_choose]
  simp only [T.ret_bind, T.prepend_nil]
  rw [SemM.run_bind, run_liftMem]
  have hm : (HasTicks.bump (HasTicks.bump s ChoiceKind.int) ChoiceKind.int).mem = s.mem := rfl
  simp only [Orc.get, hm, show (o.int (HasTicks.tick s ChoiceKind.int) != 1 && true) = true by
    simpa using hok]
  generalize hr : s.mem.malloc Fam.malloc nb.toNat 16 true
    (o.int (HasTicks.tick (HasTicks.bump s ChoiceKind.int) ChoiceKind.int)) = r
  rcases r with e' | ⟨q, m'⟩
  · rfl
  · have hq : q ≠ Ptr.null := by
      intro hq; subst hq
      unfold Mem.malloc at hr
      simp only [Bool.not_true, Bool.false_or, show ¬ Mem.maxAlloc ≤ nb.toNat by omega,
        decide_false] at hr
      obtain ⟨x, -, hp, -⟩ := Mem.alloc_eq_ok hr
      have : (0 : Nat) = s.mem.blocks.size := congrArg Ptr.blk hp
      omega
    simp only [T.ret_bind, T.prepend_nil, Libc.errnoSet, Libc.isNullVal, Libc.isNullArg,
      hq, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl


def freeOut (s : St) : Except Outcome Mem → T Event (Except Outcome Libc.Res × St)
  | .ok m => .ret [] (.ok (.ret .unit), s.setMem m)
  | .error e => .ret [] (.error e, s)

omit [Who] in
theorem checkFree_run (q : Ptr) (o : Orc) (s : St)
    (hff : s.freeForbiddenVia q.blk (some q) = false) :
    (checkFree q.blk (some q) (some .malloc) : M Unit).run o s = .ret [] (.ok (), s) := by
  unfold checkFree
  rw [SemM.run_bind, run_get]
  simp only [T.ret_bind, T.prepend_nil, hff, Bool.false_eq_true, ↓reduceIte, HeapReg.freeNote_mem]
  rfl

theorem freeGuard_run (dc : Decl) (pa : ParamAttrs) (q : Ptr) (nr : Bool) (o : Orc) (s : St)
    (hq : q ≠ Ptr.null) (hpa : pa.nofree = false ∧ pa.nofreeobj = false)
    (hff : s.freeForbiddenVia q.blk (some q) = false)
    (hfam : ∀ k fam, s.mem.fixedOf q.blk = some k → k.kind = .heap fam → fam = .malloc) :
    (Libc.freeGuard dc pa (.val q) (some .malloc) none true nr : M (Option String)).run o s =
      .ret [] (.ok none, s) := by
  have hnf : s.fnNofreeOnly q.blk (some q) = false := by simp [StG.fnNofreeOnly, hff]
  -- `Fam.cxxOpen` is false against the C library's own blocks (`Fam.lib`/`libRO`,
  -- llvm2lean IR/Sem/Libc/Base.lean:758-759), so `cxxMismatch` (:771-785) needs the family
  -- from `hfam`.
  have hmis : ∀ k l, s.mem.fixedOf q.blk = some k → Libc.cxxMismatch dc Fam.malloc none k l = none := by
    intro k l hk; unfold Libc.cxxMismatch
    split
    · rfl
    · split
      · next b hb => simp [hfam k b hk hb]
      · rfl
  have hun : ∀ k l, s.mem.fixedOf q.blk = some k → Libc.cxxUnsettled dc Fam.malloc k l = none := by
    intro k l hk; unfold Libc.cxxUnsettled
    split
    · rfl
    split
    · next b hb => simp [hfam k b hk hb]
    · rfl
  unfold Libc.freeGuard
  simp only [hq, hpa, ne_eq, not_false_eq_true, ↓reduceIte, Bool.and_false,
    Bool.false_eq_true, Option.isSome_some, Bool.true_and, access_mem, memAccess_fixedOf,
    memAccess_liveOf, Bool.or_self]
  rw [SemM.run_bind, run_get]; simp only [T.ret_bind, T.prepend_nil]
  rw [SemM.run_bind, checkFree_run q o s hff]; simp only [T.ret_bind, T.prepend_nil]
  simp only [hnf, Bool.false_eq_true, ↓reduceIte]
  split
  · rw [SemM.run_bind, run_memRead]; simp only [T.ret_bind, T.prepend_nil]
    cases hk : s.mem.fixedOf q.blk with
    | none => rfl
    | some k =>
      simp only
      rw [SemM.run_bind, run_memRead]; simp only [T.ret_bind, T.prepend_nil, hmis k _ hk, hun k _ hk]
      rfl
  · rfl

omit [Who] in
/-- **A pointer `Mem.free` accepts is not at the address 0** in a well-formed memory: it starts a
block other than the null block (`q.off = 0`, `q.blk ≠ 0`), whose address is nonzero
(`Mem.Placed.base`, `Layout.Static.nonnull`). So `freeExec_run`'s `hz` holds wherever `free`
succeeds; llvm2lean's `deallocArg` (`Libc/Base.lean:306`) sends only address 0 to
null. -/
theorem addrOf_ne_zero_of_free {m m' : Mem} (hw : m.Wf) {q : Ptr} (hb : q.blk ≠ 0)
    (hr : m.free .malloc (.val q) = .ok m') : m.addrOf q ≠ some 0 := by
  have hq : q ≠ Ptr.null := fun h => hb (congrArg Ptr.blk h)
  cases hk : m.meta? q.blk with
  | none => simp [Mem.free, hq, hk, Mem.ub] at hr
  | some k =>
    have hoff : q.off = 0 := by
      by_cases ho : q.off = 0
      · exact ho
      · simp only [Mem.free, hq, hk, ↓reduceIte, Mem.ub] at hr
        split at hr
        · cases hr
        · simp_all
    have hnz := (hw.placed.base q.blk k hk hb).nonnull
    simp only [Mem.addrOf, hk, hoff, Option.map_some, ne_eq, Option.some.injEq]
    intro h; apply hnz
    have h' : k.addr = 0 := by simpa using h
    simp [h']

/-- **`free` of a non-null pointer through LLVM2Lean's built-in** is `Mem.free` of it. `hz`:
llvm2lean's `deallocArg` (`Libc/Base.lean:306`) frees `null` instead of a pointer whose
address is 0, so without `hz` the call returns `freeOut s (.ok s.mem)`. D-0043's restated program
shows that case. `addrOf_ne_zero_of_free` discharges `hz` wherever `free` succeeds. -/
theorem freeExec_run (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (q : Ptr) (o : Orc) (s : St)
    (hq : q ≠ Ptr.null)
    (hpa : (paramAt dc.paramAttrs 0).nofree = false ∧
      (paramAt dc.paramAttrs 0).nofreeobj = false)
    (hff : s.freeForbiddenVia q.blk (some q) = false)
    (hcut : ∀ m : Mem, (s.setMem m).extFreeCut? q.blk = none)
    (hfam : ∀ k fam, s.mem.fixedOf q.blk = some k → k.kind = .heap fam → fam = .malloc)
    (hz : s.mem.addrOf q ≠ some 0) :
    (Libc.execAlloc cfg .free e dc [.ptr (.val q)] : M Libc.Res).run o s =
      freeOut s (s.mem.free .malloc (.val q)) := by
  unfold Libc.execAlloc Libc.freeChecked
  simp only [Val.asPtr, PPtr.resolveP, PPtr.resolveR, pure_bind, bind_assoc]
  rw [SemM.run_bind, PPtr.fixedR_run]
  simp only [T.ret_bind, T.prepend_nil, Libc.deallocArg_val, PPtr.addrF_fixedP, PPtr.addr?_val, hz,
    ↓reduceIte]
  rw [SemM.run_bind, freeGuard_run dc _ q _ o s hq hpa hff hfam]
  simp only [T.ret_bind, T.prepend_nil, access_mem, memAccess_free]
  rw [SemM.run_bind, run_memWrite]
  cases hm : s.mem.free Fam.malloc (PPtr.val q) with
  | error e' => rfl
  | ok m =>
    simp only [T.ret_bind, T.prepend_nil, hq, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [SemM.run_bind, SemM.run_bind, run_get]
    simp only [T.ret_bind, T.prepend_nil, hcut m]
    rfl


section Agree
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Handlers.Intrinsics
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

theorem mallocExec_agree (μ : MemMap) (gs) (vs : VState) (s : St) (h : MemInv μ vs s.mem)
    (hpad : μ.PadOf gs) (cfg : SemCfg) (hl : cfg.heapLimit = none) (e : EnvFrame) (dc : Decl)
    (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (nb : BitVec 64)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat)
    (hpos : 0 < nb.toNat) (hmax : nb.toNat < Mem.maxAlloc)
    (o : Orc) (hok : o.int (HasTicks.tick s .int) ≠ 1) :
    ∃ r, (Libc.execAlloc cfg .malloc e dc [.int 64 (.val nb)] : M Libc.Res).run o s =
        mallocOut (HasTicks.bump (HasTicks.bump s .int) .int) r ∧
      (r = .error .oom ∨
       MemResultRel.Strict
        (fun (vs', v) (q, m') => ∃ μ', μ.Le μ' ∧ MemInv μ' vs' m' ∧
          ValRel μ'.ι ptrT (vptr v) (.ptr (.val q)))
        (runMemE (handle_malloc [.DVALUE_I sz x] 8) vs) r) := by
  refine ⟨_, mallocExec_run cfg hl e dc nb o s hok hmax h.wf.nonnull, ?_⟩
  generalize hr : s.mem.malloc .malloc nb.toNat 16 true
    (o.int (HasTicks.tick (HasTicks.bump s .int) .int)) = r
  by_cases hoom : r = .error .oom
  · exact .inl hoom
  · refine .inr ?_
    rw [← hr]
    refine MemInv.malloc μ gs vs s.mem h hpad sz x nb.toNat _ hn hpos hmax ?_
    rw [hr]; rcases r with e' | ⟨q, m'⟩
    · intro h'; apply hoom; cases h'; rfl
    · simp [Except.map]

/-- **`free` through LLVM2Lean's built-in keeps `MemInv`** (`MemInv.free`), with the built-in's
own checks (`Libc.freeGuard`, the callback cut) discharged by the hypotheses `hpa`, `hff`, `hcut`.
`hz` is not derived from `MemInv`: Vellvm's `hnz` is about Vellvm's address, and for an interior
pointer LLVM2Lean's base plus offset may wrap to 0. No `AddrAgree` relates the two addresses before
F6. -/
theorem freeExec_agree (μ : MemMap) (gs) (vs : VState) (s : St) (h : MemInv μ vs s.mem)
    (hpad : μ.PadOf gs) (cfg : SemCfg) (e : EnvFrame) (dc : Decl)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : -2 ^ 64 < addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hnz : addr.toInt ≠ 0)
    (hD4 : ∀ k fam, s.mem.meta? b = some k → k.kind = .heap fam → k.live = .alive → 0 < k.size)
    (hroot : ∀ ps, Vellvm.Utils.IntMaps.lookup addr (heapV vs) = some ps →
      ∀ p ∈ ps, VPtr.aid? p = some aid)
    (hfam : ∀ k fam, s.mem.meta? b = some k → k.kind = .heap fam → fam = .malloc)
    (hpa : (paramAt dc.paramAttrs 0).nofree = false ∧
      (paramAt dc.paramAttrs 0).nofreeobj = false)
    (hff : s.freeForbiddenVia b (some (blockPtr b addr base)) = false)
    (hcut : ∀ m : Mem, (s.setMem m).extFreeCut? b = none)
    (hz : s.mem.addrOf (blockPtr b addr base) ≠ some 0)
    (o : Orc) :
    ∃ r, (Libc.execAlloc cfg .free e dc [.ptr (.val (blockPtr b addr base))] : M Libc.Res).run o s =
        freeOut s r ∧
      MemResultRel.Strict (fun (vs', _) (_, m') => MemInv μ vs' m')
        (runMemE (handle_free [.DVALUE_Pointer (addr, some [aid])]) vs) (r.map ((), ·)) := by
  have hb0 : b ≠ 0 := h.rel.inj.1 _ _ _ hι
  have hqn : blockPtr b addr base ≠ Ptr.null := by
    intro h'; exact hb0 (congrArg Ptr.blk h')
  refine ⟨_, freeExec_run cfg e dc _ o s hqn hpa hff hcut ?_ hz, ?_⟩
  · intro k fam hk hkind
    simp only [Mem.fixedOf, Option.map_eq_some_iff] at hk
    obtain ⟨k', hk', rfl⟩ := hk
    exact hfam k' fam hk' hkind
  · exact MemInv.free μ gs vs s.mem h hpad addr aid b base hι hoff hnz hD4 hroot hfam
end Agree

end Equiv.Ops
