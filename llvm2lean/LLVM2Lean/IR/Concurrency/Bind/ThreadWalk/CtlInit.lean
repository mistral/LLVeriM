import LLVM2Lean.IR.Sem.Sys.Ops
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlLink
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlKeep
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlAddrs

/-!
# The set-up makes the globals' blocks

`ctl_init_globals`: after the set-up (`entrySetup`, run as the main thread, `Who.main`), every
global's address is the start of a block of its own, made by the root thread at an index below
the thread's count of blocks (`GlobalsBelow`), and every global of the module has one. The
globals' blocks are the set-up's first allocations (`initModule`): each takes the thread's next
index and bumps its count (`ht_allocGlobal`, as `ht_allocFunc` for a code block), and the rest of
the set-up only grows the count (`allocCode`, the labels' blocks) or keeps it with the address
table (`CI.AN`): constant evaluation (`CI.an_constEval`, a walk of `Const.eval` whose leaves are
the record requests `fixedOf`, `liveOf`, `expose`) and the initialisers' writes
(`CI.an_initGlobal`).

`CtlKeep.lean`'s open kinds: the set-up keeps the windows' counters (`ctl_init_win`), a call
instruction keeps `CK.KP` (`ctl_kp_call`, the walk of `beginCall` ported from `CtlNoRoot.lean`'s),
and so do `pthread_create` and `pthread_join` (`ctl_kp_thread`), the fragment's only thread calls
other than `pthread_exit` (`threadFn_frag`). `ctl_win_ans` and `ctl_addrs_exit` are the fragment
forms of `ctl_win_of` and `ctl_addrs_of` from what is left: the answers' `CK.KP` (`withLimits`
enters and exits an activation, so `fwins` is kept only across the pair, and only on the runs
that end without a fault) and `pthread_exit`'s address table.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

set_option linter.unusedSectionVars false

namespace LLVM2Lean.IR.ThreadWalk

/-- **The globals' blocks below a count**: each address in the table is the start of a non-null
block made by the root thread at an index below `N`. -/
def GlobalsBelow (A : Array Ptr) (N : Nat) : Prop :=
  ∀ (g : GlobalId) (p : Ptr), A[g]? = some p →
    p.blk ≠ 0 ∧ p.blk.thread = Concurrency.Tid.enc Tid.root ∧ p.blk.index < N

namespace CI

/-- **The address table, the running thread's count of blocks and its windows' counters of
defined functions.** -/
def AN {pick : Pick} (s : StG (GMem pick)) : Addrs × Nat × Nat × List Nat :=
  (s.addrs, s.mem.mem.nblk, s.mem.mem.nwin, s.mem.mem.fwins)

section Walk
variable {pk : Pick} {w : Who} {α β : Type}

set_option hygiene false in
local notation "MX" => MG (GMem pk)
set_option hygiene false in
local notation "AK" => AN (pick := pk)

/-- Prove `Fixes AN x` by walking `x`, the state updates' side goals by `rfl`. -/
local macro "anw" : tactic => `(tactic| semwalk (disch := rfl))

theorem an_liftExcept (e : Except Outcome α) : Fixes AK (liftExcept e) := by
  cases e <;> simp only [liftExcept_ok, liftExcept_error] <;> anw
theorem an_ub (why : String) : Fixes AK (ub why : MX α) := Fixes.throw' _
theorem an_unsupported (w : String) : Fixes AK (unsupported w : MX α) := Fixes.throw' _
theorem an_throwIllFormed (w : String) : Fixes AK (throwIllFormed w : MX α) :=
  Fixes.throw' _
theorem an_getAddrs : Fixes AK getAddrs := by unfold getAddrs; anw

attribute [semwalk] an_liftExcept an_ub an_unsupported an_throwIllFormed an_getAddrs
/-! The thread part's own code, the oracle reads and the requests `Const.eval` and the set-up's
initialisers make keep the address table and the thread's count of blocks. -/

theorem an_liftG (f : GThread pk → Except Outcome (β × GThread pk))
    (hf : ∀ g v g', f g = .ok (v, g') → g'.nblk = g.nblk ∧ g'.nwin = g.nwin ∧ g'.fwins = g.fwins) :
    Fixes AK (liftG pk f) := by
  refine Fixes.of_run fun o s l r s' h => ?_
  unfold liftG at h
  rw [SemM.run_bind, get_run] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  cases hfs : f s.mem.mem with
  | error e => rw [hfs] at h; cases h; rfl
  | ok p =>
    obtain ⟨v, g'⟩ := p
    rw [hfs] at h
    cases h
    obtain ⟨e1, e2, e3⟩ := hf _ _ _ hfs
    show (s.addrs, g'.nblk, g'.nwin, g'.fwins) =
      (s.addrs, s.mem.mem.nblk, s.mem.mem.nwin, s.mem.mem.fwins)
    rw [e1, e2, e3]

theorem an_choose (k : ChoiceKind) : Fixes AK (choose k : MX Nat) :=
  Fixes.of_run fun o s l r s' h => by
    rw [SemM.run, choose_run] at h
    simp only [T.pure_eq, T.ret.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]; rfl

theorem an_chooseInt : Fixes AK (chooseInt : MX Nat) := an_choose _

attribute [semwalk] an_chooseInt an_choose

theorem an_chooseEnvs : ∀ n, Fixes AK (chooseEnvs n : MX (List Nat))
  | 0 => Fixes.pure' _
  | n + 1 => by
    rw [chooseEnvs]
    exact Fixes.bind (an_choose _) fun _ => Fixes.bind (an_chooseEnvs n) fun _ => Fixes.pure' _
attribute [semwalk] an_chooseEnvs

theorem an_grpNext : Fixes AK (grpNext pk) := by
  unfold grpNext
  refine FixesFrom.to_fixes fun _ => FixesFrom.get_bind fun s hs => ?_
  exact FixesFrom.bind (FixesFrom.set' (by rw [← hs]; rfl)) fun _ =>
    FixesFrom.of_fixes (Fixes.pure' _)

theorem an_issue (q : BReq β) : Fixes AK (issue pk q) := by
  unfold issue
  refine Fixes.bind an_chooseInt fun _ => ?_
  refine FixesFrom.to_fixes fun _ => FixesFrom.get_bind fun s hs => ?_
  exact FixesFrom.bind (FixesFrom.set' (by rw [← hs]; rfl)) fun _ =>
    FixesFrom.of_fixes (Fixes.pure' _)

theorem an_issueG (mk : Nat → BReq β) : Fixes AK (issueG pk mk) := by
  unfold issueG
  exact Fixes.bind an_grpNext fun _ => an_issue _

theorem an_gGrp : Fixes AK (gGrp pk) := by unfold gGrp; anw

theorem an_gRootMarks (ms : List (Nat × Nat × Nat × Keep)) : Fixes AK (gRootMarks pk ms) := by
  unfold gRootMarks
  exact Fixes.bind (Fixes.forIn_list fun _ _ => Fixes.bind (an_issueG _) fun _ => Fixes.pure' _)
    fun _ => Fixes.pure' _

theorem an_ordered {γ : Type} (r : CReq γ) :
    Fixes AK (LogHeap.ordered (S := GThread pk) (L := BOp) r) := by
  unfold LogHeap.ordered
  refine Fixes.bind Fixes.get' fun _ => ?_
  split
  · exact Fixes.throw' _
  · exact Fixes.pure' _

theorem an_gRd : Fixes AK (gRd pk) := by unfold gRd; anw

attribute [semwalk] an_issueG an_gGrp an_gRootMarks an_ordered an_gRd

/-- A request that keeps the address table and the count of blocks, its root marks and its
refusal of `unordered` around it. -/
theorem an_access_of {γ : Type} (r : CReq γ) (h : Fixes AK (gAccess pk r)) :
    Fixes AK (LHeap.access (H := GMem pk) w r) := by
  rw [access_gmem]
  unfold gOrdered gRoots
  exact Fixes.bind (Fixes.bind an_gGrp fun _ => Fixes.bind h fun _ =>
    Fixes.bind an_gGrp fun _ => Fixes.bind (an_gRootMarks _) fun _ => Fixes.pure' _) fun _ =>
    Fixes.bind (an_ordered _) fun _ => Fixes.pure' _

theorem an_fixedOf (b : BlockId) : Fixes AK (LHeap.access (H := GMem pk) w (.fixedOf b)) :=
  an_access_of _ (an_liftG _ fun _ _ _ e => by cases e; exact ⟨rfl, rfl, rfl⟩)

theorem an_liveOf (b : BlockId) : Fixes AK (LHeap.access (H := GMem pk) w (.liveOf b)) := by
  refine an_access_of _ ?_
  show Fixes AK (gLiveOf pk b)
  unfold gLiveOf
  refine Fixes.bind (an_liftG _ fun _ _ _ e => by cases e; exact ⟨rfl, rfl, rfl⟩) fun _ => ?_
  anw

theorem an_expose (b : BlockId) : Fixes AK (LHeap.access (H := GMem pk) w (.expose b)) :=
  an_access_of _ (an_liftG _ fun _ _ _ e => by cases e; exact ⟨rfl, rfl, rfl⟩)

theorem an_kInit (b : BlockId) (t : Ty) (v : Val) :
    Fixes AK (kAccess pk (.initGlobal b t v)) :=
  an_liftG _ fun g _ g' e => by
    change (g.mem.initGlobalIn g.rd b t v).map ((), g.withMem ·) = _ at e
    cases hm : g.mem.initGlobalIn g.rd b t v with
    | error _ => rw [hm] at e; cases e
    | ok m' => rw [hm] at e; cases e; exact ⟨rfl, rfl, rfl⟩

/-- **A global's initialiser written** keeps the address table and the count of blocks. -/
theorem an_initGlobal (b : BlockId) (t : Ty) (v : Val) :
    Fixes AK (LHeap.access (H := GMem pk) w (.initGlobal b t v)) := by
  refine an_access_of _ ?_
  show Fixes AK (gWrite pk (CReq.initGlobal b t v))
  have := an_kInit (pk := pk) (w := w) b t v
  unfold gWrite getMem
  semwalk (disch := first | rfl | apply_assumption)

attribute [semwalk] an_fixedOf an_liveOf an_expose an_initGlobal
theorem an_asInt (w : Nat) (v : Val) : Fixes AK (v.asInt w : MX (PVal w)) := by
  unfold Val.asInt; anw
attribute [semwalk] an_asInt
theorem an_asIntLanes (w : Nat) (v : Val) :
    Fixes AK (v.asIntLanes w : MX (List (PVal w))) := by
  unfold Val.asIntLanes; anw
theorem an_asPtr (v : Val) : Fixes AK (v.asPtr : MX PPtr) := by unfold Val.asPtr; anw
theorem an_asVec (v : Val) : Fixes AK (v.asVec : MX (List Val)) := by
  unfold Val.asVec; anw
theorem an_asAgg (v : Val) : Fixes AK (v.asAgg : MX (List Val)) := by
  unfold Val.asAgg; anw
theorem an_asBytes (v : Val) : Fixes AK (v.asBytes : MX (List Byte)) := by
  unfold Val.asBytes; anw
theorem an_getDefined {w : Nat} (why : String) (x : PVal w) :
    Fixes AK (PVal.getDefined why x : MX (BitVec w)) := by
  unfold PVal.getDefined; anw

attribute [semwalk] an_asIntLanes an_asPtr an_asVec an_asAgg an_asBytes
  an_getDefined

theorem an_asCond (w : Nat) (why : String) (v : Val) :
    Fixes AK (v.asCond w why : MX (BitVec w)) := by
  unfold Val.asCond; anw
theorem an_ibinRun {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    Fixes AK (op.run fl a b : MX (PVal w)) := by
  unfold IBinOp.run; anw
theorem an_runLanes {w : Nat} (op : IBinOp) (fl : IFlags) (a b : List (PVal w)) :
    Fixes AK (op.runLanes fl a b : MX (List (PVal w))) := by
  unfold IBinOp.runLanes; anw

attribute [semwalk] an_asCond an_ibinRun an_runLanes

theorem an_binOp (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    Fixes AK (Val.binOp op fl w a b : MX Val) := by
  unfold Val.binOp; anw
theorem an_icmp (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    Fixes AK (Val.icmp p s w a b : MX Val) := by
  unfold Val.icmp; anw
theorem an_cast (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    Fixes AK (Val.cast op fl w v a : MX Val) := by
  unfold Val.cast; anw
attribute [semwalk] an_binOp an_icmp an_cast

theorem an_bitLanes (w : Nat) (v : Val) : Fixes AK (v.bitLanes w) := by
  unfold Val.bitLanes; anw
attribute [semwalk] an_bitLanes
theorem an_byteResolveR (b : Byte) : Fixes AK (b.resolveR) := by
  unfold Byte.resolveR; anw
attribute [semwalk] an_byteResolveR
theorem an_bytesResolveR (bs : List Byte) : Fixes AK (Bytes.resolveR bs) := by
  unfold Bytes.resolveR; anw
attribute [semwalk] an_bytesResolveR
theorem an_bytesCastR (t : Ty) (bs : List Byte) : Fixes AK (Bytes.castR t bs) := by
  unfold Bytes.castR; anw
attribute [semwalk] an_bytesCastR
theorem an_bitcastLanesVal (src dst : Ty) (v : Val) :
    Fixes AK (bitcastLanesVal src dst v) := by
  unfold bitcastLanesVal; anw
attribute [semwalk] an_bitcastLanesVal
theorem an_bitcastVal (src dst : Ty) (v : Val) : Fixes AK (bitcastVal src dst v) := by
  unfold bitcastVal; anw
attribute [semwalk] an_bitcastVal
theorem an_fixedR (p : PPtr) : Fixes AK (p.fixedR) := by
  unfold PPtr.fixedR; anw
attribute [semwalk] an_fixedR
theorem an_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    Fixes AK (checkR p n a acc) := by
  unfold checkR; anw
attribute [semwalk] an_checkR
theorem an_exposeR (q : Ptr) : Fixes AK (exposeR q : MX Unit) := by
  unfold exposeR; anw
attribute [semwalk] an_exposeR
theorem an_addrR (p : PPtr) : Fixes AK (p.addrR) := by
  unfold PPtr.addrR; anw
attribute [semwalk] an_addrR
theorem an_castR (d : AddrSpace) (p : PPtr) : Fixes AK (p.castR d) := by
  unfold PPtr.castR; anw
attribute [semwalk] an_castR
theorem an_toIntR (b : Nat) (p : PPtr) : Fixes AK (p.toIntR b) := by
  unfold PPtr.toIntR; anw
attribute [semwalk] an_toIntR
theorem an_stampR (p : PPtr) : Fixes AK p.stampR := by
  unfold PPtr.stampR; anw
attribute [semwalk] an_stampR
theorem an_castVal (op : CastOp) (fl : CastFlags) (src dst : Ty) (v : Val) :
    Fixes AK (castVal op fl src dst v) := by
  unfold castVal; anw
theorem an_asIdx (v : Val) : Fixes AK v.asIdx := by unfold Val.asIdx; anw
theorem an_addrOf (w : String) (p : Option Ptr) : Fixes AK (addrOf w p) := by
  unfold addrOf; anw

attribute [semwalk] an_castVal an_asIdx an_addrOf

theorem an_gepWalk (t : Ty) (is : List Int) : Fixes AK (gepWalk t is) := by
  induction is generalizing t with
  | nil => cases t <;> simp only [gepWalk] <;> anw
  | cons i is ih => cases t <;> simp only [gepWalk] <;> anw <;> exact ih _
attribute [semwalk] an_gepWalk
theorem an_gepTerms (t : Ty) (is : List Int) : Fixes AK (gepTerms t is) := by
  unfold gepTerms; anw
theorem an_blockSize (b : BlockId) : Fixes AK (blockSize? b) := by
  unfold blockSize?; anw
theorem an_blockAddr (b : BlockId) : Fixes AK (blockAddr? b) := by
  unfold blockAddr?; anw
attribute [semwalk] an_gepTerms an_blockSize an_blockAddr
theorem an_gep (fl : GepFlags) (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace) : Fixes AK (gep fl t base idxs as) := by
  unfold gep; anw
attribute [semwalk] an_gep

theorem an_provRes (ρ : Env) (sl : I2PSlice) (v : Val) :
    Fixes AK (provRes ρ sl v) := by
  unfold provRes; anw
attribute [semwalk] an_provRes

mutual
theorem an_constEval : ∀ c : Const, Fixes AK c.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ => by rw [Const.eval]; anw
  | .global _ _ | .func _ | .extern _ | .blockaddr .. => by rw [Const.eval]; anw
  | .vec _ cs => by rw [Const.eval]; anw; exact an_constEvalList cs
  | .arr _ cs => by rw [Const.eval]; anw; exact an_constEvalList cs
  | .struct _ cs => by rw [Const.eval]; anw; exact an_constEvalList cs
  | .bin _ _ _ a b => by
    rw [Const.eval]
    exact Fixes.bind (an_constEval a) fun _ =>
      Fixes.bind (an_constEval b) fun _ => an_binOp _ _ _ _ _
  | .cast _ _ _ _ c => by
    rw [Const.eval]
    exact Fixes.bind (an_constEval c) fun _ =>
      Fixes.bind (an_castVal _ _ _ _ _) fun _ => an_provRes _ _ _
  | .gep _ _ base idxs => by
    rw [Const.eval]; anw
    all_goals first | exact an_constEval base | exact an_constEvalList idxs
theorem an_constEvalList : ∀ cs : List Const, Fixes AK (Const.evalList cs)
  | [] => by rw [Const.evalList]; anw
  | c :: cs => by
    rw [Const.evalList]
    exact Fixes.bind (an_constEval c) fun _ =>
      Fixes.bind (an_constEvalList cs) fun _ => Fixes.pure' _
end

attribute [semwalk] an_constEval

end Walk

/-! ## The set-up's allocations -/

section Init
variable {pick : Pick} [Who]

/-- `Fixes AN` as an invariant of the runs that end without a fault. -/
theorem ht_an {α : Type} {x : MG (GMem pick) α} (h : Fixes (AN (pick := pick)) x)
    (P : Addrs × Nat × Nat × List Nat → Prop) : HT (fun s => P (AN s)) x (fun _ s => P (AN s)) :=
  fun _ _ _ _ s₁ hp hr => by show P (AN s₁); rw [h.run hr]; exact hp

/-- **A block's allocation by the thread part**: the block at the thread's next position, at
offset `0`, without tags; the count one more, below the radix. -/
theorem alloc_ok {g g' : GThread pick} {size align : Nat} {kind : Kind} {live : Live} {c : Nat}
    {u l : Bool} {sp : AddrSpace} {rg : Region} {cp : Bool} {p : Ptr}
    (h : g.alloc size align kind live c u l sp rg cp = .ok (p, g')) :
    ∃ k : Fixed, k.Fits ∧
      p = ⟨BlockId.ofFixed (blockPos (Concurrency.Tid.enc Who.tid) g.nblk) k, 0, []⟩ ∧
      g'.nblk = g.nblk + 1 ∧ g.nblk < blockRadix := by
  unfold GThread.alloc at h
  cases hp : gPlace (Concurrency.Tid.enc Who.tid) g.bump size (max align 1) c with
  | none => rw [hp] at h; cases h
  | some xb =>
    obtain ⟨x, bump⟩ := xb
    rw [hp] at h
    dsimp only at h
    split at h
    · split at h
      · cases h; exact ⟨_, ‹_›, rfl, rfl, by omega⟩
      · cases h
    · cases h

/-- The end of a global's allocation: the count one more, the pointer at position `n`, an index
below the radix. -/
def GAllocPost (n : Nat) (p : Ptr) (s : StG (GMem pick)) : Prop :=
  s.mem.mem.nblk = n + 1 ∧ n < blockRadix ∧ ∃ k : Fixed, k.Fits ∧
    p = ⟨BlockId.ofFixed (blockPos (Concurrency.Tid.enc Who.tid) n) k, 0, []⟩

theorem gAllocPost_keep {α : Type} {x : MG (GMem pick) α} {n : Nat} {p : Ptr}
    (h : HT (fun s : StG (GMem pick) => s.mem.mem.nblk = n + 1) x
      (fun _ s => s.mem.mem.nblk = n + 1)) :
    HT (GAllocPost n p) x (fun _ s => GAllocPost n p s) :=
  fun o s l a s₁ hp hr => ⟨h o s l a s₁ hp.1 hr, hp.2⟩

/-- **A global's allocation** over the guessing heap: the block at the thread's next position `n`,
at offset `0`, without tags; the count of blocks one more. -/
theorem ht_allocGlobal (n size align c : Nat) (ro u : Bool) (sp : AddrSpace) (rg : Region)
    {kept : Bool} :
    HT (fun s : StG (GMem pick) => s.mem.mem.nblk = n)
      (LHeap.access ‹Who› (.allocGlobal size align ro c u sp rg kept))
      (fun p s => GAllocPost n p s) := by
  have hal : HT (fun s : StG (GMem pick) => s.mem.mem.nblk = n)
      (gAlloc pick (CReq.allocGlobal size align ro c u sp rg kept)) (fun p s => GAllocPost n p s) := by
    unfold gAlloc kAccess
    refine HT.bind (Q := GAllocPost n) ?_ fun q => ?_
    · unfold liftG
      refine HT.get_bind fun s hs => ?_
      cases hg : (gOwn (pick := pick) (CReq.allocGlobal size align ro c u sp rg kept) s.mem.mem) with
      | error e =>
        simp only [IR.liftExcept]
        exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
      | ok pg =>
        obtain ⟨p, g⟩ := pg
        change GThread.alloc s.mem.mem size align (if ro then .const else .global) .alive c u
          false sp rg = _ at hg
        obtain ⟨k, hk, rfl, hgn, hlt⟩ := alloc_ok hg
        simp only [IR.liftExcept, pure_bind]
        refine HT.bind HT.modify' fun _ => HT.pure' fun s' ⟨s0, ⟨h1, h2⟩, h3⟩ => ?_
        subst h2 h3
        refine ⟨?_, h1 ▸ hlt, k, hk, by rw [h1]⟩
        show g.nblk = n + 1
        rw [hgn, h1]
    · refine HT.bind (Q := fun _ s => GAllocPost n q s) ?_ fun _ => HT.pure' fun _ h => h
      unfold gMark
      split
      · exact HT.pure' fun _ h => h
      · exact gAllocPost_keep (ht_issueG_nblk _ _)
  have hacc : HT (fun s : StG (GMem pick) => s.mem.mem.nblk = n)
      (gAccess pick (CReq.allocGlobal size align ro c u sp rg kept))
      (fun p s => GAllocPost n p s) := by
    cases kept
    · exact hal
    · show HT _ (gAllocKept pick _) _
      unfold gAllocKept
      refine HT.bind hal fun p => ?_
      refine HT.bind (Q := fun _ s => GAllocPost n p s) ?_ fun _ => HT.pure' fun _ h => h
      unfold gKeptMark
      split
      · exact HT.pure' fun _ h => h
      · exact gAllocPost_keep (ht_issueG_nblk _ _)
  rw [access_gmem]
  unfold gOrdered gRoots
  refine HT.bind (Q := GAllocPost n) ?_ fun v => ?_
  · refine HT.bind (ht_gGrp (pick := pick) _) fun g₀ => ?_
    refine HT.bind (Q := GAllocPost n) hacc fun p => ?_
    refine HT.bind (ht_gGrp (pick := pick) _) fun g₁ => ?_
    refine HT.bind (Q := fun _ s => GAllocPost n p s) ?_ fun _ => HT.pure' fun _ h => h
    exact gAllocPost_keep (ht_gRootMarks_nblk _ _)
  · refine HT.bind (Q := fun _ s => GAllocPost n v s) ?_ fun _ => HT.pure' fun _ h => h
    exact gAllocPost_keep (ht_ordered_nblk _ _)

/-- **The globals' pointers made by one thread**: pairwise distinct, each at offset `0` of a block
at a position below the thread's count `n` and below the radix, without tags. -/
def GPtrs (t n : Nat) (ps : Array Ptr) : Prop :=
  ps.toList.Pairwise (· ≠ ·) ∧ ∀ p ∈ ps.toList, ∃ j k, j < n ∧ j < blockRadix ∧ Fixed.Fits k ∧
    p = ⟨BlockId.ofFixed (blockPos t j) k, 0, []⟩

theorem gPtrs_push {t n : Nat} {ps : Array Ptr} {k : Fixed} (h : GPtrs t n ps) (hn : n < blockRadix)
    (hk : k.Fits) : GPtrs t (n + 1) (ps.push ⟨BlockId.ofFixed (blockPos t n) k, 0, []⟩) := by
  obtain ⟨hp, hall⟩ := h
  rw [GPtrs, Array.toList_push]
  refine ⟨List.pairwise_append.mpr ⟨hp, List.pairwise_singleton _ _, ?_⟩, ?_⟩
  · intro a ha b hb heq
    simp only [List.mem_singleton] at hb
    subst hb
    obtain ⟨j, k', hj, -, hk', rfl⟩ := hall a ha
    have h2 := congrArg Ptr.blk heq
    obtain ⟨h1, -⟩ := BlockId.ofFixed_inj hk' hk h2
    simp only [blockPos] at h1
    omega
  · intro p hp'
    rcases List.mem_append.mp hp' with h | h
    · obtain ⟨j, k', hj, hj', hk', rfl⟩ := hall p h
      exact ⟨j, k', by omega, hj', hk', rfl⟩
    · simp only [List.mem_singleton] at h
      exact ⟨n, k, by omega, hn, hk, h⟩

theorem gPtrs_mono {t n n' : Nat} {ps : Array Ptr} (h : GPtrs t n ps) (hn : n ≤ n') :
    GPtrs t n' ps :=
  ⟨h.1, fun p hp => let ⟨j, k, hj, hj', hk, e⟩ := h.2 p hp; ⟨j, k, by omega, hj', hk, e⟩⟩

theorem ht_forIn_size {ε σ E γ β : Type} (I : β → σ → Prop) (μ : β → Nat)
    {f : γ → β → SemM ε σ E (ForInStep β)}
    (hf : ∀ a b, HT (I b) (f a b) fun r s => r = .yield r.value ∧ I r.value s ∧ μ r.value = μ b + 1) :
    ∀ (l : List γ) (b : β), HT (I b) (forIn l b f) fun r s => I r s ∧ μ r = μ b + l.length
  | [], b => by rw [List.forIn_nil]; exact HT.pure' fun _ h => ⟨h, rfl⟩
  | a :: l, b => by
      rw [List.forIn_cons]
      refine HT.bind (hf a b) fun r => ?_
      cases r with
      | done b' => exact HT.pre HT.of_false fun _ h => by cases h.1
      | yield b' =>
        intro o s l' a' s₁ hp hr
        have := ht_forIn_size I μ hf l b' o s l' a' s₁ hp.2.1 hr
        refine ⟨this.1, ?_⟩
        have e : μ b' = μ b + 1 := hp.2.2
        rw [this.2, e, List.length_cons]
        omega

/-- **`allocCode` only grows the count of blocks.** -/
theorem ht_allocCode_ge (n₁ n : Nat) (un : Nat → Bool) :
    HT (fun s : StG (GMem pick) => n₁ ≤ s.mem.mem.nblk) (allocCode (H := GMem pick) n un)
      (fun _ s => n₁ ≤ s.mem.mem.nblk) := by
  unfold allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine HT.bind (Q := fun _ (s : StG (GMem pick)) => n₁ ≤ s.mem.mem.nblk) ?_
    fun _ => HT.pure' fun _ h => h
  refine ht_forIn_list (fun _ (s : StG (GMem pick)) => n₁ ≤ s.mem.mem.nblk) (fun i ps => ?_) _ _
  dsimp only
  refine HT.bind (ht_chooseInt_mem (fun mm => n₁ ≤ mm.mem.nblk)) fun c => ?_
  refine HT.bind (Q := fun _ (s : StG (GMem pick)) => n₁ ≤ s.mem.mem.nblk) ?_ fun p => ?_
  · intro o s l a s₁ hp hr
    obtain ⟨h1, -⟩ := ht_allocFunc s.mem.mem.nblk c (un i) false o s l a s₁ rfl hr
    omega
  · repeat' (first
      | exact HT.pure' fun _ h => h
      | refine HT.bind (HT.pure' fun _ h => h) fun _ => ?_
      | dsimp only)

/-- **What the set-up leaves of the globals**: their table pointers are the root-made blocks
`GPtrs` describes, one per global, and the table then is the address table. -/
def GlobalsPost (m : Module) (s : StG (GMem pick)) : Prop :=
  ∃ n₁, GPtrs (Concurrency.Tid.enc Who.tid) n₁ s.addrs.globals ∧
    s.addrs.globals.size = m.globals.size ∧ n₁ ≤ s.mem.mem.nblk

/-- **The set-up's globals** (`initModule`). -/
theorem ht_initModule_globals (m : Module) :
    HT (fun _ => True) (initModule (H := GMem pick) m) (fun _ s => GlobalsPost m s) := by
  unfold initModule
  split
  · exact HT.throw'
  · refine HT.bind (Q := fun ps (s : StG (GMem pick)) =>
        GPtrs (Concurrency.Tid.enc Who.tid) s.mem.mem.nblk ps ∧ ps.size = m.globals.size) ?_
      fun globals => ?_
    · rw [← Array.forIn_toList]
      refine HT.mono' (HT.pre (ht_forIn_size (fun ps (s : StG (GMem pick)) =>
          GPtrs (Concurrency.Tid.enc Who.tid) s.mem.mem.nblk ps) Array.size (fun g ps => ?_) _ _)
        fun _ _ => ⟨List.Pairwise.nil, fun p hp => by simp at hp⟩) fun ps s h => ⟨h.1, ?_⟩
      · dsimp only
        refine HT.bind (ht_chooseInt_mem (fun mm =>
          GPtrs (Concurrency.Tid.enc Who.tid) mm.mem.nblk ps)) fun c => ?_
        refine HT.bind (Q := fun p (s : StG (GMem pick)) =>
            GPtrs (Concurrency.Tid.enc Who.tid) s.mem.mem.nblk (ps.push p)) ?_ fun p => ?_
        · intro o s l a s₁ hp hr
          obtain ⟨h1, hlt, k, hk, rfl⟩ := ht_allocGlobal s.mem.mem.nblk _ _ c _ _ _ _ o s l a s₁
            rfl hr
          rw [h1]
          exact gPtrs_push hp hlt hk
        · exact HT.pure' fun _ h => ⟨rfl, h, Array.size_push _⟩
      · rw [h.2]; simp
    · intro o s l a s₁ hp hr
      revert o s l a s₁
      refine HT.pre (P' := fun s => ∃ n₁, GPtrs (Concurrency.Tid.enc Who.tid) n₁ globals ∧
        globals.size = m.globals.size ∧ n₁ ≤ s.mem.mem.nblk) ?_ fun s h => ⟨_, h.1, h.2, Nat.le_refl _⟩
      intro o s l a s₁ ⟨n₁, hG, hsz, hn⟩ hr
      revert o s l a s₁ hn hr
      refine fun o s l a s₁ hn hr => (?_ : HT (fun s : StG (GMem pick) => n₁ ≤ s.mem.mem.nblk) _
        (fun _ s => GlobalsPost m s)) o s l a s₁ hn hr
      refine HT.bind (ht_allocCode_ge n₁ _ _) fun funcs => ?_
      refine HT.bind (ht_allocCode_ge n₁ _ _) fun decls => ?_
      dsimp only
      refine HT.bind (Q := fun _ (s : StG (GMem pick)) => n₁ ≤ s.mem.mem.nblk)
        (ht_forIn_list (fun _ (s : StG (GMem pick)) => n₁ ≤ s.mem.mem.nblk) (fun x bl => ?_) _ _)
        fun blocks => ?_
      · obtain ⟨fn, f⟩ := x
        dsimp only
        refine HT.bind (ht_forIn_list (fun _ (s : StG (GMem pick)) => n₁ ≤ s.mem.mem.nblk)
          (fun l bl' => ?_) _ _) fun _ => HT.pure' fun _ h => h
        dsimp only
        refine HT.bind (ht_chooseInt_mem (fun mm => n₁ ≤ mm.mem.nblk)) fun c => ?_
        refine HT.bind (Q := fun _ (s : StG (GMem pick)) => n₁ ≤ s.mem.mem.nblk) ?_
          fun _ => HT.pure' fun _ h => h
        intro o s l a s₁ hp hr
        obtain ⟨h1, -⟩ := ht_allocFunc s.mem.mem.nblk c false true o s l a s₁ rfl hr
        omega
      · refine HT.bind HT.modify' fun _ => ?_
        refine HT.pre (P' := fun s => (fun A : Addrs × Nat × Nat × List Nat => A.1.globals = globals ∧ n₁ ≤ A.2.1)
          (AN s)) ?_ fun s ⟨s0, h0, hs⟩ => by subst hs; exact ⟨rfl, h0⟩
        refine HT.bind (HT.mono' (ht_an ?_ fun A : Addrs × Nat × Nat × List Nat => A.1.globals = globals ∧ n₁ ≤ A.2.1)
          fun _ s h => h) fun _ => HT.pure' fun s h => ?_
        · semwalk (disch := rfl)
        · obtain ⟨h1, h2⟩ := h
          change s.addrs.globals = globals at h1
          change n₁ ≤ s.mem.mem.nblk at h2
          rw [← h1] at hG hsz
          exact ⟨n₁, hG, hsz, h2⟩

end Init

/-! ## The globals' table after the set-up -/

section Final
variable {pick : Pick}

theorem thread_index {t j : Nat} {k : Fixed} (hk : k.Fits) (hj : j < blockRadix) :
    (BlockId.ofFixed (blockPos t j) k).thread = t ∧
      (BlockId.ofFixed (blockPos t j) k).index = j := by
  have hp : BlockId.pos (BlockId.ofFixed (blockPos t j) k) = blockPos t j := by
    unfold BlockId.pos BlockId.ofFixed
    rw [Nat.add_sub_cancel, Codec.div_digit (Fixed.enc_lt hk)]
  unfold BlockId.thread BlockId.index
  rw [hp]
  unfold blockPos
  exact ⟨Codec.div_digit hj, Codec.mod_digit hj⟩

theorem globals_of {t n N : Nat} {A : Array Ptr} (h : GPtrs t n A) (hn : n ≤ N) :
    (∀ (g : GlobalId) (p : Ptr), A[g]? = some p →
      p.blk ≠ 0 ∧ p.blk.thread = t ∧ p.blk.index < N) ∧
    ∀ (g g' : GlobalId) (p p' : Ptr), A[g]? = some p → A[g']? = some p' → p.blk = p'.blk →
      g = g' := by
  have hmem : ∀ (g : GlobalId) (p : Ptr), A[g]? = some p → p ∈ A.toList := fun g p hg => by
    obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hg
    rw [← heq]; simp
  refine ⟨fun g p hg => ?_, fun g g' p p' hg hg' hb => ?_⟩
  · obtain ⟨j, k, hj, hjr, hk, rfl⟩ := h.2 p (hmem g p hg)
    obtain ⟨h1, h2⟩ := thread_index (t := t) hk hjr
    exact ⟨BlockId.ofFixed_ne_null _ _, h1, by rw [h2]; omega⟩
  · have hpp : p = p' := by
      obtain ⟨j, k, -, -, -, rfl⟩ := h.2 p (hmem g p hg)
      obtain ⟨j', k', -, -, -, rfl⟩ := h.2 p' (hmem g' p' hg')
      simp only at hb
      rw [hb]
    obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hg
    obtain ⟨hlt', heq'⟩ := Array.getElem?_eq_some_iff.mp hg'
    refine Classical.byContradiction fun hne => ?_
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · have := (List.pairwise_iff_getElem.mp h.1) g g' (by simpa using hlt) (by simpa using hlt') hl
      simp only [Array.getElem_toList] at this
      exact this (heq.trans (hpp.trans heq'.symm))
    · have := (List.pairwise_iff_getElem.mp h.1) g' g (by simpa using hlt') (by simpa using hlt) hl
      simp only [Array.getElem_toList] at this
      exact this (heq'.trans (hpp.symm.trans heq.symm))

/-- The conclusion of `ctl_init_globals`. -/
def InitGlobals (m : Module) (s : StG (GMem pick)) : Prop :=
  GlobalsBelow s.addrs.globals s.mem.mem.nblk ∧
    (∀ g < m.globals.size, (s.addrs.globals[g]?).isSome) ∧
    ∀ (g g' : GlobalId) (p p' : Ptr), s.addrs.globals[g]? = some p →
      s.addrs.globals[g']? = some p' → p.blk = p'.blk → g = g'

theorem initGlobals_of {m : Module} {s : StG (GMem pick)}
    (h : @GlobalsPost pick Who.main m s) : InitGlobals m s := by
  obtain ⟨n₁, hG, hsz, hn⟩ := h
  obtain ⟨h1, h2⟩ := globals_of hG hn
  refine ⟨h1, fun g hg => ?_, h2⟩
  have : g < s.addrs.globals.size := hsz ▸ hg
  simp [this]

end Final

end CI

section InitStep
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)}

/-- **The root's set-up makes the globals' blocks** (`ctl_init_globals`): after it, every address
in the globals' table is the start of a non-null block of its own (no two globals share a block),
made by the root thread at an index below the thread's count of blocks, and every global of the
module has one. Only the root runs a set-up in a module without the link's `errno` object. -/
theorem ctl_init_globals (hsp : m.spawns = true) (hi : i = .root) {f : FnId} {args : List Val} :
    StepCtl pick m i (.init (entrySetup m f args)) st₀ fun _ s₁ =>
      GlobalsBelow s₁.addrs.globals s₁.mem.mem.nblk ∧
      (∀ g < m.globals.size, (s₁.addrs.globals[g]?).isSome) ∧
      ∀ (g g' : GlobalId) (p p' : Ptr), s₁.addrs.globals[g]? = some p →
        s₁.addrs.globals[g']? = some p' → p.blk = p'.blk → g = g' := by
  refine (?_ : StepCtl pick m i _ st₀ fun _ s₁ => CI.InitGlobals m s₁)
  refine stepCtl_of hsp ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine HT.bind HT.any fun _ => ?_
  dsimp only
  rw [map_eq_pure_bind]
  refine HT.bind (Q := fun _ s => CI.InitGlobals m s) ?_ fun _ => HT.pure' fun _ h => h
  rw [initStep_eq _ hi]; unfold entrySetup
  refine HT.bind (Q := fun _ s => CI.InitGlobals m s) ?_ fun _ => HT.pure' fun _ h => h
  exact HT.bind (HT.mono' (@CI.ht_initModule_globals pick Who.main m) fun _ _ h =>
    CI.initGlobals_of h) fun _ => HT.pure' fun _ h => h

end InitStep

/-! ## The set-up keeps the windows' counters of defined functions -/

namespace CI

/-- **The windows' counters of defined functions** (`GThread.nwin`, `GThread.fwins`). -/
def NF {pick : Pick} (s : StG (GMem pick)) : Nat × List Nat := (s.mem.mem.nwin, s.mem.mem.fwins)

section NFWalk
variable {pk : Pick} {w : Who} {α β : Type}

set_option hygiene false in
local notation "NK" => NF (pick := pk)

theorem nf_access (r : CReq β) (hr : CK.CtrFree r) :
    Fixes NK (LHeap.access (H := GMem pk) w r) := (CK.kp_access w hr).comp Prod.snd
theorem nf_chooseInt : Fixes NK (chooseInt : MG (GMem pk) Nat) := CK.kp_chooseInt.comp Prod.snd
theorem nf_constEval (c : Const) : Fixes NK (c.eval : MG (GMem pk) Val) :=
  (an_constEval c).comp fun p => p.2.2
theorem nf_unsupported (why : String) : Fixes NK (unsupported why : MG (GMem pk) α) :=
  Fixes.throw' _
theorem nf_chooseEnvs (n : Nat) : Fixes NK (chooseEnvs n : MG (GMem pk) (List Nat)) :=
  (an_chooseEnvs n).comp fun p => p.2.2

attribute [semwalk] nf_access nf_chooseInt nf_constEval nf_unsupported nf_chooseEnvs

theorem nf_allocCode (n : Nat) (u : Nat → Bool) : Fixes NK (allocCode (H := GMem pk) n u) := by
  unfold allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  semwalk (disch := first | rfl | trivial)
attribute [semwalk] nf_allocCode

/-- **The module's initialisation keeps the windows' counters.** -/
theorem nf_initModule (m : Module) : Fixes NK (initModule (H := GMem pk) m) := by
  unfold initModule; semwalk (disch := first | rfl | trivial)

end NFWalk

end CI

section InitWin
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)}

/-- **The set-up keeps the windows' counters of defined functions** (`ctl_win_of`'s `hinit`). -/
theorem ctl_init_win (hsp : m.spawns = true) {f : FnId} {args : List Val} :
    StepCtl pick m i (.init (entrySetup m f args)) st₀ fun _ s₁ =>
      s₁.mem.mem.nwin = st₀.mem.mem.nwin ∧ s₁.mem.mem.fwins = st₀.mem.mem.fwins := by
  have h : StepCtl pick m i (.init (entrySetup m f args)) st₀ fun _ s₁ => CI.NF s₁ = CI.NF st₀ := by
    refine stepCtl_of_inv hsp (fun s => CI.NF s = CI.NF st₀) (fun _ => rfl) ?_
    letI : Who := Who.ofTid i
    unfold tstepT
    refine HT.bind HT.modify' fun _ => ?_
    refine HT.pre (P' := fun s => CI.NF s = CI.NF st₀) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
    dsimp only
    rw [map_eq_pure_bind]
    refine HT.bind (Q := fun _ s => CI.NF s = CI.NF st₀) ?_ fun _ => HT.pure' fun _ h => h
    by_cases hi : ‹Who›.tid = .root
    · rw [initStep_eq _ hi]; unfold entrySetup
      refine HT.bind (Q := fun _ s => CI.NF s = CI.NF st₀) ?_ fun _ => HT.pure' fun _ h => h
      exact HT.bind (fun _ _ _ _ _ hp hr => ((@CI.nf_initModule pick Who.main m).run hr).trans hp)
        fun _ => HT.pure' fun _ h => h
    · rw [initStep_eq_child _ hi]; unfold entrySetup
      refine fun _ _ _ _ _ hp hr => (Fixes.run ?_ hr).trans hp
      refine Fixes.bind ?_ fun p => Fixes.bind
        (Fixes.bind (@CI.nf_initModule pick Who.main m) fun _ => Fixes.pure' _)
        fun _ => Fixes.bind ?_ fun _ => Fixes.pure' _
      · unfold errnoNew; semwalk (disch := first | rfl | trivial)
      · unfold errnoInit; semwalk (disch := first | rfl | trivial)
  intro o x l nx s₁ hr
  exact Prod.mk.inj (h o x l nx s₁ hr)

/-- **A spawned thread's set-up keeps the windows' counters of defined functions**: the main
thread's gives its call target alone; another thread's allocates and writes its `errno` object,
which opens no window. -/
theorem ctl_init_win_pure (hsp : m.spawns = true) {ct : CallTarget} :
    StepCtl pick m i (.init (pure ct)) st₀ fun _ s₁ =>
      s₁.mem.mem.nwin = st₀.mem.mem.nwin ∧ s₁.mem.mem.fwins = st₀.mem.mem.fwins := by
  have h : StepCtl pick m i (.init (pure ct)) st₀ fun _ s₁ => CI.NF s₁ = CI.NF st₀ := by
    refine stepCtl_of_inv hsp (fun s => CI.NF s = CI.NF st₀) (fun _ => rfl) ?_
    letI : Who := Who.ofTid i
    unfold tstepT
    refine HT.bind HT.modify' fun _ => ?_
    refine HT.pre (P' := fun s => CI.NF s = CI.NF st₀) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
    dsimp only
    rw [map_eq_pure_bind]
    refine HT.bind (Q := fun _ s => CI.NF s = CI.NF st₀) ?_ fun _ => HT.pure' fun _ h => h
    by_cases hi : ‹Who›.tid = .root
    · rw [initStep_eq _ hi]
      exact HT.bind (Q := fun _ s => CI.NF s = CI.NF st₀) (HT.pure' fun _ h => h) fun _ =>
        HT.pure' fun _ h => h
    · rw [initStep_eq_child _ hi]
      refine fun _ _ _ _ _ hp hr => (Fixes.run ?_ hr).trans hp
      refine Fixes.bind ?_ fun p => Fixes.bind (Fixes.pure' _)
        fun _ => Fixes.bind ?_ fun _ => Fixes.pure' _
      · unfold errnoNew; semwalk (disch := first | rfl | trivial)
      · unfold errnoInit; semwalk (disch := first | rfl | trivial)
  intro o x l nx s₁ hr
  exact Prod.mk.inj (h o x l nx s₁ hr)

/-- **`ctl_win_of` without the set-up's hypothesis** (`hinit`, proved by `ctl_init_win` and
`ctl_init_win_pure`). -/
theorem ctl_win_of' {c : TCtlG (GMem pick)} (hfr : m.SumFrag = true) (hsp : m.spawns = true)
    (hc : CtlWf m c)
    (hcall : ∀ fr st c', c = .mach (.exec (.fn fr) st) → InstAt m fr (.call c') →
      StepCtl pick m i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀)
    (hth : ∀ ms f dc e st', c = .mach ms → threadCallAt? m ms = some (f, dc, e, st') → f ≠ .exit →
      StepCtl pick m i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀)
    (hans : ∀ a e st', c = .answer a e st' →
      StepCtl pick m i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀) :
    StepCtl pick m i c st₀ (WinStep m c st₀) := by
  refine ctl_win_of hfr hsp hc (fun su hsu => ?_) hcall hth hans
  subst hsu
  rcases hc with ⟨f, args, rfl⟩ | ⟨ct, rfl, -⟩
  · exact ctl_init_win hsp
  · exact ctl_init_win_pure hsp

end InitWin



/-! ## A call instruction keeps the address table and the windows' counters

`CI.kc_beginCall`: the walk of `beginCall` for `CK.KP`, ported from `CtlNoRoot.lean`'s walk for `NW`
(its leaves the requests other than an activation's entry or exit and a frame's push,
`CK.kp_access`). -/

namespace CI

section KCWalk
variable {pk : Pick} {w : Who} {α β γ : Type}

set_option hygiene false in
local notation "AX" => CK.KP (pick := pk)
set_option hygiene false in
local notation "MX" => MG (GMem pk)

/-- Prove `Fixes CK.KP x` by walking `x`, the state updates' side goals by `rfl`. -/
local macro "axw" : tactic => `(tactic| semwalk (disch := first | rfl | trivial | (intros; rfl)))

theorem kc_liftExcept (e : Except Outcome α) : Fixes AX (liftExcept e) := by
  cases e <;> simp only [liftExcept_ok, liftExcept_error] <;> axw
theorem kc_ub (why : String) : Fixes AX (ub why : MX α) := Fixes.throw' _
theorem kc_unsupported (w : String) : Fixes AX (unsupported w : MX α) := Fixes.throw' _
theorem kc_throwIllFormed (w : String) : Fixes AX (throwIllFormed w : MX α) :=
  Fixes.throw' _
theorem kc_getAddrs : Fixes AX getAddrs := by unfold getAddrs; axw

attribute [semwalk] kc_liftExcept kc_ub kc_unsupported kc_throwIllFormed kc_getAddrs

theorem kc_stackWrite (f : Stack → Except Outcome Stack) :
    Fixes AX (stackWrite f : MX Unit) := by
  unfold stackWrite; axw

theorem kc_access {β : Type} (r : CReq β) (hr : CK.CtrFree r) :
    Fixes AX (LHeap.access (H := GMem pk) w r) := CK.kp_access w hr
theorem kc_chooseInt : Fixes AX (chooseInt : MX Nat) := CK.kp_chooseInt
theorem kc_choose (k : ChoiceKind) : Fixes AX (choose k : MX Nat) := CK.kp_choose k
theorem kc_freeNote (fs : List (BlockId × List (Option Ptr))) :
    Fixes AX (HeapReg.freeNote (H := GMem pk) fs) := Fixes.pure' _
attribute [semwalk] kc_stackWrite kc_access kc_chooseInt kc_choose kc_freeNote

theorem kc_osReq {β : Type} (r : OSReq β) : Fixes AX (LHeap.osReq (H := GMem pk) w r) := by
  show Fixes AX (osReqPlain r)
  cases r <;> (simp only [osReqPlain]; axw)
attribute [semwalk] kc_osReq
theorem kc_onMain [Who] {x : MX α} (hx : Fixes AX x) : Fixes AX (Sys.onMain x) :=
  Sys.fixes_onMain hx
attribute [semwalk] kc_onMain

theorem kc_checkForeign (s : StG (GMem pk)) (b : BlockId) (x : Nat)
    (cands : List (List Root)) (n : Nat) (w' now : Bool) :
    Fixes AX (checkForeign (H := GMem pk) s b x cands n w' now) := by
  have hf : HeapReg.foreignAccess (H := GMem pk) s.mem b x cands n w' = .ok none := rfl
  unfold checkForeign; rw [hf]; dsimp only []; axw
attribute [semwalk] kc_checkForeign

theorem kc_checkEffect (p : PPtr) (n : Nat) (w' d : Bool) :
    Fixes AX (checkEffect (H := GMem pk) p n w' d) := by
  unfold checkEffect; axw
attribute [semwalk] kc_checkEffect

theorem kc_checkFree (b : BlockId) (via : Option Ptr) (fam : Option Fam) :
    Fixes AX (checkFree (H := GMem pk) b via fam) := by
  unfold checkFree; axw
theorem kc_fnNofreeAfter {α : Type} (why : Option String) (v : α) :
    Fixes AX (fnNofreeAfter why v) := by
  unfold fnNofreeAfter; split <;> axw
attribute [semwalk] kc_checkFree kc_fnNofreeAfter
theorem kc_checkRead (p : PPtr) (n : Nat) : Fixes AX (checkRead p n) := by
  unfold checkRead; axw
theorem kc_poisonInits (z : Option InitPz) : Fixes AX (poisonInits z) := by
  unfold poisonInits; split
  · axw
  · split <;> axw
theorem kc_checkWrite (p : PPtr) (n : Nat) : Fixes AX (checkWrite p n) := by
  unfold checkWrite; axw
attribute [semwalk] kc_checkRead kc_poisonInits kc_checkWrite
theorem kc_checkRmw (p : PPtr) (n : Nat) : Fixes AX (checkRmw p n) := by
  unfold checkRmw; axw
attribute [semwalk] kc_checkRmw
theorem kc_checkAtomicRmw (p : PPtr) (n : Nat) : Fixes AX (checkAtomicRmw p n) := by
  unfold checkAtomicRmw; axw
attribute [semwalk] kc_checkAtomicRmw
theorem kc_checkAtomicWrite (p : PPtr) (n : Nat) : Fixes AX (checkAtomicWrite p n) := by
  unfold checkAtomicWrite; axw
attribute [semwalk] kc_checkAtomicWrite

theorem kc_asInt (w : Nat) (v : Val) : Fixes AX (v.asInt w : MX (PVal w)) := by
  unfold Val.asInt; axw
attribute [semwalk] kc_asInt
theorem kc_asIntLanes (w : Nat) (v : Val) :
    Fixes AX (v.asIntLanes w : MX (List (PVal w))) := by
  unfold Val.asIntLanes; axw
theorem kc_asPtr (v : Val) : Fixes AX (v.asPtr : MX PPtr) := by unfold Val.asPtr; axw
theorem kc_asVec (v : Val) : Fixes AX (v.asVec : MX (List Val)) := by
  unfold Val.asVec; axw
theorem kc_asAgg (v : Val) : Fixes AX (v.asAgg : MX (List Val)) := by
  unfold Val.asAgg; axw
theorem kc_asBytes (v : Val) : Fixes AX (v.asBytes : MX (List Byte)) := by
  unfold Val.asBytes; axw
theorem kc_getDefined {w : Nat} (why : String) (x : PVal w) :
    Fixes AX (PVal.getDefined why x : MX (BitVec w)) := by
  unfold PVal.getDefined; axw

attribute [semwalk] kc_asIntLanes kc_asPtr kc_asVec kc_asAgg kc_asBytes
  kc_getDefined

theorem kc_asCond (w : Nat) (why : String) (v : Val) :
    Fixes AX (v.asCond w why : MX (BitVec w)) := by
  unfold Val.asCond; axw
theorem kc_ibinRun {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    Fixes AX (op.run fl a b : MX (PVal w)) := by
  unfold IBinOp.run; axw
theorem kc_runLanes {w : Nat} (op : IBinOp) (fl : IFlags) (a b : List (PVal w)) :
    Fixes AX (op.runLanes fl a b : MX (List (PVal w))) := by
  unfold IBinOp.runLanes; axw

attribute [semwalk] kc_asCond kc_ibinRun kc_runLanes

theorem kc_binOp (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    Fixes AX (Val.binOp op fl w a b : MX Val) := by
  unfold Val.binOp; axw
theorem kc_icmp (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    Fixes AX (Val.icmp p s w a b : MX Val) := by
  unfold Val.icmp; axw
theorem kc_cast (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    Fixes AX (Val.cast op fl w v a : MX Val) := by
  unfold Val.cast; axw
theorem kc_select1 (t : Ty) (c a b : Val) : Fixes AX (Val.select1 t c a b : MX Val) := by
  unfold Val.select1; axw
attribute [semwalk] kc_select1
theorem kc_select (t : Ty) (c a b : Val) : Fixes AX (Val.select t c a b : MX Val) := by
  unfold Val.select; axw
theorem kc_extractElement (vt : Ty) (w : Nat) (v i : Val) :
    Fixes AX (Val.extractElement vt w v i : MX Val) := by
  unfold Val.extractElement; axw
theorem kc_insertElement (vt : Ty) (w : Nat) (v e i : Val) :
    Fixes AX (Val.insertElement vt w v e i : MX Val) := by
  unfold Val.insertElement; axw
theorem kc_shuffle (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    Fixes AX (Val.shuffle t a b mask : MX Val) := by
  unfold Val.shuffle; axw
theorem kc_extractValue : ∀ (v : Val) (is : List Nat),
    Fixes AX (Val.extractValue v is : MX Val)
  | v, [] => by unfold Val.extractValue; axw
  | v, i :: is => by unfold Val.extractValue; axw; exact kc_extractValue _ is
theorem kc_insertValue : ∀ (v e : Val) (is : List Nat),
    Fixes AX (Val.insertValue v e is : MX Val)
  | v, e, [] => by unfold Val.insertValue; axw
  | v, e, i :: is => by unfold Val.insertValue; axw; exact kc_insertValue _ e is

attribute [semwalk] kc_binOp kc_icmp kc_cast kc_select kc_extractElement
attribute [semwalk] kc_insertElement kc_shuffle kc_extractValue kc_insertValue

theorem kc_bitLanes (w : Nat) (v : Val) : Fixes AX (v.bitLanes w) := by
  unfold Val.bitLanes; axw
attribute [semwalk] kc_bitLanes
theorem kc_byteResolveR (b : Byte) : Fixes AX (b.resolveR) := by
  unfold Byte.resolveR; axw
attribute [semwalk] kc_byteResolveR
theorem kc_bytesResolveR (bs : List Byte) : Fixes AX (Bytes.resolveR bs) := by
  unfold Bytes.resolveR; axw
attribute [semwalk] kc_bytesResolveR
theorem kc_bytesCastR (t : Ty) (bs : List Byte) : Fixes AX (Bytes.castR t bs) := by
  unfold Bytes.castR; axw
attribute [semwalk] kc_bytesCastR
theorem kc_bitcastLanesVal (src dst : Ty) (v : Val) :
    Fixes AX (bitcastLanesVal src dst v) := by
  unfold bitcastLanesVal; axw
attribute [semwalk] kc_bitcastLanesVal
theorem kc_bitcastVal (src dst : Ty) (v : Val) : Fixes AX (bitcastVal src dst v) := by
  unfold bitcastVal; axw
attribute [semwalk] kc_bitcastVal
theorem kc_fixedR (p : PPtr) : Fixes AX (p.fixedR) := by
  unfold PPtr.fixedR; axw
attribute [semwalk] kc_fixedR
theorem kc_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    Fixes AX (checkR p n a acc) := by
  unfold checkR; axw
attribute [semwalk] kc_checkR
theorem kc_exposeR (q : Ptr) : Fixes AX (exposeR q : MX Unit) := by
  unfold exposeR; axw
attribute [semwalk] kc_exposeR
theorem kc_addrR (p : PPtr) : Fixes AX (p.addrR) := by
  unfold PPtr.addrR; axw
attribute [semwalk] kc_addrR
theorem kc_castR (d : AddrSpace) (p : PPtr) : Fixes AX (p.castR d) := by
  unfold PPtr.castR; axw
attribute [semwalk] kc_castR
theorem kc_toIntR (b : Nat) (p : PPtr) : Fixes AX (p.toIntR b) := by
  unfold PPtr.toIntR; axw
attribute [semwalk] kc_toIntR
theorem kc_stampR (p : PPtr) : Fixes AX p.stampR := by
  unfold PPtr.stampR; axw
attribute [semwalk] kc_stampR
theorem kc_castVal (op : CastOp) (fl : CastFlags) (src dst : Ty) (v : Val) :
    Fixes AX (castVal op fl src dst v) := by
  unfold castVal; axw
theorem kc_asIdx (v : Val) : Fixes AX v.asIdx := by unfold Val.asIdx; axw
theorem kc_addrOf (w : String) (p : Option Ptr) : Fixes AX (addrOf w p) := by
  unfold addrOf; axw

attribute [semwalk] kc_castVal kc_asIdx kc_addrOf

theorem kc_gepWalk (t : Ty) (is : List Int) : Fixes AX (gepWalk t is) := by
  induction is generalizing t with
  | nil => cases t <;> simp only [gepWalk] <;> axw
  | cons i is ih => cases t <;> simp only [gepWalk] <;> axw <;> exact ih _
attribute [semwalk] kc_gepWalk
theorem kc_gepTerms (t : Ty) (is : List Int) : Fixes AX (gepTerms t is) := by
  unfold gepTerms; axw
theorem kc_blockSize (b : BlockId) : Fixes AX (blockSize? b) := by
  unfold blockSize?; axw
theorem kc_blockAddr (b : BlockId) : Fixes AX (blockAddr? b) := by
  unfold blockAddr?; axw
attribute [semwalk] kc_gepTerms kc_blockSize kc_blockAddr
theorem kc_gep (fl : GepFlags) (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace) : Fixes AX (gep fl t base idxs as) := by
  unfold gep; axw
attribute [semwalk] kc_gep

theorem kc_provRes (ρ : Env) (sl : I2PSlice) (v : Val) :
    Fixes AX (provRes ρ sl v) := by
  unfold provRes; axw
attribute [semwalk] kc_provRes

mutual
theorem kc_constEval : ∀ c : Const, Fixes AX c.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ => by rw [Const.eval]; axw
  | .global _ _ | .func _ | .extern _ | .blockaddr .. => by rw [Const.eval]; axw
  | .vec _ cs => by rw [Const.eval]; axw; exact kc_constEvalList cs
  | .arr _ cs => by rw [Const.eval]; axw; exact kc_constEvalList cs
  | .struct _ cs => by rw [Const.eval]; axw; exact kc_constEvalList cs
  | .bin _ _ _ a b => by
    rw [Const.eval]
    exact Fixes.bind (kc_constEval a) fun _ =>
      Fixes.bind (kc_constEval b) fun _ => kc_binOp _ _ _ _ _
  | .cast _ _ _ _ c => by
    rw [Const.eval]
    exact Fixes.bind (kc_constEval c) fun _ =>
      Fixes.bind (kc_castVal _ _ _ _ _) fun _ => kc_provRes _ _ _
  | .gep _ _ base idxs => by
    rw [Const.eval]; axw
    all_goals first | exact kc_constEval base | exact kc_constEvalList idxs
theorem kc_constEvalList : ∀ cs : List Const, Fixes AX (Const.evalList cs)
  | [] => by rw [Const.evalList]; axw
  | c :: cs => by
    rw [Const.evalList]
    exact Fixes.bind (kc_constEval c) fun _ =>
      Fixes.bind (kc_constEvalList cs) fun _ => Fixes.pure' _
end

theorem kc_opdEval (ρ : Env) (a : Opd) : Fixes AX (a.eval ρ) := by
  cases a with
  | loc l => simp only [Opd.eval]; axw
  | const c => exact kc_constEval c
theorem kc_opdEvalList (ρ : Env) (as : List Opd) : Fixes AX (Opd.evalList ρ as) :=
  Fixes.mapM_list (fun _ => kc_opdEval ρ _)

attribute [semwalk] kc_opdEval kc_opdEvalList

theorem kc_resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    Fixes AX (p.resolveR n al c) := by
  unfold PPtr.resolveR; axw
attribute [semwalk] kc_resolveR
theorem kc_resolveP (p : PPtr) (n : Nat) (c : Bool) : Fixes AX (p.resolveP n c) := by
  unfold PPtr.resolveP; axw
attribute [semwalk] kc_resolveP

theorem kc_ptrIcmp (p : ICmpPred) (s : Bool) (a b : PPtr) :
    Fixes AX (ptrIcmp p s a b) := by
  unfold ptrIcmp; axw
attribute [semwalk] kc_ptrIcmp
theorem kc_icmpVal (p : ICmpPred) (s : Bool) (t : Ty) (a b : Val) :
    Fixes AX (icmpVal p s t a b) := by
  unfold icmpVal; axw
theorem kc_chooseInts : ∀ n, Fixes AX (chooseInts n)
  | 0 => by rw [chooseInts]; axw
  | n + 1 => by
    rw [chooseInts]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (kc_chooseInts n) fun _ => Fixes.pure' _
attribute [semwalk] kc_chooseInts

/-! ### The OS entry (`Sem/Sys/Ops.lean`): the C library's byte copies, then the instance

The instance copies the caller's bytes through the C library's checked reads and stores, and
draws its answers from the environment oracle; a call runs one section per step
(`Sys.runSection`). -/

/-- The interpreter's cap on a copy (`Libc.bulkGuard`). -/
theorem kc_bulkGuard (cfg : SemCfg) (what : String) (n : Nat) :
    Fixes AX (Libc.bulkGuard cfg what n : MX Unit) := by
  unfold Libc.bulkGuard; axw
attribute [semwalk] kc_bulkGuard
/-- A built-in's access checks on an area (`Libc.cArea`). -/
theorem kc_cArea (p : Val) (n : Nat) (acc : Mem.Access) :
    Fixes AX (Libc.cArea p n acc : MX _) := by
  unfold Libc.cArea; axw
attribute [semwalk] kc_cArea
/-- The bytes of a checked area (`Libc.areaBytes`). -/
theorem kc_areaBytes (q : Ptr) (n : Nat) (ur : List Nat) (pz : Option InitPz) :
    Fixes AX (Libc.areaBytes q n ur pz : MX _) := by
  unfold Libc.areaBytes; axw
/-- The `captures` bar on a library read (`Libc.barCheck`). -/
theorem kc_barCheck (p : PPtr) (n : Nat) : Fixes AX (Libc.barCheck p n : MX Unit) := by
  unfold Libc.barCheck; axw
attribute [semwalk] kc_areaBytes kc_barCheck
/-- An array a reader reads whole (`Libc.readArea`). -/
theorem kc_readArea (cfg : SemCfg) (what : String) (p : Val) (n : Nat) :
    Fixes AX (Libc.readArea cfg what p n : MX _) := by
  unfold Libc.readArea; axw
/-- Bytes stored as one store (`Libc.storeBytes`). -/
theorem kc_storeBytes (d : PPtr) (bs : List UInt8) : Fixes AX (Libc.storeBytes d bs : MX Unit) := by
  unfold Libc.storeBytes; axw
attribute [semwalk] kc_readArea kc_storeBytes
/-- Environment answers (`chooseEnvs`): recursion on the count. -/
theorem kc_chooseEnvs : ∀ n, Fixes AX (chooseEnvs n : MX (List Nat))
  | 0 => by rw [chooseEnvs]; axw
  | n + 1 => by
    rw [chooseEnvs]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (kc_chooseEnvs n) fun _ => Fixes.pure' _
attribute [semwalk] kc_chooseEnvs
/-- A list's effects, in order (`List.forM`). -/
theorem kc_forM {γ : Type} {f : γ → MX PUnit} (hf : ∀ a, Fixes AX (f a)) :
    ∀ l : List γ, Fixes AX (l.forM f)
  | [] => Fixes.pure' _
  | a :: l => Fixes.bind (hf a) fun _ => kc_forM hf l
attribute [semwalk] kc_forM
/-- The environment's answer to a question (`Sys.draw`). -/
theorem kc_draw (q : OS.Ask) : Fixes AX (Sys.draw q : MX OS.Answer) := by
  unfold Sys.draw; split <;> axw
/-- The caller's bytes read (`Sys.copyIn`). -/
theorem kc_copyIn (cfg : SemCfg) (p : Val) (n : Nat) :
    Fixes AX (Sys.copyIn cfg p n : MX (List UInt8)) := by
  unfold Sys.copyIn; axw
/-- The bytes stored for the caller (`Sys.copyOut`). -/
theorem kc_copyOut (cfg : SemCfg) (p : Val) (bs : List UInt8) :
    Fixes AX (Sys.copyOut cfg p bs : MX Unit) := by
  unfold Sys.copyOut; axw
/-- The start at the first OS entry (`Sys.ensureStarted`). -/
theorem kc_ensureStarted (cfg : SemCfg) : Fixes AX (Sys.ensureStarted cfg : MX Unit) := by
  unfold Sys.ensureStarted Sys.startAnswers; axw
attribute [semwalk] kc_draw kc_copyIn kc_copyOut kc_ensureStarted
/-- The source's word at a point of a call (`Sys.src`). -/
theorem kc_src (cfg : SemCfg) (p : Sys.Point) :
    Fixes AX (Sys.src cfg p : MX (Option (List Nat))) := by
  unfold Sys.src; split <;> axw
attribute [semwalk] kc_src
/-- The answer to a question (`Sys.answer`). -/
theorem kc_answer (cfg : SemCfg) (q : OS.Ask) : Fixes AX (Sys.answer cfg q : MX OS.Answer) := by
  unfold Sys.answer; split <;> axw
attribute [semwalk] kc_answer
/-- A kernel critical section run through the instance (`OSOps.run` over `Sys.osOps`). -/
theorem kc_osRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes AX ((Sys.osOps cfg).run sp a : MX (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.osOps
  axw
attribute [semwalk] kc_osRun
/-- One section of a call (`Sys.runSection`). -/
theorem kc_runSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.runSection cfg c : MX Sys.Ret) := by
  unfold Sys.runSection; axw
attribute [semwalk] kc_runSection
/-- **A call that goes on in a later step** (`Sys.resume`): the gate, then one section. -/
theorem kc_resume (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.resume cfg c : MX Sys.Ret) := by
  unfold Sys.resume; axw
attribute [semwalk] kc_resume
/-- **A system call through the kernel's table** (`Sys.exec`) keeps `CK.KP`. -/
theorem kc_exec (cfg : SemCfg) (pointer : Nat → Val) (n : Nat) (args : List Nat) :
    Fixes AX (Sys.exec cfg pointer n args : MX Sys.Ret) := by
  unfold Sys.exec; axw
attribute [semwalk] kc_exec
theorem kc_freezeVal (v : Val) : Fixes AX (freezeVal v) := by
  unfold freezeVal; axw
theorem kc_applyLeaf (md : ValMd) (v : Val) : Fixes AX (md.applyLeaf v) := by
  unfold ValMd.applyLeaf; axw
attribute [semwalk] kc_applyLeaf
theorem kc_mdApply (md : ValMd) (v : Val) : Fixes AX (md.apply v) := by
  unfold ValMd.apply; axw

attribute [semwalk] kc_icmpVal kc_freezeVal kc_mdApply
theorem kc_mdApplyPoison (md : ValMd) (v : Val) : Fixes AX (md.applyPoison v) := by
  unfold ValMd.applyPoison; axw
attribute [semwalk] kc_mdApplyPoison

theorem kc_decode {α : Type} (k : ChoiceKind) (dec : Nat → α) :
    Fixes AX (FVM.decode k dec : MX α) :=
  Fixes.of_run fun _ _ _ _ _ h => by cases h; rfl
attribute [semwalk] kc_decode
theorem kc_pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) :
    Fixes AX (pick fp cs) := by
  unfold pick; axw
attribute [semwalk] kc_pick
theorem kc_fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes AX (fbinVal fp op fl f a b) := by unfold fbinVal; axw
theorem kc_fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) :
    Fixes AX (fnegVal fp fl f a) := by unfold fnegVal; axw
theorem kc_fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes AX (fcmpVal p fl f a b) := by unfold fcmpVal; axw
theorem kc_fcastVal (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nn : Bool) (src dst : Ty)
    (v : Val) : Fixes AX (fcastVal fp op fl nn src dst v) := by unfold fcastVal; axw
theorem kc_fmaVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes AX (fmaVal fp t a b c) := by
  unfold fmaVal; axw
theorem kc_fmuladdVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes AX (fmuladdVal fp t a b c) := by unfold fmuladdVal FVM.either; axw
attribute [semwalk] kc_fbinVal kc_fnegVal kc_fcmpVal kc_fcastVal kc_fmaVal
attribute [semwalk] kc_fmuladdVal
theorem kc_fbinCVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (cs : List Contraction)
    (ρ : Env) (a b : Val) : Fixes AX (fbinCVal fp op fl f cs ρ a b) := by
  cases cs with
  | nil => exact kc_fbinVal _ _ _ _ _ _
  | cons c cs =>
    simp only [fbinCVal, Contraction.cands, FmaOpd.read, Contraction.holds, pickAlt,
      FVM.either]
    axw
attribute [semwalk] kc_fbinCVal

theorem kc_bitextractVal (t : Ty) (src off : Val) :
    Fixes AX (bitextractVal t src off) := by
  unfold bitextractVal; axw
theorem kc_bitinsertVal (bt t : Ty) (base v off : Val) :
    Fixes AX (bitinsertVal bt t base v off) := by
  unfold bitinsertVal; axw
attribute [semwalk] kc_bitextractVal kc_bitinsertVal

theorem kc_volatilePre (okTy : Bool) (what : String) (p : PPtr) (n a : Nat)
    (acc : Mem.Access) : Fixes AX (volatilePre okTy what p n a acc) := by
  unfold volatilePre; axw
attribute [semwalk] kc_volatilePre

theorem kc_cmpxchgCapture (t : Ty) (c r : Val) : Fixes AX (cmpxchgCapture t c r) := by
  unfold cmpxchgCapture; axw
attribute [semwalk] kc_cmpxchgCapture

theorem kc_instExec (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) :
    Fixes AX (i.exec ρ ur fp sl tgt) := by
  unfold Inst.exec; axw
attribute [semwalk] kc_instExec

theorem kc_excBlock (what : String) (v : Val) : Fixes AX (Eh.excBlock what v) := by
  unfold Eh.excBlock; axw
theorem kc_getField (p : Ptr) (off : Nat) (t : Ty) : Fixes AX (Eh.getField p off t) := by
  unfold Eh.getField; axw
theorem kc_setField (p : Ptr) (off : Nat) (t : Ty) (v : Val) :
    Fixes AX (Eh.setField p off t v) := by
  unfold Eh.setField; axw
attribute [semwalk] kc_excBlock kc_getField kc_setField
theorem kc_getPtrField (what : String) (p : Ptr) (off : Nat) :
    Fixes AX (Eh.getPtrField what p off) := by
  unfold Eh.getPtrField; axw
attribute [semwalk] kc_getPtrField
theorem kc_thrownType (what : String) (p : Ptr) : Fixes AX (Eh.thrownType what p) := by
  unfold Eh.thrownType; axw
theorem kc_caught : Fixes AX Eh.caught := by unfold Eh.caught; axw
theorem kc_setCaught (e : List Ptr) : Fixes AX (Eh.setCaught e) := by
  unfold Eh.setCaught; axw
theorem kc_release (p : Ptr) : Fixes AX (Eh.release p) := by unfold Eh.release; axw
attribute [semwalk] kc_thrownType kc_caught kc_setCaught kc_release
theorem kc_allocate (n : Nat) : Fixes AX (Eh.allocate n) := by unfold Eh.allocate; axw
theorem kc_free (obj : Val) : Fixes AX (Eh.free obj) := by unfold Eh.free; axw
theorem kc_throw_ (obj tinfo dtor : Val) : Fixes AX (Eh.throw_ obj tinfo dtor) := by
  unfold Eh.throw_; axw
theorem kc_getExceptionPtr (exn : Val) : Fixes AX (Eh.getExceptionPtr exn) := by
  unfold Eh.getExceptionPtr; axw
theorem kc_beginCatch (exn : Val) : Fixes AX (Eh.beginCatch exn) := by
  unfold Eh.beginCatch; axw
theorem kc_endCatch : Fixes AX Eh.endCatch := by unfold Eh.endCatch; axw
attribute [semwalk] kc_allocate kc_free kc_throw_ kc_getExceptionPtr kc_beginCatch
attribute [semwalk] kc_endCatch
theorem kc_typeidFor (tinfo : Val) : Fixes AX (Eh.typeidFor tinfo) := by
  unfold Eh.typeidFor; axw
theorem kc_catches (m : Module) (h t : GlobalId) : Fixes AX (Eh.catches m h t) := by
  unfold Eh.catches; axw
attribute [semwalk] kc_typeidFor kc_catches
theorem kc_firstCatch (m : Module) (t : GlobalId) :
    ∀ cs : List CatchClause, Fixes AX (Eh.firstCatch m t cs)
  | [] => by rw [Eh.firstCatch]; axw
  | .all :: _ => by rw [Eh.firstCatch]; axw
  | .typeinfo g :: cs => by
    rw [Eh.firstCatch]
    exact Fixes.bind (kc_catches m g t) fun b => by
      cases b
      · exact kc_firstCatch m t cs
      · exact Fixes.pure' _
attribute [semwalk] kc_firstCatch
theorem kc_adjustedFor (m : Module) (p : Ptr) (c : CatchClause) :
    Fixes AX (Eh.adjustedFor m p c) := by
  cases c <;> simp only [Eh.adjustedFor] <;> axw
attribute [semwalk] kc_adjustedFor
theorem kc_landing? (m : Module) (lp : LandingPad) (e : Val) :
    Fixes AX (Eh.landing? m lp e) := by
  unfold Eh.landing?; axw
theorem kc_checkResume (e : Val) : Fixes AX (Eh.checkResume e) := by
  unfold Eh.checkResume; axw
attribute [semwalk] kc_checkResume kc_landing?

theorem kc_assumeAlignExec (aw ow : Nat) (p a off : Val) :
    Fixes AX (assumeAlignExec aw ow p a off) := by
  unfold assumeAlignExec; axw
attribute [semwalk] kc_assumeAlignExec

theorem kc_intLanes (t : Ty) (v : Val) : Fixes AX (intLanes t v) := by
  unfold intLanes; axw
theorem kc_ofLanes (w : Nat) (b : Bool) (xs : List (PVal w)) :
    Fixes AX (ofLanes w b xs) := by
  unfold ofLanes; axw
attribute [semwalk] kc_intLanes kc_ofLanes
theorem kc_lanes1 (t : Ty) (f : {w : Nat} → PVal w → PVal w) (a : Val) :
    Fixes AX (lanes1 t f a) := by
  unfold lanes1; axw
theorem kc_lanes2 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w) (a b : Val) :
    Fixes AX (lanes2 t f a b) := by
  unfold lanes2; axw
theorem kc_lanes3 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w → PVal w) (a b c : Val) :
    Fixes AX (lanes3 t f a b c) := by
  unfold lanes3; axw
theorem kc_immBool (v : Val) : Fixes AX (immBool v) := by unfold immBool; axw
theorem kc_memLen (w : Nat) (v : Val) : Fixes AX (memLen w v) := by unfold memLen; axw

attribute [semwalk] kc_lanes1 kc_lanes2 kc_lanes3 kc_immBool kc_memLen
theorem kc_checkInlineRanges (i : Intrinsic) (d s : PPtr) (n : Nat) :
    Fixes AX (checkInlineRanges i d s n) := by unfold checkInlineRanges; axw
attribute [semwalk] kc_checkInlineRanges
theorem kc_copyOverlapUB (d s : PPtr) (n : Nat) :
    Fixes AX (copyOverlapUB d s n) := by unfold copyOverlapUB; axw
attribute [semwalk] kc_copyOverlapUB
theorem kc_volatileBulk (vol : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    Fixes AX (volatileBulk vol i d s n) := by unfold volatileBulk; axw
attribute [semwalk] kc_volatileBulk

theorem kc_volatileAfter (vol : Bool) : Fixes AX (volatileAfter vol) := by
  unfold volatileAfter; axw
attribute [semwalk] kc_volatileAfter

theorem kc_vaBuild (pr : VaPrep) : Fixes AX (vaBuild pr : MX VaRec) := by
  unfold vaBuild; axw
attribute [semwalk] kc_vaBuild
theorem kc_vaAreas : Fixes AX (vaAreas : MX (VaRec × Option VaPrep)) := by
  unfold vaAreas; axw
theorem kc_vaFill (p : Ptr) (bs : List Byte) : Fixes AX (vaFill p bs : MX Unit) := by
  unfold vaFill; axw
attribute [semwalk] kc_vaAreas kc_vaFill
theorem kc_vaStartExec (p : Val) : Fixes AX (vaStartExec p : MX Unit) := by
  unfold vaStartExec; axw
theorem kc_vaEndExec (p : Val) : Fixes AX (vaEndExec p : MX Unit) := by
  unfold vaEndExec; axw
theorem kc_vaCopyBytes (d s : PPtr) : Fixes AX (vaCopyBytes d s : MX Val) := by
  unfold vaCopyBytes; axw
attribute [semwalk] kc_vaCopyBytes
theorem kc_vaCopyExec (d s : Val) : Fixes AX (vaCopyExec d s : MX Unit) := by
  unfold vaCopyExec; axw
attribute [semwalk] kc_vaStartExec kc_vaEndExec kc_vaCopyExec

/-! ### IR/Sem/Sys/Raw.lean: the raw entry -/

/-- The registers' words (`Sys.rawWords`): recursion on the list. -/
theorem kc_rawWords : ∀ vs : List Val, Fixes AX (Sys.rawWords vs : MX (List Nat))
  | [] => by rw [Sys.rawWords]; axw
  | v :: vs => by rw [Sys.rawWords]; axw; exact kc_rawWords vs
attribute [semwalk] kc_rawWords
/-- A call decoded through the kernel's table (`Sys.rawDecode`). -/
theorem kc_rawDecode (mem : Bool) (num : Val) (args : List Val) :
    Fixes AX (Sys.rawDecode mem num args : MX (OS.Linux.Call Val)) := by
  unfold Sys.rawDecode; axw
/-- The caller's bytes read (`Sys.rawCopyIn`). -/
theorem kc_rawCopyIn (bulk : Option Nat) (p : Val) (n : Nat) :
    Fixes AX (Sys.rawCopyIn bulk p n : MX (List UInt8)) := by
  unfold Sys.rawCopyIn; axw
/-- The bytes stored for the caller (`Sys.rawCopyOut`). -/
theorem kc_rawCopyOut (bulk : Option Nat) (p : Val) (bs : List UInt8) :
    Fixes AX (Sys.rawCopyOut bulk p bs : MX Unit) := by
  unfold Sys.rawCopyOut; axw
attribute [semwalk] kc_rawDecode kc_rawCopyIn kc_rawCopyOut
/-- A section run through the raw entry's instance (`OSOps.run` over `Sys.rawOps`). -/
theorem kc_rawRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes AX ((Sys.rawOps cfg).run sp a : MX (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.rawOps
  axw
/-- A section that copies nothing (`OSOps.run` over `Sys.quietOps`). -/
theorem kc_quietRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes AX ((Sys.quietOps cfg).run sp a : MX (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.quietOps Sys.rawOps
  axw
/-- A section that only copies in (`OSOps.run` over `Sys.inOps`). -/
theorem kc_inRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes AX ((Sys.inOps cfg).run sp a : MX (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.inOps Sys.rawOps
  axw
/-- What a section's run gives (`Sys.retOf`). -/
theorem kc_retOf (r : Option (OS.Linux.Next (OS.Linux.Call Val))) :
    Fixes AX (Sys.retOf r : MX Sys.Ret) := by
  unfold Sys.retOf; axw
attribute [semwalk] kc_rawRun kc_quietRun kc_inRun kc_retOf
/-- The sections (`Sys.rawSection`, `Sys.quietSection`, `Sys.inSection`). -/
theorem kc_rawSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.rawSection cfg c : MX Sys.Ret) := by
  unfold Sys.rawSection; axw
theorem kc_quietSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.quietSection cfg c : MX Sys.Ret) := by
  unfold Sys.quietSection; axw
theorem kc_inSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.inSection cfg c : MX Sys.Ret) := by
  unfold Sys.inSection; axw
attribute [semwalk] kc_rawSection kc_quietSection kc_inSection
/-- The sections that copy nothing (`Sys.rawQuiet`): recursion on the fuel. -/
theorem kc_rawQuiet (cfg : SemCfg) :
    ∀ k (c : OS.Linux.Call Val), Fixes AX (Sys.rawQuiet cfg k c : MX Sys.Ret)
  | 0, c => by rw [Sys.rawQuiet]; axw
  | k + 1, c => by rw [Sys.rawQuiet]; axw; exact kc_rawQuiet cfg k _
attribute [semwalk] kc_rawQuiet
/-- The copying sections (`Sys.rawCopying`), then the whole call (`Sys.rawWhole`). -/
theorem kc_rawCopying (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.rawCopying cfg c : MX Sys.Ret) := by
  unfold Sys.rawCopying; axw
attribute [semwalk] kc_rawCopying
theorem kc_rawWhole (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.rawWhole cfg c : MX Sys.Ret) := by
  unfold Sys.rawWhole; axw
attribute [semwalk] kc_rawWhole
/-- **A system call through the raw entry** (`Sys.raw`, `Sys.rawResume`) keeps
`CK.KP`. -/
theorem kc_raw (cfg : SemCfg) (mem : Bool) (num : Val) (args : List Val) :
    Fixes AX (Sys.raw cfg mem num args : MX Sys.Ret) := by
  unfold Sys.raw; axw
theorem kc_rawResume (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.rawResume cfg c : MX Sys.Ret) := by
  unfold Sys.rawResume; axw
attribute [semwalk] kc_raw kc_rawResume

/-- `kc_intrinsicExec` at one shape of the argument list, a case per intrinsic: the call
unfolded, its `match` reduced on the constructors (`simp only`), then the walk. No `split` of that
`match`: its splitter, which Lean builds anew in each module that splits it, costs about half the
default heartbeats, for the overlap of its last arm with the others. -/
local macro "kc_intr" : tactic => `(tactic| (
  intro i; cases i <;> (delta Intrinsic.exec; simp only; axw)))

section IntrShapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem kc_intrinsicExec_0 : ∀ i : Intrinsic,
    Fixes AX (i.exec [] fty cfg) := by kc_intr
theorem kc_intrinsicExec_1 : ∀ i : Intrinsic,
    Fixes AX (i.exec [a] fty cfg) := by kc_intr
theorem kc_intrinsicExec_2 : ∀ i : Intrinsic,
    Fixes AX (i.exec [a, b] fty cfg) := by kc_intr
theorem kc_intrinsicExec_3 : ∀ i : Intrinsic,
    Fixes AX (i.exec [a, b, c] fty cfg) := by kc_intr
theorem kc_intrinsicExec_4 : ∀ i : Intrinsic,
    Fixes AX (i.exec [a, b, c, d] fty cfg) := by kc_intr
theorem kc_intrinsicExec_5 : ∀ i : Intrinsic,
    Fixes AX (i.exec (a :: b :: c :: d :: e :: rest) fty cfg) := by kc_intr

end IntrShapes

theorem kc_intrinsicExec (i : Intrinsic) (args : List Val) (fty : FnTy)
    (cfg : SemCfg) : Fixes AX (i.exec args fty cfg) := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact kc_intrinsicExec_0 i
  · exact kc_intrinsicExec_1 i
  · exact kc_intrinsicExec_2 i
  · exact kc_intrinsicExec_3 i
  · exact kc_intrinsicExec_4 i
  · exact kc_intrinsicExec_5 i
attribute [semwalk] kc_intrinsicExec

theorem kc_func? (m : Module) (f : FnId) : Fixes AX (m.func? f) := by
  unfold Module.func?; axw
theorem kc_decl? (m : Module) (d : DeclId) : Fixes AX (m.decl? d) := by
  unfold Module.decl?; axw
theorem kc_block? (fn : Func) (l : Label) : Fixes AX (fn.block? l) := by
  unfold Func.block?; axw
attribute [semwalk] kc_func? kc_decl? kc_block?
theorem kc_codeTy (m : Module) (c : Code) : Fixes AX (codeTy m c) := by
  unfold codeTy; axw
attribute [semwalk] kc_codeTy
theorem kc_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Fixes AX (checkDerefBytes what attr p n) := by
  unfold checkDerefBytes; axw
attribute [semwalk] kc_checkDerefBytes
theorem kc_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Fixes AX (checkAttrs what a v) := by
  unfold checkAttrs; axw
attribute [semwalk] kc_checkAttrs
theorem kc_storeBackRead (p : Ptr) (n : Nat) : Fixes AX (storeBackRead p n) := by
  unfold storeBackRead; axw
attribute [semwalk] kc_storeBackRead
theorem kc_byvalForbidden (p : Ptr) (n al : Nat) :
    Fixes AX (byvalForbidden p n al) := by
  unfold byvalForbidden; axw
attribute [semwalk] kc_byvalForbidden
theorem kc_abiCheck (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    Fixes AX (abiCheck what as need p) := by
  unfold abiCheck; axw
attribute [semwalk] kc_abiCheck
theorem kc_checkDeref (what : String) (d n : Nat) (v : Val) (as : List ParamAttrs)
    (pend : Bool) : Fixes AX (checkDeref what d n v as pend) := by
  unfold checkDeref; axw
attribute [semwalk] kc_checkDeref
theorem kc_poisonArg (n : Option Nat) (v : Val) : Fixes AX (poisonArg n v) := by
  unfold poisonArg; axw
attribute [semwalk] kc_poisonArg
theorem kc_poisonParam (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes AX (poisonParam a u x) := by
  unfold poisonParam; axw
attribute [semwalk] kc_poisonParam
theorem kc_poisonRecorded (i : Nat) (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes AX (poisonRecorded i a u x) := by
  unfold poisonRecorded; axw
attribute [semwalk] kc_poisonRecorded
theorem kc_freeCopy (v : Val) : Fixes AX (freeCopy v) := by
  unfold freeCopy; axw
attribute [semwalk] kc_freeCopy
theorem kc_poisonDead (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes AX (poisonDead a u x) := by
  unfold poisonDead; axw
attribute [semwalk] kc_poisonDead
theorem kc_argAtExit (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes AX (argAtExit a u x) := by
  unfold argAtExit; axw
attribute [semwalk] kc_argAtExit
theorem kc_foldlM {γ δ : Type} {f : γ → δ → MX γ} (hf : ∀ a b, Fixes AX (f a b)) :
    ∀ (l : List δ) (a : γ), Fixes AX (l.foldlM f a)
  | [], _ => Fixes.pure' _
  | b :: l, a => by
    rw [List.foldlM_cons]
    exact Fixes.bind (hf a b) fun c => kc_foldlM hf l c
theorem kc_checkAttrsAll (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool) : Fixes AX (checkAttrsAll what as md v pend) := by
  unfold checkAttrsAll
  refine Fixes.bind (Fixes.forIn_list (fun _ _ => by axw)) fun _ => ?_
  refine Fixes.bind (kc_foldlM (fun _ _ => by axw) _ _) fun _ => ?_
  axw
attribute [semwalk] kc_checkAttrsAll
theorem kc_checkAbi (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes AX (checkAbi what as v) := by
  unfold checkAbi; axw
attribute [semwalk] kc_checkAbi
theorem kc_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes AX (checkArg what as v) := by
  unfold checkArg; axw
attribute [semwalk] kc_checkArg
theorem kc_poisonInitializes (pr : ParamShadow) :
    Fixes AX (poisonInitializes pr) := by
  unfold poisonInitializes; axw
theorem kc_exitParams (u : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), Fixes AX (exitParams false u arg ps i)
  | [], _ => by rw [exitParams]; axw
  | _ :: ps, i => by
    rw [exitParams]
    have := kc_exitParams u arg ps (i + 1)
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    axw
attribute [semwalk] kc_exitParams
theorem kc_enterActive (m : Module) (f : FnId) : Fixes AX (enterActive m f) := by
  unfold enterActive; axw
attribute [semwalk] kc_poisonInitializes kc_enterActive
theorem kc_vaTakeCall :
    Fixes AX (vaTakeCall : MX (Option (List (Ty × Option (Nat × Nat))))) := by
  unfold vaTakeCall; axw
theorem kc_vaPrep (fn : Func) (args : List Val) (ins : List (Ty × Option (Nat × Nat))) :
    Fixes AX (vaPrep fn args ins : MX VaPrep) := by
  unfold vaPrep; axw
attribute [semwalk] kc_vaTakeCall kc_vaPrep
theorem kc_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (vis pushed : List Val) (j : Jump) :
    Fixes AX (takeJump fn fr ρ vis pushed j) := by
  unfold takeJump; axw
attribute [semwalk] kc_takeJump
theorem kc_resolve (m : Module) (ρ : Env) (cl : Call) (c : Callee) :
    Fixes AX (c.resolve m ρ cl) := by
  unfold Callee.resolve; axw
attribute [semwalk] kc_resolve
theorem kc_codeParamAttrs (m : Module) (c : Code) : Fixes AX (c.paramAttrs m) := by
  unfold Code.paramAttrs; axw
theorem kc_codeRetAttrs (m : Module) (c : Code) : Fixes AX (c.retAttrs m) := by
  unfold Code.retAttrs; axw
attribute [semwalk] kc_codeParamAttrs kc_codeRetAttrs
theorem kc_callTargetRetAttrs (m : Module) (t : CallTarget) :
    Fixes AX (t.retAttrs m) := by
  unfold CallTarget.retAttrs; axw
attribute [semwalk] kc_callTargetRetAttrs
theorem kc_checkCallArgs (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (as : List Arg), Fixes AX (checkCallArgs ρ ps i as)
  | _, [] => by unfold checkCallArgs; axw
  | i, ⟨_, _, _⟩ :: as => by
    have ih := kc_checkCallArgs ρ ps (i + 1) as
    unfold checkCallArgs; axw
theorem kc_checkStoreBacks : ∀ xs : List ArgPre, Fixes AX (checkStoreBacks xs)
  | [] => by unfold checkStoreBacks; axw
  | .val _ :: xs => by have ih := kc_checkStoreBacks xs; unfold checkStoreBacks; axw
  | .copy .. :: xs => by have ih := kc_checkStoreBacks xs; unfold checkStoreBacks; axw
  | .storeBack .. :: xs => by have ih := kc_checkStoreBacks xs; unfold checkStoreBacks; axw
  | .refused _ :: xs => by have ih := kc_checkStoreBacks xs; unfold checkStoreBacks; axw
theorem kc_raiseRefused (pend : Option String) :
    ∀ xs : List ArgPre, Fixes AX (raiseRefused pend xs)
  | [] => by unfold raiseRefused; axw
  | .val _ :: xs => by have ih := kc_raiseRefused pend xs; unfold raiseRefused; axw
  | .copy .. :: xs => by have ih := kc_raiseRefused pend xs; unfold raiseRefused; axw
  | .storeBack .. :: xs => by have ih := kc_raiseRefused pend xs; unfold raiseRefused; axw
  | .refused _ :: _ => by unfold raiseRefused; axw
theorem kc_makeCopies (pre : List ArgPre) :
    ∀ xs : List ArgPre, Fixes AX (makeCopies pre xs)
  | [] => by unfold makeCopies; axw
  | .val _ :: xs => by have ih := kc_makeCopies pre xs; unfold makeCopies; axw
  | .copy .. :: xs => by have ih := kc_makeCopies pre xs; unfold makeCopies; axw
  | .storeBack .. :: xs => by have ih := kc_makeCopies pre xs; unfold makeCopies; axw
  | .refused _ :: _ => by unfold makeCopies; axw
attribute [semwalk] kc_checkCallArgs kc_checkStoreBacks kc_raiseRefused kc_makeCopies
theorem kc_chargeCopies (cfg : SemCfg) (n : Nat) : Fixes AX (chargeCopies cfg n : MX Unit) := by
  unfold chargeCopies; axw
theorem kc_releaseCopies (n : Nat) : Fixes AX (releaseCopies n : MX Unit) := by
  unfold releaseCopies; axw
attribute [semwalk] kc_chargeCopies kc_releaseCopies
theorem kc_evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (as : List Arg) (pend : Option String) : Fixes AX (evalCallArgs cfg n ρ ps i as pend) := by
  unfold evalCallArgs; axw
attribute [semwalk] kc_evalCallArgs
theorem kc_checkReturnedArgs (ret : Ty) (v : Val) :
    ∀ (as : List Arg) (xs : List Val), Fixes AX (checkReturnedArgs ret v as xs)
  | [], _ => by unfold checkReturnedArgs; axw
  | _ :: _, [] => by unfold checkReturnedArgs; axw
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := kc_checkReturnedArgs ret v as xs
    unfold checkReturnedArgs; axw
attribute [semwalk] kc_checkReturnedArgs
theorem kc_unwindArgs : ∀ (as : List Arg) (xs : List Val), Fixes AX (unwindArgs as xs)
  | [], _ => by unfold unwindArgs; axw
  | _ :: _, [] => by unfold unwindArgs; axw
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := kc_unwindArgs as xs
    unfold unwindArgs; axw
attribute [semwalk] kc_unwindArgs
theorem kc_unwindCopies : ∀ (as : List Arg) (xs : List Val), Fixes AX (unwindCopies as xs)
  | [], _ => by unfold unwindCopies; axw
  | _ :: _, [] => by unfold unwindCopies; axw
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := kc_unwindCopies as xs
    unfold unwindCopies; axw
attribute [semwalk] kc_unwindCopies
theorem kc_callResult (c : Call) (cr : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate) : Fixes AX (callResult c cr args v late) := by
  unfold callResult; axw
attribute [semwalk] kc_callResult
theorem kc_syncCheck (a : Atomic) : Fixes AX (syncCheck a) := by
  unfold syncCheck; axw
attribute [semwalk] kc_syncCheck
theorem kc_nosyncLate (m : Module) (i : Inst) : Fixes AX (nosyncLate m i) := by
  unfold nosyncLate; axw
attribute [semwalk] kc_nosyncLate
theorem kc_checkInstEffect (ρ : Env) (i : Inst) : Fixes AX (checkInstEffect ρ i) := by
  unfold checkInstEffect; axw
attribute [semwalk] kc_checkInstEffect
theorem kc_checkCasWrite (ρ : Env) (i : Inst) (v : Val) :
    Fixes AX (checkCasWrite ρ i v) := by
  unfold checkCasWrite; axw
attribute [semwalk] kc_checkCasWrite
theorem kc_hideByval (fn : Func) (ρ : Env) (h : Bool) : Fixes AX (hideByval fn ρ h) := by
  unfold hideByval; axw
attribute [semwalk] kc_hideByval
theorem kc_markNoModRef (h : Bool) : Fixes AX (markNoModRef h) := by
  unfold markNoModRef; axw
attribute [semwalk] kc_markNoModRef
theorem kc_hideFrame (fn : Func) (ρ : Env) (h : Bool) : Fixes AX (hideFrame fn ρ h) := by
  unfold hideFrame; axw
attribute [semwalk] kc_hideFrame
theorem kc_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    Fixes AX (vaTailTag fn ρ tl i args : MX Unit) := by
  unfold vaTailTag; axw
attribute [semwalk] kc_vaTailTag
theorem kc_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    Fixes AX (vaNoteCall fty code args : MX Unit) := by
  unfold vaNoteCall; axw
theorem kc_vaExit (fn : Func) : Fixes AX (vaExit fn : MX Unit) := by
  unfold vaExit; axw
attribute [semwalk] kc_vaNoteCall kc_vaExit
theorem kc_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    Fixes AX (beginCall cfg m fn ρ c) := by
  unfold beginCall; axw
theorem kc_allocaStep (cfg : SemCfg) (ρ : Env) (st sd : Bool) (t : Ty) (cw : Nat)
    (n : Opd) (al : Nat) : Fixes AX (allocaStep cfg ρ st sd t cw n al) := by
  unfold allocaStep; axw
attribute [semwalk] kc_beginCall kc_allocaStep


/-! ### `pthread_create` and `pthread_join` -/

theorem kc_storeArg (p : Val) (t : Ty) (v : Val) (al : Nat) :
    Fixes AX (storeArg (H := GMem pk) p t v al) := by unfold storeArg; axw
theorem kc_threadPrelude (f : ThreadFn) (e : EnvFrame) (dc : Decl) :
    Fixes AX (threadPrelude (H := GMem pk) f e dc) := by unfold threadPrelude checkArgs; axw
theorem kc_startCode (m : Module) (start : Val) : Fixes AX (startCode (H := GMem pk) m start) := by
  unfold startCode; axw
theorem kc_startPending (m : Module) (code : Code) :
    Fixes AX (startPending (H := GMem pk) m code) := by unfold startPending; axw
attribute [semwalk] kc_storeArg kc_threadPrelude kc_startCode kc_startPending
theorem kc_createChecks (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) (an : Bool)
    (start : Val) : Fixes AX (createChecks (H := GMem pk) m e dc args an start) := by
  unfold createChecks; axw
theorem kc_createFailChecks (e : EnvFrame) (dc : Decl) (args : List Val) (an : Bool) :
    Fixes AX (createFailChecks (H := GMem pk) e dc args an) := by unfold createFailChecks; axw
theorem kc_joinNote (t u : Tid) : Fixes AX (joinNote (H := GMem pk) t u) := by unfold joinNote; axw
theorem kc_joinChecks (t u : Tid) (e : EnvFrame) (args : List Val) :
    Fixes AX (joinChecks (H := GMem pk) t u e args) := by unfold joinChecks; axw
attribute [semwalk] kc_createChecks kc_createFailChecks kc_joinNote kc_joinChecks

theorem kc_threadCall_join (m : Module) (t : Tid) (dc : Decl) (e : EnvFrame) (st : List CallFrame) :
    Fixes AX (threadCall (H := GMem pk) m t .join dc e st) := by
  unfold threadCall
  refine Fixes.bind (kc_threadPrelude _ _ _) fun args => ?_
  rcases args with _ | ⟨v, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> dsimp only <;> axw

/-- **An activation's entry and exit keep `CK.KP` across the pair** (`withLimits`, its body
keeping `CK.KP`): the entry pushes a `0` on `fwins`, the exit pops it. -/
theorem ht_withLimits_kc (e : EnvFrame) {x : MX α} (hx : Fixes AX x) (K : Addrs × Nat × List Nat) :
    HT (fun s : StG (GMem pk) => CK.KP s = K) (withLimits (H := GMem pk) e x (fun _ => false))
      (fun _ s => CK.KP s = K) := by
  unfold withLimits
  refine HT.bind (Q := fun _ s => CK.KP s = (K.1, K.2.1, 0 :: K.2.2)) ?_ fun mark => ?_
  · intro o s l a s₁ hp hr
    obtain ⟨h1, h2, h3, -⟩ := access_actMark_ht (w := w) e.attrs.nofree s o s l a s₁
      ⟨rfl, rfl, rfl, Nat.le_refl _⟩ hr
    subst hp
    show (s₁.addrs, s₁.mem.mem.nwin, s₁.mem.mem.fwins) =
      (s.addrs, s.mem.mem.nwin, 0 :: s.mem.mem.fwins)
    rw [h1, h2, h3]
  refine HT.bind HT.modify' fun _ => HT.pre (P' := fun s => CK.KP s = (K.1, K.2.1, 0 :: K.2.2)) ?_
    fun s ⟨s0, h, hs⟩ => by subst hs; exact h
  refine HT.bind (CK.ht_kp hx _) fun r => ?_
  refine HT.bind (Q := fun _ s => CK.KP s = K) ?_ fun _ => HT.pure' fun _ h => h
  unfold exitLimits
  refine HT.ite' (fun h => absurd h (by simp)) fun _ => ?_
  refine HT.bind (Q := fun _ s => CK.KP s = K) ?_ fun _ =>
    HT.mono' HT.modify' fun _ s ⟨s0, h, hs⟩ => by subst hs; exact h
  intro o s l a s₁ hp hr
  obtain ⟨h1, h2, h3, -⟩ := access_actExit_ht (w := w) s o s l a s₁
    ⟨rfl, rfl, rfl, Nat.le_refl _⟩ hr
  have e' : (s.addrs, s.mem.mem.nwin, s.mem.mem.fwins) = (K.1, K.2.1, 0 :: K.2.2) := hp
  simp only [Prod.mk.injEq] at e'
  show (s₁.addrs, s₁.mem.mem.nwin, s₁.mem.mem.fwins) = K
  rw [h1, h2, h3, e'.1, e'.2.1, e'.2.2]
  rfl

/-- **`pthread_create`'s step keeps the address table and the windows' counters**, as a triple
(`ht_threadCall_create`): the clearing of the single-thread flag (`singleClear`) runs its store
inside an activation, whose exit restores the counters (`ht_withLimits_kc`). A fault in that
store leaves the activation open, so the step does not keep them on every run (no `Fixes`
form); a triple sees only the runs that end. -/
theorem kc_threadCall_create (m : Module) (t : Tid) (dc : Decl) (e : EnvFrame)
    (st : List CallFrame) (K : Addrs × Nat × List Nat) :
    HT (fun s : StG (GMem pk) => CK.KP s = K) (threadCall (H := GMem pk) m t .create dc e st)
      (fun _ s => CK.KP s = K) := by
  refine ht_threadCall_create (R := fun _ s => CK.KP s = K) (S := fun _ _ s => CK.KP s = K)
    (C := fun _ s => CK.KP s = K) (CK.ht_kp (kc_threadPrelude _ _ _) K)
    (fun _ => CK.ht_kp ?sf K) (fun _ _ => ?sc) (fun _ => CK.ht_kp CK.kp_chooseInt K)
    (fun _ _ => CK.ht_kp (kc_createFailChecks _ _ _ _) K)
    fun _ _ _ _ _ => HT.mono' (CK.ht_kp (kc_createChecks _ _ _ _ _ _) K) fun _ _ h => h
  case sf => unfold singleFirst?; axw
  case sc =>
    unfold singleClear
    refine HT.zeta ?_
    refine HT.ite' (fun _ => ?_) fun _ => HT.bind (Q := fun _ s => CK.KP s = K) (CK.ht_kp ?_ K)
      fun _ => ?_
    · exact ht_withLimits_kc _ (kc_storeArg _ _ _ _) K
    · axw
    · exact ht_withLimits_kc _ (kc_storeArg _ _ _ _) K

theorem kc_raiseDeferred (v : α) : Fixes AX (raiseDeferred (H := GMem pk) v) := by
  unfold raiseDeferred fnNofreeAfter; axw
theorem kc_oneThreadNext (n : NxC pk) : Fixes AX (oneThreadNext (H := GMem pk) n) := by
  unfold oneThreadNext; axw


/-- **A frame step at a call instruction** keeps the address table and the windows' counters. -/
theorem kc_fnStep_call {m : Module} {fr : FnFrame} {c : Call} (hi : InstAt m fr (.call c)) :
    Fixes AX (fnStep (H := GMem pk) {} m fr) := by
  obtain ⟨fn, bk, hf, hbk, hi⟩ := hi
  have h1 : (m.func? fr.fn : MX Func) = pure fn := by simp only [Module.func?, hf]
  have h2 : (fn.block? fr.blk : MX Block) = pure bk := by simp only [Func.block?, hbk]
  unfold fnStep
  rw [h1, pure_bind, h2, pure_bind]
  simp only [hi]
  axw

end KCWalk

end CI

/-- **A call instruction keeps the address table and the windows' counters** (`ctl_kp_of`'s
`hcall`). -/
theorem ctl_kp_call {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)} {fr : FnFrame}
    {st : List CallFrame} {c : Call} (hsp : m.spawns = true) (hi : InstAt m fr (.call c)) :
    StepCtl pick m i (.mach (.exec (.fn fr) st)) st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀ :=
  CK.stepCtl_kp_mach hsp rfl fun _ => by
    rw [mstep_exec, map_eq_pure_bind]
    exact Fixes.bind (CI.kc_fnStep_call hi) fun _ => Fixes.pure' _

section Thread
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)}

/-- **A step that keeps the address table and the windows' counters on every run** (both the
pool's and the sequential step). -/
theorem stepCtl_kc {c : TCtlG (GMem pick)}
    (h : Fixes (CK.KP (pick := pick)) (tstep (H := GMem pick) {} m i c)) :
    StepCtl pick m i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀ := by
  intro o x l nx s₁ hr
  exact Fixes.run (s := (Pg pick m).L.set x st₀) h hr

/-- **`pthread_create` and `pthread_join` keep the address table and the windows' counters**
(`ctl_kp_of`'s `hth` at the fragment's thread calls). -/
theorem ctl_kp_thread {e : EnvFrame} {dc : Decl} {st : List CallFrame} {f : ThreadFn}
    (hf : threadCallAt? m (.exec (.env e) st) = some (f, dc, e, st))
    (hcj : f = .create ∨ f = .join) :
    StepCtl pick m i (.mach (.exec (.env e) st)) st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀ := by
  have hthr : ∀ (w : Who) (t : Tid) (K : Addrs × Nat × List Nat),
      HT (fun s : StG (GMem pick) => CK.KP s = K) (threadCall (H := GMem pick) m t f dc e st)
        (fun _ s => CK.KP s = K) := by
    intro w t K
    rcases hcj with rfl | rfl
    · exact CI.kc_threadCall_create _ _ _ _ _ K
    · exact CK.ht_kp (CI.kc_threadCall_join _ _ _ _ _) K
  have h : HT (fun s : StG (GMem pick) => CK.KP s = CK.KP st₀)
      (tstep (H := GMem pick) {} m i (.mach (.exec (.env e) st))) (fun _ s => CK.KP s = CK.KP st₀) := by
    unfold tstep
    split
    · letI : Who := Who.ofTid i
      refine HT.bind ?_ fun _ => CK.ht_kp (CI.kc_raiseDeferred _) _
      unfold tstepT
      refine HT.bind HT.modify' fun _ => ?_
      refine HT.pre (P' := fun s => CK.KP s = CK.KP st₀) ?_
        fun s ⟨s0, h, hs⟩ => by subst hs; exact h
      dsimp only
      rw [hf]
      exact hthr _ _ _
    · letI : Who := Who.main
      rw [map_eq_pure_bind]
      refine HT.bind (Q := fun _ s => CK.KP s = CK.KP st₀) ?_ fun _ => HT.pure' fun _ h => h
      unfold sstep
      dsimp only
      rw [hf]
      exact HT.bind (hthr _ _ _) fun _ => CK.ht_kp (CI.kc_oneThreadNext _) _
  intro o x l nx s₁ hr
  exact h o ((Pg pick m).L.set x st₀) l nx s₁ rfl hr

/-- **The fragment's thread calls other than `pthread_exit`** are `pthread_create` and
`pthread_join`. -/
theorem threadFn_frag {ms : MState CallTarget CallFrame Ret} {f : ThreadFn} {dc : Decl}
    {e : EnvFrame} {st' : List CallFrame} (hfr : m.SumFrag = true)
    (hc : CtlWf (pick := pick) m (.mach ms)) (h : threadCallAt? m ms = some (f, dc, e, st'))
    (hx : f ≠ .exit) : f = .create ∨ f = .join := by
  obtain rfl := ck_threadCallAt?_some h
  obtain ⟨dc', hdc', hin⟩ : ∃ dc, m.decls[e.decl]? = some dc ∧ dc.inFrag = true :=
    ctlKind_of_wf hfr hc
  simp only [threadCallAt?, hdc'] at h
  have hf' : dc'.threadFn? = some f := by
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq, and_true] at h
      obtain ⟨f', hf', h2⟩ := h
      have : f' = f := h2.1
      subst this
      exact hf'
    · cases h
  unfold Decl.inFrag at hin
  rw [hf'] at hin
  cases f <;> simp_all

end Thread

section Frag
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)}

/-- **`ctl_addrs` for the fragment, from `pthread_exit`'s hypothesis alone** (`hexa`): every step
from a well-formed control of the fragment other than the set-up keeps the address table; the
answers by `ctl_answer_addrs`, a call instruction, `pthread_create` and `pthread_join` by
`ctl_kp_call`, `ctl_kp_thread`. -/
theorem ctl_addrs_exit {c : TCtlG (GMem pick)} (hfr : m.SumFrag = true) (hsp : m.spawns = true)
 (hc : CtlWf m c) (hi : ∀ su, c ≠ .init su)
    (hexa : ∀ ms dc e st', c = .mach ms → threadCallAt? m ms = some (.exit, dc, e, st') →
      StepCtl pick m i c st₀ fun _ s₁ => s₁.addrs = st₀.addrs) :
    StepCtl pick m i c st₀ fun _ s₁ => s₁.addrs = st₀.addrs := by
  by_cases ha : ∃ a e st', c = .answer a e st'
  · obtain ⟨a, e, st', rfl⟩ := ha
    exact ctl_answer_addrs
  refine ctl_addrs_of hfr hsp hc hi (fun fr st c' h hi' => by subst h; exact ctl_kp_call hsp hi')
    (fun ms f dc e st' h hf hx => by
      subst h
      obtain rfl := ck_threadCallAt?_some hf
      exact ctl_kp_thread hf (threadFn_frag hfr hc hf hx))
    (fun a e st' h => absurd ⟨a, e, st', h⟩ ha) hexa

/-- **`ctl_win` for the fragment, from the answers' hypothesis alone** (`ctl_win_of` with the set-up,
a call instruction, `pthread_create` and `pthread_join` proved: `ctl_init_win`, `ctl_kp_call`,
`ctl_kp_thread`). -/
theorem ctl_win_ans {c : TCtlG (GMem pick)} (hfr : m.SumFrag = true) (hsp : m.spawns = true)
 (hc : CtlWf m c)
    (hans : ∀ a e st', c = .answer a e st' →
      StepCtl pick m i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀) :
    StepCtl pick m i c st₀ (WinStep m c st₀) :=
  ctl_win_of' hfr hsp hc (fun fr st c' h hi' => by subst h; exact ctl_kp_call hsp hi')
    (fun ms f dc e st' h hf hx => by
      subst h
      obtain rfl := ck_threadCallAt?_some hf
      exact ctl_kp_thread hf (threadFn_frag hfr hc hf hx)) hans

end Frag

end LLVM2Lean.IR.ThreadWalk
