import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Ctl
import LLVM2Lean.IR.Memory.DecodeTy
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.WinFollows
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlLink
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlState
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlInit

/-!
# Registers hold only `alloca`'s pointers

`Module.PtrsFromAlloca` (defined here; `ThreadWalk/Mix.lean` imports this file) lets only an
`alloca` and the entry block's parameters have a type that can hold a pointer (`Ty.hasPtr`). Its
semantic side, over the guessing heap's runs:

* **Value typing, pointer-free part** (`Val.noPtr`: no pointer and no byte at any depth): an
  instruction of a pointer-free result type writes a pointer-free value, from an environment whose
  levels of pointer-free types hold pointer-free values (`Env.NoPtrAt`, the weakest typing the walk
  needs: levels of pointer types are unconstrained).
* **The frame step** (`ctl_exec_regPtrs`, the `StepCtlN` form): a function frame's step that
  stays in its function keeps `FnFrame.NoPtrOk`, and every pointer its registers then hold was in
  the same register before, or is the pointer its `alloca` just pushed.
* **A return into a waiting frame** (`ctl_resume_regPtrs`): the caller resumes `NoPtrOk`, with the
  pointers its registers held; under `PtrsFromAlloca` no module has an `invoke` (`no_invoke`).
* **The entry frame** (`noPtrOk_entry`) is `NoPtrOk` given pointer-free arguments at the
  parameters' pointer-free types.

The walk: the value instructions and constants (`V_exec_noPtr`, `V_const_eval_noPtr`), the memory
instructions over the guessing heap (`M_exec_noPtr`), operands (`opd_noPtr`), the frame step
(`fnStep_regs`), the return (`fnResume_regs`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR

/-! ## The module condition (copied from `ThreadWalk/Mix.lean`; Mix drops its copy when it imports
this) -/

mutual
/-- **A type that can hold a pointer**: `ptr`, a byte type (which may hold a pointer's bytes), or
an aggregate or vector of one. -/
def Ty.hasPtr : Ty → Bool
  | .ptr _ | .byte _ => true
  | .vec _ t | .arr _ t => t.hasPtr
  | .struct _ fs => Ty.hasPtrList fs
  | _ => false
/-- Some type of the list can hold a pointer. -/
def Ty.hasPtrList : List Ty → Bool
  | [] => false
  | t :: ts => t.hasPtr || Ty.hasPtrList ts
end

/-- **An instruction that yields no pointer, unless it is an `alloca`**. -/
def Inst.ptrOk : Inst → Bool
  | .alloca .. => true
  | i => !i.resultTy.hasPtr

/-- The `null` constant. -/
def Opd.isNull : Opd → Bool
  | .const (.null _) => true
  | _ => false

/-- A register, or `null`. -/
def Opd.regOrNull : Opd → Bool
  | .loc _ => true
  | o => o.isNull

/-- **A call of a thread-library function `f`** (`Decl.threadFn?`). -/
def Module.isThreadCall (m : Module) (f : ThreadFn) (c : Call) : Bool :=
  match c.callee with
  | .external d => (m.decls[d]?.bind Decl.threadFn?) == some f
  | _ => false

/-- **A call's pointer arguments as `PtrsFromAlloca` allows them**: of a call that may run module
code (not a declaration's), each a register or `null`; the argument a `pthread_create` gives the
thread it creates, `null`; the pointers the thread library stores through (`pthread_create`'s
first argument, `pthread_join`'s second), registers or `null`. -/
def Module.callPtrsOk (m : Module) (c : Call) : Bool :=
  (match c.callee with
   | .external _ => true
   | _ => c.args.all fun a => !a.ty.hasPtr || a.val.regOrNull) &&
  (!m.isThreadCall .create c ||
    ((c.args[3]?.map fun a => a.val.isNull).getD false &&
      (c.args[0]?.map fun a => a.val.regOrNull).getD true)) &&
  (!m.isThreadCall .join c || (c.args[1]?.map fun a => a.val.regOrNull).getD true)

/-- **A pointer operand an access may have**: a register, a global named as `@g`, or `null` (no
other constant: an `inttoptr` constant may resolve to an exposed block, `PPtr.resolveR`). -/
def Opd.accPtrOk : Opd → Bool
  | .loc _ => true
  | .const (.global _ _) | .const (.null _) => true
  | _ => false

/-- **An `alloca`'s count as the walk allows it**: a register or an integer literal (its
evaluation then keeps the thread's block count, `ctl_exec_alloca_blk`). -/
def Opd.countOk : Opd → Bool
  | .loc _ => true
  | .const (.int _ _) => true
  | _ => false

/-- **The instruction kinds the register walk covers** (an amendment to `PtrsFromAlloca`, for the
walk's size, not its truth): no intrinsic call (each intrinsic's result would need its own case);
an `extractvalue` only of an aggregate type with no pointer (a pointer-holding aggregate is an
entry parameter, whose field types the weak typing `Env.NoPtrAt` does not track); an access's
pointer operand a register, `@g` or `null` (`Opd.accPtrOk`); an `alloca`'s count a register or
an integer literal (`Opd.countOk`). -/
def Inst.regOk : Inst → Bool
  | .call c => match c.callee with
    | .intrinsic _ => false
    | _ => true
  | .extractValue t .. => !t.hasPtr
  | .load _ p .. | .store _ _ p .. | .cmpxchg _ p .. | .atomicrmw _ _ p .. => p.accPtrOk
  | .alloca _ _ o _ _ => o.countOk
  | _ => true

/-- **Only `alloca` yields a pointer in a register** (the register-pointer fact
`mixMoves_of_whole` uses): no instruction other than `alloca`, no parameter of a block other than
the entry block (a `phi`; the entry block's are the function's parameters) and no `invoke` result
has a type that can hold a pointer; every pointer a call passes into module code or to the thread
library's stores is a register or `null`, and every thread's argument `null`; the entry function
`f₀` takes no pointer; and every instruction is of a kind the walk covers (`Inst.regOk`). So
every register's pointer is `null` or a block the thread made after the set-up (an `alloca`'s,
`GThread.alloca_blk`), which no global has (`ne_global_of_madeAfter`). -/
def Module.PtrsFromAlloca (m : Module) (f₀ : FnId) : Bool :=
  ((m.funcs[f₀]?.map fun fn => fn.ty.params.all fun t => !t.hasPtr).getD true) &&
  m.funcs.toList.all fun fn =>
    (fn.blocks.toList.drop 1).all (fun b => b.params.all fun t => !t.hasPtr) &&
    fn.blocks.toList.all fun b =>
      b.insts.all (fun i => i.ptrOk && i.regOk &&
        match i with | .call c => m.callPtrsOk c | _ => true) &&
      match b.term with
      | .invoke c _ _ => !c.fty.ret.hasPtr && m.callPtrsOk c &&
          (match c.callee with | .intrinsic _ => false | _ => true)
      | _ => true

/-! ## Pointer-free values and environments -/

mutual
/-- **A value with no pointer**: no `ptr` value and no byte value (whose bytes may be a pointer's)
at any depth. -/
def Val.noPtr : Val → Bool
  | .int .. | .unit => true
  | .ptr _ | .byte _ => false
  | .vec vs | .agg vs => Val.noPtrList vs
/-- Every value of the list has no pointer. -/
def Val.noPtrList : List Val → Bool
  | [] => true
  | v :: vs => v.noPtr && Val.noPtrList vs
end

/-- **The levels of a pointer-free type hold pointer-free values** (the pointer-free part of
`Env.Typed`): `ρ` has `Γ`'s size, and each level whose type has no pointer holds a value with
none. Levels of a type that can hold a pointer are unconstrained. -/
def Env.NoPtrAt (Γ : Ctx) (ρ : Env) : Prop :=
  ρ.size = Γ.size ∧ ∀ (lvl : Nat) (v : Val) (t : Ty), ρ[lvl]? = some v → Γ[lvl]? = some t →
    t.hasPtr = false → v.noPtr = true

/-- **A running frame's registers, pointer-free where their types are** (`FnFrame.Placed`'s
pointer-free part): its block exists, `pc` is at an instruction or the terminator, and its
environment is `Env.NoPtrAt` the block's context at `pc`. -/
def FnFrame.NoPtrOk (m : Module) (fr : FnFrame) : Prop :=
  ∃ fn b, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧ fr.pc ≤ b.insts.length ∧
    Env.NoPtrAt (b.ctx (fn.inCtx fr.blk) fr.pc) fr.env

/-- **A frame suspended at its call, pointer-free where its registers' types are**: at a `call`
instruction (`RetK.inst`) or an `invoke` terminator, its environment `Env.NoPtrAt` the block's
context at `pc` (`ctl_resume_regPtrs`'s hypothesis). -/
def FnFrame.NoPtrWait (m : Module) (fr : FnFrame) : Prop :=
  ∃ fn b, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
    Env.NoPtrAt (b.ctx (fn.inCtx fr.blk) fr.pc) fr.env ∧
    ((b.insts[fr.pc]? = some (.call fr.site) ∧ fr.k = .inst) ∨
      (fr.pc = b.insts.length ∧ ∃ normal unwind, b.term = .invoke fr.site normal unwind ∧
        fr.k = .invoke normal unwind))

end LLVM2Lean.IR

namespace LLVM2Lean.IR.ThreadWalk

/-! ## The register invariant (moved from `ThreadWalk/Mix.lean`, strengthened: any pointer value) -/

/-! ## Fresh blocks are no global's -/

theorem BlockId.pos_ofFixed (p : Nat) {k : Fixed} (h : k.Fits) : (BlockId.ofFixed p k).pos = p := by
  simp only [BlockId.pos, BlockId.ofFixed, Nat.add_sub_cancel]
  have := Fixed.enc_lt h
  rw [Nat.add_mul_div_left _ _ (by unfold fixedRadix at *; omega), Nat.div_eq_of_lt this,
    Nat.zero_add]

/-- **A block's id gives back the thread that made it and its index among that thread's.** -/
theorem BlockId.thread_ofFixed {t n : Nat} (hn : n < blockRadix) {k : Fixed} (h : k.Fits) :
    (BlockId.ofFixed (blockPos t n) k).thread = t ∧
      (BlockId.ofFixed (blockPos t n) k).index = n := by
  simp only [BlockId.thread, BlockId.index, BlockId.pos_ofFixed _ h, blockPos]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ (by unfold blockRadix; omega), Nat.div_eq_of_lt hn, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]

/-- **`GThread.alloc` makes the block at the thread's next index** (`nblk`), not `null`. -/
theorem GThread.alloc_blk {pick : Pick} [Who] {g g' : GThread pick} {p : Ptr} {size align : Nat}
    {kind : Kind} {live : Live} {c : Nat} {unnamed label : Bool} {space : AddrSpace}
    {region : Region} {copy : Bool}
    (h : g.alloc size align kind live c unnamed label space region copy = .ok (p, g')) :
    p.blk ≠ 0 ∧ p.blk.thread = Concurrency.Tid.enc Who.tid ∧ p.blk.index = g.nblk ∧
      g'.nblk = g.nblk + 1 := by
  revert h
  simp only [GThread.alloc]
  split
  · intro h; cases h
  · split
    · rename_i hk
      split
      · rename_i hn
        intro h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := BlockId.thread_ofFixed (t := Concurrency.Tid.enc Who.tid)
          (Nat.lt_of_succ_lt hn) hk
        exact ⟨BlockId.ofFixed_ne_null _ _, h1, h2, rfl⟩
      · intro h; cases h
    · intro h; cases h

/-- **`GThread.alloca` makes the block at the thread's next index** (`GThread.alloc_blk`). -/
theorem GThread.alloca_blk {pick : Pick} [Who] {g g' : GThread pick} {p : Ptr} {size align : Nat}
    {sd : Bool} {c : Nat} (h : g.alloca size align sd c = .ok (p, g')) :
    p.blk ≠ 0 ∧ p.blk.thread = Concurrency.Tid.enc Who.tid ∧ p.blk.index = g.nblk ∧
      g'.nblk = g.nblk + 1 := by
  unfold GThread.alloca at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases ha : g.alloc size align .stack (if sd then .dead else .alive) c with
      | error e => rw [ha] at h; cases h
      | ok x =>
        obtain ⟨p₁, g₁⟩ := x
        rw [ha] at h
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hb := GThread.alloc_blk ha
        exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩

/-- **A block thread `i` may hold in a register**: `null`, or one it made, at an index from `N` on
if it is the root (after the set-up). -/
def MadeAfter (i : Tid) (N : Nat) (b : BlockId) : Prop :=
  b = 0 ∨ (b.thread = Concurrency.Tid.enc i ∧ (i = Tid.root → N ≤ b.index))

/-- **A block a thread made after the set-up is no global's** (the register-pointer fact). -/
theorem ne_global_of_madeAfter {A : Array Ptr} {N : Nat} {i : Tid} {b : BlockId}
    (hA : GlobalsBelow A N) (hb : MadeAfter i N b) :
    ∀ (g : GlobalId) (p : Ptr), A[g]? = some p → p.blk ≠ b := by
  intro g p hp he
  obtain ⟨h0, ht, hi⟩ := hA g p hp
  rcases hb with rfl | ⟨hbt, hbi⟩
  · exact h0 he
  · subst he
    have hr : i = Tid.root := Concurrency.Tid.enc_inj (hbt.symm.trans ht)
    have := hbi hr
    omega

/-- **An `alloca`'s block, made after the set-up, is `MadeAfter`.** -/
theorem madeAfter_alloca {pick : Pick} [Who] {g g' : GThread pick} {p : Ptr} {size align : Nat}
    {sd : Bool} {c : Nat} {N : Nat} (h : g.alloca size align sd c = .ok (p, g'))
    (hN : Who.tid = Tid.root → N ≤ g.nblk) : MadeAfter Who.tid N p.blk := by
  obtain ⟨-, ht, hi, -⟩ := GThread.alloca_blk h
  exact .inr ⟨ht, fun hr => hi ▸ hN hr⟩

/-- **A register's pointer value as the register invariant allows it**: a pointer to a block `P`
allows, or poison; never an address without provenance (`PtrsFromAlloca` lets no `inttoptr` result
reach a register, and `PPtr.resolveR` may resolve one to any exposed block). -/
def _root_.LLVM2Lean.IR.PPtr.In (P : BlockId → Prop) : PPtr → Prop
  | .val q => P q.blk
  | .noprov .. => False
  | .poison => True

/-- **A pointer value derived from `pp₀`** by a call's argument checks: `pp₀` itself, poison, or
a pointer into the same block (roots added or dropped). -/
def _root_.LLVM2Lean.IR.PPtr.Derived (pp₀ pp : PPtr) : Prop :=
  pp = .poison ∨ pp = pp₀ ∨ ∃ q₀ q, pp₀ = .val q₀ ∧ pp = .val q ∧ q.blk = q₀.blk

theorem _root_.LLVM2Lean.IR.PPtr.In.derived {P : BlockId → Prop} {pp₀ pp : PPtr} (h : pp₀.In P)
    (hd : pp₀.Derived pp) : pp.In P := by
  rcases hd with rfl | rfl | ⟨q₀, q, rfl, rfl, hb⟩
  · trivial
  · exact h
  · show P q.blk; rw [hb]; exact h

/-- **The pointers the thread library stores through**, of a call of declaration `d` with
arguments `args`: `pthread_create`'s first, `pthread_join`'s second (`callPtrsOk` makes them
registers or `null`). -/
def LibPtrsIn (m : Module) (P : BlockId → Prop) (d : DeclId) (args : List Val) : Prop :=
  ((m.decls[d]?.bind Decl.threadFn?) = some .create → ∀ pp, args[0]? = some (.ptr pp) → pp.In P) ∧
  ((m.decls[d]?.bind Decl.threadFn?) = some .join → ∀ pp, args[1]? = some (.ptr pp) → pp.In P)

/-- **The pointers an answer stores through**: `created`'s and `failed`'s first argument,
`joined`'s second. -/
def AnsPtrsIn (P : BlockId → Prop) (a : ThreadAnswer) (e : EnvFrame) : Prop :=
  (((∃ n, a = .created n) ∨ a = .failed) → ∀ pp, e.args[0]? = some (.ptr pp) → pp.In P) ∧
  ((∃ r, a = .joined r) → ∀ pp, e.args[1]? = some (.ptr pp) → pp.In P)

/-- **The pointers a frame holds satisfy `P`**: a function frame's registers; an environment
frame's arguments the thread library stores through (`LibPtrsIn`). -/
def CallFrame.ptrsIn (m : Module) (P : BlockId → Prop) : CallFrame → Prop
  | .fn fr => ∀ (l : Nat) (pp : PPtr), fr.env[l]? = some (.ptr pp) → pp.In P
  | .env e => LibPtrsIn m P e.decl e.args

/-- **The pointers a control holds satisfy `P`**: every frame's, a pending call's arguments into
module code (all) or into the thread library (`LibPtrsIn`), and an answer's (`AnsPtrsIn`). -/
def ctlPtrs {H : Type} [LShared H] (m : Module) (P : BlockId → Prop) : TCtlG H → Prop
  | .init _ => True
  | .mach (.call ct st) =>
      (∀ f, ct.code = .fn f → ∀ pp, Val.ptr pp ∈ ct.args → pp.In P) ∧
      (∀ d, ct.code = .decl d → LibPtrsIn m P d ct.args) ∧ ∀ f ∈ st, CallFrame.ptrsIn m P f
  | .mach (.exec fr st) => ∀ f ∈ fr :: st, CallFrame.ptrsIn m P f
  | .mach (.ret _ st) => ∀ f ∈ st, CallFrame.ptrsIn m P f
  | .answer a e st => AnsPtrsIn P a e ∧ ∀ f ∈ st, CallFrame.ptrsIn m P f
  | .sync _ _ st => ∀ f ∈ st, CallFrame.ptrsIn m P f
  | .wait _ k => ctlPtrs m P k

/-- **The register-pointer invariant** (a part of `mixMoves_of_whole`'s `J`): every pointer the
thread holds in a register, a pending call's arguments or the thread library's store arguments, at
every control its status resumes at, is `MadeAfter` (`null` or its own block made after the
set-up) or poison, and the globals' blocks are below `N` (the root's count at the set-up's end);
so a store through a register hits no global's block (`ne_global_of_madeAfter`). -/
def RegPtrs {pick : Pick} (m : Module) (i : Tid) (N : Nat) (th : ThrG pick) : Prop :=
  StatusAll (ctlPtrs m (MadeAfter i N)) th.status


/-! ## Pointer-free values: value instructions and constants -/


/-! ## Pure lemmas -/

theorem V_noPtrList_iff : ∀ {vs : List Val}, Val.noPtrList vs = true ↔ ∀ v ∈ vs, v.noPtr = true
  | [] => by simp [Val.noPtrList]
  | v :: vs => by
    simp only [Val.noPtrList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    rw [V_noPtrList_iff]

mutual
theorem noPtr_of_hasTy : ∀ (v : Val) (t : Ty), v.hasTy t = true → t.hasPtr = false →
    v.noPtr = true
  | .int .., _, _, _ => by simp [Val.noPtr]
  | .unit, _, _, _ => by simp [Val.noPtr]
  | .ptr _, t, h1, h2 => by cases t <;> simp_all [Val.hasTy, Ty.hasPtr]
  | .byte _, t, h1, h2 => by cases t <;> simp_all [Val.hasTy, Ty.hasPtr]
  | .vec vs, t, h1, h2 => by
    cases t with
    | vec n t =>
      simp only [Val.hasTy, Bool.and_eq_true] at h1
      simp only [Ty.hasPtr] at h2
      simp only [Val.noPtr]
      exact noPtrList_of_all vs t h1.2 h2
    | _ => simp [Val.hasTy] at h1
  | .agg vs, t, h1, h2 => by
    cases t with
    | arr n t =>
      simp only [Val.hasTy, Bool.and_eq_true] at h1
      simp only [Ty.hasPtr] at h2
      simp only [Val.noPtr]
      exact noPtrList_of_all vs t h1.2 h2
    | struct p ts =>
      simp only [Val.hasTy] at h1
      simp only [Ty.hasPtr] at h2
      simp only [Val.noPtr]
      exact noPtrList_of_haveTys vs ts h1 h2
    | _ => simp [Val.hasTy] at h1
theorem noPtrList_of_all : ∀ (vs : List Val) (t : Ty), Val.allHaveTy vs t = true →
    t.hasPtr = false → Val.noPtrList vs = true
  | [], _, _, _ => rfl
  | v :: vs, t, h1, h2 => by
    simp only [Val.allHaveTy, Bool.and_eq_true] at h1
    simp only [Val.noPtrList, Bool.and_eq_true]
    exact ⟨noPtr_of_hasTy v t h1.1 h2, noPtrList_of_all vs t h1.2 h2⟩
theorem noPtrList_of_haveTys : ∀ (vs : List Val) (ts : List Ty), Val.haveTys vs ts = true →
    Ty.hasPtrList ts = false → Val.noPtrList vs = true
  | [], _, _, _ => rfl
  | v :: vs, t :: ts, h1, h2 => by
    simp only [Val.haveTys, Bool.and_eq_true] at h1
    simp only [Ty.hasPtrList, Bool.or_eq_false_iff] at h2
    simp only [Val.noPtrList, Bool.and_eq_true]
    exact ⟨noPtr_of_hasTy v t h1.1 h2.1, noPtrList_of_haveTys vs ts h1.2 h2.2⟩
  | _ :: _, [], h1, _ => by simp [Val.haveTys] at h1
end

theorem V_fill_noPtr (l : Leaves) {t : Ty} (h : t.hasPtr = false) : (Val.fill l t).noPtr = true :=
  noPtr_of_hasTy _ t (Val.fill_hasTy l t) h

theorem V_poisonOf_noPtr {t : Ty} (h : t.hasPtr = false) : (Val.poisonOf t).noPtr = true :=
  V_fill_noPtr _ h

theorem V_zeroOf_noPtr {t : Ty} (h : t.hasPtr = false) : (Val.zeroOf t).noPtr = true :=
  V_fill_noPtr _ h

mutual
theorem V_freezeWith_noPtr (o : FreezeChoice) : ∀ (k : Nat) (v : Val), v.noPtr = true →
    (v.freezeWith o k).1.noPtr = true
  | _, .int .., _ => by simp [Val.freezeWith, Val.noPtr]
  | _, .unit, _ => by simp [Val.freezeWith, Val.noPtr]
  | _, .ptr _, h => by simp [Val.noPtr] at h
  | _, .byte _, h => by simp [Val.noPtr] at h
  | k, .vec vs, h => by
    simp only [Val.noPtr] at h
    simp only [Val.freezeWith, Val.noPtr]
    exact V_freezeList_noPtr o k vs h
  | k, .agg vs, h => by
    simp only [Val.noPtr] at h
    simp only [Val.freezeWith, Val.noPtr]
    exact V_freezeList_noPtr o k vs h
theorem V_freezeList_noPtr (o : FreezeChoice) : ∀ (k : Nat) (vs : List Val),
    Val.noPtrList vs = true → Val.noPtrList (Val.freezeList o k vs).1 = true
  | _, [], _ => rfl
  | k, v :: vs, h => by
    simp only [Val.noPtrList, Bool.and_eq_true] at h
    simp only [Val.freezeList, Val.noPtrList, Bool.and_eq_true]
    exact ⟨V_freezeWith_noPtr o k v h.1, V_freezeList_noPtr o _ vs h.2⟩
end

theorem V_hasPtrList_false : ∀ {ts : List Ty}, Ty.hasPtrList ts = false → ∀ t ∈ ts, t.hasPtr = false
  | [], _ => by simp
  | t :: ts, h => by
    simp only [Ty.hasPtrList, Bool.or_eq_false_iff] at h
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨h.1, V_hasPtrList_false h.2⟩

/-- The field types of a pointer-free type are pointer-free. -/
theorem V_field_hasPtr : ∀ {t : Ty} {i : Nat} {e : Ty}, t.field? i = some e → t.hasPtr = false →
    e.hasPtr = false
  | .struct _ fs, i, e, h1, h2 => by
    simp only [Ty.field?] at h1
    simp only [Ty.hasPtr] at h2
    exact V_hasPtrList_false h2 e (List.mem_of_getElem? h1)
  | .arr n t, i, e, h1, h2 => by
    simp only [Ty.field?] at h1
    simp only [Ty.hasPtr] at h2
    split at h1 <;> simp_all
  | .void, _, _, h1, _ | .int _, _, _, h1, _ | .byte _, _, _, h1, _ | .fp _, _, _, h1, _
  | .ptr _, _, _, h1, _ | .vec _ _, _, _, h1, _ => by simp [Ty.field?] at h1

theorem V_path_hasPtr : ∀ {t : Ty} {is : List Nat} {e : Ty}, t.path? is = some e →
    t.hasPtr = false → e.hasPtr = false
  | t, [], e, h1, h2 => by simp only [Ty.path?, Option.some.injEq] at h1; exact h1 ▸ h2
  | t, i :: is, e, h1, h2 => by
    simp only [Ty.path?] at h1
    cases hf : t.field? i with
    | none => simp [hf] at h1
    | some f =>
      simp only [hf, Option.bind_some] at h1
      exact V_path_hasPtr h1 (V_field_hasPtr hf h2)

theorem V_elt_hasPtr {t : Ty} (h : t.hasPtr = false) : t.elt.hasPtr = false := by
  cases t <;> simp_all [Ty.elt, Ty.hasPtr]

theorem V_vecElt_hasPtr {t : Ty} (h : t.hasPtr = false) : t.vecElt.hasPtr = false := by
  cases t <;> simp_all [Ty.vecElt, Ty.hasPtr]

theorem V_ofLanes_noPtr {w : Nat} {xs : List (PVal w)} : (Val.ofLanes w xs).noPtr = true := by
  simp [Val.ofLanes, Val.noPtr, V_noPtrList_iff]

theorem V_scalarOk_inttoptr {fl : CastFlags} {a b : Ty}
    (h : CastOp.scalarOk .inttoptr fl a b = true) : b.hasPtr = true := by
  unfold CastOp.scalarOk at h
  split at h <;> simp_all [Ty.hasPtr]

theorem V_inttoptr_dst {fl : CastFlags} {src dst : Ty} (h : CastOp.ok .inttoptr fl src dst = true) :
    dst.hasPtr = true := by
  cases src <;> cases dst <;> simp only [CastOp.ok, Bool.and_eq_true] at h <;>
    first | exact V_scalarOk_inttoptr h | (simp only [Ty.hasPtr]; exact V_scalarOk_inttoptr h.2)

theorem V_allOfTy {m : Module} {t : Ty} : ∀ {cs : List Const}, Const.allOfTy m t cs = true →
    ∀ c ∈ cs, c.wf m = true ∧ c.ty = t
  | [], _ => by simp
  | c :: cs, h => by
    simp only [Const.allOfTy, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨h.1.1, h.1.2⟩, V_allOfTy h.2⟩

theorem V_allWf {m : Module} : ∀ {cs : List Const}, Const.allWf m cs = true →
    Ty.hasPtrList (Const.tyList cs) = false → ∀ c ∈ cs, c.wf m = true ∧ c.ty.hasPtr = false
  | [], _, _ => by simp
  | c :: cs, h1, h2 => by
    simp only [Const.allWf, Bool.and_eq_true] at h1
    simp only [Const.tyList, Ty.hasPtrList, Bool.or_eq_false_iff] at h2
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨h1.1, h2.1⟩, V_allWf h1.2 h2.2⟩

/-! ## The monadic steps, over the guessing heap -/

section
variable {pick : Pick} {m : Module}

theorem V_throwIllFormed {α : Type} {P : α → Prop} {s : String} :
    Yields (throwIllFormed s : MG (GMem pick) α) P := Yields.throw'

theorem V_unsupported {α : Type} {P : α → Prop} {s : String} :
    Yields (unsupported (H := GMem pick) s : MG (GMem pick) α) P := Yields.throw'

theorem V_either {α : Type} {P : α → Prop} {k : ChoiceKind} {x y : MG (GMem pick) α}
    (hx : Yields x P) (hy : Yields y P) : Yields (FVM.either k x y) P := by
  unfold FVM.either
  exact Yields.bind_any fun _ => Yields.ite' (fun _ => hx) (fun _ => hy)

theorem V_mapM {α β : Type} {f : α → MG (GMem pick) β} {P : β → Prop} :
    ∀ {l : List α}, (∀ x ∈ l, Yields (f x) P) → Yields (l.mapM f) (fun ys => ∀ y ∈ ys, P y)
  | [], _ => by simp only [List.mapM_nil]; exact Yields.pure' (by simp)
  | x :: l, h => by
    rw [List.mapM_cons]
    refine Yields.bind (h x (by simp)) fun y hy => ?_
    refine Yields.bind (V_mapM fun z hz => h z (by simp [hz])) fun ys hys => ?_
    exact Yields.pure' (by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hy, hys⟩)

/-- Steps through a `do` block whose every value satisfies the goal's predicate. -/
local macro "vsteps" : tactic => `(tactic| repeat' (first
  | exact Yields.throw'
  | exact V_throwIllFormed
  | exact V_unsupported
  | refine V_either ?_ ?_
  | refine Yields.bind_any fun _ => ?_
  | refine Yields.pure' ?_
  | refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
  | refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
  | (dsimp only; done)
  | split
  | dsimp only))

theorem V_asVec {v : Val} (h : v.noPtr = true) :
    Yields (v.asVec : MG (GMem pick) (List Val)) fun vs => ∀ x ∈ vs, x.noPtr = true := by
  unfold Val.asVec
  split
  · simp only [Val.noPtr] at h; exact Yields.pure' (V_noPtrList_iff.1 h)
  · exact V_throwIllFormed

theorem V_asAgg {v : Val} (h : v.noPtr = true) :
    Yields (v.asAgg : MG (GMem pick) (List Val)) fun vs => ∀ x ∈ vs, x.noPtr = true := by
  unfold Val.asAgg
  split
  · simp only [Val.noPtr] at h; exact Yields.pure' (V_noPtrList_iff.1 h)
  · exact V_throwIllFormed

theorem V_extractValue : ∀ (is : List Nat) {v : Val}, v.noPtr = true →
    Yields (Val.extractValue (m := MG (GMem pick)) v is) fun r => r.noPtr = true
  | [], v, h => by simp only [Val.extractValue]; exact Yields.pure' h
  | i :: is, v, h => by
    simp only [Val.extractValue]
    refine Yields.bind (V_asAgg h) fun vs hvs => ?_
    split
    · rename_i e he; exact V_extractValue is (hvs e (List.mem_of_getElem? he))
    · exact V_throwIllFormed

theorem V_insertValue : ∀ (is : List Nat) {v e : Val}, v.noPtr = true → e.noPtr = true →
    Yields (Val.insertValue (m := MG (GMem pick)) v e is) fun r => r.noPtr = true
  | [], v, e, _, he => by simp only [Val.insertValue]; exact Yields.pure' he
  | i :: is, v, e, hv, he => by
    simp only [Val.insertValue]
    refine Yields.bind (V_asAgg hv) fun vs hvs => ?_
    split
    · rename_i c hc
      refine Yields.bind (V_insertValue is (hvs c (List.mem_of_getElem? hc)) he) fun r hr => ?_
      refine Yields.pure' ?_
      simp only [Val.noPtr, V_noPtrList_iff]
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hvs x hx
      · exact hr
    · exact V_throwIllFormed

theorem V_select1 {t : Ty} {c a b : Val} (ha : a.noPtr = true) (hb : b.noPtr = true)
    (ht : t.hasPtr = false) :
    Yields (Val.select1 (m := MG (GMem pick)) t c a b) fun r => r.noPtr = true := by
  unfold Val.select1
  refine Yields.bind_any fun x => Yields.pure' ?_
  unfold PVal.selectWith
  split
  · exact V_poisonOf_noPtr ht
  · split <;> assumption

theorem V_select {t : Ty} {c a b : Val} (ha : a.noPtr = true) (hb : b.noPtr = true)
    (ht : t.hasPtr = false) :
    Yields (Val.select (m := MG (GMem pick)) t c a b) fun r => r.noPtr = true := by
  unfold Val.select
  split
  · refine Yields.bind (V_asVec ha) fun as has => ?_
    refine Yields.bind (V_asVec hb) fun bs hbs => ?_
    refine Yields.ite' (fun _ => ?_) (fun _ => V_throwIllFormed)
    refine Yields.map (V_mapM (P := fun v => v.noPtr = true) fun x hx => ?_) fun ys hys => ?_
    · obtain ⟨c', a', b'⟩ := x
      obtain ⟨_, hx⟩ := List.of_mem_zip hx
      obtain ⟨ha', hb'⟩ := List.of_mem_zip hx
      exact V_select1 (has _ ha') (hbs _ hb') (V_elt_hasPtr ht)
    · simp only [Val.noPtr, V_noPtrList_iff]; exact hys
  · exact V_select1 ha hb ht

theorem V_extractElement {vt : Ty} {w : Nat} {v idx : Val} (hv : v.noPtr = true)
    (ht : vt.elt.hasPtr = false) :
    Yields (Val.extractElement (m := MG (GMem pick)) vt w v idx) fun r => r.noPtr = true := by
  unfold Val.extractElement
  refine Yields.bind (V_asVec hv) fun vs hvs => ?_
  refine Yields.bind_any fun x => Yields.pure' ?_
  unfold Val.extractLane
  split
  · rename_i i
    cases h : vs[i.toNat]? with
    | none => simp [V_poisonOf_noPtr ht]
    | some l => simpa using hvs l (List.mem_of_getElem? h)
  · exact V_poisonOf_noPtr ht

theorem V_insertElement {vt : Ty} {w : Nat} {v e idx : Val} (hv : v.noPtr = true)
    (he : e.noPtr = true) (ht : vt.hasPtr = false) :
    Yields (Val.insertElement (m := MG (GMem pick)) vt w v e idx) fun r => r.noPtr = true := by
  unfold Val.insertElement
  refine Yields.bind (V_asVec hv) fun vs hvs => ?_
  refine Yields.bind_any fun x => Yields.pure' ?_
  unfold Val.insertLane
  split
  · split
    · simp only [Val.noPtr, V_noPtrList_iff]
      intro y hy
      rcases List.mem_or_eq_of_mem_set hy with hy | rfl
      · exact hvs y hy
      · exact he
    · exact V_poisonOf_noPtr ht
  · exact V_poisonOf_noPtr ht

theorem V_shuffle {t : Ty} {v₁ v₂ : Val} {mask : List (Option Nat)} (h1 : v₁.noPtr = true)
    (h2 : v₂.noPtr = true) (ht : t.hasPtr = false) :
    Yields (Val.shuffle (m := MG (GMem pick)) t v₁ v₂ mask) fun r => r.noPtr = true := by
  unfold Val.shuffle
  refine Yields.bind (V_asVec h1) fun as has => ?_
  refine Yields.bind (V_asVec h2) fun bs hbs => ?_
  dsimp only
  refine Yields.bind (V_mapM (P := fun v => v.noPtr = true) fun x _ => ?_) fun ys hys =>
    Yields.pure' ?_
  · cases x with
    | none => exact Yields.pure' (V_poisonOf_noPtr ht)
    | some i =>
      dsimp only
      split
      · rename_i l hl
        refine Yields.pure' ?_
        rcases List.mem_append.1 (List.mem_of_getElem? hl) with h | h
        · exact has _ h
        · exact hbs _ h
      · exact V_throwIllFormed
  · simp only [Val.noPtr, V_noPtrList_iff]; exact hys

theorem V_binOp {op : IBinOp} {fl : IFlags} {w : Nat} {a b : Val} :
    Yields (Val.binOp (m := MG (GMem pick)) op fl w a b) fun r => r.noPtr = true := by
  unfold Val.binOp
  vsteps
  all_goals first | rfl | exact V_ofLanes_noPtr

theorem V_icmp {p : ICmpPred} {s : Bool} {w : Nat} {a b : Val} :
    Yields (Val.icmp (m := MG (GMem pick)) p s w a b) fun r => r.noPtr = true := by
  unfold Val.icmp
  vsteps
  all_goals first | rfl | exact V_ofLanes_noPtr

theorem V_cast {op : CastOp} {fl : CastFlags} {w v : Nat} {a : Val} :
    Yields (Val.cast (m := MG (GMem pick)) op fl w v a) fun r => r.noPtr = true := by
  unfold Val.cast
  vsteps
  all_goals first | rfl | exact V_ofLanes_noPtr

theorem V_freezeVal {v : Val} (h : v.noPtr = true) :
    Yields (freezeVal (H := GMem pick) v) fun r => r.noPtr = true := by
  unfold freezeVal
  exact Yields.bind_any fun _ => Yields.pure' (V_freezeWith_noPtr _ _ _ h)


theorem V_fnegVal {fp : FpCfg} {fl : FFlags} {f : FTy} {a : Val} :
    Yields (fnegVal (H := GMem pick) fp fl f a) fun r => r.noPtr = true := by
  unfold fnegVal
  vsteps
  all_goals rfl


theorem V_fcmpVal {p : FCmpPred} {fl : FFlags} {f : FTy} {a b : Val} :
    Yields (fcmpVal (H := GMem pick) p fl f a b) fun r => r.noPtr = true := by
  unfold fcmpVal
  vsteps
  all_goals rfl


theorem V_fcastVal {fp : FpCfg} {op : FCastOp} {fl : FFlags} {nn : Bool} {src dst : Ty} {v : Val} :
    Yields (fcastVal (H := GMem pick) fp op fl nn src dst v) fun r => r.noPtr = true := by
  unfold fcastVal
  vsteps
  all_goals rfl


section
variable [Who]

theorem V_icmpVal {p : ICmpPred} {s : Bool} {t : Ty} {a b : Val} :
    Yields (icmpVal (H := GMem pick) p s t a b) fun r => r.noPtr = true := by
  unfold icmpVal
  split
  · vsteps
    all_goals rfl
  · refine Yields.bind_any fun _ => Yields.bind_any fun _ => Yields.bind_any fun _ =>
      Yields.bind_any fun _ => ?_
    dsimp only
    refine Yields.ite' (fun _ => ?_) (fun _ => Yields.bind_any fun _ => ?_)
    all_goals
      refine Yields.bind (V_mapM (P := fun v => v.noPtr = true) fun x _ => ?_) fun ys hys =>
        Yields.pure' ?_
      · obtain ⟨x, y⟩ := x
        exact Yields.bind_any fun _ => Yields.pure' rfl
      · simp only [Val.noPtr, V_noPtrList_iff]; exact hys
  · exact V_icmp
  · exact V_icmp
  · exact V_throwIllFormed

theorem V_castR {t : Ty} {bs : List Byte} (ht : t.hasPtr = false) :
    Yields (Bytes.castR (H := GMem pick) t bs) fun r => r.noPtr = true := by
  unfold Bytes.castR
  split <;> first | (simp [Ty.hasPtr] at ht; done) | skip
  all_goals vsteps
  all_goals rfl

theorem V_castVal {op : CastOp} {fl : CastFlags} {src dst : Ty} {v : Val}
    (hok : op.ok fl src dst = true) (hd : dst.hasPtr = false) :
    Yields (castVal (H := GMem pick) op fl src dst v) fun r => r.noPtr = true := by
  unfold castVal
  cases op
  case inttoptr => exact absurd (V_inttoptr_dst hok) (by simp [hd])
  case bitcast =>
    dsimp only
    unfold bitcastVal
    split <;> first | (simp [Ty.hasPtr] at hd; done) | skip
    · exact V_unsupported
    · exact Yields.bind_any fun _ => V_castR hd
    · unfold bitcastLanesVal
      split <;> first | (simp [Ty.hasPtr] at hd; done) | skip
      vsteps
      all_goals first | rfl | exact V_ofLanes_noPtr
  case trunc | zext | sext =>
    dsimp only
    split
    · exact V_cast
    · exact V_cast
    · exact V_throwIllFormed
  case addrspacecast =>
    dsimp only
    split <;> first | (simp [Ty.hasPtr] at hd; done) | exact V_throwIllFormed
  all_goals
    dsimp only
    split <;> first | exact V_throwIllFormed | skip
    all_goals vsteps
    all_goals first | rfl | exact V_ofLanes_noPtr

theorem V_provRes {ρ : Env} {sl : I2PSlice} {v : Val} (h : v.noPtr = true) :
    Yields (provRes (H := GMem pick) ρ sl v) fun r => r.noPtr = true := by
  unfold provRes
  split
  · exact Yields.pure' h
  · simp [Val.noPtr] at h
  · exact Yields.pure' h

theorem V_fbinCVal {fp : FpCfg} {op : FBinOp} {fl : FFlags} {f : FTy} {cs : List Contraction}
    {ρ : Env} {a b : Val} :
    Yields (fbinCVal (H := GMem pick) fp op fl f cs ρ a b) fun r => r.noPtr = true := by
  unfold fbinCVal
  split
  · unfold fbinVal
    vsteps
    all_goals rfl
  · vsteps
    all_goals rfl

theorem V_bitextract {t : Ty} {src off : Val} (ht : t.hasPtr = false) :
    Yields (bitextractVal (H := GMem pick) t src off) fun r => r.noPtr = true := by
  unfold bitextractVal
  vsteps
  all_goals first | exact V_poisonOf_noPtr ht | exact V_castR ht

end
end

/-! ## Constants and value instructions -/

section
variable {pick : Pick} {m : Module}

mutual
/-- `V_const_eval_noPtr`, by structural recursion on the constant. -/
theorem V_constEval [Who] : ∀ (c : Const), c.wf m = true → c.ty.hasPtr = false →
    Yields (c.eval (H := GMem pick)) fun v => v.noPtr = true
  | .int w k, _, _ => by simp only [Const.eval]; exact Yields.pure' rfl
  | .poison t, _, ht | .undef t, _, ht => by
    simp only [Const.eval]; exact Yields.pure' (V_poisonOf_noPtr ht)
  | .zero t, _, ht => by simp only [Const.eval]; exact Yields.pure' (V_zeroOf_noPtr ht)
  | .null _, _, ht | .global .., _, ht | .func _, _, ht | .extern _, _, ht
  | .blockaddr .., _, ht | .gep .., _, ht => by simp [Const.ty, Ty.hasPtr] at ht
  | .vec elt cs, hc, ht => by
    simp only [Const.wf, Bool.and_eq_true] at hc
    simp only [Const.ty, Ty.hasPtr] at ht
    simp only [Const.eval]
    refine Yields.bind (V_constEvalList cs fun c hc' => ?_) fun vs hvs => Yields.pure' ?_
    · obtain ⟨h1, h2⟩ := V_allOfTy hc.2 c hc'; exact ⟨h1, h2 ▸ ht⟩
    · simp only [Val.noPtr, V_noPtrList_iff]; exact hvs
  | .arr elt cs, hc, ht => by
    simp only [Const.wf, Bool.and_eq_true] at hc
    simp only [Const.ty, Ty.hasPtr] at ht
    simp only [Const.eval]
    refine Yields.bind (V_constEvalList cs fun c hc' => ?_) fun vs hvs => Yields.pure' ?_
    · obtain ⟨h1, h2⟩ := V_allOfTy hc.2 c hc'; exact ⟨h1, h2 ▸ ht⟩
    · simp only [Val.noPtr, V_noPtrList_iff]; exact hvs
  | .struct p cs, hc, ht => by
    simp only [Const.wf] at hc
    simp only [Const.ty, Ty.hasPtr] at ht
    simp only [Const.eval]
    refine Yields.bind (V_constEvalList cs (V_allWf hc ht)) fun vs hvs => Yields.pure' ?_
    simp only [Val.noPtr, V_noPtrList_iff]; exact hvs
  | .bin op fl w a b, _, _ => by
    simp only [Const.eval]
    exact Yields.bind_any fun _ => Yields.bind_any fun _ => V_binOp
  | .cast op fl src dst c, hc, ht => by
    simp only [Const.wf, Bool.and_eq_true] at hc
    simp only [Const.ty] at ht
    simp only [Const.eval]
    exact Yields.bind_any fun _ => Yields.bind (V_castVal hc.1.1 ht) fun _ hv => V_provRes hv
/-- The constants of a list, each well formed and pointer-free, evaluate to pointer-free values. -/
theorem V_constEvalList [Who] : ∀ (cs : List Const),
    (∀ c ∈ cs, c.wf m = true ∧ c.ty.hasPtr = false) →
    Yields (Const.evalList (H := GMem pick) cs) fun vs => ∀ v ∈ vs, v.noPtr = true
  | [], _ => by simp only [Const.evalList]; exact Yields.pure' (by simp)
  | c :: cs, h => by
    simp only [Const.evalList]
    refine Yields.bind (V_constEval c (h c (by simp)).1 (h c (by simp)).2) fun v hv => ?_
    refine Yields.bind (V_constEvalList cs fun c' hc' => h c' (by simp [hc'])) fun vs hvs => ?_
    exact Yields.pure' (by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hv, hvs⟩)
end

/-- the non-memory value instructions -/
def V_valKind : Inst → Bool
  | .bin .. | .icmp .. | .cast .. | .fbin .. | .fneg .. | .fcmp .. | .fcast .. | .select ..
  | .freeze ..
  | .extractValue .. | .insertValue .. | .extractElement .. | .insertElement .. | .shuffleVector ..
  | .bitextract .. | .bitinsert .. => true
  | _ => false

theorem V_const_eval_noPtr [Who] {c : Const} (hc : c.wf m = true) (ht : c.ty.hasPtr = false) :
    Yields (c.eval (H := GMem pick)) fun v => v.noPtr = true :=
  V_constEval c hc ht

theorem V_exec_noPtr [Who] {Γ : Ctx} {ρ : Env} {i : Inst} (hkind : V_valKind i = true)
    (hk : i.regOk = true) (hr : i.resultTy.hasPtr = false) (hsh : i.shapeOk m = .ok ())
    (hops : ∀ p ∈ i.opdTys, Opd.HasTy m Γ p.1 p.2)
    (hev : ∀ p ∈ i.opdTys, p.2.hasPtr = false →
      Yields (p.1.eval (H := GMem pick) ρ) fun v => v.noPtr = true)
    (ur : List Nat) (fp : FpCfg) (sl : I2PSlice) (tgt : Target) :
    Yields (i.exec (H := GMem pick) ρ ur fp sl tgt) fun v => v.noPtr = true := by
  have := hops
  clear this hops
  cases i <;> try (simp [V_valKind] at hkind; done)
  case bin op fl w a b n =>
    simp only [Inst.exec]
    exact Yields.bind_any fun _ => Yields.bind_any fun _ => V_binOp
  case icmp p s t a b =>
    simp only [Inst.exec]
    exact Yields.bind_any fun _ => Yields.bind_any fun _ => V_icmpVal
  case cast op fl src dst a =>
    simp only [Inst.shapeOk, Check.req_eq_ok] at hsh
    simp only [Inst.resultTy] at hr
    simp only [Inst.exec]
    exact Yields.bind_any fun _ => Yields.bind (V_castVal hsh hr) fun _ hv => V_provRes hv
  case fbin op fl f a b cs =>
    simp only [Inst.exec]
    exact Yields.bind_any fun _ => Yields.bind_any fun _ => V_fbinCVal
  case fneg fl f a =>
    simp only [Inst.exec]
    exact Yields.bind_any fun _ => V_fnegVal
  case fcmp p fl f a b =>
    simp only [Inst.exec]
    exact Yields.bind_any fun _ => Yields.bind_any fun _ => V_fcmpVal
  case fcast op fl nn src dst a =>
    simp only [Inst.exec]
    exact Yields.bind_any fun _ => V_fcastVal
  case select ct t c a b =>
    simp only [Inst.resultTy] at hr
    have ha := hev (a, t) (by simp [Inst.opdTys]) hr
    have hb := hev (b, t) (by simp [Inst.opdTys]) hr
    simp only [Inst.exec]
    exact Yields.bind_any fun _ => Yields.bind ha fun _ hx => Yields.bind hb fun _ hy =>
      V_select hx hy hr
  case freeze t a =>
    simp only [Inst.resultTy] at hr
    have ha := hev (a, t) (by simp [Inst.opdTys]) hr
    simp only [Inst.exec]
    exact Yields.bind ha fun _ hx => V_freezeVal hx
  case extractValue t a idxs =>
    simp only [Inst.regOk, Bool.not_eq_true'] at hk
    have ha := hev (a, t) (by simp [Inst.opdTys]) hk
    simp only [Inst.exec]
    exact Yields.bind ha fun _ hx => V_extractValue idxs hx
  case insertValue t a et v idxs =>
    simp only [Inst.resultTy] at hr
    simp only [Inst.shapeOk, Check.req_eq_ok, Bool.and_eq_true, beq_iff_eq] at hsh
    have ha := hev (a, t) (by simp [Inst.opdTys]) hr
    have hv := hev (v, et) (by simp [Inst.opdTys]) (V_path_hasPtr hsh.2 hr)
    simp only [Inst.exec]
    exact Yields.bind ha fun _ hx => Yields.bind hv fun _ hy => V_insertValue idxs hx hy
  case extractElement t v iw idx =>
    simp only [Inst.resultTy] at hr
    simp only [Inst.shapeOk, Check.req_eq_ok, Bool.and_eq_true] at hsh
    cases t with
    | vec n e =>
      have hv := hev (v, .vec n e) (by simp [Inst.opdTys])
        (by simpa [Ty.hasPtr, Ty.vecElt] using hr)
      simp only [Inst.exec]
      exact Yields.bind hv fun _ hx => Yields.bind_any fun _ =>
        V_extractElement hx (by simpa [Ty.elt, Ty.vecElt] using hr)
    | _ => simp [Ty.isVec] at hsh
  case insertElement t v e iw idx =>
    simp only [Inst.resultTy] at hr
    have hv := hev (v, t) (by simp [Inst.opdTys]) hr
    have he := hev (e, t.vecElt) (by simp [Inst.opdTys]) (V_vecElt_hasPtr hr)
    simp only [Inst.exec]
    exact Yields.bind hv fun _ hx => Yields.bind he fun _ hy => Yields.bind_any fun _ =>
      V_insertElement hx hy hr
  case shuffleVector t a b mask =>
    simp only [Inst.resultTy, Ty.hasPtr] at hr
    cases t with
    | vec n e =>
      simp only [Ty.vecElt] at hr
      have ha := hev (a, .vec n e) (by simp [Inst.opdTys]) (by simpa [Ty.hasPtr] using hr)
      have hb := hev (b, .vec n e) (by simp [Inst.opdTys]) (by simpa [Ty.hasPtr] using hr)
      simp only [Inst.exec]
      exact Yields.bind ha fun _ hx => Yields.bind hb fun _ hy => V_shuffle hx hy hr
    | _ => simp [Inst.shapeOk, fail] at hsh
  case bitextract t bt src off =>
    simp only [Inst.resultTy] at hr
    simp only [Inst.exec]
    exact Yields.bind_any fun _ => Yields.bind_any fun _ => V_bitextract hr
  case bitinsert bt t base v off =>
    simp only [Inst.resultTy] at hr
    simp only [Inst.shapeOk, Check.req_eq_ok, Bool.and_eq_true] at hsh
    cases bt <;> simp_all [Ty.hasPtr]

end

/-! ## Memory instructions over the guessing heap -/


/-! ## `Yields` helpers -/

theorem M_yields_tryCatch {pick : Pick} {α : Type} {x : MG (GMem pick) α}
    {h : Outcome → MG (GMem pick) α} {P : α → Prop} (hx : Yields x P)
    (hh : ∀ e, Yields (h e) P) : Yields (tryCatch x h) P := by
  intro o s l a s' hr
  rw [SemM.run_tryCatch] at hr
  cases hxr : x.run o s with
  | div d => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at hr
    cases r₁ with
    | ok v =>
      simp only [T.ret_bind, T.prepend_ret] at hr
      cases hr
      exact hx o s l₁ _ _ hxr
    | error e =>
      simp only [T.ret_bind] at hr
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret hr
      exact hh e o s₁ l₂ a s' h₂

theorem M_yields_liftExcept {pick : Pick} {α : Type} (e : Except Outcome α) :
    Yields (liftExcept e : MG (GMem pick) α) (fun a => e = .ok a) := by
  cases e with
  | error x => exact Yields.throw'
  | ok v => exact Yields.pure' rfl

theorem M_bind_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-! ## Loads and read-modify-writes on a memory: the value read has the accessed type -/

theorem M_loadUBIn_hasTy {rd : Mem.Rd} {mm : Mem} {bar : List (Nat × Nat)} {t : Ty} {p : PPtr}
    {a : Nat} {v : Val} (h : Mem.loadUBIn rd mm bar t p a = .ok v) : v.hasTy t = true := by
  unfold Mem.loadUBIn at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals (cases h; try exact decode_hasTy _ _)

theorem M_loadIn_hasTy {rd : Mem.Rd} {mm : Mem} {t : Ty} {p : PPtr}
    {a : Nat} {v : Val} (h : Mem.loadIn rd mm t p a = .ok v) : v.hasTy t = true := by
  unfold Mem.loadIn at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals (cases h; try exact decode_hasTy _ _)

theorem M_loadViaUBIn_hasTy {rd : Mem.Rd} {mm : Mem} {bar : List (Nat × Nat)} {sp : AccSpace}
    {t : Ty} {p : PPtr} {a : Nat} {v : Val} (h : Mem.loadViaUBIn rd mm bar sp t p a = .ok v) :
    v.hasTy t = true := by
  unfold Mem.loadViaUBIn at h
  split at h
  · exact M_loadUBIn_hasTy h
  · obtain ⟨_, -, h⟩ := M_bind_ok h
    exact M_loadUBIn_hasTy h

theorem M_rmwIn_res {rd : Mem.Rd} {mm : Mem} {t : Ty} {p : PPtr} {a : Nat} {f : Mem.RmwUpd}
    {r : Val} {m' : Mem} (h : Mem.rmwIn rd mm t p a f = .ok (r, m')) :
    ∃ rs old w, old.hasTy t = true ∧ f rs old = .ok (r, w) := by
  unfold Mem.rmwIn at h
  obtain ⟨q, -, h⟩ := M_bind_ok h
  obtain ⟨_, -, h⟩ := M_bind_ok h
  split at h
  · exfalso
    obtain ⟨old, -, h⟩ := M_bind_ok h
    obtain ⟨⟨_, w⟩, -, h⟩ := M_bind_ok h
    cases w with
    | some _ => cases h
    | none => dsimp only at h; split at h <;> cases h
  · obtain ⟨old, hold, h⟩ := M_bind_ok h
    obtain ⟨⟨r', w⟩, hf, h⟩ := M_bind_ok h
    refine ⟨rd.fixed, old, w, M_loadIn_hasTy hold, ?_⟩
    cases w with
    | some v =>
      obtain ⟨_, -, h⟩ := M_bind_ok h
      obtain ⟨_, -, h⟩ := M_bind_ok h
      cases h; exact hf
    | none =>
      obtain ⟨_, -, h⟩ := M_bind_ok h
      cases h; exact hf

/-! ## The updates keep a pointer-free value read pointer-free -/

/-- An update whose result has no pointer when the value read has none. -/
def M_UpdNoPtr (f : Mem.RmwUpd) : Prop :=
  ∀ rs old r w, f rs old = .ok (r, w) → old.noPtr = true → r.noPtr = true

theorem M_updNoPtr_via {f : Mem.RmwUpd} (hf : M_UpdNoPtr f) (sp : AccSpace) (p : PPtr) :
    M_UpdNoPtr (rmwVia sp p f) := by
  unfold rmwVia
  split
  · exact hf
  · intro rs old r w h hold
    obtain ⟨_, -, h⟩ := M_bind_ok h
    exact hf rs old r w h hold

theorem M_updNoPtr_int (op : RmwOp) (t : Ty) (v : Val) : M_UpdNoPtr (rmwIntUpd op t v) := by
  intro rs old r w h hold
  unfold rmwIntUpd at h
  split at h
  · cases h; exact hold
  · obtain ⟨_, -, h⟩ := M_bind_ok h
    obtain ⟨_, -, h⟩ := M_bind_ok h
    cases h; exact hold
  · cases h

theorem M_updNoPtr_fp (nd : NanDefault) (op : FBinOp) (f : FTy) (c : Nat) (v : Val) :
    M_UpdNoPtr (rmwFpUpd nd op f c v) := by
  intro rs old r w h hold
  unfold rmwFpUpd at h
  obtain ⟨_, -, h⟩ := M_bind_ok h
  obtain ⟨_, -, h⟩ := M_bind_ok h
  cases h; exact hold

theorem M_updNoPtr_cmpxchg (t : Ty) (cmp new : Val) (spurious : Bool) :
    M_UpdNoPtr (cmpxchgUpd t cmp new spurious) := by
  intro rs old r w h hold
  unfold cmpxchgUpd at h
  obtain ⟨_, -, h⟩ := M_bind_ok h
  cases h
  simp [Val.noPtr, Val.noPtrList, hold]

/-! ## Load metadata keeps a value pointer-free -/

theorem M_noFPClass_noPtr (c : Option (FTy × BitVec 10)) (v : Val) (hv : v.noPtr = true) :
    (Val.noFPClass c v).noPtr = true := by
  rcases c with _ | ⟨f, mask⟩
  · exact hv
  · have leaf : ∀ u : Val, u.noPtr = true → (noFPClassLeaf f mask u).noPtr = true := by
      intro u hu
      unfold noFPClassLeaf
      split
      · split
        · split <;> simp [Val.noPtr]
        · simp [Val.noPtr]
      · exact hu
    cases v with
    | vec vs =>
      simp only [Val.noFPClass, Val.noPtr] at hv ⊢
      induction vs with
      | nil => simp [Val.noPtrList]
      | cons a as ih =>
        simp only [List.map_cons, Val.noPtrList, Bool.and_eq_true] at hv ⊢
        exact ⟨leaf a hv.1, ih hv.2⟩
    | _ => exact leaf _ hv

section
variable {pick : Pick}

theorem M_applyLeaf_noPtr [Who] (md : ValMd) (v : Val) (hv : v.noPtr = true) :
    Yields (md.applyLeaf (H := GMem pick) v) (fun v' => v'.noPtr = true) := by
  unfold ValMd.applyLeaf
  split
  · repeat' (first | exact Yields.pure' (by simp [Val.noPtr]) | split)
  · simp [Val.noPtr] at hv
  · exact Yields.pure' hv

theorem M_mapM_noPtr [Who] (g : Val → MG (GMem pick) Val)
    (hg : ∀ v, v.noPtr = true → Yields (g v) (fun v' => v'.noPtr = true)) :
    ∀ vs : List Val, Val.noPtrList vs = true →
      Yields (vs.mapM g) (fun ws => Val.noPtrList ws = true)
  | [], _ => by simp only [List.mapM_nil]; exact Yields.pure' (by simp [Val.noPtrList])
  | v :: vs, h => by
    simp only [Val.noPtrList, Bool.and_eq_true] at h
    simp only [List.mapM_cons]
    exact Yields.bind (hg v h.1) fun w hw => Yields.bind (M_mapM_noPtr g hg vs h.2) fun ws hws =>
      Yields.pure' (by simp [Val.noPtrList, hw, hws])

theorem M_mdApply_noPtr [Who] (md : ValMd) (v : Val) (hv : v.noPtr = true) :
    Yields (md.apply (H := GMem pick) v) (fun v' => v'.noPtr = true) := by
  unfold ValMd.apply
  dsimp only
  have hn := M_noFPClass_noPtr md.nofpclass v hv
  revert hn
  generalize Val.noFPClass md.nofpclass v = u
  intro hn
  split
  · rename_i vs
    refine Yields.bind (M_mapM_noPtr _ (M_applyLeaf_noPtr md) vs
      (by simpa [Val.noPtr] using hn)) fun ws hws => ?_
    refine Yields.bind (Yields.pure' (P := fun v : Val => v.noPtr = true)
      (by simpa [Val.noPtr] using hws)) fun w hw => ?_
    split
    · exact Yields.bind_any fun _ => Yields.pure' hw
    · exact Yields.pure' hw
  · refine Yields.bind (M_applyLeaf_noPtr md _ hn) fun w hw => ?_
    split
    · exact Yields.bind_any fun _ => Yields.pure' hw
    · exact Yields.pure' hw

end

/-! ## The guessing heap's loads and read-modify-writes -/

section
variable {pick : Pick}

theorem M_kAccess_yields [Who] {β : Type} (r : CReq β) :
    Yields (kAccess pick r) (fun v => ∃ g g', gOwn (pick := pick) r g = .ok (v, g')) := by
  unfold kAccess liftG
  exact Yields.bind_any fun s => Yields.bind (M_yields_liftExcept _) fun x hx =>
    Yields.bind_any fun _ => Yields.pure' ⟨_, _, hx⟩

theorem M_guessRead_yields [Who] {β : Type} (r : CReq β) (md : AccMode) (x : AccLoc) :
    Yields (guessRead pick r md x) (fun v => ∃ g g', gOwn (pick := pick) r g = .ok (v, g')) := by
  unfold guessRead
  dsimp only
  repeat' (first
    | exact Yields.throw'
    | refine Yields.bind (M_yields_tryCatch (M_kAccess_yields r) fun _ => ?_) fun _ hv => ?_
    | refine Yields.bind_any fun _ => ?_
    | refine Yields.pure' ?_
    | refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
    | split
    | assumption)

theorem M_gRmw_yields [Who] (t : Ty) (p : PPtr) (a : Nat) (f : Mem.RmwUpd) (upd fail : Atomic)
    (x : AccLoc) : Yields (gRmw pick t p a f upd fail x)
      (fun v => ∃ rd mm m₁, Mem.rmwIn rd mm t p a f = .ok (v, m₁)) := by
  unfold gRmw
  dsimp only
  repeat' (first
    | exact Yields.throw'
    | refine Yields.bind_any fun _ => ?_
    | refine Yields.pure' ?_
    | refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
    | split
    | exact ⟨_, _, _, by assumption⟩)

theorem M_access_yields [w : Who] {β : Type} (r : CReq β) {P : β → Prop}
    (h : Yields (gAccess pick r) P) : Yields (LHeap.access (H := GMem pick) w r) P := by
  rw [access_gmem]
  unfold gOrdered gRoots
  refine Yields.bind (Q := P) ?_ fun v hv => ?_
  · refine Yields.bind_any fun _ => Yields.bind h fun v hv => ?_
    exact Yields.bind_any fun _ => Yields.bind_any fun _ => Yields.pure' hv
  · exact Yields.bind_any fun _ => Yields.pure' hv

theorem M_access_load_hasTy [w : Who] (sp : AccSpace) (t : Ty) (p : PPtr) (al : Nat)
    (ur : List Nat) (ao : Option Atomic) (bar : List (Nat × Nat)) (vol : Bool) :
    Yields (LHeap.access (H := GMem pick) w (.load sp t p al ur ao bar vol))
      (fun v => v.hasTy t = true) := by
  refine M_access_yields _ (Yields.mono (P := fun v => ∃ g g',
    gOwn (pick := pick) (CReq.load sp t p al ur ao bar vol) g = .ok (v, g')) ?_ ?_)
  · cases p
    case val q => exact M_guessRead_yields _ _ _
    all_goals exact M_kAccess_yields _
  · rintro v ⟨g, g', h⟩
    cases hl : (g.mem.maskUnread p ur).loadViaUBIn g.rd bar sp t p al with
    | error e => simp [gOwn, hl, Except.map] at h
    | ok v' =>
      simp [gOwn, hl, Except.map] at h
      obtain ⟨rfl, -⟩ := h
      exact M_loadViaUBIn_hasTy hl

theorem M_gOwn_rmw [Who] {t : Ty} {p : PPtr} {a : Nat} {f : Mem.RmwUpd} {upd fail : Atomic}
    {vol : Bool} {g g' : GThread pick} {v : Val}
    (h : gOwn (pick := pick) (CReq.rmw t p a f upd fail vol) g = .ok (v, g')) :
    ∃ rd mm m₁, Mem.rmwIn rd mm t p a f = .ok (v, m₁) := by
  cases hl : Mem.rmwIn g.rd g.mem t p a f with
  | error e => simp [gOwn, hl, Except.map] at h
  | ok x =>
    obtain ⟨v', m'⟩ := x
    simp [gOwn, hl, Except.map] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨_, _, _, hl⟩

theorem M_access_rmw_noPtr [w : Who] (t : Ty) (p : PPtr) (al : Nat) (f : Mem.RmwUpd)
    (upd fail : Atomic) (vol : Bool) (hf : M_UpdNoPtr f) (ht : t.hasPtr = false) :
    Yields (LHeap.access (H := GMem pick) w (.rmw t p al f upd fail vol))
      (fun v => v.noPtr = true) := by
  refine M_access_yields _ (Yields.mono (P := fun v => ∃ rd mm m₁,
    Mem.rmwIn rd mm t p al f = .ok (v, m₁)) ?_ ?_)
  · cases p
    case val q => exact M_gRmw_yields _ _ _ _ _ _ _
    all_goals exact (M_kAccess_yields _).mono fun v ⟨_, _, h⟩ => M_gOwn_rmw h
  · rintro v ⟨rd, mm, m₁, h⟩
    obtain ⟨rs, old, w, hold, hfo⟩ := M_rmwIn_res h
    exact hf rs old v w hfo (noPtr_of_hasTy old t hold ht)

end

/-! ## The memory instructions -/

section
variable {pick : Pick} {m : Module}

theorem M_hasPtr_fp (f : FTy) : (Ty.fp f).hasPtr = false := by simp [Ty.hasPtr]

def M_memKind : Inst → Bool
  | .load .. | .store .. | .cmpxchg .. | .atomicrmw .. | .fence _ => true
  | _ => false

theorem M_exec_noPtr [Who] {Γ : Ctx} {ρ : Env} {i : Inst} (hkind : M_memKind i = true)
    (hr : i.resultTy.hasPtr = false) (hsh : i.shapeOk m = .ok ())
    (hops : ∀ p ∈ i.opdTys, Opd.HasTy m Γ p.1 p.2)
    (hev : ∀ p ∈ i.opdTys, p.2.hasPtr = false →
      Yields (p.1.eval (H := GMem pick) ρ) fun v => v.noPtr = true)
    (ur : List Nat) (fp : FpCfg) (sl : I2PSlice) (tgt : Target) :
    Yields (i.exec (H := GMem pick) ρ ur fp sl tgt) fun v => v.noPtr = true := by
  -- The result type alone decides: a load decodes at `t`, a read-modify-write returns the value
  -- read (`cmpxchg` with its flag); the operand facts are not needed.
  have _ := hsh; have _ := hops; have _ := hev
  cases i <;> simp only [M_memKind, Bool.false_eq_true] at hkind
  all_goals
    simp only [Inst.resultTy, Ty.hasPtr, Ty.hasPtrList, Bool.or_false] at hr
    unfold Inst.exec
    dsimp only
  all_goals repeat' (first
    | with_reducible refine Yields.bind (M_access_load_hasTy _ _ _ _ _ _ _ _) fun _ hv =>
        M_mdApply_noPtr _ _ (noPtr_of_hasTy _ _ hv hr)
    | with_reducible refine Yields.bind (M_access_rmw_noPtr _ _ _ _ _ _ _
        (M_updNoPtr_via (M_updNoPtr_cmpxchg _ _ _ _) _ _) hr) fun _ _ => ?_
    | with_reducible exact (M_access_rmw_noPtr _ _ _ _ _ _ _
        (M_updNoPtr_via (M_updNoPtr_int _ _ _) _ _) hr)
    | with_reducible exact (M_access_rmw_noPtr _ _ _ _ _ _ _
        (M_updNoPtr_via (M_updNoPtr_fp _ _ _ _ _) _ _) hr)
    | with_reducible exact (M_access_rmw_noPtr _ _ _ _ _ _ _
        (M_updNoPtr_via (M_updNoPtr_fp _ _ _ _ _) _ _) (M_hasPtr_fp _))
    | with_reducible refine Yields.bind_any fun _ => ?_
    | with_reducible exact Yields.throw'
    | with_reducible exact Yields.pure' (by simp [Val.noPtr])
    | with_reducible exact Yields.pure' (by assumption)
    | with_reducible refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
    | split)

end

/-! ## The module condition unpacked, environments, operands -/

section Mine
variable {pick : Pick} {m : Module} {f₀ : FnId}

theorem pfa_block (hp : m.PtrsFromAlloca f₀ = true) {f : FnId} {fn : Func} {l : Label} {b : Block}
    (hf : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some b) :
    (l ≠ 0 → ∀ t ∈ b.params, t.hasPtr = false) ∧
    (∀ i ∈ b.insts, i.ptrOk = true ∧ i.regOk = true) ∧
    (∀ c n u, b.term = .invoke c n u → c.fty.ret.hasPtr = false ∧
      ∀ x, c.callee ≠ .intrinsic x) := by
  have hfm : fn ∈ m.funcs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf)
  have hbm : b ∈ fn.blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
  unfold Module.PtrsFromAlloca at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨hpar, hblk⟩ := hp.2 fn hfm
  obtain ⟨hins, hterm⟩ := hblk b hbm
  refine ⟨fun hl t ht => ?_, fun i hi => ?_, fun c n u hc => ?_⟩
  · have hd : b ∈ fn.blocks.toList.drop 1 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
      rw [List.mem_iff_getElem?]
      refine ⟨k, ?_⟩
      rw [List.getElem?_drop, Array.getElem?_toList, Nat.add_comm]
      exact hb
    have := hpar b hd t ht
    first | exact this | simpa using this
  · have := hins i hi
    first
      | exact ⟨this.1.1, this.1.2⟩
      | (simp only [Bool.and_eq_true] at this; exact ⟨this.1.1, this.1.2⟩)
  · rw [hc] at hterm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hterm
    refine ⟨hterm.1.1, fun x hx => ?_⟩
    rw [hx] at hterm
    simp at hterm

theorem noPtrAt_append {Γ Δ : Ctx} {ρ σ : Env} (h : Env.NoPtrAt Γ ρ) (h' : Env.NoPtrAt Δ σ) :
    Env.NoPtrAt (Γ ++ Δ) (ρ ++ σ) := by
  refine ⟨by simp [h.1, h'.1], fun lvl v t hv ht hp => ?_⟩
  rw [Array.getElem?_append, h.1] at hv
  rw [Array.getElem?_append] at ht
  by_cases hlt : lvl < Γ.size
  · simp only [hlt, ↓reduceIte] at hv ht; exact h.2 _ _ _ hv ht hp
  · simp only [hlt, ↓reduceIte] at hv ht; exact h'.2 _ _ _ hv ht hp

theorem noPtrAt_push {Γ : Ctx} {ρ : Env} {v : Val} {t : Ty} (h : Env.NoPtrAt Γ ρ)
    (hv : t.hasPtr = false → v.noPtr = true) : Env.NoPtrAt (Γ.push t) (ρ.push v) := by
  rw [← Array.append_singleton, ← Array.append_singleton]
  exact noPtrAt_append h ⟨rfl, fun lvl v' t' h1 h2 hp => by
    match lvl with
    | 0 => simp at h1 h2; subst h1 h2; exact hv hp
    | _ + 1 => simp at h1⟩

theorem noPtrAt_take {Γ : Ctx} {ρ : Env} (h : Env.NoPtrAt Γ ρ) (k : Nat) :
    Env.NoPtrAt (Γ.take k) (ρ.take k) := by
  refine ⟨by simp [h.1], fun lvl v t hv ht hp => ?_⟩
  rw [Array.getElem?_take_eq] at hv ht
  by_cases hk : lvl < k
  · simp only [hk, ↓reduceIte] at hv ht; exact h.2 _ _ _ hv ht hp
  · simp only [hk, ↓reduceIte] at hv; cases hv

theorem noPtrAt_ofList {ts : List Ty} {vs : List Val} (hl : vs.length = ts.length)
    (h : ∀ (k : Nat) (v : Val) (t : Ty), vs[k]? = some v → ts[k]? = some t → t.hasPtr = false →
      v.noPtr = true) :
    Env.NoPtrAt ts.toArray vs.toArray :=
  ⟨by simp [hl], fun lvl v t hv ht hp => h lvl v t (by simpa using hv) (by simpa using ht) hp⟩

/-- A register read, or a constant's value, of a pointer-free type is pointer-free. -/
theorem opd_noPtr [Who] {Γ : Ctx} {ρ : Env} {o : Opd} {t : Ty} (hρ : Env.NoPtrAt Γ ρ)
    (ho : Opd.HasTy m Γ o t) (ht : t.hasPtr = false) :
    Yields (o.eval (H := GMem pick) ρ) fun v => v.noPtr = true := by
  obtain ⟨-, ho⟩ := ho
  cases o with
  | loc lvl =>
    simp only at ho
    cases hv : ρ[lvl]? with
    | none => simp only [Opd.eval, hv]; exact V_throwIllFormed
    | some v => simp only [Opd.eval, hv]; exact Yields.pure' (hρ.2 lvl v t hv ho ht)
  | const c =>
    obtain ⟨hc, hct⟩ := ho
    exact V_const_eval_noPtr hc (hct ▸ ht)

theorem exec_noPtr [Who] (hm : m.wf = .ok ()) {f : FnId} {fn : Func} {l : Label} {b : Block}
    (hf : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some b) {j : Nat} {i : Inst}
    (hi : b.insts[j]? = some i) (hk : i.regOk = true) (hnc : ∀ c, i ≠ .call c)
    (hr : i.resultTy.hasPtr = false) {ρ : Env} (hρ : Env.NoPtrAt (b.ctx (fn.inCtx l) j) ρ)
    (ur : List Nat) (fp : FpCfg) (sl : I2PSlice) (tgt : Target) :
    Yields (i.exec (H := GMem pick) ρ ur fp sl tgt) fun v => v.noPtr = true := by
  have hops := inst_opds_typed hm hf hb hi
  have hsh := inst_shape_ok hm hf hb hi
  have hev : ∀ p ∈ i.opdTys, p.2.hasPtr = false →
      Yields (p.1.eval (H := GMem pick) ρ) fun v => v.noPtr = true :=
    fun p hp ht => opd_noPtr hρ (hops p hp) ht
  cases hV : V_valKind i
  · cases hM : M_memKind i
    · cases i <;> simp [V_valKind, M_memKind] at hV hM
      all_goals first
        | (simp [Inst.resultTy, Ty.hasPtr] at hr; done)
        | exact absurd rfl (hnc _)
    · exact M_exec_noPtr hM hr hsh hops hev ur fp sl tgt
  · exact V_exec_noPtr hV hk hr hsh hops hev ur fp sl tgt

end Mine


/-! ## The frame step -/

section Walk
variable {pick : Pick} {m : Module} {f₀ : FnId}

/-- Steps through a `do` block whose every value satisfies the goal's predicate. -/
local macro "wsteps" : tactic => `(tactic| repeat' (first
  | exact Yields.throw'
  | exact V_throwIllFormed
  | exact V_unsupported
  | refine Yields.bind_any fun _ => ?_
  | refine Yields.pure' ?_
  | refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
  | refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
  | (dsimp only; done)
  | split))

/-- **A call of a callee that is not an intrinsic starts a call**: `beginCall` returns a target,
never a value. -/
theorem beginCall_inl [Who] (fn : Func) (ρ : Env) {c : Call} (hc : ∀ x, c.callee ≠ .intrinsic x) :
    Yields (beginCall (H := GMem pick) {} m fn ρ c) fun r => ∃ t, r = .inl t := by
  cases h : c.callee with
  | intrinsic x => exact absurd h (hc x)
  | defined g => exact (beginCall_defined {} m fn ρ h).mono fun _ ⟨t, ht, _⟩ => ⟨t, ht⟩
  | external d => exact (beginCall_external fn ρ h).mono fun _ ⟨t, ht, _⟩ => ⟨t, ht⟩
  | indirect p =>
    unfold beginCall
    simp only [h]
    wsteps
    all_goals exact ⟨_, rfl⟩

theorem mapM_len {α β : Type} {f : α → MG (GMem pick) β} {P : β → Prop} :
    ∀ {l : List α}, (∀ x ∈ l, Yields (f x) P) →
      Yields (l.mapM f) (fun ys => ys.length = l.length ∧ ∀ y ∈ ys, P y)
  | [], _ => by simp only [List.mapM_nil]; exact Yields.pure' (by simp)
  | x :: l, h => by
    rw [List.mapM_cons]
    refine Yields.bind (h x (by simp)) fun y hy => ?_
    refine Yields.bind (mapM_len fun z hz => h z (by simp [hz])) fun ys hys => ?_
    exact Yields.pure' (by simp only [List.length_cons, List.mem_cons, forall_eq_or_imp]
                           exact ⟨by rw [hys.1], hy, hys.2⟩)

/-- The values of a list of operands each of a pointer-free type are pointer-free. -/
theorem evalList_noPtr [Who] {Γ : Ctx} {ρ : Env} {os : List Opd} (hρ : Env.NoPtrAt Γ ρ)
    (hos : ∀ o ∈ os, ∃ t, Opd.HasTy m Γ o t ∧ t.hasPtr = false) :
    Yields (Opd.evalList (H := GMem pick) ρ os) fun vs =>
      vs.length = os.length ∧ ∀ v ∈ vs, v.noPtr = true :=
  mapM_len fun o ho => let ⟨_, h1, h2⟩ := hos o ho; opd_noPtr hρ h1 h2

theorem env_jump_getElem? {ρ : Env} {k : Nat} {vs : List Val} {l : Nat} {x : Val}
    (h : (Env.jump ρ k vs)[l]? = some x) : ρ[l]? = some x ∨ x ∈ vs := by
  unfold Env.jump at h
  rw [Array.getElem?_append] at h
  split at h
  · rw [Array.getElem?_take_eq] at h
    split at h
    · exact .inl h
    · cases h
  · simp only [List.getElem?_toArray] at h
    exact .inr (List.mem_of_getElem? h)

/-- **A jump's environment is `NoPtrAt` its target's context** (`jump_typed`'s pointer-free
part), for an edge with no extra value. -/
theorem jump_noPtrAt (hm : m.wf = .ok ()) {f : FnId} {fn : Func} {l : Label} {b : Block}
    (hf : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some b) {e : Edge}
    (he : e ∈ b.term.edges (fn.endCtx l)) {t : Block}
    (ht : fn.blocks[e.jump.target]? = some t) {ρ : Env} {vs : List Val}
    (hρ : Env.NoPtrAt e.ctx ρ) (hvs : Env.NoPtrAt t.params.toArray vs.toArray) :
    Env.NoPtrAt (t.ctx (fn.inCtx e.jump.target) 0) (Env.jump ρ t.inherit vs) := by
  have hterm := (Module.wf_block hm hf hb).term
  simp only [Term.wf, Check.bind_eq_ok, Check.allOk_eq_ok] at hterm
  obtain ⟨t', ht', h0, -, -, -, p, hp, hdom⟩ := Edge.wf_ok (hterm.2.2 e he)
  rw [ht] at ht'; cases ht'
  obtain ⟨hinh, -, hcert⟩ := Block.certOk_ok (Module.wf_block hm hf ht).cert
  obtain ⟨p', hp', hpl⟩ := hcert h0
  rw [hp] at hp'; cases hp'
  have hin : fn.inCtx e.jump.target = fn.endCtx p := by
    simp [Func.inCtx, Func.idomOf, ht, hp, hpl]
  obtain ⟨δ, hδ⟩ := Func.endCtx_prefix l hdom
  obtain ⟨δ', hδ'⟩ := Term.edges_ctx he
  rw [hδ', hδ, Array.append_assoc] at hρ
  have := noPtrAt_append (noPtrAt_take hρ (fn.endCtx p).size) hvs
  rw [Block.ctx_zero, hin, hinh, hin]
  unfold Env.jump
  rwa [show (fn.endCtx p ++ (δ ++ δ')).take (fn.endCtx p).size = fn.endCtx p by simp] at this

/-- What a frame step that stays in its function gives the registers: the frame `NoPtrOk`, and
each pointer in a register there before, or the `alloca`'s result pushed. -/
def RegsNext (m : Module) (fr : FnFrame) : StepRes → Prop := fun r =>
  ∀ f', r = .inl (.fn f') → f'.NoPtrOk m ∧
    ∀ (l : Nat) (pp : PPtr), f'.env[l]? = some (.ptr pp) →
    fr.env[l]? = some (.ptr pp) ∨
      ((∃ t cw o a d, InstAt m fr (.alloca t cw o a d)) ∧ f'.env = fr.env.push (.ptr pp))

theorem push_ptr_cases {ρ : Env} {v : Val} {l : Nat} {pp : PPtr}
    (h : (ρ.push v)[l]? = some (.ptr pp)) :
    ρ[l]? = some (.ptr pp) ∨ v = .ptr pp := by
  rw [Array.getElem?_push] at h
  split at h
  · cases h; exact .inr rfl
  · exact .inl h

/-- **A frame step of a frame `NoPtrOk`** (`fnStep`), in a module `PtrsFromAlloca`. -/
theorem fnStep_regs [Who] (hm : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true) {fr : FnFrame}
    (hfr : fr.NoPtrOk m) :
    Yields (fnStep (H := GMem pick) {} m fr) (RegsNext m fr) := by
  obtain ⟨fn, b, hf, hb, hpc, hρ⟩ := hfr
  obtain ⟨hpar, hins, hinv⟩ := pfa_block hp hf hb
  have h1 : (m.func? fr.fn : MG (GMem pick) Func) = pure fn := by simp only [Module.func?, hf]
  have h2 : (fn.block? fr.blk : MG (GMem pick) Block) = pure b := by simp only [Func.block?, hb]
  -- An instruction's push.
  have hpush : ∀ (v : Val) (i : Inst), b.insts[fr.pc]? = some i →
      (i.resultTy.hasPtr = false → v.noPtr = true) →
      (v.noPtr = false → ∃ t cw o a d, i = .alloca t cw o a d) →
      RegsNext m fr (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })) := by
    intro v i hi hv hal f' hf'
    cases hf'
    refine ⟨⟨fn, b, hf, hb, (List.getElem?_eq_some_iff.mp hi).1, ?_⟩, fun l q hq => ?_⟩
    · show Env.NoPtrAt (b.ctx (fn.inCtx fr.blk) (fr.pc + 1)) (fr.env.push v)
      rw [Block.ctx_succ hi]
      exact noPtrAt_push hρ hv
    · rcases push_ptr_cases hq with h | h
      · exact .inl h
      · subst h
        obtain ⟨t, cw, o, a, d, rfl⟩ := hal (by simp [Val.noPtr])
        exact .inr ⟨⟨t, cw, o, a, d, fn, b, hf, hb, hi⟩, rfl⟩
  -- A jump along an ordinary edge.
  have hjump : ∀ j, (⟨fn.endCtx fr.blk, [], false, j⟩ : Edge) ∈ b.term.edges (fn.endCtx fr.blk) →
      b.insts[fr.pc]? = none →
      Yields (takeJump (H := GMem pick) fn fr fr.env [] [] j >>= fun x => pure (.inl x))
        (RegsNext m fr) := by
    intro j hj hn
    have hpc' : fr.pc = b.insts.length := by
      have := List.getElem?_eq_none_iff.mp hn; omega
    have hρe : Env.NoPtrAt (fn.endCtx fr.blk) fr.env := by
      rw [Func.endCtx_eq_ctx hb, ← hpc']; exact hρ
    obtain ⟨t, ht, h0, hlen, hargs, -⟩ := jump_typed hm hf hb hj
    simp only [List.length_nil, List.drop_zero] at hlen hargs
    have hparN : ∀ u ∈ t.params, u.hasPtr = false := (pfa_block hp hf ht).1 h0
    unfold takeJump
    have h3 : (fn.block? j.target : MG (GMem pick) Block) = pure t := by
      simp only [Func.block?, ht]
    rw [h3, pure_bind]
    have hos : ∀ o ∈ j.args, ∃ u, Opd.HasTy m (fn.endCtx fr.blk) o u ∧ u.hasPtr = false := by
      intro o ho
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ho
      have hkl : k < t.params.length := by
        have := (List.getElem?_eq_some_iff.mp hk).1; omega
      refine ⟨t.params[k], hargs (o, t.params[k]) ?_, hparN _ (List.getElem_mem _)⟩
      rw [List.mem_iff_getElem?]
      exact ⟨k, by simp [List.getElem?_zip_eq_some, hk]⟩
    have hρ' : Env.NoPtrAt (fn.endCtx fr.blk) (fr.env ++ ([] : List Val).toArray) := by
      simpa using hρe
    refine Yields.bind (Yields.bind (evalList_noPtr hρ' hos) fun args hargsN => Yields.pure'
      (P := fun (cf : CallFrame) => ∃ args : List Val, (∀ v ∈ args, v.noPtr = true) ∧
        args.length = j.args.length ∧ ∃ f' : FnFrame, cf = .fn f' ∧ f'.fn = fr.fn ∧
          f'.blk = j.target ∧ f'.pc = 0 ∧ f'.env = Env.jump fr.env t.inherit ([] ++ args))
      ⟨args, hargsN.2, hargsN.1, _, rfl, rfl, rfl, rfl, rfl⟩) fun cf hcf => ?_
    obtain ⟨args, hN, hl, f', rfl, hfn, hblk, hpc0, henv⟩ := hcf
    refine Yields.pure' fun f'' hf' => ?_
    cases hf'
    simp only [List.nil_append] at henv
    refine ⟨⟨fn, t, hfn ▸ hf, hblk ▸ ht, hpc0 ▸ Nat.zero_le _, ?_⟩, fun l q hq => ?_⟩
    · rw [hblk, hpc0, henv]
      exact jump_noPtrAt hm hf hb hj ht hρe
        (noPtrAt_ofList (by rw [hl, hlen]) fun k v u hv hu hup => hN v (List.mem_of_getElem? hv))
    · rw [henv] at hq
      rcases env_jump_getElem? hq with h | h
      · exact .inl h
      · have := hN _ h; simp [Val.noPtr] at this
  unfold fnStep
  rw [h1, pure_bind, h2, pure_bind]
  split
  · rename_i c hc
    have hcal : ∀ x, c.callee ≠ .intrinsic x := by
      have := (hins _ (List.mem_of_getElem? hc)).2
      intro x hx; simp [Inst.regOk, hx] at this
    refine Yields.bind (beginCall_inl fn _ hcal) fun r hr => ?_
    obtain ⟨tgt, rfl⟩ := hr
    dsimp only
    wsteps
    all_goals (intro f' hf'; cases hf')
  · rename_i t cw count align sd hc
    exact Yields.bind_any fun v => Yields.pure' (hpush v _ hc
      (fun h => by simp [Inst.resultTy, Ty.hasPtr] at h) fun _ => ⟨_, _, _, _, _, rfl⟩)
  · rename_i i hnc hna hi
    have hpo := hins _ (List.mem_of_getElem? hi)
    have hr : i.resultTy.hasPtr = false := by
      have h := hpo.1
      unfold Inst.ptrOk at h
      split at h
      · rename_i t cw o a d; exact absurd rfl (hna t cw o a d)
      · simpa using h
    refine Yields.bind_any fun x => ?_
    obtain ⟨ur, pz⟩ := x
    dsimp only
    refine Yields.bind (exec_noPtr hm hf hb hi hpo.2 (fun c h => hnc c h) hr hρ ur _ _ _)
      fun v hv => ?_
    refine Yields.bind_any fun _ => Yields.bind_any fun _ => Yields.bind_any fun _ =>
      Yields.pure' ?_
    exact hpush v i hi (fun _ => hv) (fun h => by rw [hv] at h; cases h)
  · rename_i hn
    have hret : ∀ ρ r, Yields (leave (H := GMem pick) fn ρ r) (RegsNext m fr) :=
      fun ρ r => (leave_ret fn ρ r).mono fun _ h f' hf' => by subst h; cases hf'
    split
    · rename_i j ht; exact hjump j (by simp [ht, Term.edges]) hn
    · rename_i c t e ht
      refine Yields.bind_any fun _ => Yields.bind_any fun _ => ?_
      split
      · exact hjump t (by simp [ht, Term.edges]) hn
      · exact hjump e (by simp [ht, Term.edges]) hn
    · rename_i w c dflt cases ht
      refine Yields.bind_any fun _ => Yields.bind_any fun cv => ?_
      refine hjump _ ?_ hn
      rw [ht]; simp only [Term.edges]
      cases hfd : cases.find? (·.1 == cv) with
      | none => simp
      | some p =>
        simp only [Option.map_some, Option.getD_some]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hfd, rfl⟩)
    · exact hret _ _
    · exact Yields.bind_any fun _ => Yields.bind_any fun _ => hret _ _
    · exact Yields.throw'
    · exact Yields.bind_any fun _ => Yields.bind_any fun _ => hret _ _
    · rename_i a targets ht
      have hjt : ∀ j ∈ targets, Yields (takeJump (H := GMem pick) fn fr fr.env [] [] j >>=
          fun x => pure (.inl x)) (RegsNext m fr) := fun j hj =>
        hjump j (by rw [ht]; simp only [Term.edges]; exact List.mem_map.mpr ⟨j, hj, rfl⟩) hn
      refine Yields.bind_any fun _ => Yields.bind_any fun p => ?_
      split
      · refine Yields.bind_any fun _ => ?_
        try dsimp only
        split
        · split
          · exact Yields.throw'
          · split
            · rename_i j hfind
              exact hjt j (List.mem_of_find?_eq_some hfind)
            · exact Yields.throw'
        · exact Yields.throw'
      · refine Yields.bind_any fun _ => ?_
        split
        · exact Yields.throw'
        · refine Yields.bind_any fun _ => ?_
          try dsimp only
          split
          · split
            · exact Yields.throw'
            · split
              · rename_i j hfind
                exact hjt j (List.mem_of_find?_eq_some hfind)
              · exact Yields.throw'
          · exact Yields.throw'
        · exact Yields.throw'
        · exact Yields.throw'
      · exact Yields.throw'
    · rename_i c normal unwind ht
      obtain ⟨-, hcal⟩ := hinv c normal unwind ht
      refine Yields.bind (beginCall_inl fn _ hcal) fun r hr => ?_
      obtain ⟨tgt, rfl⟩ := hr
      dsimp only
      wsteps
      all_goals (intro f' hf'; cases hf')


end Walk


/-! ## The step-level facts -/

section Steps
variable {pick : Pick} {m : Module} {f₀ : FnId}

/-- **A function frame's step within its function** (the register-pointer fact): the frame it
continues at is `NoPtrOk`, and every pointer in one of its registers was in that register before,
or is the result its `alloca` pushed. -/
theorem ctl_exec_regPtrs {i : Tid} {st : List CallFrame} {s : StG (GMem pick)} {fr : FnFrame}
    (hm : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true) (hsp : m.spawns = true)
    (hfr : fr.NoPtrOk m) :
    StepCtlN pick m i (.mach (.exec (.fn fr) st)) s fun nx =>
      ∀ fr', nx = .cont (.mach (.exec (.fn fr') st)) → fr'.NoPtrOk m ∧
        ∀ (l : Nat) (pp : PPtr), fr'.env[l]? = some (.ptr pp) →
          fr.env[l]? = some (.ptr pp) ∨
            ((∃ t cw o a d, InstAt m fr (.alloca t cw o a d)) ∧
              fr'.env = fr.env.push (.ptr pp)) :=
  stepCtlN_mach hsp rfl
    (P := fun y => ∀ f', y = .inl (.exec (.fn f') st) → RegsNext m fr (.inl (.fn f')))
    (fun _ => by
      rw [mstep_exec]
      refine Yields.map (fnStep_regs hm hp hfr) fun r hr f' hy => ?_
      rcases r with (f'' | e) | (r' | ⟨t, f'' | e⟩) <;> simp [execK] at hy
      subst hy; exact hr)
    fun nx h fr' hnx => by
      rcases h with ⟨s', rfl, hs'⟩ | ⟨r, hr, _⟩
      · cases hnx; exact hs' fr' rfl fr' rfl
      · rw [hnx] at hr; cases hr

/-- **The entry frame is `NoPtrOk`** when the arguments are pointer-free at the parameters'
pointer-free types. -/
theorem noPtrOk_entry (hm : m.wf = .ok ()) {f : FnId} {fn : Func} (hf : m.funcs[f]? = some fn)
    {fr : FnFrame} (hfn : fr.fn = f) (hb0 : fr.blk = 0) (hpc : fr.pc = 0)
    (hlen : fr.env.size = fn.ty.params.length)
    (hargs : ∀ (k : Nat) (v : Val) (t : Ty), fr.env[k]? = some v → fn.ty.params[k]? = some t →
      t.hasPtr = false → v.noPtr = true) :
    fr.NoPtrOk m := by
  have h := Module.wf_func hm hf
  simp only [Func.wf, Check.bind_eq_ok, Check.req_eq_ok, decide_eq_true_eq] at h
  obtain ⟨b, hb⟩ : ∃ b, fn.blocks[0]? = some b :=
    ⟨fn.blocks[0], Array.getElem?_eq_getElem h.2.2.2.1⟩
  obtain ⟨-, h0, -⟩ := Block.certOk_ok (Module.wf_block hm hf hb).cert
  obtain ⟨hidom, -, hparams⟩ := h0 rfl
  have hin : fn.inCtx 0 = #[] := by simp [Func.inCtx, Func.idomOf, hb, hidom]
  refine ⟨fn, b, hfn ▸ hf, hb0 ▸ hb, by rw [hpc]; exact Nat.zero_le _, ?_⟩
  rw [hpc, hb0, Block.ctx_zero, hin, hparams, Array.empty_append]
  exact ⟨by simp [hlen], fun lvl v t hv ht hpt => hargs lvl v t hv (by simpa using ht) hpt⟩

end Steps


/-! ## A return into a waiting frame -/

section Resume
variable {pick : Pick} {m : Module} {f₀ : FnId}

local macro "wsteps" : tactic => `(tactic| repeat' (first
  | exact Yields.throw'
  | exact V_throwIllFormed
  | exact V_unsupported
  | refine Yields.bind_any fun _ => ?_
  | refine Yields.pure' ?_
  | refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
  | refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
  | (dsimp only; done)
  | split))

mutual
theorem poisonInts_noPtr : (v : Val) → v.noPtr = true → v.poisonInts.noPtr = true
  | .int _ _, _ => by simp [Val.poisonInts, Val.noPtr]
  | .vec vs, h => by
    simp only [Val.poisonInts, Val.noPtr] at h ⊢; exact poisonIntsList_noPtr vs h
  | .agg vs, h => by
    simp only [Val.poisonInts, Val.noPtr] at h ⊢; exact poisonIntsList_noPtr vs h
  | .ptr _, h => by simp [Val.noPtr] at h
  | .byte _, h => by simp [Val.noPtr] at h
  | .unit, _ => by simp [Val.poisonInts, Val.noPtr]
theorem poisonIntsList_noPtr : (vs : List Val) → Val.noPtrList vs = true →
    Val.noPtrList (Val.poisonIntsList vs) = true
  | [], _ => by simp [Val.poisonIntsList, Val.noPtrList]
  | v :: vs, h => by
    simp only [Val.poisonIntsList, Val.noPtrList, Bool.and_eq_true] at h ⊢
    exact ⟨poisonInts_noPtr v h.1, poisonIntsList_noPtr vs h.2⟩
end

theorem applyPoison_noPtr [Who] (md : ValMd) (v : Val) (hv : v.noPtr = true) :
    Yields (md.applyPoison (H := GMem pick) v) fun w => w.noPtr = true := by
  unfold ValMd.applyPoison
  split
  · rename_i vs
    exact Yields.bind (M_mapM_noPtr _ (M_applyLeaf_noPtr md) vs (by simpa [Val.noPtr] using hv))
      fun ws hws => Yields.pure' (by simpa [Val.noPtr] using hws)
  · exact M_applyLeaf_noPtr md _ hv

theorem foldlM_noPtr {α : Type} (f : Val → α → MG (GMem pick) Val)
    (hf : ∀ v a, v.noPtr = true → Yields (f v a) fun w => w.noPtr = true) :
    ∀ (as : List α) (v : Val), v.noPtr = true → Yields (as.foldlM f v) fun w => w.noPtr = true
  | [], v, h => by simp only [List.foldlM_nil]; exact Yields.pure' h
  | a :: as, v, h => by
    simp only [List.foldlM_cons]
    exact Yields.bind (hf v a h) fun w hw => foldlM_noPtr f hf as w hw

theorem checkDeref_noPtr [Who] (what : String) (deref orNull : Nat) (v : Val)
    (as : List ParamAttrs) (pend : Bool) (hv : v.noPtr = true) :
    Yields (checkDeref (H := GMem pick) what deref orNull v as pend) fun w => w.noPtr = true := by
  unfold checkDeref
  dsimp only
  split
  · split
    · simp [Val.noPtr] at hv
    · simp [Val.noPtr] at hv
    · simp [Val.noPtr] at hv
    · exact V_throwIllFormed
  · exact Yields.pure' hv

theorem checkAttrsAll_noPtr [Who] (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool) (hv : v.noPtr = true) :
    Yields (checkAttrsAll (H := GMem pick) what as md v pend) fun w => w.noPtr = true := by
  unfold checkAttrsAll
  dsimp only
  refine Yields.bind_any fun _ => ?_
  refine Yields.bind (foldlM_noPtr _ (fun v a h => applyPoison_noPtr _ _
    (M_noFPClass_noPtr _ _ (by split <;> first | exact poisonInts_noPtr _ h | exact h))) as v hv)
    fun va hva => ?_
  refine Yields.bind (applyPoison_noPtr md va hva) fun vm hvm => ?_
  repeat' (first
    | exact checkDeref_noPtr _ _ _ _ _ _ hvm
    | exact Yields.throw'
    | refine Yields.bind_any fun _ => ?_
    | split)

theorem callResult_noPtr [Who] (c : Call) (callee : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate) (hv : v.noPtr = true) :
    Yields (callResult (H := GMem pick) c callee args v late) fun w => w.noPtr = true := by
  unfold callResult
  dsimp only
  repeat' (first
    | (refine Yields.bind (checkAttrsAll_noPtr _ _ _ _ _ hv) fun w hw => ?_
       wsteps
       all_goals exact hw)
    | exact Yields.throw'
    | refine Yields.bind_any fun _ => ?_
    | split)

/-- **No `invoke` in a module `PtrsFromAlloca`**: an `invoke`'s unwind target is a landing pad,
not the entry block, whose first parameter is the `{ ptr, i32 }` payload. -/
theorem no_invoke (hm : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true) {f : FnId} {fn : Func}
    {l : Label} {b : Block} (hf : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some b) :
    ∀ c n u, b.term ≠ .invoke c n u := by
  intro c n u ht
  have hterm := (Module.wf_block hm hf hb).term
  simp only [Term.wf, Check.bind_eq_ok, Check.allOk_eq_ok] at hterm
  have he : (⟨fn.endCtx l, [Ty.lpad], true, u⟩ : Edge) ∈ b.term.edges (fn.endCtx l) := by
    simp [ht, Term.edges]
  obtain ⟨t, ht', h0, -, htake, -⟩ := Edge.wf_ok (hterm.2.2 _ he)
  have hpar := (pfa_block hp hf ht').1 h0
  have hmem : Ty.lpad ∈ t.params := by
    have h1 : Ty.lpad ∈ t.params.take [Ty.lpad].length := by rw [htake]; simp
    exact List.mem_of_mem_take h1
  have := hpar _ hmem
  simp [Ty.lpad, Ty.hasPtr, Ty.hasPtrList] at this

/-- **A return into a frame waiting at its `call`** (`fnResume`). -/
theorem fnResume_regs [Who] (hm : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true) {fr : FnFrame}
    {r : Ret} (hw : ∃ fn b, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
      Env.NoPtrAt (b.ctx (fn.inCtx fr.blk) fr.pc) fr.env ∧
      ((b.insts[fr.pc]? = some (.call fr.site) ∧ fr.k = .inst) ∨
        (fr.pc = b.insts.length ∧ ∃ normal unwind, b.term = .invoke fr.site normal unwind ∧
          fr.k = .invoke normal unwind)))
    (hr : ∀ v, r = .ret v → v.noPtr = true) :
    Yields (fnResume (H := GMem pick) m fr r) fun y => ∀ f', y = .inl (.fn f') →
      f'.NoPtrOk m ∧ ∀ (l : Nat) (pp : PPtr), f'.env[l]? = some (.ptr pp) →
        fr.env[l]? = some (.ptr pp) := by
  obtain ⟨fn, b, hf, hb, hρ, hk⟩ := hw
  obtain ⟨hi, hk⟩ : b.insts[fr.pc]? = some (.call fr.site) ∧ fr.k = .inst := by
    rcases hk with h | ⟨-, n, u, ht, -⟩
    · exact h
    · exact absurd ht (no_invoke hm hp hf hb _ _ _)
  unfold fnResume
  refine Yields.bind_any fun _ => Yields.bind (func?_yields m fr.fn) fun fn' hf' => ?_
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  dsimp only
  refine Yields.ite' (fun _ => Yields.bind_any fun _ => ?_) (fun _ => ?_)
  all_goals
    split
    · rename_i v
      refine Yields.bind (callResult_noPtr _ _ _ _ _ (hr v rfl)) fun w hw => ?_
      rw [hk]
      refine Yields.pure' fun f' hf' => ?_
      cases hf'
      refine ⟨⟨fn, b, hf, hb, (List.getElem?_eq_some_iff.mp hi).1, ?_⟩, fun l q hq => ?_⟩
      · show Env.NoPtrAt (b.ctx (fn.inCtx fr.blk) (fr.pc + 1)) (fr.env.push w)
        rw [Block.ctx_succ hi]
        exact noPtrAt_push hρ fun _ => hw
      · rcases push_ptr_cases hq with h | h
        · exact h
        · rw [h] at hw; simp [Val.noPtr] at hw
    · rename_i e
      refine Yields.ite' (fun _ => Yields.bind_any fun _ => ?_) (fun _ => ?_)
      all_goals
        refine Yields.bind_any fun _ => ?_
        refine Yields.bind (padFor_yields fn fr.k e) fun pad hpad => Yields.bind_any fun _ => ?_
        split
        · rename_i j e'
          obtain ⟨n, hk'⟩ := hpad j e' rfl
          rw [hk] at hk'; cases hk'
        · wsteps
          all_goals (intro f' hf'; cases hf')

/-- **A value returned into a waiting frame** (the register-pointer fact at a return): the caller
resumes `NoPtrOk`, its registers' pointers those it had. -/
theorem ctl_resume_regPtrs {i : Tid} {st : List CallFrame} {s : StG (GMem pick)} {fr : FnFrame}
    {r : Ret} (hm : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true) (hsp : m.spawns = true)
    (hw : ∃ fn b, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
      Env.NoPtrAt (b.ctx (fn.inCtx fr.blk) fr.pc) fr.env ∧
      ((b.insts[fr.pc]? = some (.call fr.site) ∧ fr.k = .inst) ∨
        (fr.pc = b.insts.length ∧ ∃ normal unwind, b.term = .invoke fr.site normal unwind ∧
          fr.k = .invoke normal unwind)))
    (hr : ∀ v, r = .ret v → v.noPtr = true) :
    StepCtlN pick m i (.mach (.ret r (.fn fr :: st))) s fun nx =>
      ∀ fr', nx = .cont (.mach (.exec (.fn fr') st)) → fr'.NoPtrOk m ∧
        ∀ (l : Nat) (pp : PPtr), fr'.env[l]? = some (.ptr pp) →
          fr.env[l]? = some (.ptr pp) :=
  stepCtlN_mach hsp rfl
    (P := fun x => ∀ f', x = .inl (.exec (.fn f') st) → f'.NoPtrOk m ∧
      ∀ (l : Nat) (pp : PPtr), f'.env[l]? = some (.ptr pp) → fr.env[l]? = some (.ptr pp))
    (fun _ => by
      rw [mstep_ret_cons]
      refine Yields.map (fnResume_regs hm hp hw hr) fun y hy f' hx => ?_
      rcases y with y | y <;> simp [retK] at hx
      subst hx; exact hy _ rfl)
    fun nx h fr' hnx => by
      rcases h with ⟨s', rfl, hs'⟩ | ⟨r, hr', _⟩
      · cases hnx; exact hs' fr' rfl
      · rw [hnx] at hr'; cases hr'

end Resume


/-! ## The block an `alloca` makes -/

section S1
set_option linter.unusedSectionVars false
variable {pick : Pick} {m : Module}

/-- A state-free precondition is kept by every computation. -/
theorem S1_keep {ε σ E α : Type} (c : Prop) {x : SemM ε σ E α} :
    HT (fun _ : σ => c) x (fun _ _ => c) :=
  fun _ _ _ _ _ h _ => h

/-- **`alloca`'s request over the guessing heap**: a block of the thread, at an index from the
thread's count at the request's start on. -/
theorem S1_ht_access_alloca [Who] (N size al : Nat) (sd : Bool) (c : Nat) :
    HT (fun s : StG (GMem pick) => s.mem.mem.nblk = N)
      (LHeap.access ‹Who› (.alloca size al sd c))
      (fun p _ => p.blk.thread = Concurrency.Tid.enc Who.tid ∧ N ≤ p.blk.index) := by
  rw [access_gmem]
  have hacc : gAccess pick (CReq.alloca size al sd c) = gAlloc pick (CReq.alloca size al sd c) :=
    rfl
  unfold gOrdered gRoots
  rw [hacc]
  refine HT.bind (Q := fun p _ => p.blk.thread = Concurrency.Tid.enc Who.tid ∧ N ≤ p.blk.index)
    ?_ fun v => ?_
  · refine HT.bind (ht_gGrp (pick := pick) _) fun g₀ => ?_
    refine HT.bind (Q := fun p _ => p.blk.thread = Concurrency.Tid.enc Who.tid ∧ N ≤ p.blk.index)
      ?_ fun p => ?_
    · unfold gAlloc kAccess
      refine HT.bind
        (Q := fun p _ => p.blk.thread = Concurrency.Tid.enc Who.tid ∧ N ≤ p.blk.index) ?_
        fun q => ?_
      · unfold liftG
        refine HT.get_bind fun s hs => ?_
        cases hg : (gOwn (pick := pick) (CReq.alloca size al sd c) s.mem.mem) with
        | error e =>
          simp only [IR.liftExcept]
          exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
        | ok pg =>
          obtain ⟨p, g⟩ := pg
          have hb := GThread.alloca_blk (show s.mem.mem.alloca size al sd c = .ok (p, g) from hg)
          simp only [IR.liftExcept, pure_bind]
          refine HT.bind HT.modify' fun _ => HT.pure' fun _ _ => ⟨hb.2.1, ?_⟩
          have := hb.2.2.1
          omega
      · exact HT.bind (S1_keep _) fun _ => HT.pure' fun _ h => h
    · exact HT.bind (S1_keep _) fun _ => HT.bind (S1_keep _) fun _ => HT.pure' fun _ h => h
  · exact HT.bind (S1_keep _) fun _ => HT.pure' fun _ h => h

/-- `stackWrite` keeps the thread's count of blocks. -/
theorem S1_ht_stackWrite [Who] (N : Nat) (f : Stack → Except Outcome Stack) :
    HT (fun s : StG (GMem pick) => s.mem.mem.nblk = N) (stackWrite (H := GMem pick) f)
      (fun _ s => s.mem.mem.nblk = N) := by
  unfold stackWrite
  refine HT.get_bind fun s hs => ?_
  simp only [IR.liftExcept]
  split
  all_goals first
    | exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
    | (simp only [pure_bind]
       exact HT.mono' HT.modify' fun _ _ ⟨s0, h0, e⟩ => by subst e; exact h0.1)

/-- A throw of an outcome ends in no value. -/
theorem S1_ht_throwThe {α : Type} {P : StG (GMem pick) → Prop} {Q : α → StG (GMem pick) → Prop}
    (e : Outcome) : HT P (throwThe Outcome e : MG (GMem pick) α) Q :=
  fun _ _ _ _ _ _ hr => by cases hr

/-- **`allocaStep`** over the guessing heap, its count a register or an integer literal: the
pointer of a block of the thread, at an index from the count at the step's start on. -/
theorem S1_ht_allocaStep [Who] (N : Nat) {cfg : SemCfg} {ρ : Env} {st sd : Bool} {t : Ty}
    {cw : Nat} {o : Opd} {al : Nat}
    (ho : (∃ l, o = Opd.loc l) ∨ ∃ w k, o = .const (.int w k)) :
    HT (fun s : StG (GMem pick) => s.mem.mem.nblk = N)
      (allocaStep (H := GMem pick) cfg ρ st sd t cw o al)
      (fun v _ => ∃ q : Ptr, v = .ptr (.val q) ∧ q.blk.thread = Concurrency.Tid.enc Who.tid ∧
        N ≤ q.blk.index) := by
  have hev : HT (fun s : StG (GMem pick) => s.mem.mem.nblk = N) (o.eval (H := GMem pick) ρ)
      (fun _ s => s.mem.mem.nblk = N) := by
    rcases ho with ⟨l, rfl⟩ | ⟨w, k, rfl⟩
    · simp only [Opd.eval]
      split
      · exact HT.pure' fun _ h => h
      · exact S1_ht_throwThe _
    · rw [Opd.eval_const, Const.eval_int]
      exact HT.pure' fun _ h => h
  unfold allocaStep
  refine HT.bind hev fun v => ?_
  refine HT.bind (Q := fun _ (s : StG (GMem pick)) => s.mem.mem.nblk = N) ?_ fun pv => ?_
  · unfold Val.asInt
    split
    · split
      · exact HT.pure' fun _ h => h
      · exact S1_ht_throwThe _
    · exact S1_ht_throwThe _
  refine HT.bind (Q := fun _ (s : StG (GMem pick)) => s.mem.mem.nblk = N) ?_ fun n => ?_
  · unfold PVal.getDefined
    split
    · exact HT.pure' fun _ h => h
    · exact S1_ht_throwThe _
  ht_zeta
  ht_zeta
  refine HT.ite' (fun _ => ?_) (fun _ => ?_)
  · refine HT.bind (Q := fun _ _ => False) ?_ fun _ => HT.of_false
    unfold ub
    exact HT.throw'
  dsimp only
  refine HT.bind (ht_chooseInt_mem (fun g => g.mem.nblk = N)) fun c => ?_
  refine HT.bind (S1_ht_stackWrite N _) fun _ => ?_
  refine HT.bind (S1_ht_access_alloca N _ _ _ _) fun p => ?_
  exact HT.pure' fun _ h => ⟨p, rfl, h⟩

/-- **The frame's next state after its `alloca`**: the next instruction, the pointer `q` pushed, a
block of thread `T` at an index from `N` on. -/
def S1_R (fr : FnFrame) (st : List CallFrame) (T N : Nat) (y : MState CallTarget CallFrame Ret) :
    Prop :=
  ∃ q : Ptr, y = .exec (.fn { fr with pc := fr.pc + 1, env := fr.env.push (.ptr (.val q)) }) st ∧
    q.blk.thread = T ∧ N ≤ q.blk.index

theorem S1_ht_fnStep [Who] (N : Nat) {fr : FnFrame} {t : Ty} {cw : Nat} {o : Opd} {a : Nat}
    {d : Bool} (ho : (∃ l, o = Opd.loc l) ∨ ∃ w k, o = .const (.int w k))
    (hi : InstAt m fr (.alloca t cw o a d)) :
    HT (fun s : StG (GMem pick) => s.mem.mem.nblk = N) (fnStep (H := GMem pick) {} m fr)
      (fun r _ => ∃ q : Ptr,
        r = .inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push (.ptr (.val q)) }) ∧
        q.blk.thread = Concurrency.Tid.enc Who.tid ∧ N ≤ q.blk.index) := by
  obtain ⟨fn, bk, hf, hb, hn⟩ := hi
  have h1 : (m.func? fr.fn : MG (GMem pick) Func) = pure fn := by simp only [Module.func?, hf]
  have h2 : (fn.block? fr.blk : MG (GMem pick) Block) = pure bk := by simp only [Func.block?, hb]
  unfold fnStep
  rw [h1, pure_bind, h2, pure_bind]
  simp only [hn]
  refine HT.bind (S1_ht_allocaStep N ho) fun v => ?_
  exact HT.pure' fun _ ⟨q, hq, h⟩ => ⟨q, by rw [hq], h⟩

theorem S1_ht_mstep [Who] (N : Nat) {fr : FnFrame} {st : List CallFrame} {t : Ty} {cw : Nat}
    {o : Opd} {a : Nat} {d : Bool} (ho : (∃ l, o = Opd.loc l) ∨ ∃ w k, o = .const (.int w k))
    (hi : InstAt m fr (.alloca t cw o a d)) :
    HT (fun s : StG (GMem pick) => s.mem.mem.nblk = N)
      (mstep (sem (H := GMem pick) {} m) (.exec (.fn fr) st))
      (fun x _ => ∃ y, x = .inl y ∧ S1_R fr st (Concurrency.Tid.enc Who.tid) N y) := by
  rw [mstep_exec, map_eq_pure_bind]
  refine HT.bind (S1_ht_fnStep N ho hi) fun r => HT.pure' fun _ ⟨q, hq, h⟩ => ?_
  subst hq
  exact ⟨_, rfl, q, rfl, h⟩

local macro "rets_steps" : tactic => `(tactic| repeat' (first
  | exact Rets.throw _
  | refine Rets.bind fun _ => ?_
  | refine Rets.pure ?_
  | split
  | dsimp only))

theorem S1_ht_machStep [Who] {i : Tid} {ms : MState CallTarget CallFrame Ret}
    {A : StG (GMem pick) → Prop} {R : MState CallTarget CallFrame Ret ⊕ Ret → Prop}
    (h : HT A (mstep (sem (H := GMem pick) {} m) ms) (fun x _ => R x)) :
    HT A (machStep (H := GMem pick) {} m i ms) (fun x _ => R x) := by
  unfold machStep
  refine HT.get_bind fun s₀ _ => ?_
  refine HT.bind (HT.pre h fun _ hp => hp.1) fun x => ?_
  refine HT.of_rets_pre fun hx => ?_
  rets_steps
  all_goals exact hx

theorem S1_ht_tstepT [Who] {i : Tid} {fr : FnFrame} {st : List CallFrame}
    {A : StG (GMem pick) → Prop} (hA : ∀ s, A s → A (StG.enterThread i.enc s))
    {R : MState CallTarget CallFrame Ret → Prop}
    (h : HT A (mstep (sem (H := GMem pick) {} m) (.exec (.fn fr) st))
      (fun x _ => ∃ y, x = .inl y ∧ R y)) :
    HT A (tstepT (H := GMem pick) {} m i (.mach (.exec (.fn fr) st)))
      (fun nx _ => ∃ y, nx = .cont (.mach y) ∧ R y) := by
  unfold tstepT
  refine HT.bind (HT.mono' HT.modify' fun _ _ ⟨s0, h0, e⟩ => by subst e; exact hA _ h0)
    fun _ => ?_
  dsimp only
  rw [show threadCallAt? m (.exec (.fn fr) st) = none from rfl]
  dsimp only
  refine HT.bind (S1_ht_machStep h) fun x => ?_
  rcases x with s' | r
  · exact HT.pure' fun _ ⟨y, hy, hR⟩ => ⟨y, by cases hy; rfl, hR⟩
  · exact HT.pre (P' := fun _ => False) HT.of_false fun _ ⟨_, hy, _⟩ => nomatch hy

/-- **The block an `alloca` makes in a thread step is the thread's**, at an index from the
thread's count of blocks at the step's start on; the count a register or an integer literal. -/
theorem ctl_exec_alloca_blk {i : Tid} {st : List CallFrame} {s : StG (GMem pick)} {fr : FnFrame}
    (hsp : m.spawns = true) {t : Ty} {cw : Nat} {o : Opd} {a : Nat} {d : Bool}
    (ho : (∃ l, o = Opd.loc l) ∨ ∃ w k, o = .const (.int w k))
    (hi : InstAt m fr (.alloca t cw o a d)) :
    StepCtl pick m i (.mach (.exec (.fn fr) st)) s fun nx _ =>
      ∀ (fr' : FnFrame) (q : Ptr), nx = .cont (.mach (.exec (.fn fr') st)) →
        fr'.env = fr.env.push (.ptr (.val q)) →
        q.blk.thread = Concurrency.Tid.enc i ∧ s.mem.mem.nblk ≤ q.blk.index := by
  intro o' x l nx s₁ hr
  rw [pg_step hsp] at hr
  letI : Who := Who.ofTid i
  have h := HT.bind
    (S1_ht_tstepT (m := m) (i := i)
      (A := fun s' : StG (GMem pick) => s'.mem.mem.nblk = s.mem.mem.nblk)
      (fun _ h => h) (S1_ht_mstep s.mem.mem.nblk ho hi))
    (fun a => ht_raiseDeferred (pick := pick)
      (Q := fun nx _ => ∃ y, nx = .cont (.mach y) ∧
        S1_R fr st (Concurrency.Tid.enc i) s.mem.mem.nblk y) a)
    o' ((Pg pick m).L.set x s) l nx s₁ rfl hr
  intro fr' q hnx henv
  obtain ⟨y, hy, q', hq', h1, h2⟩ := h
  subst hnx hq'
  cases hy
  have hb := congrArg Array.back? henv
  simp only [Array.back?_push, Option.some.injEq, Val.ptr.injEq, PPtr.val.injEq] at hb
  subst hb
  exact ⟨h1, h2⟩

end S1


/-! ## The register-pointer fact with the `alloca` bound -/

section Bound
variable {pick : Pick} {m : Module} {f₀ : FnId}

/-- Under `PtrsFromAlloca`, an `alloca`'s count is a register or an integer literal. -/
theorem alloca_count_ok (hp : m.PtrsFromAlloca f₀ = true) {fr : FnFrame} {t : Ty} {cw : Nat}
    {o : Opd} {a : Nat} {d : Bool} (hi : InstAt m fr (.alloca t cw o a d)) :
    (∃ l, o = Opd.loc l) ∨ ∃ w k, o = .const (.int w k) := by
  obtain ⟨fn, bk, hfn, hb, hi'⟩ := hi
  have hok := ((pfa_block hp hfn hb).2.1 _ (List.mem_of_getElem? hi')).2
  cases o with
  | loc l => exact .inl ⟨l, rfl⟩
  | const c =>
    cases c with
    | int w k => exact .inr ⟨w, k, rfl⟩
    | _ => simp [Inst.regOk, Opd.countOk] at hok

/-- **The block an `alloca` makes**, as the pushed register: the thread's, at an index from the
thread's block count at the step's start on (`ctl_exec_alloca_blk`, its pointer named). -/
theorem ctl_exec_alloca_blk' {i : Tid} {st : List CallFrame} {s : StG (GMem pick)} {fr : FnFrame}
    (hsp : m.spawns = true) {t : Ty} {cw : Nat} {o : Opd} {a : Nat} {d : Bool}
    (ho : (∃ l, o = Opd.loc l) ∨ ∃ w k, o = .const (.int w k))
    (hi : InstAt m fr (.alloca t cw o a d)) :
    StepCtl pick m i (.mach (.exec (.fn fr) st)) s fun nx _ =>
      ∀ fr' : FnFrame, nx = .cont (.mach (.exec (.fn fr') st)) → ∃ q : Ptr,
        fr'.env = fr.env.push (.ptr (.val q)) ∧
        q.blk.thread = Concurrency.Tid.enc i ∧ s.mem.mem.nblk ≤ q.blk.index := by
  intro o' x l nx s₁ hr
  rw [pg_step hsp] at hr
  letI : Who := Who.ofTid i
  have h := HT.bind
    (S1_ht_tstepT (m := m) (i := i)
      (A := fun s' : StG (GMem pick) => s'.mem.mem.nblk = s.mem.mem.nblk)
      (fun _ h => h) (S1_ht_mstep s.mem.mem.nblk ho hi))
    (fun a => ht_raiseDeferred (pick := pick)
      (Q := fun nx _ => ∃ y, nx = .cont (.mach y) ∧
        S1_R fr st (Concurrency.Tid.enc i) s.mem.mem.nblk y) a)
    o' ((Pg pick m).L.set x s) l nx s₁ rfl hr
  intro fr' hnx
  obtain ⟨y, hy, q', hq', h1, h2⟩ := h
  subst hnx hq'
  cases hy
  exact ⟨q', rfl, h1, h2⟩

/-- **A function frame's step within its function, with the `alloca` bound** (the
register-pointer fact in full): the frame it continues at is `NoPtrOk`, and every pointer value in
one of its registers was in that register before, or is the block its `alloca` just made: the
thread's, at an index from the thread's block count at the step's start on. -/
theorem ctl_exec_regPtrsB {i : Tid} {st : List CallFrame} {s : StG (GMem pick)} {fr : FnFrame}
    (hm : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true) (hsp : m.spawns = true)
    (hfr : fr.NoPtrOk m) :
    StepCtl pick m i (.mach (.exec (.fn fr) st)) s fun nx _ =>
      ∀ fr', nx = .cont (.mach (.exec (.fn fr') st)) → fr'.NoPtrOk m ∧
        ∀ (l : Nat) (pp : PPtr), fr'.env[l]? = some (.ptr pp) →
          fr.env[l]? = some (.ptr pp) ∨
            ((∃ t cw o a d, InstAt m fr (.alloca t cw o a d)) ∧ ∃ q, pp = .val q ∧
              q.blk.thread = Concurrency.Tid.enc i ∧ s.mem.mem.nblk ≤ q.blk.index) := by
  intro o' x l nx s₁ hr fr' hnx
  obtain ⟨hok, hpp⟩ := ctl_exec_regPtrs (s := s) hm hp hsp hfr o' x l nx s₁ hr fr' hnx
  refine ⟨hok, fun k pp h => ?_⟩
  rcases hpp k pp h with h1 | ⟨⟨t, cw, o, a, d, hi⟩, henv⟩
  · exact .inl h1
  · obtain ⟨q, hq, h1, h2⟩ :=
      ctl_exec_alloca_blk' hsp (alloca_count_ok hp hi) hi o' x l nx s₁ hr fr' hnx
    rw [hq] at henv
    have hb := congrArg Array.back? henv
    simp only [Array.back?_push, Option.some.injEq, Val.ptr.injEq] at hb
    exact .inr ⟨⟨t, cw, o, a, d, hi⟩, q, hb.symm, h1, h2⟩

end Bound

/-! ## Calls and returns -/

section S2
variable {pick : Pick} {m : Module} {f₀ : FnId}

local macro "wsteps" : tactic => `(tactic| repeat' (first
  | exact Yields.throw'
  | exact V_throwIllFormed
  | exact V_unsupported
  | refine Yields.bind_any fun _ => ?_
  | refine Yields.pure' ?_
  | refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
  | refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
  | (dsimp only; done)
  | split))

/-! ## Generic facts -/

theorem S2_and {ε σ E α : Type} {x : SemM ε σ E α} {P Q : α → Prop} (h1 : Yields x P)
    (h2 : Yields x Q) : Yields x fun a => P a ∧ Q a :=
  fun o s l a s' hr => ⟨h1 o s l a s' hr, h2 o s l a s' hr⟩

theorem S2_imp {ε σ E α : Type} {x : SemM ε σ E α} {P : α → Prop} {c : Prop} (h : c → Yields x P) :
    Yields x fun a => c → P a :=
  fun o s l a s' hr hc => h hc o s l a s' hr

/-- Two lists related pointwise. -/
inductive S2_All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : S2_All2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → S2_All2 R as bs →
      S2_All2 R (a :: as) (b :: bs)

theorem S2_all2_len {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : S2_All2 R l l') : l.length = l'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem S2_all2_idx {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : S2_All2 R l l') : ∀ (k : Nat) b, l'[k]? = some b → ∃ a, l[k]? = some a ∧ R a b := by
  induction h with
  | nil => intro k b hb; simp at hb
  | cons hab _ ih =>
    intro k b hb
    cases k with
    | zero => simp at hb; subst hb; exact ⟨_, by simp, hab⟩
    | succ k => simp at hb; simpa using ih k b hb

theorem S2_all2_comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (hRST : ∀ a b c, R a b → S b c → T a c) {l₁ : List α} {l₂ : List β} {l₃ : List γ}
    (h₁ : S2_All2 R l₁ l₂) (h₂ : S2_All2 S l₂ l₃) : S2_All2 T l₁ l₃ := by
  induction h₁ generalizing l₃ with
  | nil => cases h₂; exact .nil
  | cons hab _ ih =>
    cases h₂ with
    | cons hbc t => exact .cons (hRST _ _ _ hab hbc) (ih t)

theorem S2_all2_refl {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) : ∀ l : List α, S2_All2 R l l
  | [] => .nil
  | a :: l => .cons (h a) (S2_all2_refl h l)

theorem S2_all2_mem_right {α β : Type} {R : α → β → Prop} {P : β → Prop}
    (hP : ∀ a b, R a b → P b) {l : List α} {l' : List β} (h : S2_All2 R l l') :
    ∀ b ∈ l', P b := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hP _ _ hab
    · exact ih b hb

theorem S2_all2_zip {α β γ : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List γ} {ws : List β},
    l.length ≤ l'.length → S2_All2 (fun (p : α × γ) w => R p.1 w) (l.zip l') ws → S2_All2 R l ws
  | [], _, _, _, h => by simp only [List.zip_nil_left] at h; cases h; exact .nil
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _, hl, h => by
    simp only [List.zip_cons_cons] at h
    cases h with
    | cons hab t => exact .cons hab (S2_all2_zip (by simp at hl; omega) t)

theorem S2_mapM_all2 {α β : Type} {f : α → MG (GMem pick) β} {R : α → β → Prop} :
    ∀ {l : List α}, (∀ x ∈ l, Yields (f x) (R x)) → Yields (l.mapM f) (S2_All2 R l)
  | [], _ => by simp only [List.mapM_nil]; exact Yields.pure' .nil
  | x :: l, h => by
    rw [List.mapM_cons]
    refine Yields.bind (h x (by simp)) fun y hy => ?_
    refine Yields.bind (S2_mapM_all2 fun z hz => h z (by simp [hz])) fun ys hys => ?_
    exact Yields.pure' (.cons hy hys)

/-! ## Values derived by the boundary checks -/

theorem S2_derived_trans {a b c : PPtr} (h1 : a.Derived b) (h2 : b.Derived c) : a.Derived c := by
  rcases h2 with rfl | rfl | ⟨q₀, q, rfl, rfl, hq⟩
  · exact .inl rfl
  · exact h1
  · rcases h1 with h | h | ⟨q₁, q₂, rfl, h', hq'⟩
    · cases h
    · subst h; exact .inr (.inr ⟨q₀, q, rfl, rfl, hq⟩)
    · cases h'; exact .inr (.inr ⟨q₁, q, rfl, rfl, hq.trans hq'⟩)

/-- `w` is a pointer only where `v` is one, and then a pointer derived from `v`'s. -/
def S2_VD (v w : Val) : Prop := ∀ pp', w = .ptr pp' → ∃ pp, v = .ptr pp ∧ pp.Derived pp'

theorem S2_VD_refl (v : Val) : S2_VD v v := fun pp' h => ⟨pp', h, .inr (.inl rfl)⟩

theorem S2_VD_trans {u v w : Val} (h1 : S2_VD u v) (h2 : S2_VD v w) : S2_VD u w := by
  intro pp' hw
  obtain ⟨pp, rfl, hd⟩ := h2 pp' hw
  obtain ⟨pp₀, rfl, hd₀⟩ := h1 pp rfl
  exact ⟨pp₀, rfl, S2_derived_trans hd₀ hd⟩

/-- A boundary check's value: pointer-free where the input was, its pointer derived. -/
def S2_Kp (v w : Val) : Prop := (v.noPtr = true → w.noPtr = true) ∧ S2_VD v w

theorem S2_Kp_refl (v : Val) : S2_Kp v v := ⟨id, S2_VD_refl v⟩

theorem S2_Kp_trans {u v w : Val} (h1 : S2_Kp u v) (h2 : S2_Kp v w) : S2_Kp u w :=
  ⟨fun h => h2.1 (h1.1 h), S2_VD_trans h1.2 h2.2⟩

theorem S2_noFPClassLeaf_vd (f : FTy) (mask : BitVec 10) (v : Val) :
    S2_VD v (noFPClassLeaf f mask v) := by
  intro pp h
  unfold noFPClassLeaf at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · exact ⟨pp, h, .inr (.inl rfl)⟩

theorem S2_noFPClass_vd (c : Option (FTy × BitVec 10)) (v : Val) : S2_VD v (Val.noFPClass c v) := by
  intro pp h
  unfold Val.noFPClass at h
  split at h
  · exact ⟨pp, h, .inr (.inl rfl)⟩
  · cases h
  · exact S2_noFPClassLeaf_vd _ _ _ pp h

theorem S2_poisonInts_vd (v : Val) : S2_VD v v.poisonInts := by
  intro pp h
  cases v <;> simp [Val.poisonInts] at h
  subst h; exact ⟨_, rfl, .inr (.inl rfl)⟩

theorem S2_pre_kp (a : ParamAttrs) (v : Val) :
    S2_Kp v (Val.noFPClass a.nofpclass (if a.rangeEmpty then v.poisonInts else v)) := by
  split
  · exact ⟨fun hv => M_noFPClass_noPtr _ _ (poisonInts_noPtr _ hv),
      S2_VD_trans (S2_poisonInts_vd v) (S2_noFPClass_vd _ _)⟩
  · exact ⟨fun hv => M_noFPClass_noPtr _ _ hv, S2_noFPClass_vd _ _⟩

theorem S2_applyLeaf_vd [Who] (md : ValMd) (v : Val) :
    Yields (md.applyLeaf (H := GMem pick) v) (S2_VD v) := by
  unfold ValMd.applyLeaf
  wsteps
  all_goals first
    | exact S2_VD_refl _
    | (intro pp' h; cases h <;> exact ⟨_, rfl, .inl rfl⟩)

theorem S2_applyPoison_vd [Who] (md : ValMd) (v : Val) :
    Yields (md.applyPoison (H := GMem pick) v) (S2_VD v) := by
  unfold ValMd.applyPoison
  split
  · exact Yields.bind_any fun _ => Yields.pure' fun pp h => by cases h
  · exact S2_applyLeaf_vd md _

theorem S2_applyPoison_kp [Who] (md : ValMd) (v : Val) :
    Yields (md.applyPoison (H := GMem pick) v) (S2_Kp v) :=
  S2_and (S2_imp fun h => applyPoison_noPtr md v h) (S2_applyPoison_vd md v)

theorem S2_checkAttrs_kp [Who] (what : String) (a : ParamAttrs) (v : Val) :
    Yields (checkAttrs (H := GMem pick) what a v) (S2_Kp v) := by
  unfold checkAttrs
  dsimp only
  repeat' (first
    | exact Yields.throw'
    | exact V_throwIllFormed
    | exact V_unsupported
    | (refine Yields.bind (S2_applyPoison_kp _ _) fun w hw => ?_
       have hw' := S2_Kp_trans (S2_pre_kp a v) hw
       wsteps
       all_goals exact hw')
    | refine Yields.bind_any fun _ => ?_
    | split)

theorem S2_foldlM_vd {α : Type} (f : Val → α → MG (GMem pick) Val)
    (hf : ∀ v a, Yields (f v a) (S2_VD v)) :
    ∀ (as : List α) (v : Val), Yields (as.foldlM f v) (S2_VD v)
  | [], v => by simp only [List.foldlM_nil]; exact Yields.pure' (S2_VD_refl v)
  | a :: as, v => by
    simp only [List.foldlM_cons]
    exact Yields.bind (hf v a) fun w hw => (S2_foldlM_vd f hf as w).mono fun _ h => S2_VD_trans hw h

theorem S2_checkDeref_eq [Who] (what : String) (deref orNull : Nat) (v : Val)
    (as : List ParamAttrs) (pend : Bool) :
    Yields (checkDeref (H := GMem pick) what deref orNull v as pend) (· = v) := by
  unfold checkDeref
  dsimp only
  wsteps
  all_goals rfl

theorem S2_checkAttrsAll_kp [Who] (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool) :
    Yields (checkAttrsAll (H := GMem pick) what as md v pend) (S2_Kp v) := by
  refine S2_and (S2_imp fun h => checkAttrsAll_noPtr what as md v pend h) ?_
  unfold checkAttrsAll
  dsimp only
  refine Yields.bind_any fun _ => ?_
  refine Yields.bind (S2_foldlM_vd _ (fun v a => (S2_applyPoison_vd _ _).mono fun w hw =>
    S2_VD_trans (S2_pre_kp a v).2 hw) as v) fun va hva => ?_
  refine Yields.bind (S2_applyPoison_vd md va) fun vm hvm => ?_
  repeat' (first
    | exact (S2_checkDeref_eq _ _ _ _ _ _).mono fun w hw => by subst hw; exact S2_VD_trans hva hvm
    | exact Yields.throw'
    | refine Yields.bind_any fun _ => ?_
    | split)

/-! ## Target 1: a `ret` of a pointer-free return type -/

/-- A result that is not a frame's end or a call's start: nothing to show. -/
local macro "irr" : tactic => `(tactic| first
  | exact Yields.throw'
  | exact Yields.pure' fun _ h => by cases h
  | exact Yields.bind_any fun _ => Yields.pure' fun _ h => by cases h
  | (split <;> exact Yields.bind_any fun _ => Yields.pure' fun _ h => by cases h))

/-- The branches of `fnStep`'s terminator that end in a jump or a refusal (`indirectbr`). -/
local macro "ibr" : tactic => `(tactic|
  (refine Yields.bind_any fun _ => Yields.bind_any fun _ => ?_
   split
   · refine Yields.bind_any fun _ => ?_
     try dsimp only
     split
     · split
       · exact Yields.throw'
       · split
         · irr
         · exact Yields.throw'
     · exact Yields.throw'
   · refine Yields.bind_any fun _ => ?_
     split
     · exact Yields.throw'
     · refine Yields.bind_any fun _ => ?_
       try dsimp only
       split
       · split
         · exact Yields.throw'
         · split
           · irr
           · exact Yields.throw'
       · exact Yields.throw'
     · exact Yields.throw'
     · exact Yields.throw'
   · exact Yields.throw'))

theorem S2_fnStep_ret [Who] (hm : m.wf = .ok ()) {fr : FnFrame} (hfr : fr.NoPtrOk m) :
    Yields (fnStep (H := GMem pick) {} m fr) fun r => ∀ v, r = .inr (.inl (.ret v)) →
      ∀ fn, m.funcs[fr.fn]? = some fn → fn.ty.ret.hasPtr = false → v.noPtr = true := by
  obtain ⟨fn, b, hf, hb, hpc, hρ⟩ := hfr
  have h1 : (m.func? fr.fn : MG (GMem pick) Func) = pure fn := by simp only [Module.func?, hf]
  have h2 : (fn.block? fr.blk : MG (GMem pick) Block) = pure b := by simp only [Func.block?, hb]
  have hret : ∀ ρ r, (∀ v, r = .ret v → fn.ty.ret.hasPtr = false → v.noPtr = true) →
      Yields (leave (H := GMem pick) fn ρ r) fun r' => ∀ v, r' = .inr (.inl (.ret v)) →
        ∀ fn', m.funcs[fr.fn]? = some fn' → fn'.ty.ret.hasPtr = false → v.noPtr = true :=
    fun ρ r hr => (leave_ret fn ρ r).mono fun _ h v hv fn' hf' => by
      subst h; cases hv; rw [hf] at hf'; cases hf'; exact hr v rfl
  unfold fnStep
  rw [h1, pure_bind, h2, pure_bind]
  split
  · refine Yields.bind_any fun r => ?_
    split
    · irr
    · dsimp only
      wsteps
      all_goals (intro v hv; cases hv)
  · irr
  · refine Yields.bind_any fun x => ?_
    obtain ⟨ur, pz⟩ := x
    dsimp only
    exact Yields.bind_any fun _ => Yields.bind_any fun _ => Yields.bind_any fun _ =>
      Yields.bind_any fun _ => Yields.pure' fun _ h => by cases h
  · rename_i hn
    have hpc' : fr.pc = b.insts.length := by
      have := List.getElem?_eq_none_iff.mp hn; omega
    have hρe : Env.NoPtrAt (fn.endCtx fr.blk) fr.env := by
      rw [Func.endCtx_eq_ctx hb, ← hpc']; exact hρ
    split
    · irr
    · refine Yields.bind_any fun _ => Yields.bind_any fun _ => ?_; irr
    · refine Yields.bind_any fun _ => Yields.bind_any fun _ => ?_; irr
    · exact hret _ _ fun v hv _ => by cases hv; simp [Val.noPtr]
    · rename_i o ht
      have hty : Opd.HasTy m (fn.endCtx fr.blk) o fn.ty.ret :=
        term_opds_typed hm hf hb (o, fn.ty.ret) (by simp [ht, Term.opdTys])
      refine Yields.bind (S2_imp fun h => opd_noPtr hρe hty h) fun x hx => ?_
      refine Yields.bind (S2_checkAttrs_kp _ _ _) fun w hw => ?_
      exact hret _ _ fun v hv hr => by cases hv; exact hw.1 (hx hr)
    · exact Yields.throw'
    · exact Yields.bind_any fun _ => Yields.bind_any fun _ => hret _ _ fun v hv _ => by cases hv
    · ibr
    · refine Yields.bind_any fun r => ?_
      split
      · irr
      · exact Yields.bind_any fun _ => Yields.pure' fun _ h => by cases h

/-- **A `ret` of a function whose return type holds no pointer returns a pointer-free value.** -/
theorem ctl_exec_ret_noPtr {i : Tid} {st : List CallFrame} {s : StG (GMem pick)} {fr : FnFrame}
    (hm : m.wf = .ok ()) (hsp : m.spawns = true) (hfr : fr.NoPtrOk m) :
    StepCtlN pick m i (.mach (.exec (.fn fr) st)) s fun nx =>
      ∀ v, nx = .cont (.mach (.ret (.ret v) st)) → ∀ fn, m.funcs[fr.fn]? = some fn →
        fn.ty.ret.hasPtr = false → v.noPtr = true :=
  stepCtlN_mach hsp rfl
    (P := fun y => ∀ v, y = .inl (.ret (.ret v) st) → ∀ fn, m.funcs[fr.fn]? = some fn →
      fn.ty.ret.hasPtr = false → v.noPtr = true)
    (fun _ => by
      rw [mstep_exec]
      refine Yields.map (S2_fnStep_ret hm hfr) fun r hr v hy => ?_
      rcases r with (f'' | e) | (r' | ⟨t, f'' | e⟩) <;> simp [execK] at hy
      subst hy; exact hr _ rfl)
    fun nx h v hnx => by
      rcases h with ⟨s', rfl, hs'⟩ | ⟨r, hr, _⟩
      · cases hnx; exact hs' v rfl
      · rw [hnx] at hr; cases hr


/-! ## Target 3: a call's arguments -/

/-- Where a pointer of a register or `null` argument comes from: poison, the null block, or a
register's pointer (derived). -/
abbrev S2_PtrSrc (ρ : Env) (pp : PPtr) : Prop :=
  pp = .poison ∨ (∃ q, pp = .val q ∧ q.blk = 0) ∨
    ∃ (l : Nat) (pp₀ : PPtr), ρ[l]? = some (.ptr pp₀) ∧ pp₀.Derived pp

/-- An argument's value: pointer-free at a pointer-free type; a register's or `null`'s pointer
`S2_PtrSrc`. -/
abbrev S2_ArgOk (ρ : Env) (a : Arg) (v : Val) : Prop :=
  (a.ty.hasPtr = false → v.noPtr = true) ∧
  (a.val.regOrNull = true → ∀ pp, v = .ptr pp → S2_PtrSrc ρ pp)

theorem S2_ptrSrc_derived {ρ : Env} {pp₀ pp : PPtr} (h : S2_PtrSrc ρ pp₀) (hd : pp₀.Derived pp) :
    S2_PtrSrc ρ pp := by
  rcases h with rfl | ⟨q, rfl, hq⟩ | ⟨l, p₁, hl, hd₁⟩
  · rcases hd with rfl | rfl | ⟨_, _, h, -⟩
    · exact .inl rfl
    · exact .inl rfl
    · cases h
  · rcases hd with rfl | rfl | ⟨q₀, q', h, rfl, hb⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨q, rfl, hq⟩)
    · cases h; exact .inr (.inl ⟨q', rfl, hb.trans hq⟩)
  · exact .inr (.inr ⟨l, p₁, hl, S2_derived_trans hd₁ hd⟩)

theorem S2_argOk_kp {ρ : Env} {a : Arg} {v w : Val} (ha : S2_ArgOk ρ a v) (hk : S2_Kp v w) :
    S2_ArgOk ρ a w :=
  ⟨fun h => hk.1 (ha.1 h), fun hr pp hw =>
    let ⟨pp₀, hv, hd⟩ := hk.2 pp hw
    S2_ptrSrc_derived (ha.2 hr pp₀ hv) hd⟩

theorem S2_eval_arg [Who] {Γ : Ctx} {ρ : Env} {a : Arg} (hρ : Env.NoPtrAt Γ ρ)
    (ht : Opd.HasTy m Γ a.val a.ty) :
    Yields (a.val.eval (H := GMem pick) ρ) (S2_ArgOk ρ a) := by
  refine S2_and (S2_imp fun h => opd_noPtr hρ ht h) ?_
  cases ho : a.val with
  | loc l =>
    simp only [Opd.eval]
    split
    · rename_i v hv
      exact Yields.pure' fun _ pp hp => .inr (.inr ⟨l, pp, by rw [hv, hp], .inr (.inl rfl)⟩)
    · exact V_throwIllFormed
  | const c =>
    by_cases hn : (Opd.const c).regOrNull = true
    · cases c <;> simp [Opd.regOrNull, Opd.isNull] at hn
      simp only [Opd.eval_const, Const.eval_null]
      exact Yields.pure' fun _ pp hp => .inr (.inl ⟨Ptr.null, by cases hp; rfl, rfl⟩)
    · exact S2_imp fun h => absurd h hn

/-- What the check pass leaves an argument as, when it passes a value on. -/
def S2_out : ArgPre → Option Val
  | .val w => some w
  | .storeBack p _ _ => some (.ptr (.val p))
  | _ => none

/-- Not a `byval` copy. -/
def S2_noCopy : ArgPre → Prop
  | .copy .. => False
  | _ => True

theorem S2_argPre (what : String) (as : List ParamAttrs) (v : Val) :
    S2_noCopy (argPre what as v) ∧ ∀ w, S2_out (argPre what as v) = some w → w = v := by
  unfold argPre
  split
  · split
    · exact ⟨trivial, fun w h => by cases h⟩
    · exact ⟨trivial, fun w h => by cases h; rfl⟩
  · exact ⟨trivial, fun w h => by cases h; rfl⟩

theorem S2_abiCheck [Who] (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr)
    (hb : as.findSome? (·.byval) = none) :
    Yields (abiCheck (H := GMem pick) what as need p) fun x =>
      S2_noCopy x ∧ ∀ w, S2_out x = some w → w = .ptr (.val p) := by
  unfold abiCheck
  refine Yields.bind_any fun _ => ?_
  split
  · rename_i t ht; rw [hb] at ht; cases ht
  · wsteps
    all_goals exact ⟨trivial, fun w h => by cases h; rfl⟩

theorem S2_checkAbi [Who] (what : String) (as : List ParamAttrs) (v : Val)
    (hb : as.findSome? (·.byval) = none) :
    Yields (checkAbi (H := GMem pick) what as v) fun x =>
      S2_noCopy x ∧ ∀ w, S2_out x = some w → w = v := by
  unfold checkAbi
  split
  · split
    · split
      · exact S2_abiCheck what as _ _ hb
      · exact Yields.pure' ⟨trivial, fun w h => by cases h; rfl⟩
    · exact Yields.pure' (S2_argPre what as _)
  · exact Yields.pure' (S2_argPre what as v)

theorem S2_checkArg [Who] (what : String) (as : List ParamAttrs) (v : Val)
    (hb : as.findSome? (·.byval) = none) :
    Yields (checkArg (H := GMem pick) what as v) fun x =>
      S2_noCopy x ∧ ∀ w, S2_out x = some w → S2_Kp v w := by
  unfold checkArg
  exact Yields.bind (S2_checkAttrsAll_kp _ _ _ _ _) fun u hu =>
    (S2_checkAbi what as u hb).mono fun x hx => ⟨hx.1, fun w hw => by rw [hx.2 w hw]; exact hu⟩

theorem S2_fs2 {a b : ParamAttrs} (ha : a.byval = none) (hb : b.byval = none) :
    [a, b].findSome? (·.byval) = none := by simp [ha, hb]

theorem S2_getD_bv {ps : List ParamAttrs} (hps : ∀ p ∈ ps, p.byval = none) (i : Nat) :
    (ps.getD i {}).byval = none := by
  rw [List.getD_eq_getElem?_getD]
  cases h : ps[i]? with
  | none => rfl
  | some p => exact hps p (List.mem_of_getElem? h)

/-- The check pass's result for an argument: no copy; a value passed on `S2_ArgOk`. -/
abbrev S2_PreOk (ρ : Env) (a : Arg) (x : ArgPre) : Prop :=
  S2_noCopy x ∧ ∀ w, S2_out x = some w → S2_ArgOk ρ a w

theorem S2_checkCallArgs [Who] {Γ : Ctx} {ρ : Env} (hρ : Env.NoPtrAt Γ ρ) (ps : List ParamAttrs)
    (hps : ∀ p ∈ ps, p.byval = none) :
    ∀ (i : Nat) (args : List Arg), (∀ a ∈ args, Opd.HasTy m Γ a.val a.ty ∧ a.attrs.byval = none) →
      Yields (checkCallArgs (H := GMem pick) ρ ps i args) (S2_All2 (S2_PreOk ρ) args)
  | i, [], _ => by simp only [checkCallArgs]; exact Yields.pure' .nil
  | i, a :: as, h => by
    obtain ⟨t, o, atr⟩ := a
    simp only [checkCallArgs]
    have ha := h _ (List.mem_cons.mpr (.inl rfl))
    refine Yields.bind (S2_eval_arg (a := ⟨t, o, atr⟩) hρ ha.1) fun v hv => ?_
    refine Yields.bind (S2_checkArg _ _ v (S2_fs2 ha.2 (S2_getD_bv hps i))) fun x hx => ?_
    refine Yields.bind (S2_checkCallArgs hρ ps hps (i + 1) as
      fun a' ha' => h a' (List.mem_cons_of_mem _ ha')) fun xs hxs => ?_
    exact Yields.pure' (.cons ⟨hx.1, fun w hw => S2_argOk_kp hv (hx.2 w hw)⟩ hxs)

theorem S2_makeCopies [Who] (pre : List ArgPre) :
    ∀ xs : List ArgPre, (∀ x ∈ xs, S2_noCopy x) →
      Yields (makeCopies (H := GMem pick) pre xs) (S2_All2 (fun x v => S2_out x = some v) xs)
  | [], _ => by simp only [makeCopies]; exact Yields.pure' .nil
  | .val v :: xs, h => by
    simp only [makeCopies]
    exact Yields.bind (S2_makeCopies pre xs fun x hx => h x (List.mem_cons_of_mem _ hx))
      fun vs hvs => Yields.pure' (.cons rfl hvs)
  | .copy .. :: xs, h => False.elim (h _ (List.mem_cons.mpr (.inl rfl)))
  | .storeBack p n mask :: xs, h => by
    simp only [makeCopies]
    exact Yields.bind_any fun _ => Yields.bind (S2_makeCopies pre xs fun x hx =>
      h x (List.mem_cons_of_mem _ hx)) fun vs hvs => Yields.pure' (.cons rfl hvs)
  | .refused why :: _, _ => by simp only [makeCopies]; exact V_unsupported

theorem S2_evalCallArgs [Who] {Γ : Ctx} {ρ : Env} (hρ : Env.NoPtrAt Γ ρ) (cfg : SemCfg) (n : Nat)
    (ps : List ParamAttrs) (hps : ∀ p ∈ ps, p.byval = none) (i : Nat) (args : List Arg)
    (hargs : ∀ a ∈ args, Opd.HasTy m Γ a.val a.ty ∧ a.attrs.byval = none) (pend : Option String) :
    Yields (evalCallArgs (H := GMem pick) cfg n ρ ps i args pend) (S2_All2 (S2_ArgOk ρ) args) := by
  unfold evalCallArgs
  refine Yields.bind (S2_checkCallArgs hρ ps hps i args hargs) fun pre hpre => ?_
  refine Yields.bind_any fun _ => Yields.bind_any fun _ => Yields.bind_any fun _ => ?_
  exact (S2_makeCopies pre pre (S2_all2_mem_right (fun _ _ h => h.1) hpre)).mono fun vs hvs =>
    S2_all2_comp (fun _ x w hx hw => hx.2 w hw) hpre hvs

theorem S2_bv_varargSources {ps : List ParamAttrs} {args : List Arg}
    (hps : ∀ p ∈ ps, p.byval = none) (ha : ∀ a ∈ args, a.attrs.byval = none) (n : Nat) :
    ∀ p ∈ varargSources n ps args, p.byval = none := by
  intro p hp
  simp only [varargSources, List.mem_append, List.mem_replicate, List.mem_map] at hp
  rcases hp with (hp | ⟨-, rfl⟩) | ⟨a, ha', rfl⟩
  · exact hps p hp
  · rfl
  · exact ha a (List.mem_of_mem_drop ha')

theorem S2_bv_bsa : ∀ (site ps : List ParamAttrs), (∀ p ∈ ps, p.byval = none) →
    ∀ p ∈ byvalSiteAligns site ps, p.byval = none
  | _ :: site, p :: ps, h => by
    intro x hx
    simp only [byvalSiteAligns, List.mem_cons] at hx
    rcases hx with rfl | hx
    · split <;> exact h p (List.mem_cons.mpr (.inl rfl))
    · exact S2_bv_bsa site ps (fun q hq => h q (List.mem_cons_of_mem _ hq)) x hx
  | [], _, h => h
  | _ :: _, [], h => h

theorem S2_bv_ite {c : Prop} [Decidable c] {x y : List ParamAttrs} (hx : ∀ p ∈ x, p.byval = none)
    (hy : ∀ p ∈ y, p.byval = none) : ∀ p ∈ (if c then x else y), p.byval = none := by
  split <;> assumption

theorem S2_decl?_yields [Who] (d : DeclId) :
    Yields (m.decl? (H := GMem pick) d) (fun dc => m.decls[d]? = some dc) := by
  unfold Module.decl?
  split
  · rename_i dc h; exact Yields.pure' h
  · first | exact Yields.throw' | exact V_throwIllFormed | exact V_unsupported

theorem S2_paramAttrs [Who] (code : Code)
    (hc : ∀ g, code = .fn g → ∀ fn', m.funcs[g]? = some fn' → ∀ p ∈ fn'.paramAttrs, p.byval = none)
    (hd : ∀ d, code = .decl d → ∀ dc, m.decls[d]? = some dc → ∀ p ∈ dc.paramAttrs,
      p.byval = none) :
    Yields (code.paramAttrs (H := GMem pick) m) (fun ps => ∀ p ∈ ps, p.byval = none) := by
  cases code with
  | fn g =>
    simp only [Code.paramAttrs]
    exact Yields.bind (func?_yields m _) fun fn' h => Yields.pure' fun p hp => by
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      exact hc _ rfl fn' h p' hp'
  | decl d =>
    simp only [Code.paramAttrs]
    exact Yields.bind (S2_decl?_yields _) fun dc h => Yields.pure' fun p hp => by
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      exact hd _ rfl dc h p' hp'
  | block _ _ =>
    simp only [Code.paramAttrs]
    exact Yields.pure' fun p hp => by cases hp

local macro "bvtac" : tactic => `(tactic| repeat' (first
  | assumption
  | refine S2_bv_varargSources ?_ ?_ _
  | refine S2_bv_bsa _ _ ?_
  | refine S2_bv_ite ?_ ?_))

theorem S2_beginCall [Who] {Γ : Ctx} {ρ : Env} (hρ : Env.NoPtrAt Γ ρ) (fn : Func) {c : Call}
    (hcal : (∃ g, c.callee = .defined g ∧
        ∀ fn', m.funcs[g]? = some fn' → ∀ p ∈ fn'.paramAttrs, p.byval = none) ∨
      (∃ d, c.callee = .external d ∧
        ∀ dc, m.decls[d]? = some dc → ∀ p ∈ dc.paramAttrs, p.byval = none))
    (hargs : ∀ a ∈ c.args, Opd.HasTy m Γ a.val a.ty ∧ a.attrs.byval = none) :
    Yields (beginCall (H := GMem pick) {} m fn ρ c) fun r => ∀ t, r = .inl t →
      S2_All2 (S2_ArgOk ρ) c.args t.args ∧ ∀ g, t.code = .fn g → c.callee = .defined g := by
  have hab : ∀ a ∈ c.args, a.attrs.byval = none := fun a ha => (hargs a ha).2
  rcases hcal with ⟨g, hg, hfn⟩ | ⟨d, hd, hdc⟩
  · unfold beginCall
    simp only [hg]
    refine Yields.bind (resolve_defined _ _ _ _) fun code h => ?_
    rcases h with rfl | ⟨why, rfl⟩
    · dsimp only
      refine Yields.bind_any fun fty => ?_
      refine Yields.bind (S2_paramAttrs (.fn g) (fun g' h => by cases h; exact hfn)
        (fun d h => by cases h)) fun ps hps => ?_
      repeat' (first
        | (refine Yields.bind (S2_evalCallArgs hρ {} _ _ ?_ 0 c.args hargs _) fun vs hvs => ?_
           · bvtac
           refine Yields.bind_any fun _ => Yields.pure' fun t ht => ?_
           cases ht
           exact ⟨hvs, fun g' h => by cases h; first | rfl | exact hg⟩)
        | exact Yields.throw'
        | exact V_unsupported
        | refine Yields.bind_any fun _ => ?_
        | split
        | (dsimp only; done))
    · dsimp only
      wsteps
  · unfold beginCall
    simp only [hd]
    refine Yields.bind (resolve_external _ _ _) fun code h => ?_
    rcases h with rfl | ⟨why, rfl⟩
    · dsimp only
      refine Yields.bind_any fun fty => ?_
      refine Yields.bind (S2_paramAttrs (.decl d) (fun g' h => by cases h)
        (fun d' h => by cases h; exact hdc)) fun ps hps => ?_
      repeat' (first
        | (refine Yields.bind (S2_evalCallArgs hρ {} _ _ ?_ 0 c.args hargs _) fun vs hvs => ?_
           · bvtac
           refine Yields.bind_any fun _ => Yields.pure' fun t ht => ?_
           cases ht
           exact ⟨hvs, fun g' h => by cases h⟩)
        | exact Yields.throw'
        | exact V_unsupported
        | refine Yields.bind_any fun _ => ?_
        | split
        | (dsimp only; done))
    · dsimp only
      wsteps

/-! ## The step that starts a call -/

theorem S2_sumFrag_fn (hsf : m.SumFrag = true) {g : FnId} {fn : Func} (hf : m.funcs[g]? = some fn) :
    fn.ty.varargs = false ∧ (∀ p ∈ fn.paramAttrs, p.byval = none) ∧
      ∀ bk ∈ fn.blocks.toList, ∀ i ∈ bk.insts, i.inFrag = true := by
  unfold Module.SumFrag at hsf
  simp only [Bool.and_eq_true, List.all_eq_true] at hsf
  have h := hsf.1 fn (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf))
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h
  refine ⟨h.1.1, fun p hp => ?_, fun bk hbk i hi => (h.2 bk hbk).1 i hi⟩
  have := h.1.2 p hp
  simp only [ParamAttrs.inFrag, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
  exact this.1

theorem S2_sumFrag_decl (hsf : m.SumFrag = true) {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) : ∀ p ∈ dc.paramAttrs, p.byval = none := by
  unfold Module.SumFrag at hsf
  simp only [Bool.and_eq_true, List.all_eq_true] at hsf
  have h := hsf.2 dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd))
  try simp only [Bool.and_eq_true, List.all_eq_true] at h
  intro p hp
  have := h.2 p hp
  simp only [ParamAttrs.inFrag, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
  exact this.1

/-- **The callee's signature at a direct call** (`m.wf`'s `Call.shapeOk`, `PtrsFromAlloca`'s
`Inst.ptrOk`, `SumFrag`'s non-variadic definitions). -/
theorem S2_sig (hm : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true) (hsf : m.SumFrag = true)
    {fr : FnFrame} {c : Call} (hc : InstAt m fr (.call c)) {g : FnId} {fn' : Func}
    (hg : c.callee = .defined g) (hf' : m.funcs[g]? = some fn') :
    fn'.ty.ret.hasPtr = false ∧ fn'.ty.params = c.args.map (·.ty) := by
  obtain ⟨fn, bk, hf, hb, hi⟩ := hc
  have hsh := inst_shape_ok hm hf hb hi
  simp only [Inst.shapeOk, Check.bind_eq_ok] at hsh
  obtain ⟨htail, hmatch⟩ := Call.shapeOk_facts hsh.1
  simp only [hg] at hmatch
  obtain ⟨fn'', hf'', hty⟩ := hmatch
  rw [hf'] at hf''; cases hf''
  have hpo : (!c.fty.ret.hasPtr) = true :=
    ((pfa_block hp hf hb).2.1 _ (List.mem_of_getElem? hi)).1
  have hva := (S2_sumFrag_fn hsf hf').1
  refine ⟨by rw [hty]; simpa using hpo, ?_⟩
  obtain ⟨hlen, hmap⟩ := htail
  rw [← hty] at hlen hmap
  simp [hva] at hlen
  rw [hlen, List.take_length] at hmap
  exact hmap.symm

theorem S2_fnStep_call [Who] (hm : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true)
    (hsf : m.SumFrag = true) {fr : FnFrame} (hfr : fr.NoPtrOk m) :
    Yields (fnStep (H := GMem pick) {} m fr) fun r => ∀ x, r = .inr (.inr x) →
      ∀ t f', x = (t, .fn f') → f'.NoPtrWait m ∧ f'.env = fr.env ∧ ∃ c, InstAt m fr (.call c) ∧
        S2_All2 (S2_ArgOk fr.env) c.args t.args ∧ ∀ g, t.code = .fn g → c.callee = .defined g := by
  obtain ⟨fn, b, hf, hb, hpc, hρ⟩ := hfr
  have h1 : (m.func? fr.fn : MG (GMem pick) Func) = pure fn := by simp only [Module.func?, hf]
  have h2 : (fn.block? fr.blk : MG (GMem pick) Block) = pure b := by simp only [Func.block?, hb]
  have hlv : ∀ ρ r, Yields (leave (H := GMem pick) fn ρ r) fun r' => ∀ x, r' = .inr (.inr x) →
      ∀ t f', x = (t, .fn f') → False := fun ρ r => (leave_ret fn ρ r).mono fun _ h x h' => by
    subst h; cases h'
  unfold fnStep
  rw [h1, pure_bind, h2, pure_bind]
  split
  · rename_i c hc
    have hin : c.inFrag = true :=
      (S2_sumFrag_fn hsf hf).2.2 b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)) (.call c)
        (List.mem_of_getElem? hc)
    simp only [Call.inFrag, Bool.and_eq_true, List.all_eq_true] at hin
    obtain ⟨⟨hcal, hargsF⟩, -⟩ := hin
    have hty := inst_opds_typed hm hf hb hc
    have hargs : ∀ a ∈ c.args, Opd.HasTy m (b.ctx (fn.inCtx fr.blk) fr.pc) a.val a.ty ∧
        a.attrs.byval = none := by
      intro a ha
      refine ⟨hty (a.val, a.ty) ?_, ?_⟩
      · simp only [Inst.opdTys, Call.opdTys]
        exact List.mem_append_right _ (List.mem_map_of_mem ha)
      · have := hargsF a ha
        simp only [ParamAttrs.inFrag, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
        exact this.1
    have hcal' : (∃ g, c.callee = .defined g ∧
          ∀ fn', m.funcs[g]? = some fn' → ∀ p ∈ fn'.paramAttrs, p.byval = none) ∨
        (∃ d, c.callee = .external d ∧
          ∀ dc, m.decls[d]? = some dc → ∀ p ∈ dc.paramAttrs, p.byval = none) := by
      revert hcal
      cases c.callee with
      | defined g => intro _; exact .inl ⟨g, rfl, fun fn' h => (S2_sumFrag_fn hsf h).2.1⟩
      | external d => intro _; exact .inr ⟨d, rfl, fun dc h => S2_sumFrag_decl hsf h⟩
      | intrinsic _ => intro h; cases h
      | indirect _ => intro h; cases h
    refine Yields.bind (S2_beginCall hρ fn hcal' hargs) fun r hr => ?_
    split
    · exact Yields.pure' fun _ h => by cases h
    · rename_i tgt
      obtain ⟨hall, hcode⟩ := hr tgt rfl
      dsimp only
      wsteps
      all_goals (intro x hx t f' h; cases hx; cases h
                 exact ⟨⟨fn, b, hf, hb, hρ, .inl ⟨hc, rfl⟩⟩, rfl, c, ⟨fn, b, hf, hb, hc⟩, hall,
                   hcode⟩)
  · irr
  · refine Yields.bind_any fun x => ?_
    obtain ⟨ur, pz⟩ := x
    dsimp only
    exact Yields.bind_any fun _ => Yields.bind_any fun _ => Yields.bind_any fun _ =>
      Yields.bind_any fun _ => Yields.pure' fun _ h => by cases h
  · split
    · irr
    · refine Yields.bind_any fun _ => Yields.bind_any fun _ => ?_; irr
    · refine Yields.bind_any fun _ => Yields.bind_any fun _ => ?_; irr
    · exact (hlv _ _).mono fun _ h x hx t f' ht => (h x hx t f' ht).elim
    · exact Yields.bind_any fun _ => Yields.bind_any fun _ =>
        (hlv _ _).mono fun _ h x hx t f' ht => (h x hx t f' ht).elim
    · exact Yields.throw'
    · exact Yields.bind_any fun _ => Yields.bind_any fun _ =>
        (hlv _ _).mono fun _ h x hx t f' ht => (h x hx t f' ht).elim
    · ibr
    · rename_i c' n u ht
      exact absurd ht (no_invoke hm hp hf hb c' n u)

/-- **A frame's step that starts a call** (module `SumFrag`): the caller waits `NoPtrWait` with
its registers; the call's arguments, at their call's arguments: pointer-free at a pointer-free
type; a register's or `null`'s pointer poison, the null block's, or derived from a register's; and
a defined callee's return type pointer-free and its parameters the arguments' types. -/
theorem ctl_exec_call {i : Tid} {st : List CallFrame} {s : StG (GMem pick)} {fr : FnFrame}
    (hm : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true) (hsp : m.spawns = true)
    (hsf : m.SumFrag = true) (hfr : fr.NoPtrOk m) :
    StepCtlN pick m i (.mach (.exec (.fn fr) st)) s fun nx =>
      ∀ ct fr', nx = .cont (.mach (.call ct (.fn fr' :: st))) →
        fr'.NoPtrWait m ∧ fr'.env = fr.env ∧ ∃ c, CallAt m fr c ∧
          ct.args.length = c.args.length ∧
          (∀ (k : Nat) (a : Arg) (v : Val), c.args[k]? = some a → ct.args[k]? = some v →
            (a.ty.hasPtr = false → v.noPtr = true) ∧
            (a.val.regOrNull = true → ∀ pp, v = .ptr pp →
              pp = .poison ∨ (∃ q, pp = .val q ∧ q.blk = 0) ∨
                ∃ (l : Nat) (pp₀ : PPtr), fr.env[l]? = some (.ptr pp₀) ∧ pp₀.Derived pp)) ∧
          (∀ g fn, ct.code = .fn g → m.funcs[g]? = some fn →
            fn.ty.ret.hasPtr = false ∧ fn.ty.params = c.args.map (·.ty)) :=
  stepCtlN_mach hsp rfl
    (P := fun y => ∀ ct fr', y = .inl (.call ct (.fn fr' :: st)) →
      fr'.NoPtrWait m ∧ fr'.env = fr.env ∧ ∃ c, CallAt m fr c ∧
        ct.args.length = c.args.length ∧
        (∀ (k : Nat) (a : Arg) (v : Val), c.args[k]? = some a → ct.args[k]? = some v →
          S2_ArgOk fr.env a v) ∧
        (∀ g fn, ct.code = .fn g → m.funcs[g]? = some fn →
          fn.ty.ret.hasPtr = false ∧ fn.ty.params = c.args.map (·.ty)))
    (fun _ => by
      rw [mstep_exec]
      refine Yields.map (S2_fnStep_call hm hp hsf hfr) fun r hr ct fr' hy => ?_
      rcases r with (f'' | e) | (r' | ⟨t, f'' | e⟩) <;> simp [execK] at hy
      obtain ⟨rfl, rfl⟩ := hy
      obtain ⟨hw, henv, c, hc, hall, hcode⟩ := hr _ rfl _ _ rfl
      refine ⟨hw, henv, c, .inl hc, (S2_all2_len hall).symm, fun k a v ha hv => ?_,
        fun g fn hg hf => S2_sig hm hp hsf hc (hcode g hg) hf⟩
      obtain ⟨a', ha', hok⟩ := S2_all2_idx hall k v hv
      rw [ha] at ha'; cases ha'
      exact hok)
    fun nx h ct fr' hnx => by
      rcases h with ⟨s', rfl, hs'⟩ | ⟨r, hr, _⟩
      · cases hnx; exact hs' ct fr' rfl
      · rw [hnx] at hr; cases hr

/-! ## Target 2: a defined function's entry environment -/

/-- **A defined function's entry frame from `args`**: its environment has the parameters' count,
and each entry is the argument at its index, pointer-free where it was, a pointer derived from its
pointer (`checkAttrs`, `bindRoots`). -/
abbrev S2_EnvOk (m : Module) (f : FnId) (args : List Val) (fr : FnFrame) : Prop :=
  (∀ fn, m.funcs[f]? = some fn → fr.env.size = fn.ty.params.length) ∧
    ∀ (k : Nat) (v : Val), fr.env[k]? = some v → ∃ a, args[k]? = some a ∧ S2_Kp a v

theorem S2_rootArgs (cfg : SemCfg) (kinds : Bool) (acts : List Act) (act : Nat) :
    ∀ (i : Nat) (pairs : List (Val × ParamAttrs)),
      S2_All2 (fun p w => S2_Kp p.1 w) pairs (rootArgs cfg kinds acts act i pairs).1
  | _, [] => by simp only [rootArgs]; exact .nil
  | i, (v, a) :: rest => by
    have ih := S2_rootArgs cfg kinds acts act (i + 1) rest
    simp only [rootArgs]
    split
    · split
      · refine .cons ⟨fun h => by simp [Val.noPtr] at h, fun pp h => ?_⟩ ih
        cases h
        exact ⟨_, rfl, Or.inr (Or.inr ⟨_, _, rfl, rfl, rfl⟩)⟩
      · exact .cons (S2_Kp_refl _) ih
    · exact .cons (S2_Kp_refl _) ih

theorem S2_bindRoots [Who] (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs)
    (args : List Val) :
    Yields (bindRoots (H := GMem pick) cfg eff ps args) (S2_All2 S2_Kp args) := by
  unfold bindRoots
  dsimp only
  wsteps
  all_goals first
    | exact S2_all2_refl S2_Kp_refl args
    | exact S2_all2_zip (by simp) (S2_rootArgs _ _ _ _ _ _)

theorem S2_take_getElem? {α : Type} {l : List α} {n k : Nat} {a : α}
    (h : (l.take n)[k]? = some a) : l[k]? = some a := by
  rw [List.getElem?_take] at h
  split at h
  · exact h
  · cases h

theorem S2_initFn [Who] (cfg : SemCfg) (f : FnId) (args : List Val) (site : FnAttrs) :
    Yields (initFn (H := GMem pick) cfg m f args site) (S2_EnvOk m f args) := by
  unfold initFn
  refine Yields.bind (func?_yields m f) fun fn hf => ?_
  dsimp only
  refine Yields.ite' (fun hlen => ?_) (fun _ =>
    Yields.bind (Q := fun _ => False) V_throwIllFormed fun _ h => h.elim)
  refine Yields.bind (S2_mapM_all2 (R := fun p w => S2_Kp p.1 w) fun p _ => ?_) fun ys hys => ?_
  · obtain ⟨v, a⟩ := p
    exact S2_checkAttrs_kp _ _ _
  refine Yields.bind_any fun _ => Yields.bind_any fun _ => ?_
  refine Yields.bind (S2_bindRoots cfg _ _ ys) fun zs hzs => ?_
  refine Yields.bind_any fun _ => Yields.pure' ⟨fun fn' hf' => ?_, fun k v hv => ?_⟩
  · rw [hf] at hf'; cases hf'
    have h1 := S2_all2_len hys
    have h2 := S2_all2_len hzs
    simp only [List.length_zip, List.length_append, List.length_replicate] at h1
    simp only [Env.jump]
    simp
    omega
  · simp [Env.jump] at hv
    obtain ⟨y, hy, hk2⟩ := S2_all2_idx hzs k v hv
    obtain ⟨⟨a, atr⟩, hp, hk1⟩ := S2_all2_idx hys k y hy
    exact ⟨a, (List.getElem?_zip_eq_some.mp hp).1, S2_Kp_trans hk1 hk2⟩

theorem S2_vaInit [Who] (cfg : SemCfg) (f : FnId) (args : List Val) (site : FnAttrs) :
    Yields (vaInit (H := GMem pick) cfg m f args site) (S2_EnvOk m f args) := by
  unfold vaInit
  refine Yields.bind_any fun _ => Yields.bind_any fun _ => ?_
  dsimp only
  split <;> refine Yields.bind_any fun _ => ?_ <;>
    exact Yields.bind (S2_initFn cfg f _ _) fun fr hfr => Yields.bind_any fun _ =>
      Yields.pure' ⟨hfr.1, fun k v hv =>
        let ⟨a, ha, hk⟩ := hfr.2 k v hv
        ⟨a, S2_take_getElem? ha, hk⟩⟩

theorem S2_cast {f : FnId} {args : List Val} {fr : FnFrame} (h : S2_EnvOk m f args fr) :
    ∀ fr', CallFrame.fn fr = .fn fr' → S2_EnvOk m f args fr' := fun _ he => by cases he; exact h

theorem S2_init [Who] {ct : CallTarget} {f : FnId} (hc : ct.code = .fn f) :
    Yields (init (H := GMem pick) {} m ct) fun c => ∀ fr, c = .fn fr → S2_EnvOk m f ct.args fr := by
  unfold init
  simp only [hc]
  refine Yields.bind_any fun _ => ?_
  split
  all_goals first
    | refine Yields.bind_any fun _ => Yields.bind_any fun _ => ?_
    | refine Yields.bind_any fun _ => ?_
  all_goals split
  all_goals first
    | with_reducible exact Yields.bind (S2_vaInit _ f _ _) fun fr hfr => Yields.pure' (S2_cast hfr)
    | with_reducible exact Yields.bind (S2_initFn _ f _ _) fun fr hfr => Yields.pure' (S2_cast hfr)

/-- **A call of a defined function `f` enters it**: at its entry, its environment of the
parameters' count, each entry the argument at its index, pointer-free where the argument was, and a
pointer only where the argument was one, derived from it (`checkAttrs` may make it poison,
`bindRoots` adds roots: not `ct.args.toArray` itself). -/
theorem ctl_enter_fn_env {i : Tid} {st : List CallFrame} {s : StG (GMem pick)} {ct : CallTarget}
    {f : FnId} (hsp : m.spawns = true) (hc : ct.code = .fn f) :
    StepCtlN pick m i (.mach (.call ct st)) s fun nx =>
      ∀ fr, nx = .cont (.mach (.exec (.fn fr) st)) → fr.fn = f ∧ fr.blk = 0 ∧ fr.pc = 0 ∧
        (∀ fn, m.funcs[f]? = some fn → fr.env.size = fn.ty.params.length) ∧
        ∀ (k : Nat) (v : Val), fr.env[k]? = some v → ∃ a, ct.args[k]? = some a ∧
          (a.noPtr = true → v.noPtr = true) ∧
          ∀ pp, v = .ptr pp → ∃ pp₀, a = .ptr pp₀ ∧ pp₀.Derived pp :=
  stepCtlN_mach hsp rfl
    (P := fun y => ∀ fr, y = .inl (.exec (.fn fr) st) → fr.fn = f ∧ fr.blk = 0 ∧ fr.pc = 0 ∧
      S2_EnvOk m f ct.args fr)
    (fun _ => by
      rw [mstep_call]
      refine Yields.map (Q := fun c => ∀ fr, c = .fn fr → fr.fn = f ∧ fr.blk = 0 ∧ fr.pc = 0 ∧
        S2_EnvOk m f ct.args fr) ?_ fun c hcf fr hy => ?_
      · show Yields (init {} m ct) _
        refine (S2_and (init_fn_ctl {} m hc) (S2_init hc)).mono fun c ⟨h1, h2⟩ fr hfr => ?_
        obtain ⟨fr₁, hfr₁, hfn, hblk, hpc⟩ := h1
        subst hfr
        cases hfr₁
        exact ⟨hfn, hblk, hpc, h2 _ rfl⟩
      · cases hy; exact hcf fr rfl)
    fun nx h fr hnx => by
      rcases h with ⟨s', rfl, hs'⟩ | ⟨r, hr, _⟩
      · cases hnx; exact hs' fr rfl
      · rw [hnx] at hr; cases hr

end S2

/-! ## The block-kind route: registers hold `null` or stack blocks

A block's id encodes its fixed fields (`BlockId.fixed_ofFixed`), its kind among them: an `alloca`'s
block is a stack block, a global's a global or constant one. So "every register pointer is `null`
or a stack block" (`StackBlk`) separates them from the globals (`GlobalsKind`) with no count of
blocks: no `nblk` bound to keep. -/

section Kinds
variable {pick : Pick} {m : Module} {f₀ : FnId}

/-- **A block a register may hold** (the block-kind route): `null`, or a stack block. -/
def StackBlk (b : BlockId) : Prop := b = 0 ∨ b.fixed.kind = .stack

/-- **The globals' blocks are not `null` and not stack blocks** (a global's block is of kind
`global` or `const`). -/
def GlobalsKind (A : Array Ptr) : Prop :=
  ∀ (g : GlobalId) (p : Ptr), A[g]? = some p → p.blk ≠ 0 ∧ p.blk.fixed.kind ≠ .stack

/-- **A stack block, or `null`, is no global's.** -/
theorem ne_global_of_stack {A : Array Ptr} {b : BlockId} (hA : GlobalsKind A) (hb : StackBlk b) :
    ∀ (g : GlobalId) (p : Ptr), A[g]? = some p → p.blk ≠ b := by
  intro g p hp he
  obtain ⟨h0, hk⟩ := hA g p hp
  subst he
  rcases hb with h | h
  · exact h0 h
  · exact hk h

/-- **The register-pointer invariant, block-kind route**: every pointer the thread holds (in a
register, a pending call's arguments, the thread library's store arguments) is `null`, a stack
block or poison. -/
def RegPtrsK (m : Module) (th : ThrG pick) : Prop :=
  StatusAll (ctlPtrs m StackBlk) th.status

/-- **`GThread.alloc` makes a block of the kind asked.** -/
theorem GThread.alloc_kind [Who] {g g' : GThread pick} {p : Ptr} {size align : Nat}
    {kind : Kind} {live : Live} {c : Nat} {unnamed label : Bool} {space : AddrSpace}
    {region : Region} {copy : Bool}
    (h : g.alloc size align kind live c unnamed label space region copy = .ok (p, g')) :
    p.blk.fixed.kind = kind := by
  revert h
  simp only [GThread.alloc]
  split
  · intro h; cases h
  · split
    · rename_i hk
      split
      · intro h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [BlockId.fixed_ofFixed _ hk]
      · intro h; cases h
    · intro h; cases h

/-- **`GThread.alloca` makes a stack block.** -/
theorem GThread.alloca_kind [Who] {g g' : GThread pick} {p : Ptr} {size align : Nat}
    {sd : Bool} {c : Nat} (h : g.alloca size align sd c = .ok (p, g')) :
    p.blk.fixed.kind = .stack := by
  unfold GThread.alloca at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases ha : g.alloc size align .stack (if sd then .dead else .alive) c with
      | error e => rw [ha] at h; cases h
      | ok x =>
        obtain ⟨p₁, g₁⟩ := x
        rw [ha] at h
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact GThread.alloc_kind ha

/-- **`alloca`'s request over the guessing heap returns a stack block.** -/
theorem access_alloca_stack [Who] (size al : Nat) (sd : Bool) (c : Nat) :
    Yields (LHeap.access ‹Who› (.alloca size al sd c) : MG (GMem pick) Ptr)
      fun p => p.blk.fixed.kind = .stack := by
  rw [access_gmem]
  have hacc : gAccess pick (CReq.alloca size al sd c) = gAlloc pick (CReq.alloca size al sd c) :=
    rfl
  unfold gOrdered gRoots
  rw [hacc]
  refine Yields.bind (Q := fun p => p.blk.fixed.kind = .stack) ?_ fun v hv => ?_
  · refine Yields.bind_any fun g₀ => ?_
    refine Yields.bind (Q := fun p => p.blk.fixed.kind = .stack) ?_ fun p hp => ?_
    · unfold gAlloc kAccess
      refine Yields.bind (Q := fun p => p.blk.fixed.kind = .stack) ?_ fun q hq => ?_
      · unfold liftG
        refine Yields.bind_any fun s => ?_
        cases hg : (gOwn (pick := pick) (CReq.alloca size al sd c) s.mem.mem) with
        | error e =>
          simp only [IR.liftExcept]
          exact Yields.bind (Q := fun _ => False) Yields.throw' fun _ h => h.elim
        | ok pg =>
          obtain ⟨p, g⟩ := pg
          have hk := GThread.alloca_kind (show s.mem.mem.alloca size al sd c = .ok (p, g) from hg)
          simp only [IR.liftExcept, pure_bind]
          exact Yields.bind_any fun _ => Yields.pure' hk
      · exact Yields.bind_any fun _ => Yields.pure' hq
    · exact Yields.bind_any fun _ => Yields.bind_any fun _ => Yields.pure' hp
  · exact Yields.bind_any fun _ => Yields.pure' hv

/-- **`allocaStep` returns a pointer to a stack block.** -/
theorem allocaStep_stack [Who] {cfg : SemCfg} {ρ : Env} {st sd : Bool} {t : Ty} {cw : Nat}
    {o : Opd} {al : Nat} :
    Yields (allocaStep (H := GMem pick) cfg ρ st sd t cw o al) fun v =>
      ∃ q : Ptr, v = .ptr (.val q) ∧ q.blk.fixed.kind = .stack := by
  unfold allocaStep
  repeat' (first
    | exact Yields.bind (access_alloca_stack _ _ _ _) fun p hp => Yields.pure' ⟨p, rfl, hp⟩
    | exact Yields.throw'
    | refine Yields.bind_any fun _ => ?_
    | (dsimp only; done)
    | split
    | dsimp only)

/-- **The block an `alloca` makes is a stack block** (the frame step at an `alloca`). -/
theorem ctl_exec_alloca_stack {i : Tid} {st : List CallFrame} {s : StG (GMem pick)}
    {fr : FnFrame} (hsp : m.spawns = true) {t : Ty} {cw : Nat} {o : Opd} {a : Nat} {d : Bool}
    (hi : InstAt m fr (.alloca t cw o a d)) :
    StepCtlN pick m i (.mach (.exec (.fn fr) st)) s fun nx =>
      ∀ fr' : FnFrame, nx = .cont (.mach (.exec (.fn fr') st)) → ∃ q : Ptr,
        fr'.env = fr.env.push (.ptr (.val q)) ∧ q.blk.fixed.kind = .stack :=
  stepCtlN_mach hsp rfl
    (P := fun y => ∀ f', y = .inl (.exec (.fn f') st) → ∃ q : Ptr,
      f'.env = fr.env.push (.ptr (.val q)) ∧ q.blk.fixed.kind = .stack)
    (fun _ => by
      rw [mstep_exec]
      have hf : Yields (fnStep (H := GMem pick) {} m fr) fun r => ∀ f', r = .inl (.fn f') →
          ∃ q : Ptr, f'.env = fr.env.push (.ptr (.val q)) ∧ q.blk.fixed.kind = .stack := by
        obtain ⟨fn, bk, hfn, hb, hi'⟩ := hi
        unfold fnStep
        simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hi']
        exact Yields.bind allocaStep_stack fun v ⟨q, hv, hk⟩ => Yields.pure' fun f' h => by
          cases h; exact ⟨q, by rw [hv], hk⟩
      refine Yields.map hf fun r hr f' hy => ?_
      rcases r with (f'' | e) | (r' | ⟨t, f'' | e⟩) <;> simp [execK] at hy
      subst hy; exact hr _ rfl)
    fun nx h fr' hnx => by
      rcases h with ⟨s', rfl, hs'⟩ | ⟨r, hr, _⟩
      · cases hnx; exact hs' fr' rfl
      · rw [hnx] at hr; cases hr

/-- **A function frame's step within its function, block-kind route** (the register-pointer
fact): the frame it continues at is `NoPtrOk`, and every pointer value in one of its registers was
in that register before, or is the stack block its `alloca` just made. -/
theorem ctl_exec_regPtrsK {i : Tid} {st : List CallFrame} {s : StG (GMem pick)} {fr : FnFrame}
    (hm : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true) (hsp : m.spawns = true)
    (hfr : fr.NoPtrOk m) :
    StepCtlN pick m i (.mach (.exec (.fn fr) st)) s fun nx =>
      ∀ fr', nx = .cont (.mach (.exec (.fn fr') st)) → fr'.NoPtrOk m ∧
        ∀ (l : Nat) (pp : PPtr), fr'.env[l]? = some (.ptr pp) →
          fr.env[l]? = some (.ptr pp) ∨
            ((∃ t cw o a d, InstAt m fr (.alloca t cw o a d)) ∧ ∃ q, pp = .val q ∧
              q.blk.fixed.kind = .stack) := by
  intro o' x l nx s₁ hr fr' hnx
  obtain ⟨hok, hpp⟩ := ctl_exec_regPtrs (s := s) hm hp hsp hfr o' x l nx s₁ hr fr' hnx
  refine ⟨hok, fun k pp h => ?_⟩
  rcases hpp k pp h with h1 | ⟨⟨t, cw, o, a, d, hi⟩, henv⟩
  · exact .inl h1
  · obtain ⟨q, hq, hk⟩ := ctl_exec_alloca_stack (s := s) hsp hi o' x l nx s₁ hr fr' hnx
    rw [hq] at henv
    have hb := congrArg Array.back? henv
    simp only [Array.back?_push, Option.some.injEq, Val.ptr.injEq] at hb
    exact .inr ⟨⟨t, cw, o, a, d, hi⟩, q, hb.symm, hk⟩

end Kinds

/-! ## Values the thread library returns -/

section Answers
variable {pick : Pick} {m : Module}

local macro "rets_steps" : tactic => `(tactic| repeat' (first
  | exact Rets.throw _
  | refine Rets.bind fun _ => ?_
  | refine Rets.pure ?_
  | split
  | dsimp only))

/-- `builtinResult` returns the value it is given. -/
theorem builtinResult_noPtr {w : Who} {e : EnvFrame} {dc : Decl} {args : List Val} {v : Val}
    (hv : v.noPtr = true) :
    Rets (fun w : Val => w.noPtr = true) (builtinResult (H := GMem pick) e dc args v) := by
  unfold builtinResult
  rets_steps
  exact hv

/-- **A thread-library answer returns a pointer-free value** (its `i32` result) into the stack
below the call (`ctl_answer`'s value). With `Module.SumFrag` (declarations `pthread_create`,
`pthread_join`, `pthread_exit`, `printf`), these are the only values an environment frame returns
into a function frame: `printf` never goes on over the guessing heap (`ctl_printf`),
`pthread_exit` ends the thread (`ctl_exit`), `pthread_create` and `pthread_join` go on at an answer
(`ctl_create`, `ctl_join`). -/
theorem ctl_answer_noPtr {i : Tid} {st : List CallFrame} {st₀ : StG (GMem pick)}
    {a : ThreadAnswer} {e : EnvFrame} (hsp : m.spawns = true) :
    StepCtlN pick m i (.answer a e st) st₀ fun nx =>
      ∀ v, nx = .cont (.mach (.ret (.ret v) st)) → v.noPtr = true := by
  refine stepCtlN_of hsp ?_
  unfold tstepT
  refine Rets.bind fun _ => ?_
  dsimp only
  unfold answerStep
  dsimp only
  repeat' (first
    | (refine Rets.bind_of (Q := fun v : Val => v.noPtr = true) (builtinResult_noPtr ?hv)
          fun w hw => ?hk
       case hv => simp [Val.noPtr]
       case hk =>
         rets_steps
         all_goals (intro v h; cases h; exact hw))
    | exact Rets.throw _
    | refine Rets.bind fun _ => ?_
    | split
    | dsimp only)

end Answers

end LLVM2Lean.IR.ThreadWalk
