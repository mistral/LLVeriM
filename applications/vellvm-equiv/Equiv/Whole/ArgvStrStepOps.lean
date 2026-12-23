import Equiv.Whole.ArgvStrStepTriv
import Equiv.Whole.ArgvStrStepMem
import Equiv.Whole.ArgvStrStep
import Equiv.Ops.AddrsKeep
import Equiv.Whole.UBFreeOracleIndepBEnvResume
import Equiv.Ops.Vector
import Equiv.Ops.Agg
import Equiv.Ops.VectorElt
import Equiv.Ops.CmpConv
import Equiv.Ops.MemInvInitF6L
import Equiv.Whole.ArgvStrStepOpsPure

/-!
# `StepStrOn .ops`: the pure-operation and jump steps on two names

The `.ops` piece of `StepStrSimStmt` (`ArgvStrStepKind`): a function frame at
`bin`/`icmp`/`cast`/`select`/`freeze`/`extractValue`/`insertValue`/`extractElement`/`insertElement`/
`shuffleVector`/`gep`, or at a `br`/`condBr`/`switch`/`unreachable` terminator.

**What these steps read of the memory.** Only block *records*, never bytes or liveness:
* `fixedOf q.blk` at a `.val q` operand pointer: pointer `icmp` (`ptrIcmp`'s `fixedR`), `ptrtoint`
  (`expose`, `PPtr.toIntR`), `addrspacecast` (`castR`), `gep` on `.val` (`blockSize?`/`blockAddr?`);
* `fixedOf r.blk` at a `noprov`'s resolved contributor `r`: `gep inbounds` on `.noprov a (some r)`,
  and `provRes` (an `inttoptr` with a slice: contributors are `ctrOf` of the frame's locals and the
  module's `addrs` entries);
* `ptrtoint` writes the escaped flag of `q.blk`'s record (`Mem.escape`, through `noteHeld` reading
  that record only);
* `inttoptr`'s stamp reads every record's escaped flag and id, which `MemStrEq.meta_sb` keeps equal
  (only `sb`'s *size* differs);
* `fixedOf p.blk` at every pointer fragment of a byte-type operand of a `cast` (`bitcast` from a byte
  type, `Bytes.castR` through `Bytes.resolveR`/`Fixed.resolveByte`): `sb` is allowed there, since
  only the block's `addr`, `unnamed` and `label` are read, equal by `MemStrEq.meta_sb`.
So every fact these steps need is "the block is not `sb`". The record of `sb + 1` (the `argv`
array) is the same on both sides, so `@main`'s `argv` register is harmless here.

**The bundle** `OpsStrHyp sb x`: at the `"todo"` configuration `x`,
* `env`: every pointer leaf of every value in the running frame's environment is off `sb`
  (`ValOffSb`: a `.val r` has `r.blk ≠ sb`; a `noprov`'s resolved contributor, if any, is off `sb`);
* `addrs`: every address the module names (`globals`/`funcs`/`decls`/`blocks`) is off `sb`.
It is discharged from the lock facts (`opsStrHyp_of_facts`, `ArgvStrBundles`); `env` rests on
`StrLockFacts`' F1 including its `ByteOff` on byte leaves (a byte-to-pointer `bitcast` of `sb`'s
fragments would otherwise put `sb` in the frame).

**The proof** (`stepStrOn_ops_of`) dispatches on the step: the memory-free arms (`bin`, `select`,
`freeze`, the aggregate and vector-element operations, and the `br`/`condBr`/`switch`/`unreachable`
terminators) are `ss_ops_pure`/`ss_ops_term` (`ArgvStrStepOpsPure`); the record-reading
arms (`icmp`, `cast`, `gep`) are `OpsRecArms`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-- **A pointer value off the string block**: a pointer with provenance is not into `sb`, and an
address without provenance has no resolved contributor in `sb`. -/
def PPtrOffSb (sb : BlockId) : PPtr → Prop
  | .val r => r.blk ≠ sb
  | .noprov _ res _ _ => ∀ q, res = some q → q.blk ≠ sb
  | .poison => True

/-- **A value off the string block**: every pointer leaf (through vector lanes and aggregate
fields) is `PPtrOffSb sb`. Bytes (data or pointer fragments) are not constrained: a `cast` from a
byte type reads a fragment's block only through `Fixed.resolveByte`, which reads its `addr`,
`unnamed` and `label` and never its `size`, all equal on both sides by `MemStrEq.meta_sb`, even at
`sb`; `PPtr.decode` reads no memory, and `bytesAddrRefused` reads the activations, not the memory. -/
inductive ValOffSb (sb : BlockId) : Val → Prop
  | int (w : Nat) (v : PVal w) : ValOffSb sb (.int w v)
  | ptr (p : PPtr) : PPtrOffSb sb p → ValOffSb sb (.ptr p)
  | byte (bs : List Byte) : ValOffSb sb (.byte bs)
  | vec (vs : List Val) : (∀ v ∈ vs, ValOffSb sb v) → ValOffSb sb (.vec vs)
  | agg (vs : List Val) : (∀ v ∈ vs, ValOffSb sb v) → ValOffSb sb (.agg vs)
  | unit : ValOffSb sb .unit

/-- **The module's named addresses are off the string block** (`St.addrs`: globals, functions,
declarations and block addresses, fixed at initialisation). -/
def AddrsOffSb (sb : BlockId) (a : Addrs) : Prop :=
  (∀ q ∈ a.globals.toList, q.blk ≠ sb) ∧ (∀ q ∈ a.funcs.toList, q.blk ≠ sb) ∧
  (∀ q ∈ a.decls.toList, q.blk ≠ sb) ∧ (∀ e ∈ a.blocks, e.2.blk ≠ sb)

/-- **The `.ops` bundle** at the `"todo"` configuration `x` (module docstring): the running frame's
environment and the module's addresses are off `sb`. -/
structure OpsStrHyp (sb : BlockId) (x : MCfg) : Prop where
  env : ∀ fr st, x.1 = .exec (.fn fr) st → ∀ v ∈ fr.env.toList, ValOffSb sb v
  addrs : AddrsOffSb sb x.2.addrs

/-! ## The shared kit of the record-reading arms

Used by `OpsIcmpArm`/`OpsGepArm` and `OpsCastArm`:
a block record read off `sb` is the same on both sides (`SS.fixedOf`, `SS.fixedR`);
a plain operand's value is `ValOffSb` (`opdEval_off_run`, the post-condition for `SS.bind_eq` after
`SS.opdEval`), through `RetsOff`, runs that keep the state and return a `Q` from a state whose
addresses are off `sb`. -/

section
variable {sb : BlockId} {o : Orc}

theorem MemStrEq.fixedOf_ne {m m' : Mem} (h : MemStrEq sb m m') {b : BlockId} (hb : b ≠ sb) :
    m'.fixedOf b = m.fixedOf b := by
  simp only [Mem.fixedOf, h.meta_ne _ hb]

theorem access_fixedOf_run [Who] (b : BlockId) (o : Orc) (s : St) :
    (LHeap.access ‹Who› (.fixedOf b) : M (Option Fixed)).run o s = .ret [] (.ok (s.mem.fixedOf b), s) :=
  rfl

theorem SS.fixedOf [Who] {P : St → Prop} {b : BlockId} (hb : b ≠ sb) :
    SS sb o P Eq (LHeap.access ‹Who› (.fixedOf b) : M (Option Fixed)) (LHeap.access ‹Who› (.fixedOf b)) :=
  fun s s' _ hs hB => SSAt.of_run (access_fixedOf_run b o s) (access_fixedOf_run b o s')
    (show s.mem.fixedOf b = s'.mem.fixedOf b from (hs.mem.fixedOf_ne hb).symm) hs hB

theorem SS.fixedR [Who] {P : St → Prop} {p : PPtr} (hp : PPtrOffSb sb p) :
    SS sb o P Eq (p.fixedR : M (Option Fixed)) p.fixedR := by
  intro s s' _ hs hB
  refine SSAt.of_run (PPtr.fixedR_run p o s) (PPtr.fixedR_run p o s') ?_ hs hB
  cases p with
  | val q => exact show s.mem.fixedOf q.blk = s'.mem.fixedOf q.blk from (hs.mem.fixedOf_ne hp).symm
  | noprov _ _ _ _ => rfl
  | poison => rfl

/-- **Runs that keep the state and return a `Q`** from a state whose addresses are off `sb`. -/
def RetsOff {α : Type} (sb : BlockId) (Q : α → Prop) (x : M α) : Prop :=
  ∀ o s l v t, AddrsOffSb sb s.addrs → x.run o s = .ret l (.ok v, t) → Q v ∧ t = s

namespace RetsOff
variable {α β : Type}

theorem pure' {Q : α → Prop} {a : α} (h : Q a) : RetsOff sb Q (Pure.pure a : M α) := by
  intro o s l v t _ hr; cases hr; exact ⟨h, rfl⟩

theorem throw' {Q : α → Prop} (e : Outcome) : RetsOff sb Q (MonadExcept.throw e : M α) := by
  intro o s l v t _ hr; cases hr

theorem bind' {Q : β → Prop} {R : α → Prop} {x : M α} {f : α → M β} (hx : RetsOff sb R x)
    (hf : ∀ a, R a → RetsOff sb Q (f a)) : RetsOff sb Q (x >>= f) := by
  intro o s l v t hA hr
  obtain ⟨l₁, a, s₁, l₂, h1, h2⟩ := run_bind_ok_inv hr
  obtain ⟨hR, e⟩ := hx o s l₁ a s₁ hA h1
  rw [e] at h2
  exact hf a hR o s l₂ v t hA h2

theorem mono {Q R : α → Prop} {x : M α} (hx : RetsOff sb Q x) (h : ∀ a, Q a → R a) :
    RetsOff sb R x := fun o s l v t hA hr => (hx o s l v t hA hr).imp_left (h v)

theorem getAddrs' : RetsOff sb (AddrsOffSb sb) (IR.getAddrs : M Addrs) := by
  intro o s l v t hA hr; cases hr; exact ⟨hA, rfl⟩

theorem mapM' {Q : β → Prop} {f : α → M β} (hf : ∀ a, RetsOff sb Q (f a)) :
    ∀ l : List α, RetsOff sb (fun bs => ∀ b ∈ bs, Q b) (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact pure' (by simp)
  | a :: l => by
    rw [List.mapM_cons]
    exact bind' (hf a) fun b hb => bind' (mapM' hf l) fun bs hbs =>
      pure' (by simpa [List.forall_mem_cons] using And.intro hb hbs)

end RetsOff

mutual
theorem valOffSb_fill (l : Leaves) (hp : PPtrOffSb sb l.ptr) : ∀ t : Ty, ValOffSb sb (Val.fill l t)
  | .void => .unit
  | .int w => .int _ _
  | .byte w => .byte _
  | .fp f => .int _ _
  | .ptr _ => .ptr _ hp
  | .vec n t => .vec _ fun v hv => by
      rw [List.eq_of_mem_replicate hv]; exact valOffSb_fill l hp t
  | .arr n t => .agg _ fun v hv => by
      rw [List.eq_of_mem_replicate hv]; exact valOffSb_fill l hp t
  | .struct _ ts => .agg _ (valOffSb_fillList l hp ts)
theorem valOffSb_fillList (l : Leaves) (hp : PPtrOffSb sb l.ptr) :
    ∀ (ts : List Ty), ∀ v ∈ Val.fillList l ts, ValOffSb sb v
  | [] => by simp [Val.fillList]
  | t :: ts => fun v hv => by
    simp only [Val.fillList, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact valOffSb_fill l hp t
    · exact valOffSb_fillList l hp ts v hv
end

theorem valOffSb_poisonOf (t : Ty) : ValOffSb sb (Val.poisonOf t) :=
  valOffSb_fill ⟨fun _ => .poison, .poison⟩ trivial t

theorem pptrOffSb_null (hsb : 0 < sb) : PPtrOffSb sb (.val Ptr.null) := by
  exact Nat.ne_of_lt hsb

theorem valOffSb_zeroOf (hsb : 0 < sb) (t : Ty) : ValOffSb sb (Val.zeroOf t) :=
  valOffSb_fill ⟨fun _ => .val 0, .val Ptr.null⟩ (pptrOffSb_null hsb) t

theorem retsOff_addrOf (what : String) {q : Option Ptr} (hq : ∀ r, q = some r → r.blk ≠ sb) :
    RetsOff sb (ValOffSb sb) (IR.addrOf what q : M Val) := by
  unfold IR.addrOf
  split
  · exact RetsOff.pure' (.ptr _ (hq _ rfl))
  · exact RetsOff.throw' _

theorem retsOff_asInt (w : Nat) (v : Val) : RetsOff sb (fun _ => True) (Val.asInt w v : M (PVal w)) := by
  unfold Val.asInt
  split
  · split
    · exact RetsOff.pure' trivial
    · exact RetsOff.throw' _
  · exact RetsOff.throw' _

/-- `bitcastLanesVal` returns its operand (pointer to pointer) or integer lanes. -/
theorem retsOff_bitcastLanes (s d : Ty) {v : Val} (hv : ValOffSb sb v) :
    RetsOff sb (ValOffSb sb) (bitcastLanesVal s d v : M Val) := by
  unfold bitcastLanesVal
  have hL : ∀ w, RetsOff sb (fun _ => True) (Val.bitLanes w v : M (List (PVal w))) := by
    intro w
    unfold Val.bitLanes
    split
    · exact (RetsOff.mapM' (fun _ => retsOff_asInt _ _) _).mono fun _ _ => trivial
    · exact RetsOff.bind' (retsOff_asInt _ _) fun _ _ => RetsOff.pure' trivial
  repeat' first
    | exact RetsOff.pure' hv
    | exact RetsOff.pure' (.int _ _)
    | exact RetsOff.pure' (.vec _ (by simp; intro _ _; exact .int _ _))
    | exact RetsOff.throw' _
    | refine RetsOff.bind' (hL _) fun _ _ => ?_
    | (dsimp only; split)
    | split

variable [Who]

mutual
theorem retsOff_constEval (hsb : 0 < sb) : ∀ c : Const, ConstPlain c →
    RetsOff sb (ValOffSb sb) (c.eval : M Val)
  | .int .., _ => by rw [Const.eval]; exact RetsOff.pure' (.int _ _)
  | .poison _, _ | .undef _, _ => by rw [Const.eval]; exact RetsOff.pure' (valOffSb_poisonOf _)
  | .null _, _ => by
    rw [Const.eval]; exact RetsOff.pure' (.ptr _ (pptrOffSb_null hsb))
  | .zero _, _ => by rw [Const.eval]; exact RetsOff.pure' (valOffSb_zeroOf hsb _)
  | .global _ _, _ => by
    rw [Const.eval]
    exact RetsOff.bind' RetsOff.getAddrs' fun a ha => retsOff_addrOf _ fun r hr =>
      ha.1 r (Array.mem_toList_iff.2 (Array.mem_of_getElem? hr))
  | .func _, _ => by
    rw [Const.eval]
    exact RetsOff.bind' RetsOff.getAddrs' fun a ha => retsOff_addrOf _ fun r hr =>
      ha.2.1 r (Array.mem_toList_iff.2 (Array.mem_of_getElem? hr))
  | .extern _, _ => by
    rw [Const.eval]
    exact RetsOff.bind' RetsOff.getAddrs' fun a ha => retsOff_addrOf _ fun r hr =>
      ha.2.2.1 r (Array.mem_toList_iff.2 (Array.mem_of_getElem? hr))
  | .vec _ cs, h => by
    rw [Const.eval]
    refine RetsOff.bind' (retsOff_constEvalList hsb cs ?_) fun vs hvs => RetsOff.pure' (.vec _ hvs)
    cases h with | vec _ _ h => exact h
  | .arr _ cs, h => by
    rw [Const.eval]
    refine RetsOff.bind' (retsOff_constEvalList hsb cs ?_) fun vs hvs => RetsOff.pure' (.agg _ hvs)
    cases h with | arr _ _ h => exact h
  | .struct _ cs, h => by
    rw [Const.eval]
    refine RetsOff.bind' (retsOff_constEvalList hsb cs ?_) fun vs hvs => RetsOff.pure' (.agg _ hvs)
    cases h with | struct _ _ h => exact h
  | .cast op fl src dst c, h => by
    cases h with
    | fp f k =>
      rw [Const.eval]
      refine RetsOff.bind' (retsOff_constEval hsb _ (.int _ k)) fun v hv => ?_
      exact RetsOff.bind' (retsOff_bitcastLanes (.int f.width) (.fp f) hv) fun w hw => RetsOff.pure' hw
  | .blockaddr .., h => nomatch h
  | .bin .., h => nomatch h
  | .gep .., h => nomatch h
theorem retsOff_constEvalList (hsb : 0 < sb) : ∀ cs : List Const, (∀ c ∈ cs, ConstPlain c) →
    RetsOff sb (fun vs => ∀ v ∈ vs, ValOffSb sb v) (Const.evalList cs : M (List Val))
  | [], _ => by rw [Const.evalList]; exact RetsOff.pure' (by simp)
  | c :: cs, h => by
    rw [Const.evalList]
    exact RetsOff.bind' (retsOff_constEval hsb c (h c (List.mem_cons_self ..))) fun v hv =>
      RetsOff.bind' (retsOff_constEvalList hsb cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
        fun vs hvs => RetsOff.pure' (by simpa [List.forall_mem_cons] using And.intro hv hvs)
end

theorem retsOff_opdEval (hsb : 0 < sb) {ρ : Env} (hE : ∀ v ∈ ρ.toList, ValOffSb sb v) {a : Opd}
    (h : OpdPlain a) : RetsOff sb (ValOffSb sb) (a.eval ρ : M Val) := by
  rcases h with ⟨l, rfl⟩ | ⟨c, rfl, hc⟩
  · simp only [Opd.eval]
    split
    · rename_i v hv
      exact RetsOff.pure' (hE v (by simpa using Array.mem_of_getElem? hv))
    · exact RetsOff.throw' _
  · exact retsOff_constEval hsb c hc

/-- **A plain operand, with its value off `sb`**: the same on both sides, and (the `SS.bind`
post-condition) a `ValOffSb` value at a state whose addresses are still off `sb`. -/
theorem opdEval_off_run (hsb : 0 < sb) {ρ : Env} (hE : ∀ v ∈ ρ.toList, ValOffSb sb v) {a : Opd}
    (h : OpdPlain a) :
    ∀ (s : St) l v t, AddrsOffSb sb s.addrs → (a.eval ρ : M Val).run o s = .ret l (.ok v, t) →
      ValOffSb sb v ∧ AddrsOffSb sb t.addrs := by
  intro s l v t hA hr
  obtain ⟨hv, rfl⟩ := retsOff_opdEval hsb hE h o s l v t hA hr
  exact ⟨hv, hA⟩

omit [Who] in
/-- **Bind on a `RetsOff` run** (the `AddrsOffSb` precondition kept): the continuation gets the
run's `R`. -/
theorem SS.bind_off {α γ δ : Type} {R : α → Prop} {Rw : γ → δ → Prop} {x : M α}
    {f : α → M γ} {g : α → M δ} (hx : SS sb o (fun s => AddrsOffSb sb s.addrs) Eq x x)
    (hR : RetsOff sb R x) (hf : ∀ a, R a → SS sb o (fun s => AddrsOffSb sb s.addrs) Rw (f a) (g a)) :
    SS sb o (fun s => AddrsOffSb sb s.addrs) Rw (x >>= f) (x >>= g) :=
  SS.bind_eq (Q := fun a t => R a ∧ AddrsOffSb sb t.addrs) hx
    (fun s l a t hA h => let ⟨r, e⟩ := hR o s l a t hA h; ⟨r, e ▸ hA⟩)
    (fun a s s' hQ hs hB => hf a hQ.1 s s' hQ.2 hs hB)

omit [Who] in
/-- `mapM` of a function `SS … Eq` on every element. -/
theorem SS.mapM_eq {α β : Type} {P : St → Prop} {f : α → M β} :
    ∀ l : List α, (∀ x ∈ l, SS sb o (fun _ => True) Eq (f x) (f x)) →
      SS sb o P Eq (l.mapM f) (l.mapM f)
  | [], _ => by rw [List.mapM_nil]; exact SS.pure rfl
  | x :: l, h => by
    rw [List.mapM_cons]
    exact SS.bind_eq (Q := fun _ _ => True) ((h x (List.mem_cons_self ..)).mono_pre fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      fun _ => SS.bind_eq (Q := fun _ _ => True)
        (SS.mapM_eq l fun y hy => h y (List.mem_cons_of_mem _ hy)) (fun _ _ _ _ _ _ => trivial)
        fun _ => SS.pure rfl

omit [Who] in
/-- `asPtr` of a value off `sb` returns a pointer off `sb`. -/
theorem retsOff_asPtr {v : Val} (hv : ValOffSb sb v) : RetsOff sb (PPtrOffSb sb) (v.asPtr : M PPtr) := by
  cases hv with
  | ptr p hp => exact RetsOff.pure' hp
  | _ => exact RetsOff.throw' _

omit [Who] in
/-- `asVec` of a value off `sb` returns lanes off `sb`. -/
theorem retsOff_asVec {v : Val} (hv : ValOffSb sb v) :
    RetsOff sb (fun vs => ∀ w ∈ vs, ValOffSb sb w) (v.asVec : M (List Val)) := by
  cases hv with
  | vec vs h => exact RetsOff.pure' h
  | _ => exact RetsOff.throw' _

omit [Who] in
/-- `RetsOff.mapM'` with the hypothesis only on the list's members. -/
theorem RetsOff.mapM_mem {α β : Type} {Q : β → Prop} {f : α → M β} :
    ∀ l : List α, (∀ a ∈ l, RetsOff sb Q (f a)) → RetsOff sb (fun bs => ∀ b ∈ bs, Q b) (l.mapM f)
  | [], _ => by rw [List.mapM_nil]; exact RetsOff.pure' (by simp)
  | a :: l, h => by
    rw [List.mapM_cons]
    exact RetsOff.bind' (h a (List.mem_cons_self ..)) fun b hb =>
      RetsOff.bind' (RetsOff.mapM_mem l fun x hx => h x (List.mem_cons_of_mem _ hx)) fun bs hbs =>
        RetsOff.pure' (by simpa [List.forall_mem_cons] using And.intro hb hbs)

end


open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6)

/-- **The `.ops` piece from its bundle** (the statement `stepStrOn_ops_of` proves): if every reached
`.ops` configuration of the `"todo"` run satisfies `OpsStrHyp`, then `StepStrOn .ops`. -/
def OpsStrOfStmt : Prop :=
  (∀ (p : Equiv.Fragment.Prog) (m : Module) (f : FnId) (fn : Func),
    Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → RunHypF6 p →
    mainIdx m = some f → m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    ∀ (l : List Event) (s1 : St),
      (letI : Who := Who.main; (IR.initModule m : M Unit)).run (oracleOf6 p m "todo") St.init =
        .ret l (.ok (), s1) →
      ∀ x, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x → strKind m x.1 = .ops →
        OpsStrHyp s1.mem.blocks.size x) →
  StepStrOn .ops

/-! ## The record-reading arms

The dispatcher `stepStrOn_ops_of_arms` is in `ArgvStrStepOpsRec`, which imports `ArgvStrBundles` for
`sb_pos`. -/

section
open Equiv.Whole.ArgvStrEq

/-- **The record-reading arms** (`icmp`, `cast`, `gep`: the `.ops` instructions that are not
`OpsPure`): at a related block's instruction, from a running frame whose environment is
`ValOffSb sb`, the step is `SS` on states whose addresses are off `sb`. -/
def OpsRecArms : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (sb : BlockId) (o : Orc), Equiv.Corr.CorrP p m → 0 < sb →
    ∀ (fr : FnFrame) (st : List CallFrame) (fn : Func) (b : Block) (i : Inst),
      m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some i →
      strInstKind i = .ops → ¬ OpsPure i → (∀ v ∈ fr.env.toList, ValOffSb sb v) →
      SS sb o (fun s => AddrsOffSb sb s.addrs) Eq (haveI : Who := Who.main;
          (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret)))
        (haveI : Who := Who.main;
          (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret)))

/-! ## The three record-reading arms

`OpsRecArms` split by instruction (`opsRecArms_of`): `OpsIcmpArm` and `OpsGepArm`,
`OpsCastArm` (it includes the `fpBitcast` conversions). -/


/-- The goal of one record-reading arm at the instruction `i` (`OpsRecArms`' binders). -/
def OpsArmAt (I : Inst → Prop) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (sb : BlockId) (o : Orc), Equiv.Corr.CorrP p m → 0 < sb →
    ∀ (fr : FnFrame) (st : List CallFrame) (fn : Func) (b : Block) (i : Inst),
      m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some i →
      I i → (∀ v ∈ fr.env.toList, ValOffSb sb v) →
      SS sb o (fun s => AddrsOffSb sb s.addrs) Eq (haveI : Who := Who.main;
          (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret)))
        (haveI : Who := Who.main;
          (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret)))

def OpsIcmpArm : Prop := OpsArmAt fun i => ∃ p ss t a b, i = .icmp p ss t a b
def OpsCastArm : Prop := OpsArmAt fun i => ∃ op fl src dst a, i = .cast op fl src dst a
def OpsGepArm : Prop := OpsArmAt fun i => ∃ fl t base idxs as, i = .gep fl t base idxs as

theorem opsRecArms_of (hI : OpsIcmpArm) (hC : OpsCastArm) (hG : OpsGepArm) : OpsRecArms := by
  intro p m sb o hc hsb fr st fn b i hf hb hi _ hpure hE
  cases i with
  | icmp => exact hI p m sb o hc hsb fr st fn b _ hf hb hi ⟨_, _, _, _, _, rfl⟩ hE
  | cast => exact hC p m sb o hc hsb fr st fn b _ hf hb hi ⟨_, _, _, _, _, rfl⟩ hE
  | gep => exact hG p m sb o hc hsb fr st fn b _ hf hb hi ⟨_, _, _, _, _, rfl⟩ hE
  | _ => exact (hpure trivial).elim

end

end Equiv.Whole.ArgvStrEq
