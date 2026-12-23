import Equiv.Whole.ArgvStrStepMem
import Equiv.Whole.ArgvStrBundles

/-!
# The `.mem` dispatcher: `MemStrOfStmt` from the memory intrinsics' arm

`MemStrOfStmt` (`ArgvStrStepMem`) asks for `StepStrOn .mem` from the `.mem` bundle `MemStrHyp`. A
`.mem` step (`strKind`, `ArgvStrStepKind`) is a function frame's `fnStep` at one of:

| head | run | proved |
|---|---|---|
| `load` | `checkInstEffect` (fast path, `MemStrHyp.free`), `Inst.exec`'s `memAccess` load (`MemStrEq.loadReq`) | here |
| `store` | `checkInstEffect` (fast path), `Inst.exec`'s `memAccess` store (`MemStrEq.storeVia`) | here |
| `call` of `memcpy`, `memmove`, `memset` | `beginCall`'s `.intrinsic` branch (`evalCallArgs`, `vaTailTag`/`hideFrame`, `Intrinsic.exec`, `callResult`) | `MemIntrArmStmt` |

Every other machine state has another kind (`strKind`), so it is absurd here.

**Statements.** `MemIntrG` (the memory intrinsics' states) and `MemIntrArmStmt` (their arm, a named
premise, in the shape of `ArgvStrStepCall.CallArmStmt`); `stepStrOn_mem_of_intr : MemIntrArmStmt →
MemStrOfStmt`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6)

/-- **The memory intrinsics' states**: a function frame at a `call` of kind `.mem` (`strInstKind`:
a call of the intrinsic `memcpy`, `memmove` or `memset`). -/
def MemIntrG (m : Module) : MState CallTarget CallFrame Ret → Prop
  | .exec (.fn fr) _ => ∃ fn b c, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
      b.insts[fr.pc]? = some (.call c) ∧ strInstKind (.call c) = .mem
  | _ => False

/-- **The memory intrinsics' arm of `.mem`**, as a statement (a named premise of
`stepStrOn_mem_of_intr`): at a reached
`"todo"` configuration `x` at a call of `memcpy`, `memmove` or `memset` (`MemIntrG`), under the
`.mem` bundle (`MemStrHyp`), the two `mstep` runs from `x`'s state and any `ArgvStrEq`-related one
are related (`SS`). A `Prop`; nothing assumes it. -/
def MemIntrArmStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (f : FnId) (fn : Func),
    Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → RunHypF6 p →
    mainIdx m = some f → m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    ∀ (l : List Event) (s1 : St),
      (letI : Who := Who.main; (IR.initModule m : M Unit)).run (oracleOf6 p m "todo") St.init =
        .ret l (.ok (), s1) →
      ∀ x, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
        MemStrHyp m s1.mem.blocks.size (oracleOf6 p m "todo") x → MemIntrG m x.1 →
        SS s1.mem.blocks.size (oracleOf6 p m "todo") (· = x.2) Eq
          (haveI : Who := Who.main;
            (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))
          (haveI : Who := Who.main;
            (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))

/-! ## The load and store arms, and the dispatcher -/

open FVM.SemM
open Equiv.Corr (OpdRel InstRel CodeRel)

section
variable {sb : BlockId} {o : Orc}

/-- Private copy of `ArgvStrStepAlloc`'s. -/
private theorem MemStrEq.addr?_isSome' {m m' : Mem} (h : MemStrEq sb m m') (p : PPtr) :
    (p.addr? m').isSome = (p.addr? m).isSome := by
  cases p with
  | val q =>
    simp only [PPtr.addr?_val, Mem.addrOf, Option.isSome_map]
    by_cases hq : q.blk = sb
    · obtain ⟨k, k', h1, h2, -⟩ := h.meta_sb
      rw [hq, h1, h2]; rfl
    · rw [h.meta_ne _ hq]
  | _ => rfl

private theorem SS.mapM' {α β : Type} {P : St → Prop} {f : α → M β}
    (hf : ∀ a, SS sb o (fun _ => True) Eq (f a) (f a)) :
    ∀ l : List α, SS sb o P Eq (l.mapM f) (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact SS.pure rfl
  | a :: l => by
    rw [List.mapM_cons]
    refine SS.bind' (SS.mono_pre (hf a) fun _ _ => trivial) fun b b' hb => ?_
    subst hb
    refine SS.bind' (SS.mapM' hf l) fun bs bs' hbs => ?_
    subst hbs
    exact SS.pure rfl

variable [Who]

private theorem applyLeaf_empty_ptr' (p : PPtr) :
    (ValMd.applyLeaf {} (.ptr p) : M Val) =
      IR.memRead (fun mm => .ok (if (p.addr? mm).isSome then .ptr p else .ptr .poison)) := by
  rw [ValMd.applyLeaf_ptr_mem]
  apply SemM.ext; intro o s
  rw [run_memRead, run_bind_ok (run_getMem o s)]
  cases h : p.addr? s.mem <;> simp [run_pure]

private theorem SS.applyLeaf_empty' {P : St → Prop} (v : Val) :
    SS sb o P Eq (ValMd.applyLeaf {} v : M Val) (ValMd.applyLeaf {} v) := by
  cases v with
  | int n x => cases x <;> exact SS.pure rfl
  | ptr p =>
    rw [applyLeaf_empty_ptr']
    exact SS.memRead_mem fun m m' h _ => by rw [h.addr?_isSome']
  | _ => exact SS.pure rfl

/-- `ValMd.apply {}`: the metadata-free value check reads only whether a pointer has an address. -/
theorem SS.apply_empty {P : St → Prop} (v : Val) :
    SS sb o P Eq (ValMd.apply {} v : M Val) (ValMd.apply {} v) := by
  have e : (ValMd.apply {} v : M Val) = ValMd.applyPoison {} v := by
    unfold ValMd.apply ValMd.applyPoison; simp only [Val.noFPClass_none]; cases v <;> simp
  rw [e]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    refine SS.bind' (SS.mapM' (fun a => SS.applyLeaf_empty' a) vs) fun _ _ h => ?_
    subst h; exact SS.pure rfl
  | _ => unfold ValMd.applyPoison; exact SS.applyLeaf_empty' _

end

section
variable {sb : BlockId} {o : Orc}

/-- **A plain operand's run** leaves the state unchanged and gives `OpdVal`. -/
theorem opdEval_post {a : Opd} (hp : OpdPlain a) (ρ : Env) {s : St} {l : List Event} {v : Val}
    {t : St} (h : (letI : Who := Who.main; (a.eval ρ : M Val)).run o s = .ret l (.ok v, t)) :
    t = s ∧ OpdVal o s ρ a v := by
  letI : Who := Who.main
  obtain ⟨r, h1, -⟩ := MemFree.opdEval ρ hp o s
  refine ⟨?_, l, t, h⟩
  rw [h1] at h; cases h; rfl

/-- The pointers `MemStrHyp.acc` allows: off `sb` with `SbAbove`, or poison. -/
def AccPtr (sb : BlockId) (mm : Mem) (q : PPtr) : Prop :=
  (∃ r : Ptr, q = .val r ∧ r.blk ≠ sb ∧ SbAbove sb mm r.blk) ∨ q = .poison

/-- **A load at an `AccPtr`** (`MemStrEq.loadUB`; poison is UB on both sides). -/
theorem SS.loadAcc [Who] {s0 : St} {q : PPtr} (hq : AccPtr sb s0.mem q) (t : Ty) (al : Nat)
    (bar : List (Nat × Nat)) :
    SS sb o (· = s0) Eq (LHeap.access ‹Who› (.load {} t q al [] none bar) : M Val)
      (LHeap.access ‹Who› (.load {} t q al [] none bar)) := by
  simp only [access_mem, memAccess_loadB, Mem.maskUnread_nil, Mem.loadViaUB_zero]
  refine SS.memRead fun s s' hP hm _ => ?_
  subst hP
  rcases hq with ⟨r, rfl, hr, hlow⟩ | rfl
  · exact hm.loadUB hr hlow bar t al
  · rfl

/-- **A store at an `AccPtr`** (`MemStrEq.storeVia`; poison is UB on both sides). -/
theorem SS.storeAcc [Who] {s0 : St} {q : PPtr} (hq : AccPtr sb s0.mem q) (t : Ty) (v : Val) (al : Nat) :
    SS sb o (· = s0) Eq (LHeap.access ‹Who› (.store {} t q v al none) : M Unit)
      (LHeap.access ‹Who› (.store {} t q v al none)) := by
  simp only [access_mem, memAccess_store]
  refine SS.memWrite fun s s' hP hm hB => ?_
  subst hP
  rcases hq with ⟨r, rfl, hr, hlow⟩ | rfl
  · exact hm.storeVia hB hr hlow {} t v al
  · exact ⟨fun m1 h => (nomatch h), fun e h => h⟩

/-- `resolveR` is the identity at an `AccPtr` (a pointer value or poison). -/
theorem resolveR_acc [Who] {mm : Mem} {q : PPtr} (hq : AccPtr sb mm q) (n al : Nat) :
    (q.resolveR n al : M (PPtr × Nat)) = pure (q, al) := by
  rcases hq with ⟨r, rfl, -⟩ | rfl <;> rfl

/-- `ArgvStrEq` keeps `addrBarSet`. -/
theorem addrBarSet_eq {s s' : St} (hs : ArgvStrEq sb s s') : s'.addrBarSet = s.addrBarSet := by
  rw [hs.rest]; simp only [StG.addrBarSet_mem]; rfl

/-- `ArgvStrEq` keeps `accessFree`. -/
theorem accessFree_eq {s s' : St} (hs : ArgvStrEq sb s s') : s'.accessFree = s.accessFree := by
  rw [hs.rest, St.accessFree_setMem]

/-- The pointer of an access operand, from `MemStrHyp.acc`'s disjunction. -/
theorem accPtr_of {mm : Mem} {v : Val}
    (h : (∃ r : Ptr, v = .ptr (.val r) ∧ r.blk ≠ sb ∧ SbAbove sb mm r.blk) ∨ v = .ptr .poison) :
    ∃ q, v = .ptr q ∧ AccPtr sb mm q := by
  rcases h with ⟨r, rfl, hr, hl⟩ | rfl
  · exact ⟨_, rfl, .inl ⟨r, rfl, hr, hl⟩⟩
  · exact ⟨_, rfl, .inr rfl⟩

/-- **The `load` arm**: a plain `load` (the shape `InstRel.load` fixes) whose pointer operand is an
access pointer (`MemStrHyp.acc`) under `accessFree` (`MemStrHyp.free`) steps in `SS … Eq`. -/
theorem ss_load {m : Module} (fr : FnFrame) (st : List CallFrame) {fn : Func} {b : Block}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b) {t : Ty} {p : Opd} {a : Nat}
    (hi : b.insts[fr.pc]? = some (.load t p a false {} none {})) (hp : OpdPlain p) (s0 : St)
    (hfree : s0.accessFree = true)
    (hacc : ∀ v, OpdVal o s0 fr.env p v →
      (∃ r : Ptr, v = .ptr (.val r) ∧ r.blk ≠ sb ∧ SbAbove sb s0.mem r.blk) ∨ v = .ptr .poison) :
    SS sb o (· = s0) Eq (haveI : Who := Who.main;
        (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main;
        (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  letI : Who := Who.main
  simp only [mstep, sem, fnStep, Module.func?, hf, pure_bind, Func.block?, hb, hi]
  simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, poisonInits,
      Inst.exec, pure_bind, bind_assoc]
  refine SS.map (Rv := Eq) _ _ ?_ fun _ _ h => h ▸ rfl
  refine SS.get_bind fun s s' hP hs hB => ?_
  subst hP
  have hf' : s'.accessFree = true := by rw [accessFree_eq hs]; exact hfree
  simp only [hfree, hf', ite_true, pure_bind, Bool.false_eq_true, ite_false]
  refine SS.toAt (P := (· = s)) ?_ rfl hs hB
  refine SS.bind_eq (Q := fun v t => t = s ∧ OpdVal o s fr.env p v) (SS.opdEval hp)
    (fun s1 l v t hs1 h => by subst hs1; exact opdEval_post hp _ h) fun v => ?_
  intro s1 s1' hQ hs1 hB1
  obtain ⟨rfl, hov⟩ := hQ
  obtain ⟨q, rfl, hq⟩ := accPtr_of (hacc v hov)
  refine SS.toAt (P := (· = s1)) ?_ rfl hs1 hB1
  simp only [Val.asPtr_ptr, pure_bind, resolveR_acc hq]
  refine SS.bind' (Rv := Eq) ?_ fun _ _ h => by subst h; exact SS.pure rfl
  split
  · refine SS.get_bind fun s2 s2' hP2 hs2 hB2 => ?_
    subst hP2
    rw [addrBarSet_eq hs2]
    exact (SS.bind' (SS.loadAcc hq _ _ _) fun v _ h => by subst h; exact SS.apply_empty v).toAt
      rfl hs2 hB2
  · exact SS.bind' (SS.loadAcc hq _ _ _) fun v _ h => by subst h; exact SS.apply_empty v

/-- **The `store` arm**, as `ss_load` (the value operand is plain, the pointer an access pointer). -/
theorem ss_store {m : Module} (fr : FnFrame) (st : List CallFrame) {fn : Func} {b : Block}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b) {t : Ty} {vo p : Opd}
    {a : Nat} (hi : b.insts[fr.pc]? = some (.store t vo p a false none {})) (hvo : OpdPlain vo)
    (hp : OpdPlain p) (s0 : St) (hfree : s0.accessFree = true)
    (hacc : ∀ v, OpdVal o s0 fr.env p v →
      (∃ r : Ptr, v = .ptr (.val r) ∧ r.blk ≠ sb ∧ SbAbove sb s0.mem r.blk) ∨ v = .ptr .poison) :
    SS sb o (· = s0) Eq (haveI : Who := Who.main;
        (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main;
        (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  letI : Who := Who.main
  simp only [mstep, sem, fnStep, Module.func?, hf, pure_bind, Func.block?, hb, hi]
  simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, poisonInits,
      Inst.exec, pure_bind, bind_assoc]
  refine SS.map (Rv := Eq) _ _ ?_ fun _ _ h => h ▸ rfl
  refine SS.get_bind fun s s' hP hs hB => ?_
  subst hP
  have hf' : s'.accessFree = true := by rw [accessFree_eq hs]; exact hfree
  simp only [hfree, hf', ite_true, pure_bind, Bool.false_eq_true, ite_false]
  refine SS.toAt (P := (· = s)) ?_ rfl hs hB
  refine SS.bind_eq (Q := fun _ t => t = s) (SS.opdEval hvo)
    (fun s1 l v t hs1 h => by subst hs1; exact (opdEval_post hvo _ h).1) fun w => ?_
  refine SS.bind_eq (Q := fun v t => t = s ∧ OpdVal o s fr.env p v)
    (SS.mono_pre (SS.opdEval hp) fun _ _ => trivial)
    (fun s1 l v t hs1 h => by subst hs1; exact opdEval_post hp _ h) fun v => ?_
  intro s1 s1' hQ hs1 hB1
  obtain ⟨rfl, hov⟩ := hQ
  obtain ⟨q, rfl, hq⟩ := accPtr_of (hacc v hov)
  refine SS.toAt (P := (· = s1)) ?_ rfl hs1 hB1
  simp only [Val.asPtr_ptr, pure_bind, resolveR_acc hq]
  refine SS.bind' (Rv := Eq) ?_ fun _ _ h => by subst h; exact SS.pure rfl
  exact SS.bind' (SS.storeAcc hq _ _ _) fun _ _ _ => SS.pure rfl



/-- **One `.mem` step**: at a `.mem` configuration `(c, s)` of a module related by `CorrP`, where
`MemStrHyp` holds, the step is in `SS … Eq` at `(· = s)`, given the memory intrinsics' arm at `c`
(used only when `c` is a call of `memcpy`/`memmove`/`memset`, `MemIntrG`). A `load` is `ss_load`, a
`store` `ss_store`; the related instruction (`InstRel`, from `CorrP`) gives their shapes and plain
operands. Every other machine state is not `.mem`. -/
theorem ss_mem_at {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m)
    {c : MState CallTarget CallFrame Ret} {s : St} (hk : strKind m c = .mem)
    (hH : MemStrHyp m sb o (c, s))
    (hI : MemIntrG m c → SS sb o (· = s) Eq
      (haveI : Who := Who.main; (mstep (sem {} m) c : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main; (mstep (sem {} m) c : M (MState CallTarget CallFrame Ret ⊕ Ret)))) :
    SS sb o (· = s) Eq
      (haveI : Who := Who.main; (mstep (sem {} m) c : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main; (mstep (sem {} m) c : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  match c, hk, hH, hI with
  | .call _ _, hk, _, _ => simp [strKind] at hk
  | .ret r [], hk, _, _ => simp [strKind] at hk
  | .ret _ (_ :: _), hk, _, _ => simp [strKind] at hk
  | .exec (.env e) st, hk, _, _ =>
    cases hx : e.exit with
    | some _ => simp [strKind, hx] at hk
    | none =>
      cases hd : m.decls[e.decl]? with
      | none => simp [strKind, hx, hd] at hk
      | some dc =>
        simp only [strKind, hx, hd] at hk
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hk
        split at hk <;> cases hk
  | .exec (.fn fr) st, hk, hH, hI =>
    cases hf' : m.funcs[fr.fn]? with
    | none => simp [strKind, hf'] at hk
    | some fn' =>
      cases hb : fn'.blocks[fr.blk]? with
      | none => simp [strKind, hf', hb] at hk
      | some b =>
        cases hi : b.insts[fr.pc]? with
        | none =>
          simp only [strKind, hf', hb, hi] at hk
          revert hk; cases b.term <;> simp [strTermKind]
        | some i =>
          simp only [strKind, hf', hb, hi] at hk
          have hhd : headInst m fr = some i := by simp [headInst, hf', hb, hi]
          obtain ⟨⟨ws, hw⟩, -⟩ := hc
          obtain ⟨d, w, -, -, hRf⟩ := Equiv.Whole.CallGlue.Forall3.get hw.funcs (by simpa using hf')
          obtain ⟨bid, vb, -, -, sc0, -, -, -, hC, -⟩ := hRf.blocks fr.blk b hb
          obtain ⟨sc', id, ins, md, hIR⟩ := codeRel_get hC hi
          cases hIR with
          | op hE => cases hE <;> simp [strInstKind] at hk
          | alloca => simp [strInstKind] at hk
          | load _ _ hpo =>
            exact ss_load fr st hf' hb hi (opdPlain_of_opdRel hpo) s hH.free
              (hH.acc fr st _ rfl hhd _ (by simp [accOpds]))
          | store _ _ hvo hpo =>
            exact ss_store fr st hf' hb hi (opdPlain_of_opdRel hvo) (opdPlain_of_opdRel hpo) s
              hH.free (hH.acc fr st _ rfl hhd _ (by simp [accOpds]))
          | @call _ _ _ _ _ _ _ cc _ => exact hI ⟨fn', b, cc, hf', hb, hi, hk⟩

end

/-- **The `.mem` dispatcher**: `MemStrOfStmt` from the memory intrinsics' arm, by `ss_mem_at` at
every reached `.mem` configuration (`MemStrHyp` from the bundle premise). -/
theorem stepStrOn_mem_of_intr (hI : MemIntrArmStmt) : MemStrOfStmt := by
  intro hO p m f fn hp hc hR hmi hf hty l s1 hrun
  apply stepStrSim_of_SSAt
  rintro ⟨c, s⟩ x' ⟨hReach, hk⟩ hxx
  have hH := hO p m f fn hp hc hR hmi hf hty l s1 hrun (c, s) hReach hk
  exact SS.toAt (ss_mem_at hc hk hH (hI p m f fn hp hc hR hmi hf hty l s1 hrun _ hReach hH)) rfl
    hxx.2.1 hxx.2.2

end Equiv.Whole.ArgvStrEq
