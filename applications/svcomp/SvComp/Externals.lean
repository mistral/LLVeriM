import SvComp.Logic

/-!
# Program-logic support for the admitted externals with arguments

`Spec.call_nondet` (`SvComp/Logic.lean`) covers the `__VERIFIER_nondet_*` integer functions. This
module covers the other admitted environment calls that take arguments:

* `Spec.beginCall_decl`: the start of a direct call with arguments to an external declaration
  that is not a nondet integer function, which resolves to the call target `.decl d`;
* `Spec.call_nondetMemory`: `__VERIFIER_nondet_memory(p, n)` (`nondetMemoryStep`), for a range
  the call may write, writes `n` defined data bytes that every list of environment answers may
  give (`nondetBytes`);
* `Spec.call_memcmp`: `memcmp(p, q, n)` (`Libc.Fn.memcmp`), for ranges whose bytes are all
  defined data (`memcmpOrder`), returns an `int` of the comparison's sign whose magnitude every
  environment answer may give (`Libc.cmpResult`).

Both call specs take the call site without function attributes, Clang's form, and the access fast
path (`St.accessFree`), as the memory intrinsics' specs do (`Spec.exec_memcpy`); their static side
conditions (`nondetMemoryOf`, `memcmpOf`, `Unmonitored`) close by `rfl` on a literal module.
-/

open Std.WP Lean.Order

namespace SvComp

open LLVM2Lean FVM LLVM2Lean.IR

/-! ## Environment answers -/

/-- `n` environment answers advance the environment counter `n` times. -/
def bumpEnv : Nat → St → St
  | 0, s => s
  | n + 1, s => bumpEnv n (HasTicks.bump s .env)

theorem bumpEnv_mem : ∀ (n : Nat) (s : St), (bumpEnv n s).mem = s.mem
  | 0, _ => rfl
  | n + 1, s => bumpEnv_mem n (HasTicks.bump s .env)

theorem bumpEnv_accessFree : ∀ (n : Nat) (s : St), (bumpEnv n s).accessFree = s.accessFree
  | 0, _ => rfl
  | n + 1, s => bumpEnv_accessFree n (HasTicks.bump s .env)

/-- `n` environment answers: some `n` naturals, the counter advanced `n` times. -/
theorem run_chooseEnvs (o : Orc) : ∀ (n : Nat) (s : St), ∃ ks : List Nat, ks.length = n ∧
    (chooseEnvs n : M (List Nat)).run o s = .ret [] (.ok ks, bumpEnv n s)
  | 0, s => ⟨[], rfl, rfl⟩
  | n + 1, s => by
    obtain ⟨ks, hl, hr⟩ := run_chooseEnvs o n (HasTicks.bump s .env)
    refine ⟨o.get .env (HasTicks.tick s .env) :: ks, by simp [hl], ?_⟩
    rw [chooseEnvs, run_bind_ret (x := (chooseEnv : M Nat)) rfl, run_bind_ret hr]
    rfl

/-- **A library call's area on the fast path** (`Libc.cArea`): a range that passes the access check
in an object whose lifetime has not ended is the pointer itself, nothing masked, the state kept. -/
theorem run_cArea_free {q : Ptr} {n : Nat} {acc : Mem.Access} {o : Orc} {s : St} {k : BlockMeta}
    (hck : s.mem.check q n 1 acc = .ok k) (hlv : k.live ≠ .dead) (hf : s.accessFree = true) :
    (Libc.cArea (.ptr (.val q)) n acc : M (Ptr × List Nat × Option InitPz)).run o s =
      .ret [] (.ok (q, [], none), s) := by
  obtain ⟨-, hk, -, hhk, hw, -, -, -, hr⟩ := Mem.check_eq_ok_iff.mp hck
  have hr' : s.mem.reused k = false := by
    cases acc with
    | read => exact hr rfl
    | write => exact Mem.reused_of_live_ne (by rw [(hw rfl).1]; decide)
  have hlv' : s.mem.livenessOf q.blk = ⟨k.live, false, false, k.noModRef⟩ := by
    simp [Mem.livenessOf, hk, hhk, hr']
  have hrec : Mem.checkRec (s.mem.fixedOf q.blk) ⟨k.live, false, false, k.noModRef⟩ q n 1 acc =
      .ok (k.fixed, ⟨k.live, false, false, k.noModRef⟩) := by
    have h := Mem.check_map_eq s.mem q n 1 acc
    rw [hck, hlv'] at h
    simpa [Except.map, hhk, hr'] using h.symm
  have hrecC : Mem.checkRecC (s.mem.fixedOf q.blk) ⟨k.live, false, false, k.noModRef⟩ q n 1 acc =
      .ok (k.fixed, ⟨k.live, false, false, k.noModRef⟩) := Mem.checkRecC_eq_ok.mpr hrec
  unfold Libc.cArea
  simp only [Val.asPtr_ptr, pure_bind, Mem.deref, liftExcept_ok]
  rw [SemM.run_bind_ok (run_access_fixedOf _ _ _)]
  simp only [T.prepend_nil]
  rw [SemM.run_bind_ok (run_access_liveOf _ _ _)]
  simp only [T.prepend_nil, hlv', Bool.false_eq_true, false_and, ↓reduceIte, hrecC, liftExcept_ok,
    pure_bind, beq_iff_eq, hlv]
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]; rfl
  · simp only [hn, ↓reduceIte]
    cases acc with
    | write =>
      simp only [↓reduceIte, discard, LawfulFunctor.map_const, Function.comp_apply,
        map_eq_pure_bind, bind_assoc, pure_bind]
      rw [SemM.run_bind_ok (checkEffect_run_free _ n true o s hf), T.prepend_nil]
      rfl
    | read =>
      simp only [reduceCtorEq, ↓reduceIte]
      have hr := checkEffect_run_free (.val q) n false o s hf
      have hz := unmarkedInits_of_run_nil hr
      unfold checkRead
      simp only [bind_assoc]
      rw [M.run_get_bind, SemM.run_bind_ok (checkEffect_defer_of_ok true hr), T.prepend_nil,
        readInits_of_run_ok hr, hz]
      rfl

/-- **`__VERIFIER_nondet_memory(p, n)` on the fast path**, its range writable in a live object:
it writes `n` bytes chosen by the environment and changes nothing else. -/
theorem nondetMemoryStep_run (o : Orc) (s : St) (d : DeclId) (tys : List Ty) (p : Ptr)
    (n : BitVec 64) (hf : s.accessFree = true) {k : BlockMeta}
    (hk : s.mem.check p n.toNat 1 .write = .ok k) (hl : k.live ≠ .dead) :
    ∃ ks : List Nat, ks.length = n.toNat ∧
      (nondetMemoryStep { decl := d, args := [.ptr (.val p), .int 64 (.val n)], argTys := tys }).run
        o s = .ret [] (.ok (.ret .unit), (bumpEnv n.toNat s).setMem
          (s.mem.writeBytes p.blk p.off.toNat (nondetBytes ks))) := by
  obtain ⟨ks, hl', hr⟩ := run_chooseEnvs o n.toNat s
  refine ⟨ks, hl', ?_⟩
  simp only [nondetMemoryStep, show ((({} : FnAttrs) == {}) = true) from rfl, ↓reduceIte,
    Libc.natArg, Val.asInt_int, pure_bind]
  have hpre := run_cArea_free (o := o) hk hl hf
  rw [run_bind_ret hpre]
  dsimp only
  rw [run_bind_ret hr]
  simp only [memWrite, getMem, bind_assoc, pure_bind]
  rw [M.run_get_bind]
  simp only [St.view_eq, bumpEnv_mem, liftExcept_ok, pure_bind]
  rfl

theorem nondetMemoryDecl_attrs {dc : Decl} (h : nondetMemoryDecl dc = true) :
    dc.name = nondetMemoryName ∧ dc.attrs = {} := by
  simp only [nondetMemoryDecl, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.2⟩

/-- The adapter's call of an admitted `__VERIFIER_nondet_memory` declaration from a call site
with no attribute is its step (`nondetMemoryStep`). -/
theorem call_nondetMemory_eq {cfg : Config} {m : Module} {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (hn : nondetMemoryDecl dc = true) (args : List Val)
    (tys : List Ty) (hu : Unmonitored cfg m ⟨.decl d, args, tys, {}⟩) :
    call cfg m ⟨.decl d, args, tys, {}⟩ =
      nondetMemoryStep { decl := d, args := args, argTys := tys } := by
  have hdecl : m.decl? d = pure dc := by simp [Module.decl?, hd]
  obtain ⟨hname, hatt⟩ := nondetMemoryDecl_attrs hn
  have hnd : nondetDecl dc = false := by simp [nondetDecl, hname, nondetMemoryName, nondetWidth]
  rw [call, callBig_unfold, init_unmonitored hu]
  simp only [IR.init, hdecl, pure_bind]
  rw [iter_unfold]
  simp only [bigStep, SvComp.sem, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hdecl,
    pure_bind, hnd, hn, bind_assoc, hatt]
  have hm : ({} : FnAttrs).meet {} = {} := rfl
  simp only [hm, bigK_ret]
  conv => rhs; rw [← bind_pure (nondetMemoryStep _)]
  congr 1



/-- The static checks of a direct call with arguments to the external declaration `d` that is not
a `__VERIFIER_nondet_*` integer function (whose calls `Spec.beginCall_nondet` takes): the checks of
any direct call to a declaration (`Own.declOK`), decided on the literal module (by `rfl`). -/
def declCallOK (m : Module) (d : DeclId) (fty : FnTy) (args : List Arg) (ra : ParamAttrs)
    (site : FnAttrs) : Bool :=
  (nondetWidthOf m d).isNone && !ra.noalias && Own.declOK m d fty args ra site

/-- **A direct call with arguments to an external declaration**: its arguments, checked against
the call site's and the declaration's attributes, then the call target `.decl d`
(`Own.Spec.beginCall_decl`, which the walks over owned memory take). The static checks are a side
condition decided on the literal module. -/
@[spec] theorem Spec.beginCall_decl (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env)
    (d : DeclId) (fty : FnTy) (args : List Arg) (attrs : FnAttrs) (ra : ParamAttrs) (tk : TailKind)
    (md : ValMd) (cc : Option CallConv) (h : declCallOK m d fty args ra attrs = true)
    (Q : CallTarget ⊕ Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (beginCall cfg m fn ρ ⟨.external d, fty, args, attrs, ra, tk, md, cc⟩)
      (wp (do
          let vs ← evalCallArgs cfg
            (Call.copyCharge ⟨.external d, fty, args, attrs, ra, tk, md, cc⟩ cfg) ρ
            ((m.decls[d]?.map (·.paramAttrs.map ParamAttrs.valueChecks)).getD []) 0 args
          pure (Sum.inl ⟨.decl d, vs, args.map (·.ty), attrs⟩) : M (CallTarget ⊕ Val)) Q E)
      Q E := by
  simp only [declCallOK, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hsite : Code.siteAttrs m attrs ra (.decl d) = attrs := by simp [Code.siteAttrs, h.1.2]
  simpa only [hsite] using Own.Spec.beginCall_decl cfg m fn ρ d fty args attrs ra tk md cc h.2 Q E

/-- A call site with empty return attributes leaves `Code.siteAttrs` unchanged. -/
theorem siteAttrs_empty (m : Module) (a : FnAttrs) (c : Code) :
    Code.siteAttrs m a {} c = a := by cases c <;> rfl

/-- Whether `d` is an admitted `__VERIFIER_nondet_memory` declaration of `m`; decided on a
literal module by `rfl`. -/
def nondetMemoryOf (m : Module) (d : DeclId) : Bool := (m.decls[d]?).any nondetMemoryDecl

/-- **A call of `__VERIFIER_nondet_memory(p, n)`** (`nondetMemoryStep`, the environment frame of
`SvComp.sem`): on the fast path, with the `n` bytes at `p` writable in a live object (`Mem.check`),
every list of `n` environment answers is a possible run, which writes their bytes
(`nondetBytes`) at `p` and advances the environment counter `n` times (`bumpEnv`); nothing else
changes. The side conditions close by `rfl` on a literal module. -/
@[spec] theorem Spec.call_nondetMemory {cfg : Config} {m : Module} {d : DeclId} {tys : List Ty}
    {p : Ptr} {n : BitVec 64} (hn : nondetMemoryOf m d = true)
    (hu : Unmonitored cfg m ⟨.decl d, [.ptr (.val p), .int 64 (.val n)], tys, {}⟩)
    (Q : Ret → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (call cfg m ⟨.decl d, [.ptr (.val p), .int 64 (.val n)], tys, {}⟩)
      (fun o s h => s.accessFree = true ∧
        (∃ k, s.mem.check p n.toNat 1 .write = .ok k ∧ k.live ≠ .dead) ∧
        ∀ ks : List Nat, ks.length = n.toNat →
          Q (.ret .unit) o ((bumpEnv n.toNat s).setMem
            (s.mem.writeBytes p.blk p.off.toNat (nondetBytes ks))) h) Q E := by
  obtain ⟨dc, hd, hdc⟩ : ∃ dc, m.decls[d]? = some dc ∧ nondetMemoryDecl dc = true := by
    unfold nondetMemoryOf at hn
    cases hd : m.decls[d]? with
    | none => simp [hd] at hn
    | some dc => exact ⟨dc, rfl, by simpa [hd] using hn⟩
  refine ⟨fun o s h ⟨hf, ⟨k, hk, hl⟩, hq⟩ => ?_⟩
  rw [call_nondetMemory_eq hd hdc _ _ hu]
  obtain ⟨ks, hlen, hr⟩ := nondetMemoryStep_run o s d tys p n hf hk hl
  rw [M.wp_of_run hr]
  exact hq ks hlen

/-! ## `memcmp` -/

/-- The order `memcmp(p, q, n)` finds in memory `mm`, when the call is defined: both ranges pass
the access check of a read (`Mem.check`) in objects whose lifetime has not ended, and every byte
of both is defined data (`cmpBytes`). `none` when the call is UB. -/
def memcmpOrder (mm : Mem) (p q : Ptr) (n : Nat) : Option Ordering := do
  let kp ← (mm.check p n 1 .read).toOption
  let kq ← (mm.check q n 1 .read).toOption
  if kp.live = .dead ∨ kq.live = .dead then none
  let xs ← (mm.byvalBytes (.val p) n 1).toOption
  let ys ← (mm.byvalBytes (.val q) n 1).toOption
  cmpBytes (xs.map mm.resolveByte) (ys.map mm.resolveByte)

/-- At `Mem` a byte's resolution reads the fragment's block record: `Mem.resolveByte`. -/
theorem run_byteResolveR (b : Byte) (o : Orc) (s : St) :
    (Byte.resolveR (H := Mem) b).run o s = .ret [] (.ok (s.mem.resolveByte b), s) := by
  cases b <;> rfl

/-- At `Mem` resolving bytes is `Mem.resolveByte` on each, the state unchanged. -/
theorem run_bytesResolveR : ∀ (bs : List Byte) (o : Orc) (s : St),
    (Bytes.resolveR (H := Mem) bs).run o s = .ret [] (.ok (bs.map s.mem.resolveByte), s)
  | [], _, _ => rfl
  | b :: bs, o, s => by
    simp only [Bytes.resolveR, List.mapM_cons]
    rw [run_bind_ret (run_byteResolveR b o s)]
    have := run_bytesResolveR bs o s
    simp only [Bytes.resolveR] at this
    rw [run_bind_ret this]
    rfl

/-- **`memcmp(p, q, n)` on the fast path**: the comparison `memcmpOrder` finds, signed by one
environment answer (`cmpResult`). -/
theorem memcmpStep_run (o : Orc) (s : St) (d : DeclId) (tys : List Ty) (p q : Ptr)
    (n : BitVec 64) (ord : Ordering)
    (hf : s.accessFree = true) (ho : memcmpOrder s.mem p q n.toNat = some ord) :
    (memcmpStep { decl := d, args := [.ptr (.val p), .ptr (.val q), .int 64 (.val n)], argTys := tys }).run
      o s =
      .ret [] (.ok (.ret (.int 32 (.val (cmpResult ord (o.get .env (HasTicks.tick s .env)))))),
        HasTicks.bump s .env) := by
  simp only [memcmpOrder, Option.bind_eq_bind] at ho
  cases hkp : s.mem.check p n.toNat 1 .read with
  | error _ => simp [hkp, Except.toOption] at ho
  | ok kp =>
  cases hkq : s.mem.check q n.toNat 1 .read with
  | error _ => simp [hkp, hkq, Except.toOption] at ho
  | ok kq =>
  cases hxs : s.mem.byvalBytes (.val p) n.toNat 1 with
  | error _ => simp [hkp, hkq, hxs, Except.toOption] at ho
  | ok xs =>
  cases hys : s.mem.byvalBytes (.val q) n.toNat 1 with
  | error _ => simp [hkp, hkq, hxs, hys, Except.toOption] at ho
  | ok ys =>
  simp only [hkp, hkq, hxs, hys, Except.toOption, Option.bind_some] at ho
  split at ho
  · cases ho
  rename_i hlive
  simp only [not_or] at hlive
  have hrx : (LHeap.access (H := Mem) mainWho (.byvalBytes (.val p) n.toNat 1 [])).run o s =
      .ret [] (.ok xs, s) := by
    simp only [access_mem, memAccess, Mem.maskUnread_nil, memRead, getMem, bind_assoc, pure_bind]
    rw [M.run_get_bind]; simp only [St.view_eq, hxs, liftExcept_ok]; rfl
  have hry : (LHeap.access (H := Mem) mainWho (.byvalBytes (.val q) n.toNat 1 [])).run o s =
      .ret [] (.ok ys, s) := by
    simp only [access_mem, memAccess, Mem.maskUnread_nil, memRead, getMem, bind_assoc, pure_bind]
    rw [M.run_get_bind]; simp only [St.view_eq, hys, liftExcept_ok]; rfl
  have hlp' : kp.live ≠ .dead := hlive.1
  have hlq' : kq.live ≠ .dead := hlive.2
  simp only [memcmpStep, show ((({} : FnAttrs) == {}) = true) from rfl, ↓reduceIte,
    Libc.natArg, Val.asInt_int, pure_bind]
  rw [run_bind_ret (run_cArea_free hkp hlp' hf)]
  dsimp only
  rw [run_bind_ret (run_cArea_free hkq hlq' hf), run_bind_ret hrx,
    run_bind_ret (run_bytesResolveR _ _ _), run_bind_ret hry,
    run_bind_ret (run_bytesResolveR _ _ _)]
  simp only [poisonInits_none, pure_bind, ho]
  rfl

theorem memcmpDecl_attrs {dc : Decl} (h : memcmpDecl dc = true) :
    dc.name = "memcmp" ∧ dc.attrs = {} := by
  simp only [memcmpDecl, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.2⟩

/-- The adapter's call of an admitted `memcmp` declaration from a call site with no attribute is
its step (`memcmpStep`). -/
theorem call_memcmp_eq {cfg : Config} {m : Module} {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (hm : memcmpDecl dc = true) (args : List Val)
    (tys : List Ty) (hu : Unmonitored cfg m ⟨.decl d, args, tys, {}⟩) :
    call cfg m ⟨.decl d, args, tys, {}⟩ =
      memcmpStep { decl := d, args := args, argTys := tys } := by
  have hdecl : m.decl? d = pure dc := by simp [Module.decl?, hd]
  obtain ⟨hname, hatt⟩ := memcmpDecl_attrs hm
  have hnd : nondetDecl dc = false := by simp [nondetDecl, hname, nondetWidth]
  have hnm : nondetMemoryDecl dc = false := by simp [nondetMemoryDecl, hname, nondetMemoryName]
  rw [call, callBig_unfold, init_unmonitored hu]
  simp only [IR.init, hdecl, pure_bind]
  rw [iter_unfold]
  simp only [bigStep, SvComp.sem, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hdecl,
    pure_bind, hnd, hnm, hm, bind_assoc, hatt]
  have hmeet : ({} : FnAttrs).meet {} = {} := rfl
  simp only [hmeet, bigK_ret]
  conv => rhs; rw [← bind_pure (memcmpStep _)]
  congr 1

/-- Whether `d` is an admitted `memcmp` declaration of `m`; decided on a literal module by `rfl`.
-/
def memcmpOf (m : Module) (d : DeclId) : Bool := (m.decls[d]?).any memcmpDecl

/-- **A call of `memcmp`** (`memcmpStep`, under the adapter): defined when both ranges are
readable in live objects and hold defined data bytes (`memcmpOrder`), on the fast path
(`St.accessFree`); the result is an `int` of the sign of the comparison (`cmpResult`), its
magnitude every environment answer, and the call advances the environment oracle's counter and
changes nothing else. -/
@[spec] theorem Spec.call_memcmp {cfg : Config} {m : Module} {d : DeclId} {tys : List Ty}
    {p q : Ptr} {n : BitVec 64} (hd : memcmpOf m d = true)
    (hu : Unmonitored cfg m
      ⟨.decl d, [.ptr (.val p), .ptr (.val q), .int 64 (.val n)], tys, {}⟩)
    (Q : Ret → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (call cfg m ⟨.decl d, [.ptr (.val p), .ptr (.val q), .int 64 (.val n)], tys, {}⟩)
      (fun o s h => s.accessFree = true ∧
        ∃ ord, memcmpOrder s.mem p q n.toNat = some ord ∧
          ∀ k : Nat, Q (.ret (.int 32 (.val (cmpResult ord k)))) o
            (HasTicks.bump s .env) h) Q E := by
  obtain ⟨dc, hdc, hm⟩ : ∃ dc, m.decls[d]? = some dc ∧ memcmpDecl dc = true := by
    unfold memcmpOf at hd
    cases h : m.decls[d]? with
    | none => simp [h] at hd
    | some dc => exact ⟨dc, rfl, by simpa [h] using hd⟩
  refine ⟨fun o s h ⟨hf, ord, ho, hQ⟩ => ?_⟩
  rw [call_memcmp_eq hdc hm _ _ hu]
  rw [M.wp_of_run (memcmpStep_run o s d tys p q n ord hf ho)]
  exact hQ _

/-! ## The two calls over owned memory

The call specifications above are whole-state; the body walks (`llvm_bwalk`, `llvm_lvcgen`) take a
call through a local triple of it, which owns the memory the call touches and passes any other owned
memory (the frame rule), in the relative shape `body_call_keepE` and `ltripleL_call_keepTo` take
(`s = s₀ ∧ A s` before, the answer and a relation to `s₀` after):

* `ltripleL_call_nondetMemory`: `__VERIFIER_nondet_memory(p, n)`, `n ≠ 0`, from the `n` cells at
  `p` owned in full whatever they hold (`ownOut`), to the same cells holding `n` data bytes the
  environment chose (`ownNondet`);
* `ltripleL_call_memcmp`: `memcmp(p, q, n)` of two owned data-byte arrays (`ownArr`, any
  permission), the comparison decided by their bytes, the arrays kept.

Both leave their caller its stack, its blocks' records and its `tagged` flag (`KeptGT`): what a
caller's facts on the fast path need to cross the call (`KeptGT.accessFree`, `KeptGT.kindsFree`,
`KeptGT.accessOK`). -/

section Own
open FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp MemModel

/-- **What the environment's calls with arguments leave their caller**: its stack and its blocks'
records (`KeptG`), and its `tagged` flag. -/
def KeptGT (s₀ s : St) : Prop := KeptG s₀ s ∧ s.tagged = s₀.tagged

/-- **The cells `[p, p + n)` holding `n` data bytes the environment chose** (`nondetBytes`), owned
in full with their block's record. -/
def ownNondet (p : Ptr) (n : Nat) : LProp :=
  fun r => ∃ ks : List Nat, ks.length = n ∧ ownArr p Perm.full (nondetBytes ks) r

theorem KeptGT.accessFree {s₀ s : St} (hk : KeptGT s₀ s) (h : s₀.accessFree = true) :
    s.accessFree = true := by
  simp only [StG.accessFree] at h ⊢
  rw [hk.1.acts, hk.1.errno, hk.2]; exact h

theorem KeptGT.kindsFree {s₀ s : St} (hk : KeptGT s₀ s)
    (h : s₀.acts.all (·.kindsFree) = true) : s.acts.all (·.kindsFree) = true := by
  rw [hk.1.acts]; exact h

theorem KeptGT.accessOK {s₀ s : St} (hk : KeptGT s₀ s) {p : Ptr} {n a : Nat} {acc : Mem.Access}
    (h : AccessOK (globOf s₀.mem) p n a acc) : AccessOK (globOf s.mem) p n a acc :=
  hk.1.guardsKept.accessOK h

/-- `n` environment answers change only the counters. -/
theorem bumpEnv_setTicks : ∀ (n : Nat) (s : St), ∃ t, bumpEnv n s = s.setTicks t
  | 0, s => ⟨s.ticks, by cases s; rfl⟩
  | n + 1, s => by
    obtain ⟨t, ht⟩ := bumpEnv_setTicks n (HasTicks.bump s .env)
    exact ⟨t, by rw [bumpEnv, ht]; rfl⟩

/-- **`__VERIFIER_nondet_memory(p, n)` over owned memory**, `n ≠ 0` (`Spec.call_nondetMemory`):
from a caller state `s₀` on the fast path where the `n` bytes at `p` are writable (`AccessOK`),
with those cells owned in full whatever they hold (`ownOut`), the call returns and the cells hold
`n` data bytes the environment chose (`ownNondet`); the caller keeps its stack, its blocks'
records and its `tagged` flag (`KeptGT`). Any other owned memory passes the call. -/
theorem ltripleL_call_nondetMemory {cfg : Config} {m : Module} {d : DeclId} {tys : List Ty}
    (hd : nondetMemoryOf m d = true) (p : Ptr) (n : Nat) (hn0 : n ≠ 0) (hn64 : n < 2 ^ 64)
    (hu : Unmonitored cfg m
      ⟨.decl d, [.ptr (.val p), .int 64 (.val (BitVec.ofNat 64 n))], tys, {}⟩)
    (f : BlockId × Nat → Option Byte) (s₀ : St) {D : DivPost Event} :
    LTriple stL (call cfg m ⟨.decl d, [.ptr (.val p), .int 64 (.val (BitVec.ofNat 64 n))], tys,
        {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ s.accessFree = true ∧
          AccessOK (globOf s.mem) p n 1 .write) ∧ ownOut p n f r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptGT s₀ s) ∧ ownNondet p n r)
      (fun _ _ _ _ => False) D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, hown₀⟩ => ?_⟩
  obtain ⟨⟨hs, hf, hG⟩, hown⟩ := own_sep_pure.1 hown₀
  subst hs
  clear hown₀
  obtain ⟨r, c, hj, a, b, hab, hR, hb⟩ := hown
  obtain ⟨ac, hac, hbac⟩ := Res.Join.assoc hab.comm hj.comm
  have hli : infoOf s.mem p.blk = some .alive := Res.info_of_join hbac.comm hb.2.2.1
  obtain ⟨k, -, hkl, hck⟩ := check_of_guard hG hli (by decide) (fun _ => rfl)
  have htn : (BitVec.ofNat 64 n).toNat = n := by simp [Nat.mod_eq_of_lt hn64]
  refine (Spec.call_nondetMemory hd hu _ _).le_wp o s hi
    ⟨hf, ⟨k, by rw [htn]; exact hck, by rw [hkl]; decide⟩, fun ks hks => ?_⟩
  rw [htn] at hks ⊢
  -- The write is the store of a byte-typed value of `n` bytes, whose `LocalG` frames the rest.
  have hsz : (Ty.byte (8 * n)).storeSize = n := by
    simp only [Ty.storeSize, Ty.layout, Layout.storeSize]; omega
  have hlen : (nondetBytes ks).length = n := by simp [nondetBytes, hks]
  have henc : encode (.byte (8 * n)) (.byte (nondetBytes ks)) = nondetBytes ks := by
    simp only [encode, hlen]; rw [ite_eq_left (by omega)]
  have hloc := store_localG (.byte (8 * n)) p (.byte (nondetBytes ks)) 1
    (by simp only [Ty.storable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega)
    (by simp only [Ty.admits, beq_iff_eq, hlen]; omega) Perm.full f
  rw [hsz, henc] at hloc
  have hrun : MemModel.run (μ := Mem) (Op.store {} (.byte (8 * n)) (.val p)
      (.byte (nondetBytes ks)) 1) s.mem =
      .ok ((), s.mem.writeBytes p.blk p.off.toNat (nondetBytes ks)) := by
    show unitAns (s.mem.store (.byte (8 * n)) (.val p) (.byte (nondetBytes ks)) 1) = _
    have hst : (Ty.byte (8 * n)).storable = true := by
      simp only [Ty.storable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
    have had : (Ty.byte (8 * n)).admits (.byte (nondetBytes ks)) = true := by
      simp only [Ty.admits, beq_iff_eq, hlen]; omega
    simp [Mem.store, Mem.deref, hst, had, hsz, hck, henc, bind, Except.bind, pure, Except.pure,
      unitAns]
  have hpost := hloc s.mem b ac hwf hG hbac.comm hb
  rw [hrun] at hpost
  obtain ⟨-, b', hb', hj'⟩ := hpost
  obtain ⟨ab', hab', hcab'⟩ := Res.Join.assoc hac.comm hj'
  obtain ⟨t, ht⟩ := bumpEnv_setTicks n s
  rw [ht]
  refine ⟨Mem.Wf.writeBytes_of_check hwf hck hlen, ab', c, hcab', a, b', hab', hR,
    ⟨rfl, ⟨⟨⟨rfl, rfl, rfl, id, rfl, rfl⟩, Nat.le_refl _⟩, rfl⟩, rfl⟩, ks, hks, ?_⟩
  unfold ownArr
  rw [hlen]
  exact hb'

/-- **An owned array the access guard lets read is what `memcmp` reads**: the check passes in its
alive block, and the bytes the read finds (`Mem.byvalBytes`) are the owned ones. -/
theorem byvalBytes_of_ownArr {m : Mem} {c b : MemInst.LRes} {p : Ptr} {π : Perm} {bs : List Byte}
    (hj : InView c b m) (hb : ownArr p π bs b) (hG : AccessOK (globOf m) p bs.length 1 .read) :
    ∃ k, m.meta? p.blk = some k ∧ m.check p bs.length 1 .read = .ok k ∧ k.live = .alive ∧
      m.byvalBytes (.val p) bs.length 1 = .ok bs := by
  have hli : infoOf m p.blk = some .alive := Res.info_of_join hj hb.2.2.1
  obtain ⟨k, hk, hkl, hck⟩ := check_of_guard hG hli (by decide) (fun h => nomatch h)
  refine ⟨k, hk, hck, hkl, ?_⟩
  unfold Mem.byvalBytes
  by_cases h0 : bs.length = 0
  · rw [List.length_eq_zero_iff.mp h0]; rfl
  · simp only [h0, ↓reduceIte, Mem.deref, hck, bind, Except.bind, pure, Except.pure]
    rw [bytesOf_eq_readOwned hkl (fun l hl => Res.cell_of_join hj (hb.1 l hl)),
      readOwned_arrCells]

/-- **`memcmp(p, q, n)` over owned memory** (`Spec.call_memcmp`): from a caller state `s₀` on the
fast path, no live activation restricting inaccessible memory, both `n`-byte ranges readable
(`AccessOK`) and owned at any permissions as data bytes `xs` and `ys` (`ownArr`), the call returns
an `int` of the sign of their comparison `ord` (`Libc.cmpResult`, its magnitude any environment
answer) and keeps both arrays; the caller keeps its stack, its blocks' records and its `tagged`
flag (`KeptGT`). Any other owned memory passes the call. -/
theorem ltripleL_call_memcmp {cfg : Config} {m : Module} {d : DeclId} {tys : List Ty}
    (hd : memcmpOf m d = true) (p q : Ptr) (π π' : Perm) (xs ys : List (BitVec 8)) (n : Nat)
    (hx : xs.length = n) (hy : ys.length = n) (hn64 : n < 2 ^ 64) (ord : Ordering)
    (hord : cmpBytes (xs.map Byte.ofBits) (ys.map Byte.ofBits) = some ord)
    (hu : Unmonitored cfg m
      ⟨.decl d, [.ptr (.val p), .ptr (.val q), .int 64 (.val (BitVec.ofNat 64 n))], tys, {}⟩)
    (s₀ : St) {D : DivPost Event} :
    LTriple stL (call cfg m ⟨.decl d, [.ptr (.val p), .ptr (.val q),
        .int 64 (.val (BitVec.ofNat 64 n))], tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ s.accessFree = true ∧ s.acts.all (·.kindsFree) = true ∧
          AccessOK (globOf s.mem) p n 1 .read ∧ AccessOK (globOf s.mem) q n 1 .read) ∧
        (ownArr p π (xs.map Byte.ofBits) ∗ ownArr q π' (ys.map Byte.ofBits)) r)
      (fun v _ s _ r => ((∃ k, v = .ret (.int 32 (.val (cmpResult ord k)))) ∧
          KeptGT s₀ s) ∧
        (ownArr p π (xs.map Byte.ofBits) ∗ ownArr q π' (ys.map Byte.ofBits)) r)
      (fun _ _ _ _ => False) D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, hown₀⟩ => ?_⟩
  obtain ⟨⟨hs, hf, _, hGp, hGq⟩, hown⟩ := own_sep_pure.1 hown₀
  subst hs
  clear hown₀
  have hown' := hown
  obtain ⟨r, c, hj, a, b, hab, hR, hb⟩ := hown
  obtain ⟨ac, -, hbac⟩ := Res.Join.assoc hab.comm hj.comm
  obtain ⟨b₁, b₂, h12, hb₁, hb₂⟩ := hb
  obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := ViewPart.split h12 ⟨ac, hbac.comm⟩
  have hlx : (xs.map Byte.ofBits).length = n := by simp [hx]
  have hly : (ys.map Byte.ofBits).length = n := by simp [hy]
  obtain ⟨kp, hkp, hckp, hlp, hbp⟩ := byvalBytes_of_ownArr (m := s.mem) hc₁ hb₁
    (by rw [hlx]; exact hGp)
  obtain ⟨kq, hkq, hckq, hlq, hbq⟩ := byvalBytes_of_ownArr (m := s.mem) hc₂ hb₂
    (by rw [hly]; exact hGq)
  rw [hlx] at hckp hbp
  rw [hly] at hckq hbq
  have hres : ∀ l : List (BitVec 8), (l.map Byte.ofBits).map s.mem.resolveByte = l.map Byte.ofBits
    := fun l => by induction l <;> simp_all
  have ho : memcmpOrder s.mem p q n = some ord := by
    simp [memcmpOrder, hckp, hckq, hlp, hlq, hbp, hbq, Except.toOption, hres, hord]
  have htn : (BitVec.ofNat 64 n).toNat = n := by simp [Nat.mod_eq_of_lt hn64]
  refine (Spec.call_memcmp hd hu _ _).le_wp o s hi
    ⟨hf, ord, by rw [htn]; exact ho, fun k => ⟨hwf, own_sep_pure.2 ⟨⟨⟨k, rfl⟩,
      ⟨⟨⟨rfl, rfl, rfl, id, rfl, rfl⟩, Nat.le_refl _⟩, rfl⟩, rfl⟩, hown'⟩⟩⟩

end Own

end SvComp
