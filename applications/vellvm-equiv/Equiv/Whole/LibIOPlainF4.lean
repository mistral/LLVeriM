import Equiv.Whole.LibIOF4
import Equiv.Corr.DefAttrs

/-!
# `putchar` under inert function attributes (F4)

`LibIOF4.L.putchar_call` asks the call's attributes to be empty (`dc.attrs.meet site = {}`), which
an F4 declaration with inert attributes (`nounwind`, `nofree`, `nosync`, ...) does not meet. The
step reads only `mem`, `noreturn`, `willreturn`, `fpEnvNonDefault` and `returnsTwice` of them
(`PlainAttrs`), and `nosync` only with `m.mayRunThreads`. Here: `putchar_call` under `PlainAttrs`,
and `PlainAttrs` from `DeclRel` with inert Vellvm attributes (`declRel_plain`). The attribute lemmas
mirror `EnvPlain`/`declRel_env_plain`, under their own names
so the two branches merge without a clash.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Whole.LibIOPlainF4

/-- The attributes an environment call's step reads, at their default. -/
structure PlainAttrs (a : FnAttrs) : Prop where
  mem : a.mem = {}
  noreturn : a.noreturn = false
  willreturn : a.willreturn = false
  fpEnv : a.fpEnvNonDefault = false
  returnsTwice : a.returnsTwice = false

theorem PlainAttrs.empty : PlainAttrs ({} : FnAttrs) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem PlainAttrs.meet_empty {a : FnAttrs} (h : PlainAttrs a) : PlainAttrs (a.meet {}) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [FnAttrs.meet, h1, h2, h3, h4, h5] <;> rfl

theorem apply_plain {b c : FnAttrs} (hb : PlainAttrs b) {r : LLVM2Lean.Frontend.Raw.Attr}
    (hr : Equiv.Corr.inertRaw r = true) (h : LLVM2Lean.Frontend.Elab.applyFnAttr .env b r = .ok c) :
    PlainAttrs c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  cases r with
  | enum s =>
    simp only [Equiv.Corr.inertRaw, List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [LLVM2Lean.Frontend.Elab.applyFnAttr, LLVM2Lean.Frontend.Elab.fnAttrsDropped, pure, Except.pure] at h <;> subst h <;>
      exact ⟨h1, h2, h3, h4, h5⟩
  | uwtable o =>
    simp [LLVM2Lean.Frontend.Elab.applyFnAttr, pure, Except.pure] at h; subst h; exact ⟨h1, h2, h3, h4, h5⟩
  | str k v =>
    unfold LLVM2Lean.Frontend.Elab.applyFnAttr at h
    split at h <;> simp_all [pure, Except.pure] <;> (try split at h) <;> (try simp_all) <;>
      (try subst h) <;> constructor <;> first | rfl | assumption
  | _ => simp [Equiv.Corr.inertRaw] at hr

theorem fold_plain : ∀ (rs : List LLVM2Lean.Frontend.Raw.Attr) {b c : FnAttrs},
    PlainAttrs b → rs.all Equiv.Corr.inertRaw = true →
    rs.foldlM (LLVM2Lean.Frontend.Elab.applyFnAttr .env) b = .ok c → PlainAttrs c
  | [], b, c, hb, _, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; exact h ▸ hb
  | r :: rs, b, c, hb, hr, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hr
    rw [List.foldlM_cons] at h
    cases h1 : LLVM2Lean.Frontend.Elab.applyFnAttr .env b r with
    | error e => rw [h1] at h; cases h
    | ok b' =>
      rw [h1] at h
      exact fold_plain rs (apply_plain hb hr.1 h1) hr.2 h

theorem fnRaw_decl_inert (f : Vellvm.Syntax.LLVMAst.fn_attr) (hf : Equiv.Fragment.inertFnAttr f = true) :
    Equiv.Corr.fnRaw? true f = Equiv.Corr.fnRaw? false f := by
  cases f <;> simp [Equiv.Fragment.inertFnAttr] at hf <;> rfl

theorem mapM_decl_inert : ∀ (l : List Vellvm.Syntax.LLVMAst.fn_attr),
    l.all Equiv.Fragment.inertFnAttr = true →
      l.mapM (Equiv.Corr.fnRaw? true) = l.mapM (Equiv.Corr.fnRaw? false)
  | [], _ => rfl
  | f :: l, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp only [List.mapM_cons, fnRaw_decl_inert f hl.1, mapM_decl_inert l hl.2]

/-- `FnAttrRel .env true` on inert Vellvm attributes gives `PlainAttrs`. -/
theorem fnAttrRel_plain {l : List Vellvm.Syntax.LLVMAst.fn_attr} {a : FnAttrs}
    (h : Equiv.Corr.FnAttrRel .env true l a) (hl : l.all Equiv.Fragment.inertFnAttr = true) :
    PlainAttrs a := by
  unfold Equiv.Corr.FnAttrRel Equiv.Corr.fnAttrs? at h
  rw [mapM_decl_inert l hl] at h
  cases hm : l.mapM (Equiv.Corr.fnRaw? false) with
  | none => rw [hm] at h; cases h
  | some rs =>
    rw [hm] at h
    simp only [Bool.and_eq_true] at h
    cases he : LLVM2Lean.Frontend.Elab.elabFnAttrs .env rs with
    | error e => rw [he] at h; simp at h
    | ok b =>
      rw [he] at h
      have ha : a = Equiv.Corr.declFix rs b := of_decide_eq_true h.2
      have hb := fold_plain rs (b := {}) PlainAttrs.empty (Equiv.Corr.mapM_inert l hl hm) he
      subst ha
      exact ⟨hb.mem, hb.noreturn, hb.willreturn, hb.fpEnv, hb.returnsTwice⟩

/-- `DeclRel` with inert Vellvm attributes gives `PlainAttrs` on the declaration. -/
theorem declRel_plain {vd : Vellvm.Syntax.LLVMAst.declaration Vellvm.Syntax.DynamicTypes.dtyp}
    {dc : Decl} (h : Equiv.Corr.DeclRel vd dc) (hl : vd.dc_attrs.all Equiv.Fragment.inertFnAttr = true) :
    PlainAttrs dc.attrs :=
  fnAttrRel_plain h.2.2.2.1 hl

section L
local instance : Who := Who.main
open Equiv.Whole.LibIOF4.L

theorem putchar_prelude (e : EnvFrame) (dc : Decl) (x : BitVec 32) (o : Orc) (s : St)
    (ha : PlainAttrs e.attrs) (hargs : e.args = [.int 32 (.val x)]) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hK : s.acts.all (·.kindsFree) = true) :
    (Libc.prelude .putchar e dc : M (List Val)).run o s = .ret [] (.ok [.int 32 (.val x)], s) := by
  have hc : (checkArgs "library call argument" Libc.builtinChecks [] [Val.int 32 (.val x)] :
      M (List Val)).run o s = .ret [] (.ok [.int 32 (.val x)], s) := rfl
  have hk := kindExcluded?_of_kindsFree hK Libc.Fn.putchar.effects
  simp [Libc.prelude, ha.mem, ha.willreturn, ha.fpEnv, hargs, checkArgs_empty _ _ hpa, SemM.run_bind, hc]
  have h1 : Val.hasPoisonList [Val.int 32 (PVal.val x)] = false := rfl
  have h2 : ({} : MemEffects).coversWrites (Libc.Fn.putchar.effectsOn [Val.int 32 (PVal.val x)]) = true := rfl
  have h3 : ({} : MemEffects).readNoneExcluded? (Libc.Fn.putchar.effectsOn [Val.int 32 (PVal.val x)]) = none := rfl
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, and_self]
  rw [run_get_bind]
  simp [hk]
  rw [show ∀ {α β : Type} (f : α → β) (x : M α), f <$> x = x >>= fun a => pure (f a) from
    fun _ _ => rfl, SemM.run_bind, forIn_yield_run o s _ _ (fun y hy u => by
      obtain ⟨pa, i⟩ := y
      have : pa = {} := hpa _ (List.fst_mem_of_mem_zipIdx hy)
      subst this
      simp only [breaks_empty])]
  rfl

theorem pending_none (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (m : Module) (acts : List Act)
    (ha : PlainAttrs e.attrs) (hK : acts.all (·.kindsFree) = true) (ht : m.mayRunThreads = false) :
    Libc.pending f e dc acts m = none := by
  have hr : ({} : MemEffects).readExcluded? (f.effectsOn e.args) = none := by
    have hrw : Access.readwrite.covers Access.read = true := rfl
    simp [MemEffects.readExcluded?, hrw]
  simp [Libc.pending, ha.mem, hr, kindReadExcluded?_of_kindsFree hK, ht]

/-- `LibIOF4.L.putchar_env`, also keeping the activations, `atexit`, `accessFree` and the address
table. -/
theorem putchar_env_full (m : Module) (e : EnvFrame) (dc : Decl) (x : BitVec 32) (o : Orc) (s : St)
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .putchar)
    (hrep : m.replaces? .putchar = none) (hst : e.started = false) (hex : e.exit = none)
    (hpre : (Libc.prelude .putchar e dc : M (List Val)).run o s = .ret [] (.ok [.int 32 (.val x)], s))
    (hnr : e.attrs.noreturn = false) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hpend : Libc.pending .putchar e dc s.acts m = none) (hos : s.os.started = false) :
    ∃ s', (envStep {} m e : M StepRes).run o s =
      .ret [Event.out 1 [(Char.ofNat (x.toNat % 256)).toNat.toUInt8]]
        (.ok (.inr (.inl (.ret (.int 32 (.val (BitVec.ofNat 32 (x.toNat % 256))))))), s') ∧
      s'.mem = s.mem ∧ s'.acts = s.acts ∧ s'.active = s.active ∧ s'.atexit = s.atexit ∧
      s'.accessFree = s.accessFree ∧ s'.addrs = s.addrs := by
  have hos1 : (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)).os.started = false := hos
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind, hpre, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, run_memRead_size, putchar_run _ _ _ _ _ _ h0 hos1, builtinResult, hnr,
    exitParams_empty _ _ _ _ _ hpa, hpend]
  simp [HasTicks.bump]
  rfl

/-- **`putchar(x)` under a zero environment, plain attributes**: `LibIOF4.L.putchar_call` with
`PlainAttrs (dc.attrs.meet site)` for `dc.attrs.meet site = {}`. The call keeps the memory and
the state's activations, `atexit` list, `accessFree` flag and address table. -/
theorem putchar_call (m : Module) (d : DeclId) (dc : Decl) (x : BitVec 32) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s : St)
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .putchar)
    (hrep : m.replaces? .putchar = none) (hat : PlainAttrs (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hos : s.os.started = false) :
    ∃ s', (Module.call {} m ⟨.decl d, [.int 32 (.val x)], tys, site⟩ : M Ret).run o s =
      .ret [Event.out 1 [(Char.ofNat (x.toNat % 256)).toNat.toUInt8]]
        (.ok (.ret (.int 32 (.val (BitVec.ofNat 32 (x.toNat % 256))))), s') ∧
      s'.mem = s.mem ∧ s'.acts = s.acts ∧ s'.active = s.active ∧ s'.atexit = s.atexit ∧
      s'.accessFree = s.accessFree ∧ s'.addrs = s.addrs := by
  let e : EnvFrame := { decl := d, args := [.int 32 (.val x)], argTys := tys, attrs := dc.attrs.meet site }
  obtain ⟨s', hs, hr⟩ := putchar_env_full m e dc x o s h0 hd hb hrep rfl rfl
    (putchar_prelude _ dc x o s hat rfl hpa hK) hat.noreturn hpa (pending_none .putchar _ dc m s.acts hat hK ht) hos
  exact ⟨s', call_env_ret m d dc _ tys site o s s' _ _ hd hs, hr⟩

end L

end Equiv.Whole.LibIOPlainF4
