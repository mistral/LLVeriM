import Equiv.Whole.EntryF6PtrInit
import Equiv.Ops.InitModuleNoOom
import Equiv.Whole.EntryF6LSet

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Corr (ConstRel ConstsRel ZeroConst)
open Equiv.Bridge (TyRel TyRelList)

/-!
# LLVM2Lean's set-up returns on an `InF6` program's twin module

`InitModuleNoOom.initModule_ret`/`mainSetupL_ret` ask that every global's
initialiser evaluate *purely* (`Const.eval c = pure v`), which fails on F6's pointer
initialisers: `Const.eval` of a global's address reads the address table (`getAddrs`). This file
removes that premise for programs related by `CorrP`.

* `constEval_ret` / `constsEval_ret`: every `ConstRel`-related constant evaluates, without
  changing the state, to a value of its type (`Ty6`), from any state whose address table has the
  module's sizes (`AddrsOk`). Global, function and declaration addresses are in range because
  `ConstRel` ties their indices to the module.
* `initModule_QT6`: `InitModuleNoOom.initModule_QT` with the initialiser premise replaced by
  `ConstRel` plus storability. Its proof is a copy of `initModule_QT`'s, with `AddrsOk` carried
  through the initialiser loop (the table is installed before it).
* `hI6_of_corr`, `hpl_of_corr`, `hk_of_corr`: the premises from `CorrP p m` and `InF6 p`
  (storability is `OkF6`'s `memTyD6`, through `EntryF6PtrInit.good6`).
* `initModule_ret6`, `mainSetupL_ret6`: the `.ret []` forms, with only the size premises left.
-/

namespace Equiv.Whole.EntryF6LRetCore

/-- The address table's sizes are the module's. -/
def AddrsOk (m : Module) (A : Addrs) : Prop :=
  A.globals.size = m.globals.size ∧ A.funcs.size = m.funcs.size ∧ A.decls.size = m.decls.size

section
variable [Who]
set_option linter.unusedSectionVars false

def EvRet {α : Type} (x : M α) (o : Orc) (s : St) (P : α → Prop) : Prop :=
  ∃ v, x.run o s = .ret [] (.ok v, s) ∧ P v

theorem evRet_pure {α : Type} (a : α) (o : Orc) (s : St) {P : α → Prop} (h : P a) :
    EvRet (pure a : M α) o s P := ⟨a, rfl, h⟩

theorem evRet_bind {α β : Type} {x : M α} {f : α → M β} {o : Orc} {s : St} {P : α → Prop}
    {Q : β → Prop} (hx : EvRet x o s P) (hf : ∀ a, P a → EvRet (f a) o s Q) : EvRet (x >>= f) o s Q := by
  obtain ⟨a, h, ha⟩ := hx
  obtain ⟨b, h', hb⟩ := hf a ha
  exact ⟨b, by rw [run_bind_ret h, h'], hb⟩

/-- The typing of a related constant's value: some counterpart of `dt` types it. -/
def Ty6 (dt : Vellvm.Syntax.DynamicTypes.dtyp) (v : Val) : Prop := ∃ t, TyRel dt t ∧ v.hasTy t = true

theorem evRet_addr (w : String) {A : Array Ptr} {i : Nat} (o : Orc) (s : St) (h : i < A.size) :
    EvRet (addrOf w A[i]? : M Val) o s (Ty6 (.DTYPE_Base .DTYPE_Pointer)) := by
  rw [Array.getElem?_eq_getElem h]
  exact evRet_pure _ o s ⟨_, .ptr, rfl⟩

theorem evRet_getAddrs (o : Orc) (s : St) : EvRet (getAddrs : M Addrs) o s (· = s.addrs) := by
  refine ⟨s.addrs, ?_, rfl⟩
  simp only [getAddrs]
  rw [run_bind_ret (run_get o s)]; rfl

theorem evalList_of {o : Orc} {s : St} : ∀ {cs : List Const} {P : Val → Prop},
    (∀ c ∈ cs, EvRet (Const.eval c : M Val) o s P) →
    EvRet (Const.evalList cs : M (List Val)) o s (fun vs => vs.length = cs.length ∧ ∀ v ∈ vs, P v)
  | [], _, _ => by rw [Const.evalList]; exact evRet_pure _ o s ⟨rfl, by simp⟩
  | c :: cs, P, h => by
    rw [Const.evalList]
    refine evRet_bind (h c (List.mem_cons_self ..)) fun v hv => ?_
    refine evRet_bind (evalList_of fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) fun vs ⟨hl, hvs⟩ => ?_
    exact evRet_pure _ o s ⟨by simp [hl], by
      simp only [List.mem_cons]; rintro w (rfl | hw)
      · exact hv
      · exact hvs w hw⟩

theorem allHaveTy_of : ∀ {vs : List Val} {t : Ty}, (∀ v ∈ vs, v.hasTy t = true) → Val.allHaveTy vs t = true
  | [], _, _ => rfl
  | v :: vs, t, h => by
    simp only [Val.allHaveTy, Bool.and_eq_true]
    exact ⟨h v (List.mem_cons_self ..), allHaveTy_of fun w hw => h w (List.mem_cons_of_mem _ hw)⟩

theorem ty6_struct {p : Bool} {dts : List Vellvm.Syntax.DynamicTypes.dtyp}
    {fs : List (Vellvm.Syntax.DynamicTypes.dtyp × Equiv.Corr.VExp)} {vs : List Val}
    (hd : dts = fs.map Prod.fst) (h : Equiv.Corr.Forall2 (fun x v => Ty6 x.1 v) fs vs) :
    Ty6 (.DTYPE_Struct p dts) (.agg vs) := by
  subst hd
  suffices ∃ ts, TyRelList (fs.map Prod.fst) ts ∧ Val.haveTys vs ts = true by
    obtain ⟨ts, hts, hv⟩ := this
    exact ⟨_, .struct p _ ts hts, by simpa [Val.hasTy] using hv⟩
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons hx _ ih =>
    obtain ⟨t, ht, hv⟩ := hx
    obtain ⟨ts, hts, hvs⟩ := ih
    exact ⟨t :: ts, .cons ht hts, by simp [Val.haveTys, hv, hvs]⟩

theorem forall2_elts {de : Vellvm.Syntax.DynamicTypes.dtyp} {t : Ty}
    {es : List (Vellvm.Syntax.DynamicTypes.dtyp × Equiv.Corr.VExp)} {vs : List Val}
    (ht : TyRel de t) (he : ∀ x ∈ es, x.1 = de) (h : Equiv.Corr.Forall2 (fun x v => Ty6 x.1 v) es vs) :
    vs.length = es.length ∧ Val.allHaveTy vs t = true := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @cons a b as bs hx _ ih =>
    obtain ⟨t', ht', hv⟩ := hx
    have ha : a.1 = de := he a (List.mem_cons_self ..)
    rw [ha] at ht'
    have := Equiv.Bridge.TyRel.unique ht' ht
    subst this
    obtain ⟨hl, hvs⟩ := ih fun x hx => he x (List.mem_cons_of_mem _ hx)
    exact ⟨by simp [hl], by simp [Val.allHaveTy, hv, hvs]⟩

theorem ty6_arr {n : N} {de : Vellvm.Syntax.DynamicTypes.dtyp} {t : Ty}
    {es : List (Vellvm.Syntax.DynamicTypes.dtyp × Equiv.Corr.VExp)} {vs : List Val}
    (ht : TyRel de t) (he : ∀ x ∈ es, x.1 = de) (hl : n.toNat = es.length)
    (h : Equiv.Corr.Forall2 (fun x v => Ty6 x.1 v) es vs) :
    Ty6 (.DTYPE_Array false n de) (.agg vs) := by
  obtain ⟨hvl, hv⟩ := forall2_elts ht he h
  exact ⟨_, .arr n de t ht, by simp [Val.hasTy, hvl, hl, hv]⟩

theorem ty6_vec {n : N} {de : Vellvm.Syntax.DynamicTypes.dtyp} {t : Ty}
    {es : List (Vellvm.Syntax.DynamicTypes.dtyp × Equiv.Corr.VExp)} {vs : List Val}
    (ht : TyRel de t) (he : ∀ x ∈ es, x.1 = de) (hl : n.toNat = es.length)
    (h : Equiv.Corr.Forall2 (fun x v => Ty6 x.1 v) es vs) :
    Ty6 (.DTYPE_Array true n de) (.vec vs) := by
  obtain ⟨hvl, hv⟩ := forall2_elts ht he h
  exact ⟨_, .vec n de t ht, by simp [Val.hasTy, hvl, hl, hv]⟩

theorem ty6_splat {n : N} {de : Vellvm.Syntax.DynamicTypes.dtyp} {t : Ty}
    {vs : List Val} (ht : TyRel de t) (hl : vs.length = n.toNat) (h : ∀ v ∈ vs, Ty6 de v) :
    Ty6 (.DTYPE_Array true n de) (.vec vs) := by
  refine ⟨_, .vec n de t ht, ?_⟩
  have : Val.allHaveTy vs t = true := allHaveTy_of fun v hv => by
    obtain ⟨t', ht', hw⟩ := h v hv
    rw [Equiv.Bridge.TyRel.unique ht' ht] at hw; exact hw
  simp [Val.hasTy, hl, this]

mutual
theorem constEval_ret {m : Module} {o : Orc} {s : St} (hA : AddrsOk m s.addrs) :
    ∀ {dt : Vellvm.Syntax.DynamicTypes.dtyp} {e : Equiv.Corr.VExp} {c : Const}, ConstRel m dt e c →
    EvRet (Const.eval c : M Val) o s (Ty6 dt)
  | _, _, _, .int (sz := sz) => by
    rw [Const.eval_int]; exact evRet_pure _ o s ⟨_, .int sz, by simp⟩
  | _, _, _, .bool (b := b) => by
    rw [Const.eval_int]; exact evRet_pure _ o s ⟨_, .int .xH, by simp⟩
  | _, _, _, .undef ht => by
    rw [Const.eval_undef]; exact evRet_pure _ o s ⟨_, ht, Val.poisonOf_hasTy _⟩
  | _, _, _, .poison ht => by
    rw [Const.eval_poison]; exact evRet_pure _ o s ⟨_, ht, Val.poisonOf_hasTy _⟩
  | _, _, _, .zero ht hz => by
    cases hz with
    | zero t => rw [Const.eval_zero]; exact evRet_pure _ o s ⟨_, ht, Val.zeroOf_hasTy _⟩
    | int w => rw [Const.eval_int]; exact evRet_pure _ o s ⟨_, ht, by simp⟩
    | null as => rw [Const.eval_null]; exact evRet_pure _ o s ⟨_, ht, rfl⟩
  | _, _, _, .null => by
    rw [Const.eval_null]; exact evRet_pure _ o s ⟨_, .ptr, rfl⟩
  | _, _, _, .fp hf hk => by
    obtain ⟨dv, w, -, hw, hr⟩ := Equiv.Ops.GInitF5.fp_top5 (H := Mem) (ι := Equiv.Whole.EntryF6PtrInit.ιAll) hf hk
    rw [hw]; exact evRet_pure _ o s (Equiv.Bridge.ValRel.hasTy hr)
  | _, _, _, .func hf _ => by
    rw [Const.eval]
    refine evRet_bind (evRet_getAddrs o s) fun A hA' => ?_
    subst hA'
    have hi : _ < s.addrs.funcs.size := hA.2.1 ▸ (Array.getElem?_eq_some_iff.1 hf).1
    exact evRet_addr _ o s hi
  | _, _, _, .global hg _ => by
    rw [Const.eval]
    refine evRet_bind (evRet_getAddrs o s) fun A hA' => ?_
    subst hA'
    have hi : _ < s.addrs.globals.size := hA.1 ▸ (Array.getElem?_eq_some_iff.1 hg).1
    exact evRet_addr _ o s hi
  | _, _, _, .decl hd _ _ => by
    rw [Const.eval]
    refine evRet_bind (evRet_getAddrs o s) fun A hA' => ?_
    subst hA'
    have hi : _ < s.addrs.decls.size := hA.2.2 ▸ (Array.getElem?_eq_some_iff.1 hd).1
    exact evRet_addr _ o s hi
  | _, _, _, .struct hdts hs => by
    rw [Const.eval]
    refine evRet_bind (constsEval_ret hA hs) fun vs hvs => ?_
    exact evRet_pure _ o s (ty6_struct hdts hvs)
  | _, _, _, .packedStruct hdts hs => by
    rw [Const.eval]
    refine evRet_bind (constsEval_ret hA hs) fun vs hvs => ?_
    exact evRet_pure _ o s (ty6_struct hdts hvs)
  | _, _, _, .array ht he _ hl hs => by
    rw [Const.eval]
    refine evRet_bind (constsEval_ret hA hs) fun vs hvs => ?_
    exact evRet_pure _ o s (ty6_arr ht he hl hvs)
  | _, _, _, .cstring ht he hl hs => by
    rw [Const.eval]
    refine evRet_bind (constsEval_ret hA hs) fun vs hvs => ?_
    exact evRet_pure _ o s (ty6_arr ht he hl hvs)
  | _, _, _, .vector ht he hl hs => by
    rw [Const.eval]
    refine evRet_bind (constsEval_ret hA hs) fun vs hvs => ?_
    exact evRet_pure _ o s (ty6_vec ht he hl hvs)
  | _, _, _, .splat (cs := cs) ht hl _ h => by
    rw [Const.eval]
    refine evRet_bind (evalList_of (cs := cs) fun c hc => constEval_ret hA (h c hc)) fun vs ⟨hvl, hvs⟩ => ?_
    exact evRet_pure _ o s (ty6_splat ht (hvl.trans hl.symm) hvs)
theorem constsEval_ret {m : Module} {o : Orc} {s : St} (hA : AddrsOk m s.addrs) :
    ∀ {es : List (Vellvm.Syntax.DynamicTypes.dtyp × Equiv.Corr.VExp)} {cs : List Const},
    ConstsRel m es cs →
    EvRet (Const.evalList cs : M (List Val)) o s (fun vs => Equiv.Corr.Forall2 (fun x v => Ty6 x.1 v) es vs)
  | _, _, .nil => by rw [Const.evalList]; exact evRet_pure _ o s .nil
  | _, _, .cons hc hs => by
    rw [Const.evalList]
    refine evRet_bind (constEval_ret hA hc) fun v hv => ?_
    refine evRet_bind (constsEval_ret hA hs) fun vs hvs => ?_
    exact evRet_pure _ o s (.cons hv hvs)
end
end

variable [Who] in
open Equiv.Sim.L Equiv.Ops.PlaceOk Equiv.Ops.InitModuleNoOom in
/-- `InitModuleNoOom.initModule_QT` with the initialisers related (`ConstRel`) instead of pure. -/
theorem initModule_QT6 {m : Module} (hk : m.kernels = [])
    (hpl : ∀ g ∈ m.globals.toList, g.kind = .plain)
    (hI : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      (∃ dt e, ConstRel m dt e c ∧ TyRel dt g.ty) ∧ g.ty.storable = true)
    (hal : ∀ g ∈ m.globals.toList, g.blockAlign ≤ B) (L0 : Nat)
    (hB : L0 + gsum m.globals.toList ≤ B) :
    QT (fun s => liveBytes s.mem ≤ L0) (IR.initModule m : M Unit)
      (fun _ s => liveBytes s.mem ≤ L0 + gsum m.globals.toList) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · rename_i hl
    exfalso
    simp only [Module.launchOnly, hk, List.isEmpty_nil, Bool.not_true, Bool.false_or,
      Array.any_eq_true, bne_iff_ne, ne_eq] at hl
    obtain ⟨i, hi, hne⟩ := hl
    exact hne (hpl _ (Array.mem_toList_iff.2 (Array.getElem_mem hi)))
  -- the globals' blocks
  let all := m.globals.toList
  refine QT.bind (R := fun gs s => gs.toList.length = all.length ∧
      SizesOk (all.zip gs.toList) s.mem ∧ liveBytes s.mem ≤ L0 + gsum all) ?_ fun gs => ?_
  · refine ((QT.forIn_suffix (fun pre gs s => gs.toList.length = pre.length ∧
        SizesOk (pre.zip gs.toList) s.mem ∧ liveBytes s.mem ≤ L0 + gsum pre)
      all (fun pre x rest gs hsplit => ?_) all [] #[] rfl).pre
        (fun s hs => ⟨rfl, fun _ h => by simp at h, by simpa [gsum] using hs⟩))
    have hx : x ∈ all := hsplit ▸ List.mem_append_right _ (List.mem_cons_self ..)
    have hsum : gsum pre + x.ty.allocSize ≤ gsum all := by
      rw [← hsplit, gsum_append, gsum_cons]; omega
    have hall : gsum all = gsum m.globals.toList := rfl
    refine QT.chooseInt.bind fun c => ?_
    refine (QT.liftMem (Q := fun p s => (gs.push p).toList.length = (pre ++ [x]).length ∧
        SizesOk ((pre ++ [x]).zip (gs.push p).toList) s.mem ∧
        liveBytes s.mem ≤ L0 + gsum (pre ++ [x])) fun s hs => ?_).bind fun p =>
      QT.pure _ fun s h => ⟨_, rfl, h⟩
    obtain ⟨s₀, ⟨hlen, hsz, hlive⟩, rfl⟩ := hs
    obtain ⟨p, mm, e⟩ := allocGlobal_ok (HasTicks.bump s₀ .int).mem x.isConst c
      (x.isConst && x.unnamedAddr) x.space .all
      (show liveBytes s₀.mem + x.ty.allocSize ≤ B by omega) (hal x hx)
    rw [e]
    dsimp only
    obtain ⟨hp, -, -, y, hy⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e
    unfold Mem.allocGlobal at e
    have hlb := liveBytes_alloc e
    simp only [↓reduceIte] at hlb
    refine ⟨by simp [hlen], fun z hz => ?_, ?_⟩
    · rw [Array.toList_push, List.zip_append (by simpa using hlen.symm)] at hz
      rcases List.mem_append.1 hz with hz | hz
      · exact SizesOk.alloc hsz e z hz
      · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hz
        subst hz
        exact ⟨_, by rw [hp]; exact hy, rfl⟩
    · show liveBytes mm ≤ _
      have hb : (HasTicks.bump s₀ ChoiceKind.int).mem = s₀.mem := rfl
      have h0 : gsum [] = 0 := rfl
      rw [hlb, hb, gsum_append, gsum_cons, h0]
      omega
  -- code blocks: size 0, so the live bytes and the globals' sizes are kept
  let J : St → Prop := fun s => SizesOk (all.zip gs.toList) s.mem ∧ liveBytes s.mem ≤ L0 + gsum all
  have hb : ∀ s k, J s → J (HasTicks.bump s k) := fun s k h => h
  have hc : ∀ s c u l p mm, J s → s.mem.allocFunc c u l = .ok (p, mm) → J (s.setMem mm) := by
    intro s c u l p mm ⟨h1, h2⟩ e
    unfold Mem.allocFunc at e
    have := liveBytes_alloc e
    exact ⟨SizesOk.alloc h1 e, by show liveBytes mm ≤ _; simp at this; omega⟩
  refine QT.pre (P' := fun s => gs.toList.length = all.length ∧ J s) ?_ fun s h => h
  refine QT.pure_pre fun hlen => ?_
  refine (QT.allocCode hb (fun s c _ p mm => hc s c _ false p mm) _).bind fun funcs =>
    QT.pure_pre fun hfs => ?_
  refine (QT.allocCode hb (fun s c _ p mm => hc s c _ false p mm) _).bind fun decls =>
    QT.pure_pre fun hds => ?_
  refine QT.bind (R := fun _ => J) ?_ fun bl => ?_
  · refine QT.forIn_list (fun _ => J) fun x _ b => ?_
    refine (QT.forIn_list (fun _ => J) fun l _ b' => ?_).bind fun r => QT.pure _ fun s h => h
    refine QT.chooseInt.bind fun c => ?_
    refine (QT.liftMem (Q := fun _ => J) fun s hs => ?_).bind fun p => QT.pure _ fun s h => h
    obtain ⟨s₀, h₀, rfl⟩ := hs
    obtain ⟨p, mm, h⟩ := Mem.allocFunc_ok (HasTicks.bump s₀ .int).mem c Bool.false Bool.true
    rw [h]
    exact hc _ _ _ _ _ _ (hb _ _ h₀) h
  -- the address table: its sizes are the module's
  let J' : St → Prop := fun s => J s ∧ AddrsOk m s.addrs
  refine QT.bind (R := fun _ => J') (QT.modify fun s hs => ?_) fun _ => ?_
  · refine ⟨hs, ?_, hfs, hds⟩
    show gs.size = m.globals.size
    simpa [all] using hlen
  refine (QT.forIn_list (fun _ => J') fun x hx b => ?_).bind fun _ =>
    QT.pure _ fun s h => h.1.2
  obtain ⟨hxg, -⟩ := List.of_mem_zip hx
  split
  · rename_i c hc'
    obtain ⟨⟨dt, e, hr, ht⟩, hst⟩ := hI x.1 hxg c hc'
    refine (show QT J' (Const.eval c : M Val) (fun v s => J' s ∧ x.1.ty.admits v = true) from
      fun o s hs => ?_).bind fun v => ?_
    · obtain ⟨v, hrun, t, ht', hv⟩ := constEval_ret (o := o) hs.2 hr
      rw [Equiv.Bridge.TyRel.unique ht' ht] at hv
      exact ⟨v, s, hrun, hs, LLVM2Lean.IR.Sound.admits_of_hasTy _ _ hv⟩
    refine (QT.memWrite (P := fun s => J' s ∧ x.1.ty.admits v = true) (Q := fun _ => J')
      fun s ⟨⟨⟨h1, h2⟩, hA⟩, had⟩ => ?_).bind fun _ => QT.pure _ fun s h => h
    obtain ⟨k, hk, hks⟩ := h1 x hx
    have e := initGlobal_ok hst hk had (by rw [hks]; exact Ty.storeSize_le_allocSize _)
    refine ⟨_, e, ⟨fun z hz => ?_, ?_⟩, hA⟩
    · obtain ⟨k', hk', hs'⟩ := h1 z hz
      exact ⟨k', by show Mem.meta? (s.mem.writeBytes _ _ _) _ = _; rw [meta?_initGlobal e]; exact hk', hs'⟩
    · show liveBytes (s.mem.writeBytes _ _ _) ≤ _; rw [liveBytes_initGlobal e]; exact h2
  · -- `init = none`: the environment's bytes, `[allocSize x i8]` over the whole block
    -- (LLVM2Lean `IR/Sem/Run.lean`), as in `InitModuleNoOom.initModule_QT`
    refine (Equiv.Ops.InitModuleNoOom.QT.chooseEnvs (fun _ h => h) _).bind fun ks => ?_
    refine (QT.memWrite (Q := fun _ => J') fun s ⟨⟨h1, h2⟩, hA⟩ => ?_).bind fun _ =>
      QT.pure _ fun s h => h
    obtain ⟨k, hk, hks⟩ := h1 x hx
    have e := Mem.initGlobal_ofEnv (n := x.1.ty.allocSize) ks hk (by rw [hks]; exact Nat.le_refl _)
    refine ⟨_, e, ⟨fun z hz => ?_, ?_⟩, hA⟩
    · obtain ⟨k', hk', hs'⟩ := h1 z hz
      exact ⟨k', by show Mem.meta? (s.mem.writeBytes _ _ _) _ = _; rw [meta?_initGlobal e]; exact hk', hs'⟩
    · show liveBytes (s.mem.writeBytes _ _ _) ≤ _; rw [liveBytes_initGlobal e]; exact h2

/-- `initModule_QT6`'s initialiser premise for an `InF6` program's twin module: each global's
initialiser is `ConstRel`-related at its type (`GlobalRel`), and that type is storable
(`OkF6`'s `memTyD6`, `EntryF6PtrInit.good6`). -/
theorem hI6_of_corr {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) :
    ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      (∃ dt e, ConstRel m dt e c ∧ TyRel dt g.ty) ∧ g.ty.storable = true := by
  intro g hg c hgc
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  obtain ⟨a, ha, hr⟩ := Equiv.Whole.BlockSane4Entry.forall2_mem_right hw.globals hg
  obtain ⟨e, c', -, hc', hcr⟩ := hr.2.2.2.2.2.1
  rw [hgc] at hc'
  cases hc'
  refine ⟨⟨a.g_typ, e, hcr, hr.2.1⟩, ?_⟩
  obtain ⟨t, ht, -, -, -, hst⟩ := Equiv.Whole.EntryF6PtrInit.good6 _
    (Equiv.Whole.EntryF6PtrLow.globalOkD6 p hp a ha).2
  rwa [Equiv.Bridge.TyRel.unique (Equiv.Bridge.toTy?_eq_some_iff.1 ht) hr.2.1] at hst

theorem hpl_of_corr {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m) :
    ∀ g ∈ m.globals.toList, g.kind = .plain := by
  intro g hg
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  obtain ⟨a, -, hr⟩ := Equiv.Whole.BlockSane4Entry.forall2_mem_right hw.globals hg
  exact hr.2.2.2.2.2.2.2.2.2.2.1

theorem hk_of_corr {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m) :
    m.kernels = [] := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  exact Equiv.Corr.CorrWith.kernels hw

open Equiv.Sim.L Equiv.Ops.PlaceOk Equiv.Ops.InitModuleNoOom in
/-- **`initModule` returns** from the empty memory for an `InF6` program's twin module, when
the globals fit (`InitModuleNoOom.initModule_ret` without its pure-initialiser premise). -/
theorem initModule_ret6 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) (hal : ∀ g ∈ m.globals.toList, g.blockAlign ≤ B)
    (hB : gsum m.globals.toList ≤ B) (o : Orc) :
    ∃ s1, (haveI : Who := Who.main; (initModule m : M Unit).run o { mem := Mem.empty }) =
      .ret [] (.ok (), s1) := by
  letI : Who := Who.main
  obtain ⟨u, s1, h, -⟩ := initModule_QT6 (hk_of_corr hc) (hpl_of_corr hc) (hI6_of_corr hp hc)
    hal 0 (by omega) o St.init (Nat.le_of_eq liveBytes_init)
  exact ⟨s1, h⟩

open Equiv.Sim.L Equiv.Ops.PlaceOk Equiv.Ops.InitModuleNoOom in
/-- **`main`'s set-up with `argc = 1` returns** from `St.init` for an `InF6` program's twin
module, when the globals and `argv` fit (`InitModuleNoOom.mainSetupL_ret` without its
pure-initialiser premise). -/
theorem mainSetupL_ret6 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) (f : FnId) (file : String)
    (hal : ∀ g ∈ m.globals.toList, g.blockAlign ≤ B)
    (hB : gsum m.globals.toList + (file.toUTF8.toList.length + 1) + 16 ≤ B) (o : Orc) :
    ∃ pl s1, (mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) := by
  letI : Who := Who.main
  have hq := initModule_QT6 (hk_of_corr hc) (hpl_of_corr hc) (hI6_of_corr hp hc) hal 0
    (by omega)
  have ha := argvSetupL_QT_live file (0 + gsum m.globals.toList) (by omega)
  have hQ : QT (fun s => liveBytes s.mem = 0) (mainSetupL m f file : M CallTarget)
      (fun c _ => ∃ p, c = ⟨.fn f, [.int 32 (.val 1), .ptr (.val p)], [], {}⟩) := by
    unfold mainSetupL
    refine (hq.pre fun s h => Nat.le_of_eq h).bind fun _ => ?_
    rw [bind_assoc]
    refine ha.bind fun v => ?_
    rw [pure_bind]
    exact QT.pure _ fun s ⟨p, hv⟩ => ⟨p, by subst hv; rfl⟩
  obtain ⟨c, s1, h, pl, rfl⟩ := hQ o St.init liveBytes_init
  exact ⟨pl, s1, h⟩

end Equiv.Whole.EntryF6LRetCore
