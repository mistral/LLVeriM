import Equiv.Whole.MemInvInitF6Back
import Equiv.Whole.EntryF6PtrInit

/-!
# an F6 initialiser at the entry map

`const_top6'` is `EntryF6PtrInit.const_top6` at the real map: a `Corr` constant that is an F5 atom
over the global names, at an F5 register type, denotes (from any state whose global environment is
`genv`) a value related at `ι` to the value LLVM2Lean's `Const.eval` returns, without changing the
state, from any state whose address table is `A`. `hb` says that global `j`'s binding in `genv` is a
pointer with one allocation id that `ι` maps to block `j + 1` at its base, and that `A` gives global
`j` the pointer `⟨j + 1, 0, []⟩` (`MemInvInitF4.global_block`). `GlobOnly` refutes the `.func` and
`.decl` arms of `ConstRel` (`atomD5` puts the name among the globals). Its consumer is
`MemInvInitF6BackCore.global_init6`.
-/

namespace Equiv.Whole.MemInvInitF6Back

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Handlers.Global Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Equiv.Ops.MainEntryF4
open Equiv.Corr (ConstRel atomD5 tyD5)
open Equiv.Bridge (PtrMap ValRel)
open Equiv.Whole.EntryF6Defs (ModF6)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- A `pure` value's run returns it at once, without changing the state. -/
private theorem run_pure6 {α : Type} (a : α) (o : Orc) (st : St) :
    (pure a : M α).run o st = .ret [] (.ok a, st) := by
  cases st; rfl

/-- A computation equal to `pure a` runs as `pure a`. -/
private theorem run_of_pure6 {α : Type} {x : M α} {a : α} (h : x = pure a) (o : Orc) (st : St) :
    x.run o st = .ret [] (.ok a, st) := by
  rw [h]; exact run_pure6 a o st

/-- The premise `hb` of `const_top6'`. -/
private abbrev HB6 (q : Vellvm.Syntax.CFG.mcfg dtyp) (genv : global_env) (ι : PtrMap) (A : Addrs) :
    Prop :=
  ∀ j (hj : j < q.m_globals.length), ∃ a aid,
    Maps.lookup q.m_globals[j].g_ident genv = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
    ι.blockOf aid = some (j + 1, a) ∧ A.globals[j]? = some ⟨j + 1, 0, []⟩

/-- `atomD5` puts a global name among the globals' names. -/
private theorem mem_of_atom6 {gl : List global_id} {s : string}
    (ha : atomD5 gl (.EXP_Ident (.ID_Global (.Name s))) = true) : Name s ∈ gl := by
  simpa [atomD5] using ha

mutual
/-- `const_top6'` by recursion on `ConstRel`. -/
private theorem ctop6 {q : Vellvm.Syntax.CFG.mcfg dtyp} {m : Module} (hM : ModF6 q m)
    (hGO : Equiv.Corr.GlobOnly m (q.m_globals.map (·.g_ident)))
    {genv : global_env} {ι : PtrMap} {A : Addrs} (hb : HB6 q genv ι A) :
    ∀ {dt : dtyp} {e : exp dtyp} {c : Const}, ConstRel m dt e c →
    atomD5 (q.m_globals.map (·.g_ident)) e = true → tyD5 dt = true →
    ∃ (dv : dvalue) (w : Val),
      (∀ s : FusedS, s.2.2 = genv → TopRet (denote_exp (some dt) e) s s dv) ∧
      (∀ (o : Orc) (st : St), st.addrs = A →
        (letI : Who := Who.main; (Const.eval c : M Val)).run o st = .ret [] (.ok w, st)) ∧
      ValRel ι dt dv w
  | _, _, _, .int (sz := sz) (x := x), _, _ => by
    letI : Who := Who.main
    obtain ⟨dv, w, h1, h2, h3⟩ := Equiv.Sim.InstrF2.const_sim2 (H := Mem) (ι := ι)
      (l := Maps.empty) (ConstRel.int (m := m) (sz := sz) (x := x)) rfl rfl
    refine ⟨dv, w, fun s _ => ?_, fun o st _ => run_of_pure6 h2 o st, h3⟩
    simp only [Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] at h1
    simp only [denote_exp]
    split at h1
    · rename_i v hv; cases h1; exact Equiv.Ops.GInitF5.topRet_EOU5 _ _ hv s
    all_goals cases h1
  | _, _, _, .bool (b := b), _, _ => by
    letI : Who := Who.main
    obtain ⟨dv, w, h1, h2, h3⟩ := Equiv.Sim.InstrF2.const_sim2 (H := Mem) (ι := ι)
      (l := Maps.empty) (ConstRel.bool (m := m) (b := b)) rfl rfl
    refine ⟨dv, w, fun s _ => ?_, fun o st _ => run_of_pure6 h2 o st, h3⟩
    cases b <;> simp only [Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal,
      Option.some.injEq] at h1 <;> subst h1 <;> simp only [denote_exp] <;>
      exact Equiv.Ops.GInitF5.topRet_pure5 _ s
  | _, _, _, .undef (dt := dt) ht, _, _ =>
    ⟨poison_of_dtyp dt, _, fun s _ => by
      simp only [denote_exp]; exact Equiv.Ops.GInitF5.topRet_pure5 _ s,
      fun o st _ => run_of_pure6 (by simp [Const.eval]) o st, Equiv.Ops.ValRel.poisonOfDtyp ht⟩
  | _, _, _, .poison (dt := dt) ht, _, _ =>
    ⟨poison_of_dtyp dt, _, fun s _ => by
      simp only [denote_exp]; exact Equiv.Ops.GInitF5.topRet_pure5 _ s,
      fun o st _ => run_of_pure6 (by simp [Const.eval]) o st, Equiv.Ops.ValRel.poisonOfDtyp ht⟩
  | _, _, _, .zero ht hz, _, hd => by
    obtain ⟨dv, hdv, hr⟩ := Equiv.Whole.EntryF6PtrInit.zero_rel6 (ι := ι) ht hd
    refine ⟨dv, _, fun s _ => by
      simp only [denote_exp]; exact Equiv.Ops.GInitF5.topRet_EOU5 _ _ hdv s, fun o st _ => ?_, hr⟩
    apply run_of_pure6
    cases hz with
    | zero => simp [Const.eval]
    | int w => cases ht; simp [Const.eval]; rfl
    | null => cases ht; rfl
  | _, _, _, .null, _, _ =>
    ⟨_, _, fun s _ => by simp only [denote_exp]; exact Equiv.Ops.GInitF5.topRet_pure5 _ s,
      fun o st _ => run_of_pure6 rfl o st, Equiv.Whole.EntryF6PtrInit.valRel_null⟩
  | _, _, _, .fp hf hk, _, _ => by
    letI : Who := Who.main
    obtain ⟨dv, w, h1, h2, h3⟩ := Equiv.Ops.GInitF5.fp_top5 (H := Mem) (ι := ι) hf hk
    exact ⟨dv, w, fun s _ => h1 s, fun o st _ => run_of_pure6 h2 o st, h3⟩
  | _, _, _, .func (f := f) (fn := fn) hf hn, ha, _ =>
    absurd hn ((hGO _ (mem_of_atom6 ha)).1 f fn hf)
  | _, _, _, .decl (d := d) (dc := dc) hd hn _, ha, _ =>
    absurd hn ((hGO _ (mem_of_atom6 ha)).2 d dc hd)
  | _, _, _, .global (s := s) (g := g) (gl := gl) hgl hn, _, _ => by
    have hlen : q.m_globals.length = m.globals.toList.length :=
      Equiv.Ops.MemInvInitF4.Forall2_length hM.globals
    have hgl' : m.globals.toList[g]? = some gl := by simpa using hgl
    have hg : g < q.m_globals.length := by
      rw [hlen]; exact (List.getElem?_eq_some_iff.1 hgl').1
    have hrel := Equiv.Ops.MemInvInitF4.forall2_getElem? hM.globals
      (List.getElem?_eq_getElem hg) hgl'
    have hid : q.m_globals[g].g_ident = Name s := by rw [hrel.1, hn]
    obtain ⟨a, aid, hl, hι, hA⟩ := hb g hg
    rw [hid] at hl
    refine ⟨DVALUE_Base (DVALUE_Pointer (a, some [aid])), .ptr (.val ⟨g + 1, 0, []⟩),
      fun st hst => ?_, fun o st hst => ?_, ?_⟩
    · simp only [denote_exp, lookup_id]
      exact TopRet.gread _ _ st (by rw [hst]; exact hl)
    · letI : Who := Who.main
      show (do addrOf "global" (← getAddrs).globals[g]? : M Val).run o st = _
      rw [run_bind_ret (x := (getAddrs : M Addrs)) (a := st.addrs) (s₁ := st)
        (by simp only [getAddrs]; rw [run_bind_ret (run_get o st)]; exact run_pure6 _ o st)]
      rw [hst, hA]; exact run_pure6 _ o st
    · have := Equiv.Bridge.PtrRel.alloc (ι := ι) a aid (g + 1) a hι
      simp only [Int.sub_self] at this
      exact ValRel.ptr _ _ this
  | _, _, _, .struct (dts := dts) (fs := fs) (cs := cs) hdts hcs, ha, _ => by
    subst hdts
    obtain ⟨vs, ws, hv, hw, hr⟩ := ctops6 hM hGO hb hcs (by simpa [atomD5] using ha)
    refine ⟨canonicalize_agg (DTYPE_Struct false (fs.map Prod.fst)) vs, .agg ws,
      fun s hs => ?_, fun o st hst => ?_, ValRel.canonicalize_agg (.struct false _ vs ws hr)⟩
    · simp only [denote_exp]
      exact TopRet.seq (hv s hs) (Equiv.Ops.GInitF5.topRet_pure5 _ s)
    · simp only [Const.eval]; rw [run_bind_ret (hw o st hst)]; exact run_pure6 _ o st
  | _, _, _, .array (n := n) (de := de) (es := es) ht he _ hl hcs, ha, _ => by
    obtain ⟨vs, ws, hv, hw, hr⟩ := ctops6 hM hGO hb hcs (by simpa [atomD5] using ha)
    refine ⟨canonicalize_agg (array_typ_of_texps false es) vs, .agg ws, fun s hs => ?_,
      fun o st hst => ?_, ?_⟩
    · simp only [denote_exp]
      exact TopRet.seq (hv s hs) (Equiv.Ops.GInitF5.topRet_pure5 _ s)
    · simp only [Const.eval]; rw [run_bind_ret (hw o st hst)]; exact run_pure6 _ o st
    have hvl := Equiv.Sim.InstrF2.fields_length hr; simp at hvl
    exact Equiv.Sim.InstrF2.canon_arr hl he hvl
      (.arr n de _ vs ws ht (by omega) (Equiv.Sim.InstrF2.elts_of_fields hr he))
  | _, _, _, .vector (n := n) (de := de) (es := es) ht he hl hcs, ha, _ => by
    obtain ⟨vs, ws, hv, hw, hr⟩ := ctops6 hM hGO hb hcs (by simpa [atomD5] using ha)
    refine ⟨canonicalize_agg (array_typ_of_texps true es) vs, .vec ws, fun s hs => ?_,
      fun o st hst => ?_, ?_⟩
    · simp only [denote_exp]
      exact TopRet.seq (hv s hs) (Equiv.Ops.GInitF5.topRet_pure5 _ s)
    · simp only [Const.eval]; rw [run_bind_ret (hw o st hst)]; exact run_pure6 _ o st
    have hvl := Equiv.Sim.InstrF2.fields_length hr; simp at hvl
    exact Equiv.Sim.InstrF2.canon_arr hl he hvl
      (.vec n de _ vs ws ht (by omega) (Equiv.Sim.InstrF2.elts_of_fields hr he))
  | _, _, _, .cstring (n := n) (de := de) (es := es) ht he hl hcs, ha, _ => by
    obtain ⟨vs, ws, hv, hw, hr⟩ := ctops6 hM hGO hb hcs (by simpa [atomD5] using ha)
    refine ⟨DVALUE_Array false vs, .agg ws, fun s hs => ?_, fun o st hst => ?_, ?_⟩
    · simp only [denote_exp]
      exact TopRet.seq (hv s hs) (Equiv.Ops.GInitF5.topRet_pure5 _ s)
    · simp only [Const.eval]; rw [run_bind_ret (hw o st hst)]; exact run_pure6 _ o st
    have hvl := Equiv.Sim.InstrF2.fields_length hr; simp at hvl
    exact .arr n de _ vs ws ht (by omega) (Equiv.Sim.InstrF2.elts_of_fields hr he)
  | _, _, _, .packedStruct .., _, hd => by simp [tyD5] at hd
  | _, _, _, .splat .., ha, _ => by simp [atomD5, Equiv.Corr.atomD] at ha
/-- `ctop6` on the fields of an aggregate literal. -/
private theorem ctops6 {q : Vellvm.Syntax.CFG.mcfg dtyp} {m : Module} (hM : ModF6 q m)
    (hGO : Equiv.Corr.GlobOnly m (q.m_globals.map (·.g_ident)))
    {genv : global_env} {ι : PtrMap} {A : Addrs} (hb : HB6 q genv ι A) :
    ∀ {es : List (dtyp × exp dtyp)} {cs : List Const}, Equiv.Corr.ConstsRel m es cs →
    Equiv.Corr.atomD5L (q.m_globals.map (·.g_ident)) es = true →
    ∃ (vs : List dvalue) (ws : List Val),
      (∀ s : FusedS, s.2.2 = genv →
        TopRet (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp (some te.1) te.2) es) s s vs) ∧
      (∀ (o : Orc) (st : St), st.addrs = A →
        (letI : Who := Who.main; (Const.evalList cs : M (List Val))).run o st = .ret [] (.ok ws, st)) ∧
      Equiv.Bridge.ValRelFields ι (es.map Prod.fst) vs ws
  | _, _, .nil, _ =>
    ⟨[], [], fun s _ => by simp only [Vellvm.Utils.ListUtil.map_monad]; exact TopRet.ret _ s,
      fun o st _ => by simp only [Const.evalList]; exact run_pure6 _ o st, .nil⟩
  | _, _, .cons hc hcs, ha => by
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at ha
    obtain ⟨v, w, hv, hw, hr⟩ := ctop6 hM hGO hb hc ha.1.2 ha.1.1
    obtain ⟨vs, ws, hvs, hws, hrs⟩ := ctops6 hM hGO hb hcs ha.2
    refine ⟨v :: vs, w :: ws, fun s hs => ?_, fun o st hst => ?_, .cons hr hrs⟩
    · simp only [Vellvm.Utils.ListUtil.map_monad]
      exact TopRet.seq (hv s hs) (TopRet.seq (hvs s hs) (Equiv.Ops.GInitF5.topRet_pure5 _ s))
    · simp only [Const.evalList]
      rw [run_bind_ret (hw o st hst), run_bind_ret (hws o st hst)]; exact run_pure6 _ o st
end

/-- **An F6 initialiser at the entry map** (module docstring). -/
theorem const_top6' {q : Vellvm.Syntax.CFG.mcfg dtyp} {m : Module} (hM : ModF6 q m)
    (hGO : Equiv.Corr.GlobOnly m (q.m_globals.map (·.g_ident)))
    {genv : global_env} {ι : PtrMap} {A : Addrs}
    (hb : ∀ j (hj : j < q.m_globals.length), ∃ a aid,
      Maps.lookup q.m_globals[j].g_ident genv =
        some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
      ι.blockOf aid = some (j + 1, a) ∧ A.globals[j]? = some ⟨j + 1, 0, []⟩) :
    ∀ {dt : dtyp} {e : exp dtyp} {c : Const}, ConstRel m dt e c →
    atomD5 (q.m_globals.map (·.g_ident)) e = true → tyD5 dt = true →
    ∃ (dv : dvalue) (w : Val),
      (∀ s : FusedS, s.2.2 = genv → TopRet (denote_exp (some dt) e) s s dv) ∧
      (∀ (o : Orc) (st : St), st.addrs = A →
        (letI : Who := Who.main; (Const.eval c : M Val)).run o st = .ret [] (.ok w, st)) ∧
      ValRel ι dt dv w :=
  ctop6 hM hGO hb

end Equiv.Whole.MemInvInitF6Back
