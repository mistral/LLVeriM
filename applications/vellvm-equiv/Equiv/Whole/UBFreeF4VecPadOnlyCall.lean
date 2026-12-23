import Equiv.Whole.UBFreeF4VecPadOnlyStmts
import Equiv.Whole.UBFreeF4ConverseEntry
import Equiv.Whole.RunHypF3NoMem

/-!
# `VecPadOnly` at a call's entry

`vecPadOnly_call : vecPadOnly_call_stmt` (`UBFreeF4VecPadOnlyStmts`).
The callee's locals are its arguments (`RelF3.lookup_argFrame`), each the value of an F4 atom
operand of the call (`callOkD4`'s `tatomD4`). `RelF4.atomAids4` traces each aid of such a value
to a local the operand mentions, or to a global (`globalLogE`). `VecPadOnly` excludes the global, and
puts a local holding an aid of `V` at a vecPad `alloca` of the top frame's definition. Then
`AllocEndVecElemD` forbids the call from mentioning it (`elemUseOkD`'s last case). The caller's frame
keeps its `bmap` and state, and the globals and the log are unchanged (`vecPadOnly_frame`).
-/

namespace Equiv.Whole.UBFreeF4VecPadOnly

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VCaller RunsTo isCall entryFrm LogE ptrOf)
open Equiv.Whole.UBFreeF4AllocEndVecE (VecPadOnly VecPadDef vecPadD)

set_option autoImplicit false

/-- A pointer's aid is among its value's aids. -/
theorem aid_mem_of_ptrOf {v : dvalue} {addr : Z} {aid : N} (h : ptrOf v = some (addr, aid)) :
    aid ∈ RelF3.dvAids v := by
  unfold ptrOf at h
  split at h
  · rename_i a
    simp only [RelF3.dvAids]
    cases hq : Equiv.Bridge.VPtr.aid? a <;> simp_all
  · cases h

/-- **No aid of `V` in a value logged by `globalLogE`.** -/
theorem notV_of_globalLogE {q : mcfg dtyp} {V : N → Prop} {x : VPos} (h : VecPadOnly q V x)
    {aid : N} (ha : V aid) (hg : (GlueF4.globalLogE q x aid).isSome = true) : False := by
  obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 hg
  obtain ⟨g, -, gv, addr, hl, hp, -⟩ := UBFreeF4ConverseEntry.globalLogE_some hle
  obtain ⟨-, -, -, hG⟩ := h aid ha
  exact hG _ gv hl (aid_mem_of_ptrOf hp)

/-- **An F4 atom evaluated in `x.st` holds no aid of `V`** when it mentions no vecPad `alloca` of the
top frame's definition (`hno`, read off `elemUsesOkD` for the blocks of the top frame's map).
`RelF4.atomAids4` traces the aid to a mentioned local or a global; `VecPadOnly` excludes the global
and puts the local at a vecPad `alloca` of the top frame's definition. -/
theorem atom_notV {q : mcfg dtyp} {F : FTab} {V : N → Prop} {x : VPos} (hC : VPOCtx q x)
    (h : VecPadOnly q V x) {dt : dtyp} {e : exp dtyp}
    (hA : Equiv.Corr.atomD4 (Equiv.Corr.globNamesD q) e = true)
    (hno : ∀ (y : raw_id) (S : N) (bs : List (block dtyp)), x.top.bmap = ocfg_map bs →
      elemUsesOkD y S bs = true → Equiv.Corr.mentionsD y e = false)
    {dv : dvalue} (hev : Equiv.Whole.RunHypF3.EvalTo F (some dt) e x.st dv) :
    ∀ a, V a → a ∉ RelF3.dvAids dv := by
  intro a ha hav
  rcases RelF4.atomAids4 (mcfg_ctx F) q x hC.globs dt e hA x.st dv
      (RunHypF3Reach.RunsTo.vrun hev) a hav with ⟨y, u, hy, hm, hau⟩ | hg
  · obtain ⟨le, -, hL, -⟩ := h a ha
    obtain ⟨-, d', hd', hbm, blk, hblk, t, anns, md', hal, hvp, -⟩ :=
      hL (x.top.bmap, x.st) (List.mem_cons_self ..) y u hy hau
    have hel := hC.elem d' hd' blk hblk y t anns md' hal hvp
    have := hno y _ _ hbm hel
    simp only at hm
    rw [this] at hm; cases hm
  · exact notV_of_globalLogE h ha hg

/-- A block of the top frame's map, read through `elemUsesOkD`: its code does not mention `y` outside
`load`/`store`, and its terminator does not mention `y`. -/
theorem elemUses_block {bs : List (block dtyp)} {bm : rmap (block dtyp)} {cur : block_id}
    {b : block dtyp} (hb : RM.find cur bm = some b) (hbm : bm = ocfg_map bs) {y : raw_id} {S : N}
    (hel : elemUsesOkD y S bs = true) :
    (∀ ii ∈ b.blk_code, elemUseOkD y S ii.1.2 = true) ∧
      Equiv.Corr.termMentionsD y b.blk_term.1.2 = false := by
  rw [hbm] at hb
  have hbd := RunHypF3NoMem.mem_of_find_ocfg_map hb
  simp only [elemUsesOkD, List.all_eq_true, Bool.and_eq_true] at hel
  have h := hel b hbd
  refine ⟨fun ii hii => h.1.2 ii hii, ?_⟩
  simpa using h.2

/-- **(3a)** `VecPadOnly` at a call's entry. -/
theorem vecPadOnly_call : vecPadOnly_call_stmt := by
  intro q F V x c id dt argsE anns obs md dvs dfg b0 hC hcode _hdfg _hb0 hargs h
  -- the call instruction, in a block of the top frame's map
  obtain ⟨b, pre, hb, hbc⟩ := hC.suffix.1
  obtain ⟨d, hd, hbm⟩ := hC.defs (x.top.bmap, x.st) (List.mem_cons_self ..)
  simp only at hbm
  have hbd : b ∈ (df_instrs d).blks := by
    rw [hbm] at hb; exact RunHypF3NoMem.mem_of_find_ocfg_map hb
  have hii : ((id, INSTR_Call (dt, EXP_Ident (ID_Global (dc_name (df_prototype dfg)))) argsE anns obs),
      md) ∈ b.blk_code := by
    rw [hbc, hcode]; simp
  have hok := Equiv.Corr.callOkD4_of_f4frD hC.f4 hd hbd hii ⟨_, _, _, _, rfl⟩
  simp only [Equiv.Corr.callOkD4, Bool.and_eq_true, List.all_eq_true] at hok
  have hat : ∀ pe ∈ argsE, Equiv.Corr.tatomD4 (Equiv.Corr.globNamesD q) pe.1 = true :=
    fun pe hpe => (hok.1.1.1.1.1.2 pe hpe).1
  -- every argument value holds no aid of `V`
  have hval : ∀ pe ∈ argsE, ∀ dv, Equiv.Whole.RunHypF3.EvalTo F (some pe.1.1) pe.1.2 x.st dv →
      ∀ a, V a → a ∉ RelF3.dvAids dv := by
    intro pe hpe dv hev
    have hA := hat pe hpe
    obtain ⟨⟨t, e⟩, attrs⟩ := pe
    simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at hA
    refine atom_notV hC h hA.2 (fun y S bs hbm' hel => ?_) hev
    have h1 := (elemUses_block hb hbm' hel).1 _ hii
    simp only [elemUseOkD, Equiv.Corr.instrMentionsD, Bool.not_eq_true', Bool.or_eq_false_iff,
      List.any_eq_false] at h1
    have := h1.2 _ hpe
    simpa using this
  have hcall : ∀ p ∈ Equiv.Sim.Call.callArgs argsE dvs, ∀ a, V a → a ∉ RelF3.dvAids p.2 := by
    unfold Equiv.Sim.Call.callArgs
    clear hcode hii hok hat hbc
    induction hargs with
    | nil => simp
    | @cons pe dv as ds hr _ ih =>
      intro p hp
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hval pe (List.mem_cons_self ..) dv hr
      · exact ih (fun pe' hpe' => hval pe' (List.mem_cons_of_mem _ hpe')) p hp
  refine vecPadOnly_frame (x := x) (fun _ _ => rfl) rfl ?_ h
  intro fs' hfs' y v hy a ha hav
  simp only [frames, List.mem_cons, List.map_cons] at hfs'
  rcases hfs' with rfl | rfl | hfs'
  · obtain ⟨p, hp, rfl⟩ := RelF3.lookup_argFrame dfg _ y v hy
    exact absurd hav (hcall p hp a ha)
  · exact ⟨(x.top.bmap, x.st), List.mem_cons_self .., rfl, hy⟩
  · exact ⟨fs', List.mem_cons_of_mem _ hfs', rfl, hy⟩

end Equiv.Whole.UBFreeF4VecPadOnly
