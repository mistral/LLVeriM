import Equiv.Whole.StartLinkRoomUDecl

/-!
# case 6: one library call site, pinned (F4)

The F4 copy of `ArgvStrEq.SiteCore6` / `declResume_of_site` (`ArgvStrChainPinDeclPuts.lean:63`,
`:578`), shared by the `puts` (`StartLinkRoomUCase6Puts.lean`) and `putchar`
(`StartLinkRoomUCase6Putchar.lean`) halves of
`DeclResumeArm4 fun b => b = .puts ∨ b = .putchar`.

* `SiteCore4 g`: at the caller's `MidF4RL` at pinned `lb`, `isp`, `ρ`, `s`, in `DeclResumeArm4`'s
  setting, a direct call of the declaration `@g` whose `Module.call` run returns `r` at `s'` gives
  `r = .ret w`, one `VStep4` from `x` (same callers and log) and `MidF4RL` after the call, at the
  same `μ`.
* `declResume_of_site4`: `SiteCore4 g` gives `DeclResumeArm4`'s conclusion at every declaration named
  `g` (the head call identified through `headInst`, `PosAt`, `CodeRel.cons`, `InstRel.call`,
  `CalleeRel.external`).

Axioms: the standard three. No `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUDecl

open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit VDef)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (FTab VPos LogExt SegAt)
open Equiv.Whole.StartLinkStepMem (Hyp)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Syntax.RawIdMaps (rmap)
open Vellvm.Semantics.DynamicValues (dvalue)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **One library call site, pinned, F4** (`ArgvStrEq.SiteCore6` at F4; `g` = `"putchar"` /
`"puts"`). In `DeclResumeArm4`'s setting at the chain's oracle `o'`: the caller's `MidF4RL` at
pinned `lb`, `isp`, `ρ`, `s`, whose Vellvm head is a direct call of `@g` (a declaration of
`lower p`) and whose LLVM2Lean head `b.insts[isp.length]` is `.call c'`, which `beginCall` turns
into `c` at `s` (state kept), and a run of `Module.call {} m c` at `s` returning `r` at `s'` give:
`r = .ret w` with `w` plain at `s'`, one `VStep4` from `x` (same callers and log), and `MidF4RL` at
`isp ++ [.call c']`, `ρ.push w`, `s'`, at the same `μ`, on a segment with the same `s0`, `dt` and
function. -/
def SiteCore4 (g : String) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (fa : M (List Val))
    (o o' : Orc), Hyp p m lm file f fa o → GlueF3.ArgcFileOk m file → LibOk m file o' →
    ∀ (ws : List FnWit) (F : FTab) (genv : rmap dvalue)
      (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) (lb : Label) (isp : List Inst) (ρ : Env)
      (s : St) (id : instr_id) (dt : dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
      (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd)
      (rest' : code dtyp) (c' : Call) (c : CallTarget) (l : List Event) (r : Ret) (s' : St),
      Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m →
      MidF4RL p ws m F genv o' lb isp ρ s μ x cv cl →
      x.top.code =
        ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm g))) args anns obs), md) :: rest' →
      Equiv.FragX.nm g ∈ Equiv.Corr.declNamesD (Equiv.Corr.lower p) →
      (∃ b, cl.fn.blocks[lb]? = some b ∧ b.insts[isp.length]? = some (.call c')) →
      (haveI : Who := Who.main; (beginCall {} m cl.fn ρ c' : M (CallTarget ⊕ Val)).run o' s) =
        .ret [] (.ok (.inl c), s) →
      (haveI : Who := Who.main; Module.call {} m c).run o' s = .ret l (.ok r, s') →
      ∃ (w : Val) (x' : VPos) (cv' : SegV) (cl' : SegL), r = .ret w ∧
        (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o') s' w) ∧
        GlueF4.VStep4 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧ x'.log = x.log ∧
        cv'.s0 = cv.s0 ∧ cl'.s0 = cl.s0 ∧ cv'.dt = cv.dt ∧ cl'.f = cl.f ∧
        MidF4RL p ws m F genv o' lb (isp ++ [.call c']) (ρ.push w) s' μ x' cv' cl'

/-- **`DeclResumeArm4` at one declared built-in, from its pinned site core** (F6
`ArgvStrEq.declResume_of_site`): the Vellvm head is the related call (`CodeRel.cons`,
`InstRel.call`, `CallRel`, `CalleeRel.external` at `dc`) of `@g`, which `CorrWith.decls` puts in
`declNamesD`; the LLVM2Lean head is `headInst`'s. The site's one `VStep4` at the same `μ` and log
is `VSteps4`, `μ.Le μ` and `LogExt.refl`. -/
theorem declResume_of_site4 {g : String} (hsite : SiteCore4 g) :
    ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (fa : M (List Val))
    (o o' : Orc), Hyp p m lm file f fa o → GlueF3.ArgcFileOk m file → LibOk m file o' →
    ∀ (ws : List FnWit) (F : FTab) (genv : rmap dvalue)
      (μ : MemMap) (x : VPos) (d : DeclId) (dc : Decl) (c : CallTarget) (c' : Call) (fc : FnFrame)
      (cv : SegV) (cl : SegL) (isp : List Inst) (s0 s' : St) (l : List Event) (r : Ret),
      Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m →
      c.code = .decl d → m.decls[d]? = some dc →
      dc.name = g → cl.f = fc.fn → isp.length = fc.pc →
      Equiv.Whole.ArgvStrEq.headInst m fc = some (.call c') → c'.callee = .external d →
      (haveI : Who := Who.main;
        (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run o' s0) =
        .ret [] (.ok (.inl c), s0) →
      MidF4RL p ws m F genv o' fc.blk isp fc.env s0 μ x cv cl →
      (haveI : Who := Who.main; Module.call {} m c).run o' s0 = .ret l (.ok r, s') →
      ∃ (w : Val) (μ' : MemMap) (x' : VPos) (cv' : SegV) (cl' : SegL), r = .ret w ∧
        (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o') s' w) ∧ μ.Le μ' ∧
        GlueF4.VSteps4 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧ LogExt x.log x'.log ∧
        cv'.s0 = cv.s0 ∧ cl'.s0 = cl.s0 ∧ cv'.dt = cv.dt ∧ cl'.f = cl.f ∧
        MidF4RL p ws m F genv o' fc.blk (isp ++ [.call c']) (fc.env.push w) s' μ' x' cv' cl' := by
  intro p m lm file f fa o o' hHy hA hLo ws F genv μ x d dc c c' fc cv cl isp s0 s' l r hCW _hc hdc
    hname hfn hlen hhead hcal hbc hMid hrun
  have hMid' := hMid
  obtain ⟨-, dd, ww, hH, -, -, -, ⟨b, isr, hMB⟩, -⟩ := hMid'
  obtain ⟨vb, sc0, pre, rest, stV, hb, hvb, hcur, hsc, hcodeV, hins, hCR, -, -, -, -, -, -,
    -, -, -, -, -, hpos, -⟩ := hMB
  obtain ⟨-, hcx, -, -⟩ := hpos x rfl
  have hf : m.funcs[fc.fn]? = some cl.fn := hfn ▸ hH.1
  have hiL : b.insts[isp.length]? = some (.call c') := by
    rw [hlen]; simpa [Equiv.Whole.ArgvStrEq.headInst, hf, hb] using hhead
  have hiL' := hiL
  rw [hins] at hiL'
  cases hCR with
  | nil => simp at hiL'
  | cons hI hmd hCR' =>
  rename_i id ins md c0 iL' isr'
  have e : iL' = .call c' := by simpa using hiL'
  subst e
  cases hI with
  | op h => cases h
  | call hCl =>
  rename_i dt fe args anns obs
  obtain ⟨s0', hf0, -, hCe, -⟩ := hCl
  rw [hcal] at hCe
  cases hCe with
  | external hd' hnm =>
  rw [hdc] at hd'
  cases hd'
  subst hf0
  have hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm g))) args anns obs), md) :: c0 := by
    rw [← hname, ← hnm] at *
    exact hcx
  have hdecl : Equiv.FragX.nm g ∈ Equiv.Corr.declNamesD (Equiv.Corr.lower p) := by
    have hm : dc ∈ m.decls.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hdc
    obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hCW.decls hm
    refine List.mem_map.2 ⟨vd, (List.mem_filter.1 hvd).1, ?_⟩
    rw [hr.1, hname]; rfl
  obtain ⟨w, x', cv', cl', hr, hPV, hstep, hcal', hlog, h1, h2, h3, h4, hM'⟩ :=
    hsite p m lm file f fa o o' hHy hA hLo ws F genv μ x cv cl fc.blk isp fc.env s0
      id dt args anns obs md c0 c' c l r s' hCW hMid hcode hdecl ⟨b, hb, hiL⟩ hbc hrun
  exact ⟨w, μ, x', cv', cl', hr, hPV, Equiv.Bridge.MemMap.Le.refl μ, .step hstep (.refl _), hcal',
    by rw [hlog]; exact LogExt.refl _, h1, h2, h3, h4, hM'⟩

/-- `dc.builtin? = some .puts` names `dc` `"puts"`. -/
theorem name_puts4 {dc : Decl} (h : dc.builtin? = some .puts) : dc.name = "puts" := by
  have h1 := Equiv.Sim.HeapDeclF4.name_of_builtin h
  unfold Libc.Fn.ofName? at h1
  split at h1 <;> first | assumption | (simp at h1) | (split at h1 <;> simp at h1)

/-- `dc.builtin? = some .putchar` names `dc` `"putchar"`. -/
theorem name_putchar4 {dc : Decl} (h : dc.builtin? = some .putchar) : dc.name = "putchar" := by
  have h1 := Equiv.Sim.HeapDeclF4.name_of_builtin h
  unfold Libc.Fn.ofName? at h1
  split at h1 <;> first | assumption | (simp at h1) | (split at h1 <;> simp at h1)

/-- **The `puts`/`putchar` arm from its two site cores** (F6 `declResumeArm_puts_of`). -/
theorem declResumeArm4_puts_of (hPuts : SiteCore4 "puts") (hPutchar : SiteCore4 "putchar") :
    DeclResumeArm4 fun b => b = .puts ∨ b = .putchar := by
  intro p m lm file f fa o o' hH hA hL ws F genv μ x d dc c c' fc cv cl isp s0 s' l r hCW hc hdc hB
  obtain ⟨b0, hb0, rfl | rfl⟩ := hB
  · exact declResume_of_site4 hPuts p m lm file f fa o o' hH hA hL ws F genv μ x d dc c c' fc cv cl
      isp s0 s' l r hCW hc hdc (name_puts4 hb0)
  · exact declResume_of_site4 hPutchar p m lm file f fa o o' hH hA hL ws F genv μ x d dc c c' fc cv
      cl isp s0 s' l r hCW hc hdc (name_putchar4 hb0)

end Equiv.Whole.StartLinkRoomUDecl
