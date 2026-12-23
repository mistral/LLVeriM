import Equiv.Whole.ArgvStrChainAccInst
import Equiv.Whole.ArgvStrAccEnv
import Equiv.Whole.CallLibF6
import Equiv.Whole.ArgvSealedCleanF6

/-!
# `StrAccCall` from chain invariant C

F3 at a reached external `free`/`puts` call head (`ArgvStrAccEnv.StrAccCall`): the raw value of
the call's first operand is `FreeArgOk sb` (a pointer with provenance off `argvBlks sb`, poison,
null, or a pointer without provenance at address `0`). This is the `StrAccCall` half that
`strAccEnv_of_call_of` consumes. `strAcc_inst_of_chainStmt` does not cover it, because
`accOpds (.call c) = []` for an external callee. The route is that of `ArgvStrChainAccInst`, through
the function-frame clause of `ChainF6` (`FrameF6At`, so `MidF6R` and `MidBlockF6At`).

* `freeArgOk_of_codeRel`: the operand core. `CodeRel`'s head is `InstRel.call` to a declaration
  pinned as `free` or `puts`, whose type is `ptr → _` (`ty_eq`), so the call has one `ptr` argument.
  `opd_ptr_val6W` relates the two values (`ValRel` at `ptr`), and each `PtrRel` case concludes:
  - poison: `FreeArgOk`'s poison disjunct (inside `AccOffP`);
  - `alloc`: the allocation is not `argv`'s (`ArgvSealedF6.argvSealed_opdF6`, from `RunHypF6`'s
    clause 3 `NoWildAccess`), so its block is off `argvBlks sb` (`ptrRel_blk_ne_argv`);
  - `nullBlock`/`nullBlockWild`: block `0`, and `sb ≠ 0` (`ι` injective);
  - `noprovNil`/`noprovWild` at address `0`: the noprov-0 disjunct;
  - `noprovNil`/`noprovWild` at a nonzero address: for `free`, F4's `BadFree` holds at `x`
    (`free` of a nonzero address with no allocation id), which `RunHypF6`'s F4 clause 6 refutes; for
    `puts`, the operand is a global (`libArgsOkD`, `puts_arg_global`), whose value is a `.val`
    pointer or poison (`addr_const6`).
* `strAccCall_of_mid`: at a `MidBlockF6At` position, as `strAcc_inst_of_mid` (`Ad` is not read).
* `strAccCall_of_frameF6At`: at a frame `fr` whose `FrameF6At` holds (`LinkSeg` is not read).
  `EntrySealedP p` follows from `InF6` and `CorrWith`, as in `strAcc_inst_of_frameF6At`.
* `strAccCall_of_chainF6`: `StrAccCall` at every `ChainF6` configuration. Only `ChainCtx` and the
  `.exec (.fn fr)` clause are read; `CallF6`, `CallerF6` and `RetF6` are not.
* `strAccCall_of_chainStmt` (hAC): from `ChainStmt`, `StrAccCall` at every `ReachL` configuration
  of the `"todo"` run in the `ChainSetting` setting, at `s1.mem.blocks.size`. As for
  `strAcc_inst_of_chainStmt`, getting from `OnReach`'s `StrCtx` to a `ChainSetting` is part of
  `strLinkV_of_chain`.

Of `RunHypF6`, clause 3 (`NoWildAccess`) and F4's clause 6 (`¬ BadFree`) are read.

Rule 6 instances are in `ArgvStrChainAccCallExamples`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel VState)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.F6 (Reach6 RunHypF6 oracleOf6)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvSealedF6 (EntrySealedP)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RelF4
open Equiv.Whole.RelF6

theorem freeArgOk_of_codeRel {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : Module}
    {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {μ : MemMap} {d : VDef} {vb : VBlock}
    {f : Nat} {fn : Func} {lb : Label} {b : Block} {sc : Equiv.Corr.Scope}
    {pre rest : code dtyp} {isp isr : List Inst} {ρ : Env} {s : St} {st : FusedS}
    {genv : rmap dvalue} {o : Orc} {sb : BlockId} {b1 b2 : Z}
    (hc : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hS0 : EntrySealedP p) (hH : RunHypF6 p) (hx : Reach6 p F x)
    (hdm : d ∈ (Equiv.Corr.lower p).m_definitions) (hvbm : vb ∈ d.df_instrs.blks)
    (hf : m.funcs[f]? = some fn) (hb : fn.blocks[lb]? = some b)
    (hcodeV : vb.blk_code = pre ++ rest) (hins : b.insts = isp ++ isr)
    (hCR : Equiv.Corr.CodeRel m sc rest isr)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) sc)
      (fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ)
    (hcode : x.top.code = rest) (hst : x.st = st) (hg : globals st = genv)
    (hG : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s) (hI : μ.ι.Injective)
    (h2 : μ.ι.blockOf (N.ofNat 2) = some (sb, b2)) (h1 : μ.ι.blockOf (N.ofNat 1) = some (sb + 1, b1)) :
    ∀ c dI dc, isr.head? = some (.call c) → c.callee = .external dI → m.decls[dI]? = some dc →
      (dc.name = "free" ∨ dc.name = "puts") →
      ∀ a v, c.args.head? = some a → OpdVal o s ρ a.val v → FreeArgOk sb v := by
  intro c0 dI dc hi hce hdI hname a v ha hv
  cases hCR with
  | nil => cases hi
  | @cons _ id ins md rest' i0 is hIR _ _ =>
  simp only [List.head?_cons, Option.some.injEq] at hi
  subst hi
  have him : ((id, ins), md) ∈ vb.blk_code := by rw [hcodeV]; simp
  have hw := Equiv.Whole.WalkSideF3.wf_walk3 hc hf hb hins
  have hwf := Equiv.Sim.Instr.Inst.wf_ok hw
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d, Equiv.Corr.instrMentionsD y ins = false := by
    intro y hy
    have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hvbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  cases hIR with
  | op hX => cases hX
  | call hC =>
    rename_i dt fe args anns obs
    have hnmA : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
        args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
      intro y hy
      have := hnm y hy; simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
      exact this.2
    obtain ⟨s', hfe, -, hcal, hcty, hAR, -⟩ := Equiv.Whole.RelF4.callRel_mask hnmA hC
    subst hfe
    rw [hce] at hcal
    cases hcal with
    | external hd hn =>
    rw [hdI] at hd
    cases hd
    subst hn
    have hdn : dc.name = "free" ∨ dc.name = "puts" := hname
    obtain ⟨vd, hvd, hrel⟩ := hc.decl_at hdI
    have hdty : dc.ty = ⟨[.ptr], (if dc.name = "free" then .void else .int 32), false⟩ := by
      rcases hdn with hn | hn
      · have hpin : Equiv.Corr.pinnedFn? dc.name = some .free := by rw [hn]; rfl
        rw [hrel.ty_eq hpin, hn]; rfl
      · have hpin : Equiv.Corr.pinnedFn? dc.name = some .puts := by rw [hn]; rfl
        rw [hrel.ty_eq hpin, hn]; rfl
    have hsh := hwf.2
    have hfty : dc.ty = c0.fty := by
      simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hce, hdI, FVM.FrontendKit.req] at hsh
      cases hne : (dc.ty == c0.fty)
      · simp [hne, Bind.bind, Except.bind] at hsh
      · exact beq_iff_eq.1 hne
    have hva : c0.fty.varargs = false := by rw [← hfty, hdty]
    have hcty' := hcty
    unfold Equiv.Corr.CallTyRel at hcty'
    rw [hva] at hcty'
    simp only [Bool.false_eq_true, ↓reduceIte] at hcty'
    obtain ⟨-, hpar⟩ := hcty'
    have hpars : c0.args.map (·.ty) = [.ptr 0] := by rw [← hpar, ← hfty, hdty]
    obtain ⟨a0, ha0, ha0t⟩ : ∃ a0, c0.args = [a0] ∧ a0.ty = .ptr 0 := by
      cases hca : c0.args with
      | nil => rw [hca] at hpars; cases hpars
      | cons a0 t =>
        rw [hca] at hpars
        cases t with
        | nil => exact ⟨a0, rfl, by simpa using hpars⟩
        | cons _ _ => simp at hpars
    rw [ha0] at ha hAR
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rcases hAR with _ | ⟨-, -, ht0, hO0, hAR'⟩
    rename_i dt0 e0 pas0 rargs
    cases hAR'
    obtain rfl := Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht0 ha0t
    have hF := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hvbm him ⟨_, _, _, _, rfl⟩
    have hparts := Equiv.Whole.InF5Facts.callOkD5_parts hF
    have h5 : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e0 = true := by
      have h := hparts.argsOk
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Equiv.Corr.tatomD5] at h
      exact h.1.2
    have hck : LLVM2Lean.IR.Opd.check m (fn.inCtx lb ++ b.params.toArray ++
        (isp.map Inst.resultTy).toArray) a0.val (.ptr 0) = .ok () := by
      have := hwf.1 (a0.val, a0.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys, ha0])
      rwa [ha0t] at this
    have hgo := globalOpd_of_atomD5 hc h5
    letI : Who := Who.main
    obtain ⟨l, s'', hv⟩ := hv
    obtain ⟨av, w, hav, hev, hvr⟩ := Equiv.Whole.PtrOpWildF6.opd_ptr_val6W o hE hO0 hG hgo hck
    have hrun := Equiv.Sim.MemIntrSim4.run_of_evalsTo hev
    rw [hrun] at hv
    cases hv
    have he : Equiv.Whole.RunHypF3.EvalTo F (some (DTYPE_Base DTYPE_Pointer)) e0 x.st av :=
      Equiv.Whole.RelF4.evalTo_atom4 (by rw [hst, hg]; exact hav)
    -- `puts`' operand is a global, whose value is poison or a `.val` pointer (`addr_const6`)
    have hnp : dc.name = "puts" → ∀ k r so stp, w ≠ .noprov k r so stp := by
      intro hn k r so stp hw
      have hlib := hparts.libArgs
      have hdecl : Equiv.FragX.nm "puts" ∈ Equiv.Corr.declNamesD (Equiv.Corr.lower p) :=
        List.mem_map.2 ⟨vd, (List.mem_filter.1 hvd).1, by rw [hrel.1, hn]; rfl⟩
      have hlib' : Equiv.Corr.libArgsOkD (Equiv.Corr.declNamesD (Equiv.Corr.lower p))
          (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) (Equiv.FragX.nm "puts") [e0] = true := by
        rw [← hn]; simpa [Equiv.FragX.nm] using hlib
      obtain ⟨g, hge, -⟩ := Equiv.Whole.RelF4.puts_arg_global hdecl hlib'
      subst hge
      generalize a0.val = op0 at hO0 hev
      cases hO0 with
      | const hK =>
        obtain ⟨a2, w2, -, hev2, hcase⟩ := Equiv.Whole.PtrOpWildF6.addr_const6 (l := locals st) (ρ := ρ) o hK hG hgo
        have hrun2 := Equiv.Sim.MemIntrSim4.run_of_evalsTo hev2
        have hrun3 := (Equiv.Sim.MemIntrSim4.run_of_evalsTo hev).symm.trans hrun2
        have h : Val.ptr w = Val.ptr w2 := by
          have := congrArg (fun r => match r with | .ret _ (.ok v, _) => some v | _ => none) hrun3
          simpa using this
        injection h with h
        subst h
        subst hw
        rcases hcase with ⟨_, hq⟩ | ⟨_, _, hq⟩ | ⟨_, _, _, _, _, _, hq, _⟩ <;> cases hq
    have hcode' := hcode
    have hsb : sb ≠ 0 := hI.1 _ _ _ h2
    generalize hw : (Val.ptr w : Val) = vw at hvr
    cases hvr with
    | poison _ t ht =>
      simp [Equiv.Bridge.toTy?] at ht
      subst ht
      exact .inl (.inr (by simp [Val.poisonOf, Val.fill]))
    | ptr a q hR =>
      cases hw
      cases hR with
      | alloc z aid bk base hbk =>
        have hn := Equiv.Whole.ArgvSealedF6.argvSealed_opdF6 hc hp hS0 hH.2.2.2.1 hx hcode'
          (o := (DTYPE_Base DTYPE_Pointer, e0)) (by simp [Equiv.Corr.instrOpdsD]) he aid
          (by simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?])
        obtain ⟨r, hq, -, hne⟩ := Equiv.Whole.ArgvStrAccess.ptrRel_blk_ne_argv
          (PtrRel.alloc z aid bk base hbk) rfl hn hI
        refine .inl (.inl ⟨r, by rw [hq], ?_⟩)
        simp only [argvBlks, List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h)
        · exact hne _ _ (.inr rfl) (h ▸ h2)
        · exact hne _ _ (.inl rfl) (h ▸ h1)
      | nullBlock z =>
        refine .inl (.inl ⟨_, rfl, ?_⟩)
        simp only [argvBlks, List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h)
        · exact hsb h.symm
        · exact Nat.succ_ne_zero sb h.symm
      | nullBlockWild z =>
        refine .inl (.inl ⟨_, rfl, ?_⟩)
        simp only [argvBlks, List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h)
        · exact hsb h.symm
        · exact Nat.succ_ne_zero sb h.symm
      | noprovNil z res sole stp =>
        by_cases h0 : BitVec.ofInt 64 z.toInt = 0
        · exact .inr (.inr ⟨res, sole, stp, by rw [h0]⟩)
        exfalso
        rcases hdn with hn | hn
        · refine hH.1.2.2.2.2.2 F x hx ⟨_, e0, _, z, ?_, he, ⟨_, rfl, rfl⟩, ?_, ?_⟩
          · unfold Equiv.Whole.GlueF4.headFree
            rw [hcode', hn]
            have : Equiv.Whole.GlueF4.isFreeExp
                (EXP_Ident (ID_Global (Name (string.ofString "free"))) : exp dtyp) = true := by
              decide +kernel
            simp [this]
          · intro hz; apply h0; rw [hz]; rfl
          · rintro ⟨aid, hpa, -⟩
            simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?] at hpa
        · exact hnp hn _ _ _ _ rfl
      | noprovWild z res sole stp =>
        by_cases h0 : BitVec.ofInt 64 z.toInt = 0
        · exact .inr (.inr ⟨res, sole, stp, by rw [h0]⟩)
        exfalso
        rcases hdn with hn | hn
        · refine hH.1.2.2.2.2.2 F x hx ⟨_, e0, _, z, ?_, he, ⟨_, rfl, rfl⟩, ?_, ?_⟩
          · unfold Equiv.Whole.GlueF4.headFree
            rw [hcode', hn]
            have : Equiv.Whole.GlueF4.isFreeExp
                (EXP_Ident (ID_Global (Name (string.ofString "free"))) : exp dtyp) = true := by
              decide +kernel
            simp [this]
          · intro hz; apply h0; rw [hz]; rfl
          · rintro ⟨aid, hpa, -⟩
            simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?] at hpa
        · exact hnp hn _ _ _ _ rfl

/-! ## 2. The per-position, frame and chain forms -/

/-- **`StrAccCall` in a block**: at an `R_F6` position in the middle of a block (`MidBlockF6At` at the
frame's label `fr.blk`, executed prefix `isp` of length `fr.pc`, registers `fr.env`, state `s`), if
the frame's head instruction calls an external `free` or `puts`, every value of its first operand
is `FreeArgOk sb`. The premises are `strAcc_inst_of_mid`'s; `Ad` is not read. -/
theorem strAccCall_of_mid {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {w : FnWit}
    {d : VDef} {Tr : Nat → Prop} {inv : Env → Mem → Prop} {fr : FnFrame} {s : St} {sb : BlockId}
    {b1 b2 : Z} {isp : List Inst} {Ad : PtrMap → Mem → Prop}
    (hc : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hH : RunHypF6 p) (hS0 : EntrySealedP p) (hx : Reach6 p F x)
    (hH1 : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl)
    (hfn : ∃ fn, m.funcs[fr.fn]? = some fn ∧ cl.fn = fn)
    (hM : MidBlockF6At (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      cv cl Tr inv (some x) true fr.blk isp fr.env s Ad)
    (hpc : isp.length = fr.pc)
    (hI : μ.ι.Injective) (h2 : μ.ι.blockOf (N.ofNat 2) = some (sb, b2))
    (h1 : μ.ι.blockOf (N.ofNat 1) = some (sb + 1, b1)) :
    ∀ c dI dc, headInst m fr = some (.call c) → c.callee = .external dI → m.decls[dI]? = some dc →
      (dc.name = "free" ∨ dc.name = "puts") →
      ∀ a v, c.args.head? = some a → OpdVal o s fr.env a.val v → FreeArgOk sb v := by
  obtain ⟨fn, hf, hcl⟩ := hfn
  obtain ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, -, -, hcodeV, hins, hCR, hE6, -, hFV, -, -, hG,
    -, -, -, -, -, hpos, -⟩ := hM
  subst hcl
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hH1.2.1
  have hvbm := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  obtain ⟨-, hcode, -, hst⟩ := hpos x rfl
  intro c dI dc hi
  have hi' : isr.head? = some (.call c) := by
    simp only [headInst, hf, hb, Option.bind_eq_bind, Option.bind_some, hins, ← hpc] at hi
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
    simpa [List.head?_eq_getElem?] using hi
  exact freeArgOk_of_codeRel hc hp hS0 hH hx hdm hvbm hf hb hcodeV hins hCR
    (WildPairsF6.EnvRel6.toEnvRel hE6) hcode hst hFV.2.1 hG hI h2 h1 c dI dc hi'

/-- **`StrAccCall` at a related function frame**: `strAccCall_of_mid` at the `MidF6R` that
`FrameF6At` carries (`LinkSeg` is not read). `EntrySealedP` comes from `InF6` and `CorrWith`. -/
theorem strAccCall_of_frameF6At {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {lk : Link} {fr : FnFrame} {s : St} {sb : BlockId} {b1 b2 : Z}
    (hc : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) (hH : RunHypF6 p)
    (hF : FrameF6At p ws m F genv o μ x lk fr s)
    (hI : μ.ι.Injective) (h2 : μ.ι.blockOf (N.ofNat 2) = some (sb, b2))
    (h1 : μ.ι.blockOf (N.ofNat 1) = some (sb + 1, b1)) :
    ∀ c dI dc, headInst m fr = some (.call c) → c.callee = .external dI → m.decls[dI]? = some dc →
      (dc.name = "free" ∨ dc.name = "puts") →
      ∀ a v, c.args.head? = some a → OpdVal o s fr.env a.val v → FreeArgOk sb v := by
  obtain ⟨cv, cl, isp, -, hf, hpc, -, d, w, hH1, -, -, -, hM, -, hx⟩ := hF
  have hS0 : EntrySealedP p := Equiv.Whole.ArgvSealedF6.entrySealedP_of_F6 hp
    (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_corrWith hp hc)
  exact strAccCall_of_mid hc hp hH hS0 hx hH1 ⟨cl.fn, hf ▸ hH1.1, rfl⟩ hM hpc hI h2 h1

/-- **`StrAccCall` from C**: at every configuration related by `ChainF6` at string block `sb`,
`StrAccCall` holds. Only the function-frame clause (`FrameF6At`) and `ChainCtx` are read; the
pinned `CallF6`/`CallerF6`/`RetF6` are not. -/
theorem strAccCall_of_chainF6 {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {sb : BlockId} {y : MCfg} (hC : ChainF6 p ws m F genv o sb y) : StrAccCall m o sb y := by
  intro fr st c dI dc hy
  obtain ⟨μ, x, lk, ⟨hc, hp, hH, hI, ⟨b2, h2⟩, ⟨b1, h1⟩⟩, hA⟩ := hC
  obtain ⟨cf, s⟩ := y
  simp only at hy
  subst hy
  exact strAccCall_of_frameF6At hc hp hH hA.1 hI h2 h1 c dI dc

/-- **`StrAccCall` on the run, from `ChainStmt`** (hAC): in the setting `ChainSetting`, every
`ReachL` configuration of the `"todo"` run satisfies `StrAccCall` at `s1.mem.blocks.size`, the
`StrAccCall` half that `strAccEnv_of_call_of` consumes, in the `ChainSetting` setting. -/
theorem strAccCall_of_chainStmt (hS : ChainStmt) {p : Equiv.Fragment.Prog} {ws : List FnWit}
    {m : Module} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {f : FnId} {fn : Func} {l : List Event} {s1 : St} (hset : ChainSetting p ws m F genv f fn l s1)
    {y : MCfg} (hy : ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") y) :
    StrAccCall m (oracleOf6 p m "todo") s1.mem.blocks.size y :=
  strAccCall_of_chainF6 (hS p ws m F genv f fn l s1 hset y hy)

end Equiv.Whole.ArgvStrEq
