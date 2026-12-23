import Equiv.Whole.ArgvStrLock
import Equiv.Whole.ArgvStrAccess
import Equiv.Whole.RelF6
import Equiv.Whole.PtrOpWildF6
import Equiv.Whole.WalkSideF3
import Equiv.Sim.InstrF6Mem
import Equiv.Sim.MemIntrSim4
import Equiv.Whole.CallStepF6
import Equiv.Whole.WalkLibLocalsF6
import Equiv.Whole.InF5Facts
import Equiv.Whole.MemIntrRest6

/-!
# F3's function-frame half at one block position

`StrAcc.inst` (`ArgvStrLock`, F3) says that at a function frame every access operand of the head
instruction evaluates to a pointer with provenance off the `argv` blocks `[sb, sb + 1]`. This file
proves it **per position**: from one `R_F6` block position (`RelF6.MidBlockF6` or
`RelF6.AtBlockF6`) whose L-side witnesses are the frame's block, its executed prefix, its registers
and the state. The chain invariant (the ReachL ↔ `R_F6` correspondence) then
discharges the premise at every `ReachL` function frame; this file does not state that
correspondence.

## 1. The positions with the L-side witnesses as parameters

`MidBlockF6At … lb isp ρ s` is `RelF6.MidBlockF6`'s body with the label `lb`, the executed prefix
`isp`, the registers `ρ` and the state `s` as parameters instead of existentials;
`AtBlockF6At … lb ρ s` is the same for `RelF6.AtBlockF6`. Both keep RelF6's memory-agreement
parameter `Ad`, last and with RelF6's default `AddrAgreeNoArgv`, so a consumer at another `Ad`
(e.g. the aa route's `AdAA R relocK`) can use them unchanged. `midBlockF6_iff` and `atBlockF6_iff`
say the positions are the existential closures of these, at every `Ad`.

## 2. The value and operand steps

`accOffP_of_valRel`: a Vellvm access operand of a reached head (`F6.headAccessOps`) that evaluates
to `a` with `ValRel ι ptr a v` gives `AccOffP sb v`, by `ArgvStrAccess.accessBlk_ne_argvStr6` under
an injective `ι` with `ι.blockOf 2 = (sb, _)` and `ι.blockOf 1 = (sb + 1, _)`; a poison `v` is the
right disjunct. `accOffP_of_opdRel` lifts it to an L operand related by `OpdRel` under `EnvRel`
(`PtrOpWildF6.opd_ptr_val6W`).

## 3. The head of a related code suffix, and the per-position theorems

`accOffP_of_codeRel`: if `CodeRel` relates the reached code suffix `rest` to `isr`, every access
operand (`accOpds`) of `isr`'s head is `AccOffP` (`load`/`store` addresses and the pointer
arguments of `memcpy`/`memmove`/`memset`; F6's access operands are atoms, `load_facts6`,
`store_facts6`, `callOkD5_of_inF6`; dead locals are masked, `opdRel_mask`/`callRel_mask`).
`strAcc_inst_of_mid` and `strAcc_inst_of_at` are `StrAcc.inst`'s body at a frame `fr` from a
`MidBlockF6At` (prefix of length `fr.pc`) or `AtBlockF6At` (`fr.pc = 0`) position at the frame's
label, registers and state, with the `R_F6` head `RelF1.HeadF1` at the same `w`, `d`, `cv`, `cl`.
Of `RunHypF6` they read only clause 3, `NoWildAccess`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel VState)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3 VAddrBound PtrBytesOk FragsIn PtrBytesFrag)
open Equiv.Ops.LiveBound (SizeBound)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF3 (AtBlockF3 MidBlockF3 LocalsLive)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
open Equiv.Whole.RelF4
open Equiv.Whole.RelF6

/-! `AtBlockF6At`, `MidBlockF6At`, `atBlockF6_iff` and `midBlockF6_iff` (this namespace) are defined in
`RelF6`, beside `AtBlockF6`/`MidBlockF6`, so that `R_F6`'s OS-state wrappers can name the pinned block
state. -/

/-! ## 2. The value step: a related pointer at an access is off the `argv` blocks -/

open Equiv.Whole.ArgvStrAccess (accessBlk_ne_argvStr6)
open Equiv.Whole.ArgvSealedF6 (EntrySealedP)

/-- **A related access address is `AccOffP`**: if Vellvm's access operand `e` at a reached
position evaluates to `a` and `ValRel ι ptr a (.ptr q)`, then `.ptr q` is poison or a pointer with
provenance off `argvBlks sb`, given `ι` injective and the `argv` ids at `sb` (aid 2) and `sb + 1`
(aid 1). -/
theorem accOffP_of_valRel {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : Module}
    {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {e : exp dtyp} {a : dvalue}
    {ι : PtrMap} {q : PPtr} {sb : BlockId} {b1 b2 : Z}
    (hc : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hS0 : EntrySealedP p) (hW : Equiv.Whole.F6.NoWildAccess p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (ho : ((DTYPE_Base DTYPE_Pointer : dtyp), e) ∈ Equiv.Whole.F6.headAccessOps x)
    (he : Equiv.Whole.RunHypF3.EvalTo F (some (DTYPE_Base DTYPE_Pointer)) e x.st a)
    (hv : ValRel ι (DTYPE_Base DTYPE_Pointer) a (.ptr q)) (hI : ι.Injective)
    (h2 : ι.blockOf (N.ofNat 2) = some (sb, b2)) (h1 : ι.blockOf (N.ofNat 1) = some (sb + 1, b1)) :
    AccOffP sb (.ptr q) := by
  generalize hw : (Val.ptr q : Val) = w at hv
  cases hv with
  | ptr a q' hR =>
    cases hw
    obtain ⟨r, rfl, hne⟩ := accessBlk_ne_argvStr6 (o := (_, e)) hc hp hS0 hW hx ho he hR hI
    refine .inl ⟨r, rfl, ?_⟩
    simp only [argvBlks, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h)
    · exact hne _ _ (.inr rfl) (h ▸ h2)
    · exact hne _ _ (.inl rfl) (h ▸ h1)
  | poison _ t ht =>
    simp [Equiv.Bridge.toTy?] at ht
    subst ht
    exact .inr (by simp [Val.poisonOf, Val.fill])

/-- A `ptr` atom of F6 code names only module globals (`atomD5`), so its constant is `@g + 0`
(`GlobalOpd`). -/
theorem globalOpd_of_atomD5 {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : Module}
    (hc : CorrWith ws (Equiv.Corr.lower p) m) {e : exp dtyp}
    (h5 : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e = true) :
    Equiv.Sim.InstrF4Mem.GlobalOpd m e := by
  cases e
  case EXP_Ident i =>
    cases i
    case ID_Global g =>
      exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hc (by simpa [Equiv.Corr.atomD5] using h5)
    all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
  all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h

/-- **An access operand related at a position is `AccOffP`**: the operand core of
`strAcc_inst_of_mid`. A Vellvm access operand `(ptr, e)` of the head of a reached `x` whose state
is `st` (`x.st = st`, globals `genv`), related (`OpdRel` at the scope of `EnvRel`) to `op`: every
value of `op` at `(o, s, ρ)` is poison or a pointer off `argvBlks sb`. `opd_ptr_val6W` evaluates
both sides and relates them (`ValRel`); `accOffP_of_valRel` concludes. -/
theorem accOffP_of_opdRel {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : Module}
    {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {e : exp dtyp} {μ : MemMap}
    {sc : Equiv.Corr.Scope} {Γ : Ctx} {ρ : Env} {s : St} {st : FusedS} {genv : rmap dvalue}
    {o : Orc} {op : Opd} {sb : BlockId} {b1 b2 : Z}
    (hc : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hS0 : EntrySealedP p) (hW : Equiv.Whole.F6.NoWildAccess p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (ho : ((DTYPE_Base DTYPE_Pointer : dtyp), e) ∈ Equiv.Whole.F6.headAccessOps x)
    (hst : x.st = st) (hg : globals st = genv)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ (locals st) ρ)
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e op)
    (h5 : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e = true)
    (hG : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s)
    (hck : LLVM2Lean.IR.Opd.check m Γ op (.ptr 0) = .ok ())
    (hI : μ.ι.Injective)
    (h2 : μ.ι.blockOf (N.ofNat 2) = some (sb, b2)) (h1 : μ.ι.blockOf (N.ofNat 1) = some (sb + 1, b1)) :
    ∀ v, OpdVal o s ρ op v → AccOffP sb v := by
  letI : Who := Who.main
  intro v ⟨l, s', hv⟩
  obtain ⟨a, w, ha, hev, hrel⟩ := Equiv.Whole.PtrOpWildF6.opd_ptr_val6W o hE hO hG
    (globalOpd_of_atomD5 hc h5) hck
  have hrun := Equiv.Sim.MemIntrSim4.run_of_evalsTo hev
  rw [hrun] at hv
  cases hv
  have he : Equiv.Whole.RunHypF3.EvalTo F (some (DTYPE_Base DTYPE_Pointer)) e x.st a :=
    Equiv.Whole.RelF4.evalTo_atom4 (by rw [hst, hg]; exact ha)
  exact accOffP_of_valRel hc hp hS0 hW hx ho he hrel hI h2 h1

/-! ## 3. The head instruction of a related code suffix -/

/-- **The access operands of a related head are `AccOffP`**, over the facts a block position
gives: the Vellvm block `vb` of the reached definition `d` has the code `pre ++ rest`, the L block
`b` the instructions `isp ++ isr`, `CodeRel` relates `rest` and `isr`, the registers are related
(`EnvRel` at the masked scope and `b`'s context after `isp`), and the reached `x` is at `rest` in
the state `st`. The head of `isr` is a `load`, `store` or memory-intrinsic call whose address
operands are F6 atoms (`load_facts6`/`store_facts6`/`callOkD5`) in `headAccessOps x`, so
`accOffP_of_opdRel` applies to each; every other head has no access operand (`accOpds`). -/
theorem accOffP_of_codeRel {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : Module}
    {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {μ : MemMap} {d : VDef} {vb : VBlock}
    {f : Nat} {fn : Func} {lb : Label} {b : Block} {sc : Equiv.Corr.Scope}
    {pre rest : code dtyp} {isp isr : List Inst} {ρ : Env} {s : St} {st : FusedS}
    {genv : rmap dvalue} {o : Orc} {sb : BlockId} {b1 b2 : Z}
    (hc : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hS0 : EntrySealedP p) (hW : Equiv.Whole.F6.NoWildAccess p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hdm : d ∈ (Equiv.Corr.lower p).m_definitions) (hvbm : vb ∈ d.df_instrs.blks)
    (hf : m.funcs[f]? = some fn) (hb : fn.blocks[lb]? = some b)
    (hcodeV : vb.blk_code = pre ++ rest) (hins : b.insts = isp ++ isr)
    (hCR : Equiv.Corr.CodeRel m sc rest isr)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) sc)
      (fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ)
    (hcode : x.top.code = rest) (hst : x.st = st) (hg : globals st = genv)
    (hG : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s) (hI : μ.ι.Injective)
    (h2 : μ.ι.blockOf (N.ofNat 2) = some (sb, b2)) (h1 : μ.ι.blockOf (N.ofNat 1) = some (sb + 1, b1)) :
    ∀ i, isr.head? = some i → ∀ op ∈ accOpds i, ∀ v, OpdVal o s ρ op v → AccOffP sb v := by
  intro i hi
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
  | op hX => cases hX <;> simp [accOpds]
  | alloca => simp [accOpds]
  | load ht hann hO hal hmd =>
    rename_i x0 dt e anns t pL a
    intro op hop
    simp only [accOpds, List.mem_singleton] at hop
    subst hop
    have hOm := Equiv.Whole.RelF4.opdRel_mask (fun y hy => by simpa [Equiv.Corr.instrMentionsD] using hnm y hy) hO
    have h5 := (Equiv.Sim.InstrF6Mem.load_facts6 hp hdm hvbm him).2.1
    have hck : LLVM2Lean.IR.Opd.check m _ op (.ptr 0) = .ok () :=
      hwf.1 (op, _) (by simp [LLVM2Lean.IR.Inst.opdTys])
    exact accOffP_of_opdRel hc hp hS0 hW hx
      (by simp [Equiv.Whole.F6.headAccessOps, Equiv.Whole.RunHypF3.headAccess, hcode]) hst hg hE hOm h5
      hG hck hI h2 h1
  | store ht hann hvo hO hal =>
    rename_i n dt v e anns t vo pL a
    intro op hop
    simp only [accOpds, List.mem_singleton] at hop
    subst hop
    have hOm := Equiv.Whole.RelF4.opdRel_mask (fun y hy => by
      have := hnm y hy; simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
      exact this.2) hO
    have h5 := (Equiv.Sim.InstrF6Mem.store_facts6 hp hdm hvbm him).2.2.1
    have hck : LLVM2Lean.IR.Opd.check m _ op (.ptr 0) = .ok () :=
      hwf.1 (op, _) (by simp [LLVM2Lean.IR.Inst.opdTys])
    exact accOffP_of_opdRel hc hp hS0 hW hx
      (by simp [Equiv.Whole.F6.headAccessOps, Equiv.Whole.RunHypF3.headAccess, hcode]) hst hg hE hOm h5
      hG hck hI h2 h1
  | call hC =>
    rename_i dt fe args anns obs c
    have hnmA : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
        args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
      intro y hy
      have := hnm y hy; simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
      exact this.2
    have hIm := Equiv.Corr.InstRel.call (id := id) (Equiv.Whole.RelF4.callRel_mask hnmA hC)
    obtain ⟨s', hfe, -, hcal, -⟩ := hC
    subst hfe
    cases hmi : Equiv.Corr.memIntr? s' with
    | none =>
      generalize hcl : c.callee = cl at hcal
      cases hcal with
      | intrinsic h => rw [hmi] at h; cases h
      | defined => simp [accOpds, hcl]
      | external => simp [accOpds, hcl]
    | some i =>
      have hm : Equiv.Corr.isMemIntrCall (INSTR_Call (dt, EXP_Ident (ID_Global (Name s'))) args anns obs)
          = true := by simp [Equiv.Corr.isMemIntrCall, hmi]
      have hF := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hvbm him ⟨_, _, _, _, rfl⟩
      have hok := Equiv.Whole.InF5Facts.memIntrCall_of_callOkD5
        (Equiv.Whole.WalkLibLocalsF6.memIntr_hdecl6 hp) hF hm
      obtain ⟨n0, s0, i', a0, a1, a2, e3, at3, anns', fty, largs, tk, -, hins', hi', -, hc', -, -, -,
        -, -, -, -, hpar, -, hsg, hA'⟩ := Equiv.Corr.memIntrCall_parts hIm hok hw
      cases hins'
      subst hc'
      obtain ⟨⟨dt0, e0⟩, pas0⟩ := a0
      obtain ⟨⟨dt1, e1⟩, pas1⟩ := a1
      obtain ⟨⟨dt2, e2⟩, pas2⟩ := a2
      rcases hA' with _ | ⟨-, -, ht0, hO0, hA'⟩
      rename_i la0 largs
      rcases hA' with _ | ⟨-, -, ht1, hO1, hA'⟩
      rename_i la1 largs
      rcases hA' with _ | ⟨-, -, ht2, hO2, hA'⟩
      rename_i la2 largs
      rcases hA' with _ | ⟨-, -, ht3, hO3, hA'⟩
      rename_i la3 largs
      rcases hA' with _ | _
      have hA5 : ∀ a ∈ [((dt0, e0), pas0), ((dt1, e1), pas1), ((dt2, e2), pas2),
          ((DTYPE_Base (DTYPE_I .xH), e3), at3)],
          Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) a.1.2 = true := by
        intro a ha
        simp only [Equiv.Corr.callOkD5, Bool.and_eq_true, List.all_eq_true] at hF
        have := hF.1.1.1.1.1.2 _ ha
        simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at this
        exact this.1.2
      have hck : ∀ a ∈ [la0, la1, la2, la3], LLVM2Lean.IR.Opd.check m (fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) a.val a.ty = .ok () := by
        intro a ha
        exact hwf.1 (a.val, a.ty) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          simp only [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]
          rcases ha with rfl | rfl | rfl | rfl <;> simp)
      have hcode' : x.top.code = ((id, INSTR_Call (DTYPE_Base DTYPE_Void,
          EXP_Ident (ID_Global (Name s'))) [((dt0, e0), pas0), ((dt1, e1), pas1), ((dt2, e2), pas2),
          ((DTYPE_Base (DTYPE_I .xH), e3), at3)] anns []), md) :: rest' := hcode
      -- one access operand: `ptr` at position 0 or 1
      have hone : ∀ {dtk ek} {lak : LLVM2Lean.IR.Arg}, lak ∈ [la0, la1, la2, la3] →
          lak.ty = .ptr 0 → TyRel dtk lak.ty →
          Equiv.Corr.OpdRel m (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) sc) dtk ek lak.val →
          Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) ek = true →
          (dtk, ek) ∈ Equiv.Whole.MemIntrRest6.intrOps
            (INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name s')))
              [((dt0, e0), pas0), ((dt1, e1), pas1), ((dt2, e2), pas2),
                ((DTYPE_Base (DTYPE_I .xH), e3), at3)] anns []) →
          ∀ v, OpdVal o s ρ lak.val v → AccOffP sb v := by
        intro dtk ek lak hmem hty htr hO h5 hin
        obtain rfl := Equiv.Sim.MemIntrSim4.tyRel_ptr_inv htr hty
        have hk := hck lak hmem
        rw [hty] at hk
        exact accOffP_of_opdRel hc hp hS0 hW hx
          (Equiv.Whole.MemIntrRest6.mem_headAccessOps (vi := ((_, _), md)) hcode' hin) hst hg hE hO h5
          hG hk hI h2 h1
      obtain ⟨w, -, hsg⟩ := hsg
      simp only [List.map_cons, List.map_nil] at hpar
      rcases hsg with ⟨rfl, hpp⟩ | ⟨hi'', hpp⟩
      · rw [hpp] at hpar
        simp only [List.cons.injEq] at hpar
        intro op hop
        simp only [accOpds, List.mem_singleton] at hop
        subst hop
        exact hone (by simp) hpar.1.symm ht0 hO0 (hA5 ((dt0, e0), pas0) (by simp))
          (by simp [Equiv.Whole.MemIntrRest6.intrOps, hi', Equiv.Whole.GlueF4.intrAccesses])
      · rw [hpp] at hpar
        simp only [List.cons.injEq] at hpar
        intro op hop
        rcases hi'' with rfl | rfl <;>
        · simp only [accOpds, List.mem_cons, List.not_mem_nil, or_false] at hop
          rcases hop with rfl | rfl
          · exact hone (by simp) hpar.1.symm ht0 hO0 (hA5 ((dt0, e0), pas0) (by simp))
              (by simp [Equiv.Whole.MemIntrRest6.intrOps, hi', Equiv.Whole.GlueF4.intrAccesses])
          · exact hone (by simp) hpar.2.1.symm ht1 hO1 (hA5 ((dt1, e1), pas1) (by simp))
              (by simp [Equiv.Whole.MemIntrRest6.intrOps, hi', Equiv.Whole.GlueF4.intrAccesses])

/-! ## 3. The per-position theorems -/

/-- **F3's `StrAcc.inst` in a block**: at an `R_F6` position in the
middle of a block, given as `MidBlockF6At` at the frame's label `fr.blk`, executed prefix `isp` of
length `fr.pc`, registers `fr.env` and state `s`, every access operand of the frame's head
instruction evaluates to a pointer off the `argv` blocks `[sb, sb + 1]` or to poison. `hH1` is the
`R_F6` head (`RelF1.HeadF1`) at the same `d`, `w`, `cv` and `cl`; `hfn` names the frame's function
as `cl.fn`. The memory-agreement parameter `Ad` is not read (the proof uses no `MemF6` conjunct), so
the theorem holds at every `Ad`, the aa route's `AdAA R relocK` included. -/
theorem strAcc_inst_of_mid {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {w : FnWit}
    {d : VDef} {Tr : Nat → Prop} {inv : Env → Mem → Prop} {fr : FnFrame} {s : St} {sb : BlockId}
    {b1 b2 : Z} {isp : List Inst} {Ad : PtrMap → Mem → Prop}
    (hc : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hH : Equiv.Whole.F6.RunHypF6 p) (hS0 : EntrySealedP p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hH1 : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl)
    (hfn : ∃ fn, m.funcs[fr.fn]? = some fn ∧ cl.fn = fn)
    (hM : MidBlockF6At (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      cv cl Tr inv (some x) true fr.blk isp fr.env s Ad)
    (hpc : isp.length = fr.pc)
    (hI : μ.ι.Injective) (h2 : μ.ι.blockOf (N.ofNat 2) = some (sb, b2))
    (h1 : μ.ι.blockOf (N.ofNat 1) = some (sb + 1, b1)) :
    ∀ i, headInst m fr = some i → ∀ op ∈ accOpds i, ∀ v, OpdVal o s fr.env op v → AccOffP sb v := by
  obtain ⟨fn, hf, hcl⟩ := hfn
  obtain ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, -, -, hcodeV, hins, hCR, hE6, -, hFV, -, -, hG,
    -, -, -, -, -, hpos, -⟩ := hM
  subst hcl
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hH1.2.1
  have hvbm := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  obtain ⟨-, hcode, -, hst⟩ := hpos x rfl
  intro i hi
  have hi' : isr.head? = some i := by
    simp only [headInst, hf, hb, Option.bind_eq_bind, Option.bind_some, hins, ← hpc] at hi
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
    simpa [List.head?_eq_getElem?] using hi
  exact accOffP_of_codeRel hc hp hS0 hH.2.2.2.1 hx hdm hvbm hf hb hcodeV hins hCR
    (WildPairsF6.EnvRel6.toEnvRel hE6) hcode hst hFV.2.1 hG hI h2 h1 i hi'

/-- **F3's `StrAcc.inst` at a block's entry**: `strAcc_inst_of_mid` at
`AtBlockF6At`, where the frame is at `pc = 0`. -/
theorem strAcc_inst_of_at {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {w : FnWit}
    {d : VDef} {Tr : Nat → Prop} {inv : Env → Mem → Prop} {fr : FnFrame} {s : St} {sb : BlockId}
    {b1 b2 : Z} {Ad : PtrMap → Mem → Prop}
    (hc : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hH : Equiv.Whole.F6.RunHypF6 p) (hS0 : EntrySealedP p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hH1 : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl)
    (hfn : ∃ fn, m.funcs[fr.fn]? = some fn ∧ cl.fn = fn)
    (hA : AtBlockF6At (Equiv.Corr.lower p) μ m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      cv cl Tr inv (some x) true fr.blk fr.env s Ad)
    (hpc : fr.pc = 0)
    (hI : μ.ι.Injective) (h2 : μ.ι.blockOf (N.ofNat 2) = some (sb, b2))
    (h1 : μ.ι.blockOf (N.ofNat 1) = some (sb + 1, b1)) :
    ∀ i, headInst m fr = some i → ∀ op ∈ accOpds i, ∀ v, OpdVal o s fr.env op v → AccOffP sb v := by
  obtain ⟨fn, hf, hcl⟩ := hfn
  obtain ⟨b, vb, sc0, vs, hb, hvb, -, -, hsc, -, hE6, hFV, -, -, hG, -, -, -, -, -, hpos, -⟩ := hA
  obtain ⟨vb', hvb', sc0', -, -, -, hCR, hsc', -⟩ := Equiv.Whole.Scope.blockRel_at hH1.2.2.2.1 hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
  subst e0
  subst hcl
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hH1.2.1
  have hvbm := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  obtain ⟨-, hcode, -, hst⟩ := hpos x rfl
  intro i hi
  have hi' : b.insts.head? = some i := by
    simpa [headInst, hf, hb, hpc, List.head?_eq_getElem?] using hi
  exact accOffP_of_codeRel (pre := []) (isp := []) hc hp hS0 hH.2.2.2.1 hx hdm hvbm hf hb rfl rfl hCR
    (by simpa using WildPairsF6.EnvRel6.toEnvRel hE6) hcode hst hFV.2.1 hG hI h2 h1 i hi'

end Equiv.Whole.ArgvStrEq
