import Equiv.Sim.Instr
import Equiv.Corr.Examples

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Ops (ResultRel RetsTo vfreeze runMG)
open Equiv.Corr (VBlock VProg OpdRel ExpInstRel CodeRel TermRel codeSlots phiIds findBlock atomD opOkD
  instrOkD termOkD)
open LLVM2Lean.IR (Env Ctx Val Opd Inst Term Block Func Module FnId Label Ret Outcome MG LHeap Who
  SemCfg CallTarget M St instsB termB leaveB)
open FVM (Orc blockStep)

set_option autoImplicit false

/-! # Corpus instances and a mutation of `Equiv.Sim.Instr`

Non-vacuity of the instruction-level simulation lemmas (rule 6), on corpus blocks (Vellvm's
OCaml-parser dump and LLVM2Lean's elaborated module of the same `.ll`, as `Equiv.Corr.Examples`).
Every hypothesis is discharged by the kernel (`decide +kernel` on `corr?`'s checkers and
`Inst.wfList`), and every conclusion is used, so the instances fail if a lemma is vacuous.

* `code_sim_h`: `code_sim` on the loop block `h` of `phi2.ll` (`%i1 = add %i, 1`,
  `%c = icmp ult %i1, 2`), at `%i = 0`: the value disjunct, LLVM2Lean's environment holds
  `%i1 = 1` at level 1 (Vellvm's `codeLocals` gives `1`); the UB disjunct is refuted by running
  LLVM2Lean's block (`L_h`).
* `not_envRel_bad` (**mutation**): with `%i1 = 2` in LLVM2Lean's environment (`ρBad`), `EnvRel` at
  the extended scope fails, so `code_sim`'s environment clause rejects a wrong `ρ'`.
* `code_sim_divzero`: `code_sim` on `divzero.ll` (`%z = sub 1, 1`, `%d = sdiv 10, %z`): the UB
  disjunct (Vellvm's `codeLocals` is `none`, refuting the value disjunct).
* `opd_sim_z`, `instr_sim_sdiv0`: `opd_sim` on `%z` and `instr_sim` on the `sdiv` by `0`, UB on
  both sides (`ResultRel.Strict.ub`).
* `freeze_sim_poison`: `freeze_sim` on `freeze.ll`'s `freeze i32 %a` with `%a` poison, at
  `Orc.zero` (E2; the gap E3 is in `Equiv.Sim.Instr`'s docstring).

`term_sim` (`Equiv/Sim/Term.lean`) gets its instances (the jump of `phi2.ll`'s
`h` with its φ, and `ret.ll`'s return) with its proof.
-/

open Equiv.Corr.Examples
namespace Equiv.Sim.Instr.Examples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## `phi2.ll`'s loop block `h`: `code_sim`, value disjunct -/

def hBlk : VBlock := ((phi2V.m_definitions.headD default).df_instrs.blks.getD 1 default)
def hInsts : List Inst := (phi2M.funcs[0]!.blocks[1]!).insts
def xi : raw_id := .Name (string.ofString "i")
def xi1 : raw_id := .Name (string.ofString "i1")
def scH : Equiv.Corr.Scope := [some xi]
def v0 : dvalue := .DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 0))
def l0 : local_env := Maps.add xi v0 Maps.empty
def ρ0 : Env := #[.int 32 (.val (Equiv.Bridge.Int.toBV 32 (Vellvm.Numeric.Integers.repr 32 0)))]

theorem hCode : CodeRel phi2M scH hBlk.blk_code hInsts := Equiv.Corr.code?_sound (by decide +kernel)
theorem hOk : hBlk.blk_code.all (fun p => instrOkD false none p.1) = true := by decide +kernel
theorem hN : ((scH ++ codeSlots hBlk.blk_code).filterMap id).Nodup := by decide +kernel
theorem hw : LLVM2Lean.IR.Inst.wfList phi2M #[.int 32] 0 hInsts = .ok () := by decide +kernel
theorem hE : EnvRel Equiv.Bridge.PtrMap.empty scH #[.int 32] l0 ρ0 := by
  refine ⟨rfl, rfl, fun lvl x hx => ?_⟩
  match lvl, hx with
  | 0, hx =>
    simp only [scH, List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
    exact ⟨v0, _, _, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl, rfl, _, TyRel.int 32, ValRel.int 32 _⟩

def fh : Func := phi2M.funcs[0]!

/-- LLVM2Lean's run of the block `h` at `%i = 0`: it jumps back to `h` with `%i1 = 1`. -/
theorem L_h [Who] (cfg : SemCfg) (call : CallTarget → M Ret) :
    blockStep (instsB cfg phi2M call 0 fh 1 fh.blocks[1]!.term ρ0 hInsts) =
      (pure (.inl (1, #[.int 32 (.val 1#32)])) : M _) := by
  simp [phi2M, hInsts, fh, ρ0, instsB, LLVM2Lean.IR.stepI, LLVM2Lean.IR.execK, Inst.exec, LLVM2Lean.IR.icmpVal, termB, LLVM2Lean.IR.jumpB, Func.block?, LLVM2Lean.IR.Opd.evalList, LLVM2Lean.IR.Env.jump, liftM, monadLift, MonadLift.monadLift, LLVM2Lean.IR.IBinOp.run,
    LLVM2Lean.IR.IBinOp.ubDec, LLVM2Lean.IR.IBinOp.isDiv, LLVM2Lean.IR.IBinOp.isSDiv,
    LLVM2Lean.IR.Val.asCond, LLVM2Lean.IR.PVal.getDefined, Equiv.Bridge.Int.toBV_repr, LLVM2Lean.IR.IBinOp.eval, LLVM2Lean.IR.ICmpPred.eval]
  all_goals first | rfl | decide | skip

/-- `n` read as a Vellvm `i32` value (a test, so that the kernel can check it). -/
def isI32 (n : Int) : Option dvalue → Bool
  | some (.DVALUE_Base (.DVALUE_I 32 x)) => decide ((Vellvm.Numeric.Integers.unsigned 32 x).toInt = n)
  | _ => false

theorem isI32_val {n : Int} {dv : dvalue} {w : Val} {ι : Equiv.Bridge.PtrMap} {dt : dtyp}
    (h : isI32 n (some dv) = true) (hv : ValRel ι dt dv w) (hn : 0 ≤ n) :
    w = .int 32 (.val (BitVec.ofNat 32 n.toNat)) := by
  unfold isI32 at h
  split at h
  · rename_i x hx
    cases hx
    cases hv with
    | int _ _ =>
      simp only [decide_eq_true_eq] at h
      subst h; rfl
  · cases h

theorem codeLocals_h : isI32 1 ((codeLocals l0 hBlk.blk_code).bind (Maps.lookup xi1)) = true := by
  decide +kernel

/-- `code_sim` on the loop block: LLVM2Lean's `ρ'` holds `%i1 = 1` at level 1. -/
theorem code_sim_h [Who] (cfg : SemCfg) (call : CallTarget → M Ret) (o : Orc) (s : St) :
    ∃ ρ', ρ'[1]? = some (.int 32 (.val 1#32)) ∧
      (blockStep (instsB cfg phi2M call 0 fh 1 fh.blocks[1]!.term ρ0 hInsts)).run o s =
        (blockStep (termB cfg phi2M call 0 fh ρ' fh.blocks[1]!.term)).run o s := by
  rcases code_sim (cfg := cfg) (call := call) (f := 0) (fn := fh) 1 fh.blocks[1]!.term 0 hE hCode hOk hN hw o s with
    ⟨l', ρ', hl, hE', hb⟩ | ⟨msg, why, -, hb⟩
  · have h1 := codeLocals_h
    obtain ⟨dv, w, t, hdv, hρ, -, dt, -, hv⟩ := hE'.2.2 1 xi1 (by decide +kernel)
    rw [hl, Option.bind_some, hdv] at h1
    exact ⟨ρ', by rw [hρ, isI32_val h1 hv (by decide)]; rfl, hb⟩
  · rw [L_h] at hb; cases hb

/-! ## Mutation: a wrong `ρ'` -/

/-- The loop block's environment after its code with `%i1 = 2` (instead of `1`). -/
def ρBad : Env := #[.int 32 (.val 0#32), .int 32 (.val 2#32), .int 1 (.val 1#1)]

/-- **Rejected:** `code_sim`'s environment clause fails for the wrong `ρ'`. -/
theorem not_envRel_bad (l' : local_env) (hl : codeLocals l0 hBlk.blk_code = some l') (Γ : Ctx) :
    ¬ EnvRel Equiv.Bridge.PtrMap.empty (scH ++ codeSlots hBlk.blk_code) Γ l' ρBad := by
  intro hE'
  have h1 := codeLocals_h
  obtain ⟨dv, w, t, hdv, hρ, -, dt, -, hv⟩ := hE'.2.2 1 xi1 (by decide +kernel)
  rw [hl, Option.bind_some, hdv] at h1
  rw [isI32_val h1 hv (by decide)] at hρ
  revert hρ; decide

/-! ## `divzero.ll`: the undefined-behaviour disjunct -/

def divzeroV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/divzero.ll.v.ast"
def divzeroM : Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/divzero.ll"
def dBlk : VBlock := ((divzeroV.m_definitions.headD default).df_instrs.blks.getD 0 default)
def fd : Func := divzeroM.funcs[0]!

theorem dCode : CodeRel divzeroM [] dBlk.blk_code fd.blocks[0]!.insts := Equiv.Corr.code?_sound (by decide +kernel)
theorem dOk : dBlk.blk_code.all (fun p => instrOkD false none p.1) = true := by decide +kernel
theorem dN : (([] ++ codeSlots dBlk.blk_code).filterMap id).Nodup := by decide +kernel
theorem dw : LLVM2Lean.IR.Inst.wfList divzeroM #[] 0 fd.blocks[0]!.insts = .ok () := by decide +kernel
theorem dNone : codeLocals Maps.empty dBlk.blk_code = none := by decide +kernel

/-- `code_sim` on `divzero.ll`'s block (`sdiv i32 10, 0`): undefined behaviour on both sides. -/
theorem code_sim_divzero [Who] (cfg : SemCfg) (call : CallTarget → M Ret) (o : Orc) (s : St) :
    ∃ (msg : string) (why : String),
      (∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
        locals st = Maps.empty →
        TauTo (r.run (ITree.bind (denote_code dBlk.blk_code va) kv) st) (raiseUB msg)) ∧
      (blockStep (instsB cfg divzeroM call 0 fd 0 fd.blocks[0]!.term #[] fd.blocks[0]!.insts)).run o s =
        .ret [] (.error (.ub why), s) := by
  rcases code_sim (cfg := cfg) (call := call) (f := 0) (fn := fd) 0 fd.blocks[0]!.term 0
      (EnvRel.nil Equiv.Bridge.PtrMap.empty Maps.empty) dCode dOk dN dw o s with ⟨l', ρ', hl, -⟩ | h
  · rw [dNone] at hl; cases hl
  · exact h

/-! ## `opd_sim` and `instr_sim` on `divzero.ll`'s `sdiv i32 10, %z` (`%z = 0`) -/

/-- The Vellvm expression of an `%x = op` instruction (`EXP_Null` otherwise). -/
def opOf : (instr_id × instr dtyp) × List (metadata dtyp) → exp dtyp
  | ((_, .INSTR_Op e), _) => e
  | _ => .EXP_Null

def xz : raw_id := .Name (string.ofString "z")
def dSdiv : exp dtyp := opOf (dBlk.blk_code.getD 1 default)
def lz : local_env := Maps.add xz (.DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 0))) Maps.empty
def ρz : Env := #[.int 32 (.val (Equiv.Bridge.Int.toBV 32 (Vellvm.Numeric.Integers.repr 32 0)))]

theorem hEz : EnvRel Equiv.Bridge.PtrMap.empty [some xz] #[.int 32] lz ρz := by
  refine ⟨rfl, rfl, fun lvl x hx => ?_⟩
  match lvl, hx with
  | 0, hx =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
    exact ⟨_, _, _, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl, rfl, _, TyRel.int 32, ValRel.int 32 _⟩

theorem dSdivRel : ExpInstRel divzeroM [some xz] dSdiv (fd.blocks[0]!.insts.getD 1 default) :=
  Equiv.Corr.expInst?_sound (by decide +kernel)
theorem dSdivOk : opOkD false dSdiv = true := by decide +kernel
theorem dSdivWf : LLVM2Lean.IR.Inst.wf divzeroM #[.int 32] (fd.blocks[0]!.insts.getD 1 default) = .ok () := by
  decide +kernel

/-- `opd_sim` on the divisor `%z`: Vellvm reads `0`, LLVM2Lean's `Opd.eval` gives `0`. -/
theorem opd_sim_z [Who] :
    ∃ (dv : dvalue) (w : Val), atomVal lz (some (.DTYPE_Base (.DTYPE_I 32))) (.EXP_Ident (.ID_Local xz)) = some dv ∧
      (Opd.eval ρz (.loc 0) : MG LLVM2Lean.IR.Mem Val) = pure w ∧
      ValRel Equiv.Bridge.PtrMap.empty (.DTYPE_Base (.DTYPE_I 32)) dv w :=
  opd_sim (H := LLVM2Lean.IR.Mem) hEz (.loc (x := xz) (lvl := 0) rfl) rfl (TyRel.int 32) (m := divzeroM) (by decide +kernel)

/-- An undefined-behaviour result (a test, so that the kernel can check it). -/
def isUB : Option (EOU dvalue) → Bool
  | some (.raise_ub _) => true
  | _ => false

/-- `instr_sim` on the `sdiv` by `0`: undefined behaviour on both sides (`ResultRel.Strict.ub`). -/
theorem instr_sim_sdiv0 [Who] (fp : LLVM2Lean.IR.FpCfg) (sl : LLVM2Lean.IR.I2PSlice) :
    ∃ (msg : string) (why : String),
      opVal lz dSdiv = some (.raise_ub msg) ∧
      (Inst.exec ρz (fd.blocks[0]!.insts.getD 1 default) [] fp sl : MG LLVM2Lean.IR.Mem Val) =
        LLVM2Lean.IR.liftExcept (.error (.ub why)) := by
  obtain ⟨r, y, dt, hop, hex, -, hrel, -⟩ :=
    instr_sim (H := LLVM2Lean.IR.Mem) fp sl hEz dSdivRel dSdivOk dSdivWf
  have hub : isUB (opVal lz dSdiv) = true := by decide +kernel
  cases hrel with
  | ub msg why => exact ⟨msg, why, hop, hex⟩
  | oom => rw [hop] at hub; cases hub
  | val v w _ => rw [hop] at hub; cases hub

/-! ## `freeze_sim` on `freeze.ll`'s `freeze i32 %a` (`%a` poison, `add nsw` overflow) -/

def freezeV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/freeze.ll.v.ast"
def freezeM : Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/freeze.ll"
def frBlk : VBlock := ((freezeV.m_definitions.headD default).df_instrs.blks.getD 0 default)
def xa : raw_id := .Name (string.ofString "a")
def pois : dvalue := .DVALUE_Base .DVALUE_Poison
def la : local_env := Maps.add xa pois Maps.empty
def ρa : Env := #[LLVM2Lean.IR.Val.poisonOf (.int 32)]

theorem hEa : EnvRel Equiv.Bridge.PtrMap.empty [some xa] #[.int 32] la ρa := by
  refine ⟨rfl, rfl, fun lvl x hx => ?_⟩
  match lvl, hx with
  | 0, hx =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
    exact ⟨_, _, _, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl, rfl, _, TyRel.int 32,
      ValRel.poison _ _ rfl⟩

def frExp : exp dtyp := .OP_Freeze (.DTYPE_Base (.DTYPE_I 32), .EXP_Ident (.ID_Local xa))

/-- `frExp` is `freeze.ll`'s second instruction, and `.freeze (.int 32) (.loc 0)` LLVM2Lean's. -/
theorem frExp_corpus : opOf (frBlk.blk_code.getD 1 default) = frExp ∧
    freezeM.funcs[0]!.blocks[0]!.insts.getD 1 default = .freeze (.int 32) (.loc 0) := by
  constructor <;> with_unfolding_all rfl

theorem frRel : ExpInstRel freezeM [some xa] frExp (.freeze (.int 32) (.loc 0)) :=
  Equiv.Corr.expInst?_sound (by decide +kernel)

/-- `freeze_sim` on the poison `%a`: at `Orc.zero`, both sides give a related value (`0`). -/
theorem freeze_sim_poison [Who] (s : LLVM2Lean.IR.StG LLVM2Lean.IR.Mem) :
    ∃ (dv r : dvalue) (x' : Val), atomVal la (some (.DTYPE_Base (.DTYPE_I 32))) (.EXP_Ident (.ID_Local xa)) = some dv ∧
      RetsTo (vfreeze (.DTYPE_Base (.DTYPE_I 32)) dv) r ∧
      runMG Orc.zero (Inst.exec ρa (.freeze (.int 32) (.loc 0)) : MG LLVM2Lean.IR.Mem Val) s = .ok x' ∧
      ValRel Equiv.Bridge.PtrMap.empty (.DTYPE_Base (.DTYPE_I 32)) r x' :=
  freeze_sim (H := LLVM2Lean.IR.Mem) (m := freezeM) hEa frRel (by decide +kernel) (by decide +kernel) s
end Equiv.Sim.Instr.Examples
