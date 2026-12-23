import Equiv.Whole.UBFreeOracleIndepAStepKind
import Equiv.Whole.UBFreeOracleIndepAReach

/-!
# Oracle independence (A): the `.triv` piece of `StepSimAStmt`

`stepSimA_triv` proves
`StepSimAOn .triv` (`UBFreeOracleIndepAStepKind`).

In the F4 setting (`InF4L m`, from `UBFreeF4.Setting` by `inF4L_of_corrP`), every instruction and
terminator of every block is in F4 (`blockL4_of`), and an instruction or terminator of kind
`.triv` is not (`instL4_of_triv`, `termL4_of_triv`). So a `.triv` step is one of:

| machine state | step (`mstep (sem {} m)`) | lemma |
|---|---|---|
| `.exec (.fn fr) _`, no function `fr.fn` | `Module.func?` throws `illFormed` | `stepConst_fn_none` |
| `.exec (.fn fr) _`, no block `fr.blk` | `Func.block?` throws `illFormed` | `stepConst_blk_none` |
| `.exec (.env e) _`, `e.exit = none`, no declaration `e.decl` | `Module.decl?` throws `illFormed` | `stepConst_decl_none` |
| `.ret r []` | the machine halts with `r` | `stepConst_halt` |

Each of these steps is `StepConst`: the same result at every oracle and state, with no events and
the state unchanged. Two `StepConst` steps from renamed states end with the same result and renamed
states (`StepRelA`, through `resRelU_refl`).
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepTriv
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAAssemble Equiv.Whole.UBFreeOracleIndepACompose
open Equiv.Whole.UBFreeOracleIndepAStepKind
set_option autoImplicit false

/-- A machine state whose step does the same thing at every oracle and state, without events. -/
def StepConst (m : Module) (c : MState CallTarget CallFrame Ret) (r : Except Outcome Ret) : Prop :=
  ∀ (o : Orc) (s : St), (haveI : Who := Who.main;
    (mstep (sem {} m) c : M (MState CallTarget CallFrame Ret ⊕ Ret))).run o s =
      .ret [] (r.map Sum.inr, s)

theorem machineT_of_const {m : Module} {c : MState CallTarget CallFrame Ret}
    {r : Except Outcome Ret} (h : StepConst m c r) (o : Orc) (s : St) :
    machineT {} m o (c, s) = .ret [] (.inr (r, s)) := by
  unfold machineT SemM.cstep
  simp only
  rw [h o s, T.map_ret]
  cases r <;> rfl

theorem stepConst_fn_none (m : Module) (fr : FnFrame) (st : List CallFrame)
    (hf : m.funcs[fr.fn]? = none) :
    StepConst m (.exec (.fn fr) st) (.error (.illFormed "call: no such function")) := by
  intro o s
  simp only [mstep, sem, fnStep, Module.func?, hf]
  rfl

theorem stepConst_blk_none (m : Module) (fr : FnFrame) (st : List CallFrame) (fn : Func)
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = none) :
    StepConst m (.exec (.fn fr) st) (.error (.illFormed "jump: no such block")) := by
  intro o s
  simp only [mstep, sem, fnStep, Module.func?, hf, pure_bind, Func.block?, hb]
  rfl

theorem stepConst_decl_none (m : Module) (e : EnvFrame) (st : List CallFrame)
    (hx : e.exit = none) (hd : m.decls[e.decl]? = none) :
    StepConst m (.exec (.env e) st) (.error (.illFormed "call: no such declaration")) := by
  intro o s
  simp only [mstep, sem, envStep, hx, Module.decl?, hd]
  rfl

theorem stepConst_halt (m : Module) (r : Ret) : StepConst m (.ret r []) (.ok r) := by
  intro o s
  simp only [mstep, SemM.run_pure]
  rfl

/-- An instruction of kind `.triv` is not in F4. -/
theorem instL4_of_triv (fr ha : Bool) (i : Inst) (h : instKind i = .triv) :
    Equiv.Corr.instL4 fr ha i = false := by
  cases i <;> simp only [instKind, reduceCtorEq] at h <;> try rfl
  rename_i c
  simp only [Equiv.Corr.instL4, Equiv.Corr.callL4]
  split at h <;> simp_all

/-- A terminator of kind `.triv` is not in F4. -/
theorem termL4_of_triv (t : Term) (h : termKind t = .triv) : Equiv.Corr.termL4 t = false := by
  cases t <;> simp_all [termKind, Equiv.Corr.termL4]

/-- A block of an F4 definition is an F4 block. -/
theorem blockL4_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs)
    {b : Block} (hb : b ∈ fn.blocks) :
    b.insts.all (Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn)) = true ∧
      Equiv.Corr.termL4 b.term = true := by
  have h := hm.1
  simp only [Equiv.Corr.bodyL4?, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  have h1 := h.2 fn hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨k, hk⟩ := Equiv.Corr.mem_zipIdx_of_mem (Array.mem_toList_iff.mpr hb)
  have h2 := h1.1.2 _ hk
  simp only [Equiv.Corr.blockL4, Bool.and_eq_true] at h2
  exact ⟨h2.1.2, h2.2⟩

/-- **A `.triv` step of an F4 module does the same thing at every oracle and state**, without
events: a throw of `illFormed` (a missing function, block or declaration) or the halt. -/
theorem stepConst_of_triv {m : Module} (hm : Equiv.Corr.InF4L m)
    (c : MState CallTarget CallFrame Ret) (hk : stepKind m c = .triv) :
    ∃ r, StepConst m c r := by
  match c, hk with
  | .exec (.fn fr) st, hk =>
    simp only [stepKind] at hk
    split at hk
    · exact ⟨_, stepConst_fn_none m fr st ‹_›⟩
    · rename_i fn hf
      split at hk
      · exact ⟨_, stepConst_blk_none m fr st fn hf ‹_›⟩
      · rename_i b hb
        have hB := blockL4_of hm (Array.mem_of_getElem? hf) (Array.mem_of_getElem? hb)
        split at hk
        · rename_i i hi
          have h1 := List.all_eq_true.mp hB.1 i (List.mem_of_getElem? hi)
          rw [instL4_of_triv _ _ i hk] at h1; cases h1
        · have h2 := hB.2
          rw [termL4_of_triv _ hk] at h2; cases h2
  | .exec (.env e) st, hk =>
    simp only [stepKind] at hk
    split at hk
    · cases hk
    · rename_i hx
      split at hk
      · split at hk <;> cases hk
      · exact ⟨_, stepConst_decl_none m e st (Option.not_isSome_iff_eq_none.mp hx) ‹_›⟩
  | .ret r [], _ => exact ⟨_, stepConst_halt m r⟩
  | .call _ _, hk => simp [stepKind] at hk
  | .ret _ (_ :: _), hk => simp [stepKind] at hk

/-- `ResRelU Eq` is reflexive. -/
theorem resRelU_refl {α : Type} : ∀ r : Except Outcome α, ResRelU Eq r r
  | .ok _ => rfl
  | .error e => OutRel.refl e

/-- **`StepSimAOn .triv`**: in the F4 setting a `.triv` step is a throw of `illFormed` or the
halt, the same at both oracles. -/
theorem stepSimA_triv : StepSimAOn .triv := by
  intro p m file hs _ f args _ o _ x x' _ _ h1 hk hr _ _ l y hy
  have hm : Equiv.Corr.InF4L m := Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 p hs.1) hs.1 hs.2.1 hs.2.2.1
  obtain ⟨r, hc⟩ := stepConst_of_triv hm x.1 hk
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at h1 hr hc
  subst h1
  rw [machineT_of_const hc] at hy
  cases hy
  refine .inr (.inr ⟨_, machineT_of_const hc Orc.zero s', ⟨resRelU_refl r, hr⟩⟩)
end Equiv.Whole.UBFreeOracleIndepAStepTriv
