import Equiv.Whole.RelF3
import Equiv.Whole.GlueF4
import Equiv.Corr.FragmentF4
import Equiv.Ops.HeapRoots
import Equiv.Sim.TermF4
import Equiv.Sim.TermF4Edge
import Equiv.Sim.LocalsLive4
import Equiv.Whole.LibCallL4
import Equiv.Whole.LibIOPlainF4
import Equiv.Whole.LibIOPutsPlainF4
import Equiv.Whole.PutsUbF4
import Equiv.Whole.PutsStrF4
import Equiv.Whole.PutsUbF4L
import Equiv.Whole.LiveBridgeF3
import Equiv.Sim.CallF4
import Equiv.Whole.RelF3Lock
import Equiv.Sim.InstrF4Mem
import Equiv.Sim.BlockSane4
import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.NoFrag4Boundary
import Equiv.Ops.AccessFreeF4

/-!
# The relation `R_F4` closed under `StepF4`

Definitions are complete; every theorem except the assembled `lock_main0_F4`/`lock_main_argc_F4` and the
`GlobalsInv` lemmas (`ptrRel_mono`, `globalsInv_mono`, `globalsInv_of_addrs`; instance in
`RelF4Examples`) is `sorry`. The entries `R_F4_callee_entry`/`R_F4_main_entry0` are proved on the 3
standard axioms: `R_F4_callee_entry` directly at `InvF4`, `R_F4_main_entry0` as `R_F3_main_entry0` +
`invF4_of_invF3`.
`R_F4` is `RelF3.R_F3` with two invariants that
F4's globals and library functions need, carried at every related pair:

* **`GlobalsInv μ q genv s`** (`GlueF4`): each global's Vellvm pointer, bound in the global
  environment `genv`, is related at `μ.ι` to LLVM2Lean's `s.addrs.globals[i]`. Both are fixed at
  the entry (`genv` is `FramesV`'s, `addrs` is unchanged by every step), and `μ` only grows, so the
  invariant is preserved by `PtrRel`'s monotonicity (`RelF3.PtrLe`). An operand `@g` is related
  through it (the F4 case of `opd_sim`).
* **`LibTable q F genv`** (`GlueF4`): the library functions are bound, so a call of `@puts` or
  `@putchar` resolves to its denotation (`GlueF4.LibStep`).

The memory part is `RelF3`'s: `MemInv μ` already covers the heap (`VHeapBytes`, `HeapNotDead`),
and `malloc`/`free`/`llvm.mem*` are in-block code steps of the block lock (`Ops.MemInv.malloc`,
`free`, `memcpy`, `memset`, at the call sites `InF4D` admits).
The block invariant is `InvF4`, `RelF3.InvF3` widened so that locals may hold heap and global
pointers, with `InstrF4Mem.NoFrag4`: `load_sim4`'s no-fragment premise `hNF`. Its entries take it
as premises: a callee's `NoFrag4` at the caller's state (`R_F4_callee_entry`'s `hNF`, the caller's
obligation in `call_step4`), `@main`'s `GlueF4.NoFragG` (no fragment byte in a global's block, the
glue's obligation from `initModule` at F4). Its preservation over a step is the step lemmas'
(`walk_step4_instr'` by `NoFrag4Code.noFrag4_step`, `walk_step4_lib'` by `NoFrag4Mem`,
`call_step4`/`atTerm_step4` across a call). Instance and mutation in `NoFragInvExamples`. The block
positions are `AtBlockF4`/`MidBlockF4`/`AtTermF4`: `RelF3`'s, except that the environments are
related on the scope with the **dead slots masked** (`maskSc (Corr.deadF4 q d)`; D-0019). A dead
local is the result of a `puts`/`putchar` call, whose value differs between the two semantics;
`InF4D`'s `outputUnusedD` says no block of the definition reads it (`Corr.noDead_of_f4frD`), so the
code, φ and terminator relations transfer to the masked scope (`opdRel_mask`, `argsRel_mask`,
`callRel_mask`). Instance and mutation in `RelF4Examples`.
-/

namespace Equiv.Whole.RelF4

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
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

/-! ## The relation -/

/-! ### D-0019: the dead slots

The result of `puts`/`putchar` differs between the semantics (D-0019): Vellvm's `puts` returns
`0`, LLVM2Lean's returns the oracle's answer. `InF4D` admits a call of a declared `puts`/`putchar`
only when its result is never read (`Corr.outputUnusedD`), so the local that holds it is *dead*:
`Corr.deadF4 q d`. F4's block relations `AtBlockF4`/`MidBlockF4`/`AtTermF4` relate the environments
on the scope with the dead slots masked (`maskSc`): a masked slot constrains nothing, as the slot of
a `void` call. The code relation (`CodeRel`) keeps the unmasked scope; an operand that mentions no
dead local is related at the masked scope as at the unmasked one (`opdRel_mask`), and
`Corr.noDead_of_f4frD` says that no operand of `d` mentions a dead local. -/

/-- The scope `sc` with the slots of the locals in `dead` masked (`none`). -/
def maskSc (dead : List local_id) (sc : Equiv.Corr.Scope) : Equiv.Corr.Scope :=
  sc.map fun o => o.bind fun x => if dead.contains x then none else some x

@[simp] theorem maskSc_length (dead : List local_id) (sc : Equiv.Corr.Scope) :
    (maskSc dead sc).length = sc.length := by simp [maskSc]

@[simp] theorem maskSc_append (dead : List local_id) (sc sc' : Equiv.Corr.Scope) :
    maskSc dead (sc ++ sc') = maskSc dead sc ++ maskSc dead sc' := by simp [maskSc]

@[simp] theorem maskSc_nil (dead : List local_id) : maskSc dead [] = [] := rfl

/-- A masked slot is the original slot, or `none`. -/
theorem maskSc_getElem? {dead : List local_id} {sc : Equiv.Corr.Scope} {lvl : Nat} {x : local_id}
    (h : (maskSc dead sc)[lvl]? = some (some x)) : sc[lvl]? = some (some x) ∧ x ∉ dead := by
  simp only [maskSc, List.getElem?_map] at h
  cases hs : sc[lvl]? with
  | none => rw [hs] at h; cases h
  | some o =>
    rw [hs] at h
    cases o with
    | none => cases h
    | some y =>
      simp only [Option.map_some, Option.bind_some, Option.some.injEq] at h
      by_cases hy : dead.contains y = true
      · rw [if_pos hy] at h; cases h
      · rw [if_neg hy] at h; cases h
        exact ⟨rfl, fun hm => hy (List.contains_iff_mem.2 hm)⟩

/-- A slot of a local not in `dead` is kept by the mask. -/
theorem maskSc_getElem?_of_not_mem {dead : List local_id} {sc : Equiv.Corr.Scope} {lvl : Nat}
    {x : local_id} (h : sc[lvl]? = some (some x)) (hx : x ∉ dead) :
    (maskSc dead sc)[lvl]? = some (some x) := by
  have : dead.contains x = false := by
    cases hc : dead.contains x with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.1 hc) hx
  simp only [maskSc, List.getElem?_map, h, Option.map_some, Option.bind_some, this]
  rfl

/-- Masking twice is masking once. -/
@[simp] theorem maskSc_idem (dead : List local_id) (sc : Equiv.Corr.Scope) :
    maskSc dead (maskSc dead sc) = maskSc dead sc := by
  simp only [maskSc, List.map_map]
  congr 1
  funext o
  cases o with
  | none => rfl
  | some y =>
    by_cases hy : y ∈ dead
    · simp [hy]
    · simp [hy]

/-- A local out of the scope is out of the masked scope. -/
theorem not_mem_maskSc {dead : List local_id} {sc : Equiv.Corr.Scope} {x : local_id}
    (hx : x ∉ sc.filterMap id) : x ∉ (maskSc dead sc).filterMap id := by
  intro hm
  obtain ⟨o, ho, he⟩ := List.mem_filterMap.1 hm
  simp only [id] at he; subst he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ho
  exact hx (List.mem_filterMap.2 ⟨some x, List.mem_of_getElem? (maskSc_getElem? hi).1, rfl⟩)

/-- **Masking weakens `EnvRel`.** -/
theorem EnvRel.mask {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : rmap dvalue} {ρ : Env}
    (dead : List local_id) (hE : EnvRel ι sc Γ l ρ) : EnvRel ι (maskSc dead sc) Γ l ρ := by
  obtain ⟨h1, h2, h3⟩ := hE
  exact ⟨by rw [maskSc_length, h1], h2, fun lvl x h => h3 lvl x (maskSc_getElem? h).1⟩

/-- **Operand transfer to the masked scope**: an operand that mentions no `dead` local keeps its
relation when `dead`'s slots are masked. -/
theorem opdRel_mask {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {dt : dtyp}
    {e : exp dtyp} {o : LLVM2Lean.IR.Opd} {dead : List local_id}
    (hnm : ∀ x ∈ dead, Equiv.Corr.mentionsD x e = false) (h : Equiv.Corr.OpdRel m sc dt e o) :
    Equiv.Corr.OpdRel m (maskSc dead sc) dt e o := by
  cases h with
  | @loc x _ hs =>
    refine .loc (maskSc_getElem?_of_not_mem hs fun hx => ?_)
    have := hnm x hx
    simp [Equiv.Corr.mentionsD] at this
  | const hc => exact .const hc

/-- `opdRel_mask` for a `getelementptr`'s indices. -/
theorem gepIdxsRel_mask {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {dead : List local_id} :
    ∀ {es : List (dtyp × exp dtyp)} {os : List (Nat × LLVM2Lean.IR.Opd)},
    (∀ x ∈ dead, Equiv.Corr.mentionsDL x es = false) → Equiv.Corr.GepIdxsRel m sc es os →
    Equiv.Corr.GepIdxsRel m (maskSc dead sc) es os
  | _, _, _, .nil => .nil
  | _, _, hnm, .cons ho hr => by
    refine .cons (opdRel_mask (fun x hx => ?_) ho) (gepIdxsRel_mask (fun x hx => ?_) hr)
    · have := hnm x hx; simp only [Equiv.Corr.mentionsDL, Bool.or_eq_false_iff] at this
      exact this.1
    · have := hnm x hx; simp only [Equiv.Corr.mentionsDL, Bool.or_eq_false_iff] at this
      exact this.2

/-- `opdRel_mask` for a call's arguments. -/
theorem argsRel_mask {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {dead : List local_id} :
    ∀ {cps : List LLVM2Lean.IR.ParamAttrs}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {as : List LLVM2Lean.IR.Arg},
    (∀ x ∈ dead, args.any (fun ((_, e), _) => Equiv.Corr.mentionsD x e) = false) →
    Equiv.Corr.ArgsRel m sc cps args as → Equiv.Corr.ArgsRel m (maskSc dead sc) cps args as
  | _, _, _, _, .nil => .nil
  | _, _, _, hnm, .cons hp hn ht ho hr => by
    refine .cons hp hn ht (opdRel_mask (fun x hx => ?_) ho) (argsRel_mask (fun x hx => ?_) hr)
    · have := hnm x hx; simp only [List.any_cons, Bool.or_eq_false_iff] at this
      exact this.1
    · have := hnm x hx; simp only [List.any_cons, Bool.or_eq_false_iff] at this
      exact this.2

/-- `argsRel_mask` through `CallRel`. -/
theorem callRel_mask {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {dead : List local_id}
    {md dt f args anns obs c}
    (hnm : ∀ x ∈ dead, args.any (fun ((_, e), _) => Equiv.Corr.mentionsD x e) = false)
    (h : Equiv.Corr.CallRel m sc md dt f args anns obs c) :
    Equiv.Corr.CallRel m (maskSc dead sc) md dt f args anns obs c := by
  obtain ⟨s, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨s, h1, h2, h3, h4, argsRel_mask hnm h5, h6⟩

/-- Whether a φ list reads `x` (`Corr.blockMentionsD`'s φ part). -/
def phisMentionsD (x : local_id) (phis : Equiv.Corr.VPhis) : Bool :=
  phis.any (fun ((_, Phi _ _ args), _) => args.any (fun (_, e) => Equiv.Corr.mentionsD x e))

/-- `opdRel_mask` for the φ arguments a jump passes: the target's φ-nodes mention no `dead` local. -/
theorem phiArgsRel_mask {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {src : Equiv.Corr.BlockId}
    {dead : List local_id} {phis : Equiv.Corr.VPhis} {os : List LLVM2Lean.IR.Opd}
    (hnm : ∀ x ∈ dead, phisMentionsD x phis = false) (h : Equiv.Corr.PhiArgsRel m sc src phis os) :
    Equiv.Corr.PhiArgsRel m (maskSc dead sc) src phis os := by
  induction h with
  | nil => exact .nil
  | @cons y fm dt ins md e o rest os ha ho hall hr ih =>
    have hx : ∀ x ∈ dead, ∀ e' ∈ ins.map Prod.snd, Equiv.Corr.mentionsD x e' = false := by
      intro x hx e' he'
      have := hnm x hx
      simp only [phisMentionsD, List.any_cons, Bool.or_eq_false_iff, List.any_eq_false] at this
      obtain ⟨⟨b, e''⟩, hm, rfl⟩ := List.mem_map.1 he'
      cases hc : Equiv.Corr.mentionsD x e''
      · rfl
      · exact absurd hc (by simpa using this.1 (b, e'') hm)
    refine .cons ha (opdRel_mask (fun x h => hx x h _ (Equiv.Corr.assoc_mem ha)) ho)
      (fun e' he' => opdRel_mask (fun x h => hx x h e' (List.mem_map_of_mem (f := Prod.snd) he'))
        (hall e' he'))
      (ih fun x h => ?_)
    have := hnm x h
    simp only [phisMentionsD, List.any_cons, Bool.or_eq_false_iff] at this
    exact this.2

/-- `phiArgsRel_mask` through `JumpRel`: no block of `bs` has a φ-node that mentions a `dead` local. -/
theorem jumpRel_mask {m : LLVM2Lean.IR.Module} {bs : List VBlock} {w : FnWit} {sc : Equiv.Corr.Scope}
    {src tgt : Equiv.Corr.BlockId} {j : LLVM2Lean.IR.Jump} {dead : List local_id}
    (hnm : ∀ x ∈ dead, ∀ b ∈ bs, phisMentionsD x b.blk_phis = false)
    (h : Equiv.Corr.JumpRel m bs w sc src tgt j) :
    Equiv.Corr.JumpRel m bs w (maskSc dead sc) src tgt j := by
  obtain ⟨h1, h2, b, hb, hp⟩ := h
  exact ⟨h1, h2, b, hb, phiArgsRel_mask (fun x hx => hnm x hx b (List.mem_of_find?_eq_some hb)) hp⟩

/-- `jumpRel_mask` for a `switch`'s cases. -/
theorem casesRel_mask {m : LLVM2Lean.IR.Module} {bs : List VBlock} {w : FnWit} {sc : Equiv.Corr.Scope}
    {src : Equiv.Corr.BlockId} {sz : positive} {dead : List local_id}
    (hnm : ∀ x ∈ dead, ∀ b ∈ bs, phisMentionsD x b.blk_phis = false) :
    ∀ {brs : List (Vellvm.Syntax.LLVMAst.tint_literal × Equiv.Corr.BlockId)}
    {cs : List (BitVec sz.toNat × LLVM2Lean.IR.Jump)},
    Equiv.Corr.CasesRel m bs w sc src sz brs cs → Equiv.Corr.CasesRel m bs w (maskSc dead sc) src sz brs cs
  | _, _, .nil => .nil
  | _, _, .cons hj hr => .cons (jumpRel_mask hnm hj) (casesRel_mask hnm hr)

/-- **Terminator transfer to the masked scope**: a terminator that mentions no `dead` local, in a
function none of whose φ-nodes does, keeps its relation when `dead`'s slots are masked. -/
theorem termRel_mask {m : LLVM2Lean.IR.Module} {bs : List VBlock} {w : FnWit} {sc : Equiv.Corr.Scope}
    {src : Equiv.Corr.BlockId} {ret : LLVM2Lean.IR.Ty} {vt : Equiv.Corr.VTerm} {t : LLVM2Lean.IR.Term}
    {dead : List local_id}
    (hnt : ∀ x ∈ dead, Equiv.Corr.termMentionsD x vt = false)
    (hnm : ∀ x ∈ dead, ∀ b ∈ bs, phisMentionsD x b.blk_phis = false)
    (h : Equiv.Corr.TermRel m bs w sc src ret vt t) :
    Equiv.Corr.TermRel m bs w (maskSc dead sc) src ret vt t := by
  cases h with
  | ret hty ho => exact .ret hty (opdRel_mask (fun x hx => by simpa [Equiv.Corr.termMentionsD] using hnt x hx) ho)
  | retVoid hr => exact .retVoid hr
  | condBr hc h1 h2 =>
    exact .condBr (opdRel_mask (fun x hx => by simpa [Equiv.Corr.termMentionsD] using hnt x hx) hc)
      (jumpRel_mask hnm h1) (jumpRel_mask hnm h2)
  | br hj => exact .br (jumpRel_mask hnm hj)
  | switch hc hd hcs =>
    exact .switch (opdRel_mask (fun x hx => by simpa [Equiv.Corr.termMentionsD] using hnt x hx) hc)
      (jumpRel_mask hnm hd) (casesRel_mask hnm hcs)
  | unreachable => exact .unreachable

/-- **D-0019 for the terminator** (`Corr.noDead_of_f4frD`): in an F4 program, the terminator of a
block of `d` and every φ-node of `d` mention no local of `deadF4 q d`. -/
theorem noDead_term_phis {q : mcfg dtyp} (hD : InF4D q) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) :
    (∀ x ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.termMentionsD x vb.blk_term.1.2 = false) ∧
    (∀ x ∈ Equiv.Corr.deadF4 q d, ∀ b ∈ d.df_instrs.blks, phisMentionsD x b.blk_phis = false) := by
  refine ⟨fun x hx => ?_, fun x hx b hb => ?_⟩
  · have h := Equiv.Corr.noDead_of_f4frD hD hd hx hvb
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at h
    exact h.2
  · have h := Equiv.Corr.noDead_of_f4frD hD hd hx hb
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at h
    exact h.1.1

/-- Masking commutes with `take` (a successor's inherited prefix). -/
@[simp] theorem maskSc_take (dead : List local_id) (sc : Equiv.Corr.Scope) (n : Nat) :
    maskSc dead (sc.take n) = (maskSc dead sc).take n := by simp [maskSc, List.map_take]

/-! ### `malloc` roots in locals (`HeapRoots.RootsInv`, for `free`)

F4's `free` site (`FreeSim4.freeCall_sim4'`) needs the freed local to hold a *root*
(`HeapSite.RootVal`: offset 0 of a live `malloc` block younger than every `nofree` activation). Under
`freeOk` the argument of every `free` is a local of `Corr.mallocRootsD d` (`FragX.freeOk_call`), so
the block relations carry `RootsInv` for `mallocRootsD d`, with Vellvm's pointer in a local
(`lvF4`) and LLVM2Lean's pointer in its scope slot (`llF4`). It is kept separate from `InvF4`:
`InvF4` reads only `ρ` and the memory, `RootsInv` reads the state's activations. A
`malloc` result re-establishes it (`HeapSite.rootsInv_bind_root`), other instructions keep it
(`_bind_other`/`_copy`/`_bind_none`, `.mono`/`.grel`/`.call`). At a definition's entry no root is
bound: the roots are locals the blocks define (`mallocRootsD_sub`), which SSA keeps apart from the
arguments (`rootsF4_entry`). -/

/-- Vellvm's pointer in local `i` (`none` if `i` is unbound or holds no pointer). -/
def lvF4 (l : Vellvm.Semantics.Handlers.Local.local_env) (i : local_id) : Option Equiv.Bridge.VPtr :=
  match Maps.lookup i l with
  | some (DVALUE_Base (DVALUE_Pointer a)) => some a
  | _ => none

/-- LLVM2Lean's pointer in local `i`'s slot of the scope `sc` (`none` if `i` has no slot or its
value is no pointer with provenance). -/
def llF4 (sc : Equiv.Corr.Scope) (ρ : Env) (i : local_id) : Option LLVM2Lean.IR.Ptr :=
  match sc.idxOf? (some i) with
  | some n =>
    match ρ[n]? with
    | some (.ptr (.val q)) => some q
    | _ => none
  | none => none

/-- **The roots of `d` hold root values** (`HeapSite.RootsInv` over `Corr.mallocRootsD d`) in
Vellvm's locals `l` and LLVM2Lean's environment `ρ` at scope `sc`, state `s`. -/
def RootsF4 (μ : MemMap) (d : VDef) (sc : Equiv.Corr.Scope) (l : Vellvm.Semantics.Handlers.Local.local_env) (ρ : Env) (s : St) :
    Prop :=
  Equiv.Ops.HeapSite.RootsInv μ s (Equiv.Corr.mallocRootsD d) (lvF4 l) (llF4 sc ρ)

/-- **The live activations, F4**: every live activation is plain
(`HeapSite.PlainActs`: no parameter shadows, no external limits, `kindsFree`) and its mark is at
most the block count (`HeapSite.LiveMarks`). Like `RootsF4` it reads the state's activations, so it
is a block-relation conjunct and not part of `InvF4` (which reads only `ρ` and the memory). Its
consumers: `call_step4_lib`'s `hK` at `putchar`/`puts` (`HeapSite.hK_of_plain` on `.1`),
`mallocCall_sim4`/`freeCall_sim4`'s `hplain` (`.1`) and the `NofreeYoung` of the block `malloc`
makes (`HeapSite.nofreeYoung_malloc_live` on `.2`). A definition's entry pushes a plain activation
whose mark is the block count (`actsF4_enter`, from `inertAttrsL`); `@main` is entered from a
state with no activation (`actsF4_nil`). -/
def ActsF4 (s : St) : Prop :=
  Equiv.Ops.HeapSite.PlainActs s.acts ∧ Equiv.Ops.HeapSite.LiveMarks s

/-- A state with no activation (before `@main` is entered). -/
theorem actsF4_nil {s : St} (h : s.acts = []) : ActsF4 s :=
  ⟨fun a ha => (by rw [h] at ha; cases ha), (haveI : Who := Who.main; Equiv.Ops.HeapSite.liveMarks_nil h)⟩

/-- **Entering an F4 definition keeps `ActsF4`**: an inert attribute record has the default
`memory(...)`, so the pushed activation is plain (`HeapSite.plainFrame_act`), and its mark is the
block count (`HeapSite.liveMarks_enter`). -/
theorem actsF4_enter (cfg : SemCfg) (g : FnId) {a : FnAttrs} (ha : Equiv.Corr.inertAttrsL a = true)
    {s : St} (h : ActsF4 s) : ActsF4 (haveI : Who := Who.main; enterSt cfg g (a.meet {}) s) := by
  letI : Who := Who.main
  have hm : (a.meet {}).mem = {} := by
    obtain ⟨x, y, z, n, o, rfl⟩ := (Equiv.Corr.inertAttrsL_iff a).1 ha; rfl
  exact ⟨Equiv.Ops.HeapSite.plainActs_of_frame
      (Equiv.Ops.HeapSite.plainFrame_act _ _ hm (enterSt_acts cfg g _ s)) h.1,
    Equiv.Ops.HeapSite.liveMarks_enter cfg g _ h.2⟩

/-- A memory that keeps every block's record has at least as many blocks (`meta?` is `blocks[b]?`). -/
theorem blocks_le_of_meta {m m' : LLVM2Lean.IR.Mem}
    (h : ∀ b k, m.meta? b = some k → m'.meta? b = some k) : m.blocks.size ≤ m'.blocks.size := by
  rcases Nat.eq_zero_or_pos m.blocks.size with h0 | hp
  · rw [h0]; exact Nat.zero_le _
  · have hlt : m.blocks.size - 1 < m.blocks.size := Nat.sub_lt hp Nat.one_pos
    have hk : m.meta? (m.blocks.size - 1) = some m.blocks[m.blocks.size - 1] := by
      simp [LLVM2Lean.IR.Mem.meta?, hlt]
    exact Nat.le_of_pred_lt (LLVM2Lean.IR.Mem.meta?_lt (h _ _ hk))

/-- **A non-call code step keeps `ActsF4`**: the activations
are unchanged (`InstrF3.LFrameStep`'s `acts`, a conjunct of `CodeOk3`/`CodeOk4`/`CodeOk4A`) and every
block record is kept (`InstrF3.CodeKeep`'s second conjunct, also in those forms), so the block count
does not shrink and every mark stays below it (`HeapSite.liveMarks_mono`). At a walk position,
`ha := hF.2.2.1` and `hk := hK.2.1` for `hF : LFrameStep s s'` and `hK : CodeKeep s.mem s'.mem …`. -/
theorem actsF4_step {s s' : St} (h : ActsF4 s) (ha : s'.acts = s.acts)
    (hk : ∀ b k, s.mem.meta? b = some k → s'.mem.meta? b = some k) : ActsF4 s' :=
  ⟨by rw [ha]; exact h.1,
    (haveI : Who := Who.main; Equiv.Ops.HeapSite.liveMarks_mono h.2 ha (blocks_le_of_meta hk))⟩

/-- No root bound on Vellvm's side: `RootsF4` holds. -/
theorem rootsF4_of_lv {μ : MemMap} {d : VDef} {sc : Equiv.Corr.Scope} {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env}
    {s : St} (h : ∀ i ∈ Equiv.Corr.mallocRootsD d, lvF4 l i = none) : RootsF4 μ d sc l ρ s :=
  fun i hi v _ hv _ => by rw [h i hi] at hv; cases hv

/-- No root has a slot: `RootsF4` holds. -/
theorem rootsF4_of_sc {μ : MemMap} {d : VDef} {sc : Equiv.Corr.Scope} {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env}
    {s : St} (h : ∀ i ∈ Equiv.Corr.mallocRootsD d, some i ∉ sc) : RootsF4 μ d sc l ρ s := by
  intro i hi v q _ hq
  have hn : sc.idxOf? (some i) = none := List.idxOf?_eq_none_iff.2 (h i hi)
  simp [llF4, hn] at hq

/-- No root when nothing is a root. -/
theorem rootsF4_nil {μ : MemMap} {d : VDef} {sc : Equiv.Corr.Scope} {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env}
    {s : St} (h : Equiv.Corr.mallocRootsD d = []) : RootsF4 μ d sc l ρ s :=
  rootsF4_of_lv (fun i hi => by rw [h] at hi; cases hi)

/-- **`RootsF4` past a non-pointer result** (a library call's resume): the scope gains `slot`,
LLVM2Lean's environment a non-pointer `v`, Vellvm's local `slot` a non-pointer value, and the state
keeps its memory and activations. -/
theorem rootsF4_push_nonptr {μ : MemMap} {d : VDef} {sc : Equiv.Corr.Scope} {slot : Option local_id}
    {l l' : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env} {v : Val} {s s' : St}
    (h : RootsF4 μ d sc l ρ s) (hv : ∀ q, v ≠ .ptr (.val q))
    (hl : ∀ i, lvF4 l' i = if slot = some i then none else lvF4 l i)
    (hm : s'.mem = s.mem) (ha : s'.acts = s.acts) :
    RootsF4 μ d (sc ++ [slot]) l' (ρ.push v) s' := by
  intro i hi w qq hw hq
  have hw' := hw
  rw [hl i] at hw'
  by_cases hs : slot = some i
  · rw [if_pos hs] at hw'; cases hw'
  rw [if_neg hs] at hw'
  have hidx : (sc ++ [slot]).idxOf? (some i) = sc.idxOf? (some i) := by
    simp only [List.idxOf?, List.findIdx?_append, List.findIdx?_cons, List.findIdx?_nil]
    have : (slot == some i) = false := by simpa using hs
    simp [this]
  have hq' : llF4 sc ρ i = some qq := by
    unfold llF4 at hq ⊢
    rw [hidx] at hq
    cases hn : sc.idxOf? (some i) with
    | none => simp only [hn] at hq; cases hq
    | some n =>
      simp only [hn] at hq ⊢
      rw [Array.getElem?_push] at hq
      by_cases hns : n = ρ.size
      · exfalso
        rw [if_pos hns] at hq
        revert hq
        cases v with
        | ptr p => cases p with
          | val q0 => exact absurd rfl (hv q0)
          | _ => intro hq; cases hq
        | _ => intro hq; cases hq
      · rw [if_neg hns] at hq; exact hq
  obtain ⟨aid, h1, h2, h3, h4, hb⟩ := h i hi w qq hw' hq'
  refine ⟨aid, h1, h2, h3, h4, ?_⟩
  unfold Equiv.Ops.HeapSite.HeapRootBlk Equiv.Ops.HeapSite.NofreeYoung at *
  rw [hm, ha]; exact hb

/-- One step of `mallocRootsD` adds only locals the blocks define. -/
theorem mallocStepD_sub (bs : List VBlock) (S : List local_id) {x : local_id}
    (hx : x ∈ Equiv.Corr.mallocStepD bs S) : x ∈ bs.flatMap Equiv.Corr.blockDefs := by
  simp only [Equiv.Corr.mallocStepD, List.mem_flatMap, List.mem_append, List.mem_filterMap] at hx
  obtain ⟨b, hb, hx⟩ := hx
  refine List.mem_flatMap.2 ⟨b, hb, ?_⟩
  simp only [Equiv.Corr.blockDefs, Equiv.Corr.phiIds, Equiv.Corr.codeSlots, List.mem_append,
    List.mem_map, List.mem_filterMap]
  rcases hx with ⟨⟨⟨y, ph⟩, md⟩, hmem, hy⟩ | ⟨⟨⟨iid, ins⟩, md⟩, hmem, hy⟩
  · obtain ⟨fm, dt, args⟩ := ph
    simp only at hy
    split at hy
    · cases hy; exact .inl ⟨_, hmem, rfl⟩
    · cases hy
  · right
    refine ⟨some x, ⟨_, hmem, ?_⟩, rfl⟩
    split at hy
    · split at hy
      · cases hy; simp_all [Equiv.Corr.slotOf]
      · cases hy
    · split at hy
      · cases hy; simp_all [Equiv.Corr.slotOf]
      · cases hy
    · cases hy

/-- **The roots are locals the blocks define** (`mallocRootsD` iterates `mallocStepD` from `[]`). -/
theorem mallocRootsD_sub (d : VDef) {x : local_id} (hx : x ∈ Equiv.Corr.mallocRootsD d) :
    x ∈ d.df_instrs.blks.flatMap Equiv.Corr.blockDefs := by
  unfold Equiv.Corr.mallocRootsD at hx
  simp only at hx
  generalize List.range _ = r at hx
  suffices h : ∀ (r : List Nat) (S : List local_id),
      (∀ y ∈ S, y ∈ d.df_instrs.blks.flatMap Equiv.Corr.blockDefs) →
      x ∈ r.foldl (fun S _ => Equiv.Corr.mallocStepD d.df_instrs.blks S) S →
      x ∈ d.df_instrs.blks.flatMap Equiv.Corr.blockDefs from
    h r [] (fun _ h => by cases h) hx
  intro r
  induction r with
  | nil => intro S hS h; exact hS x h
  | cons n r ih =>
    intro S _ h
    exact ih _ (fun y hy => mallocStepD_sub _ _ hy) h

/-- **At a definition's entry no root has a slot**: the entry scope is the arguments
(`RelInit.entry_block`), and SSA keeps the roots (defined by the blocks) apart from them. -/
theorem rootsF4_entry {m : Module} {w : FnWit} {d : VDef} {fn : Func} (hR : FuncRel m w d fn)
    {μ : MemMap} {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env} {s : St} :
    RootsF4 μ d (d.df_args.map some) l ρ s := by
  refine rootsF4_of_sc fun i hi hs => ?_
  obtain ⟨vb, hvb, hi'⟩ := List.mem_flatMap.1 (mallocRootsD_sub d hi)
  obtain ⟨j, hj, e⟩ := List.mem_map.1 hs
  cases e
  exact (Equiv.Whole.Scope.ssa hR).2.2.1 vb hvb _ hi' hj

/-- **Every non-`argv` local's allocation is in `RunF3On4`'s Bad log** (`GlueF4.logG`, the log
overlaid with the globals): each allocation id carried by a local other than `ex` (`argv`) has an
entry in `logG q x`. A stack or heap allocation is in `x.log` (`alloca`/`malloc` log it), a global's
is `globalLogE`'s overlay entry (`@g`, or a `getelementptr` off it); `argv`'s blocks are not module
globals and are reached only through `ex` (`FragX.argvUnused`). So an access through any local is
read by `Bad`'s log clauses over `logG`, which is what lets `excused4_global` turn LLVM2Lean's
excuse into `Bad4`. It is indexed by `q` (the overlay's globals), so it is a conjunct of
`AtBlockF4`/`MidBlockF4`/`AtTermF4`, not of `InvF4`. -/
def LocalsInLogG (q : mcfg dtyp) (x : VPos) (ex : Option local_id) : Prop :=
  ∀ i v, Maps.lookup i (locals x.st) = some v → ex ≠ some i → ∀ aid ∈ RelF3.dvAids v,
    (GlueF4.logG q x aid).isSome = true

/-- **`LocalsInLogG`/`MemInLogG` past a step that keeps the log, the globals and Vellvm's
memory**, and binds only locals carrying no allocation id (a library call's non-pointer result). -/
theorem inLogG_of {q : mcfg dtyp} {x y : RunHypF3.VPos} {ex : Option local_id}
    (hx : LocalsInLogG q x ex ∧ GlueF4.MemInLogG q x) (hl : y.log = x.log)
    (hg : globals y.st = globals x.st) (hm : y.st.1 = x.st.1)
    (hloc : ∀ i v, Maps.lookup i (locals y.st) = some v → ex ≠ some i →
      Maps.lookup i (locals x.st) = some v ∨ RelF3.dvAids v = []) :
    LocalsInLogG q y ex ∧ GlueF4.MemInLogG q y := by
  have hG : GlueF4.logG q y = GlueF4.logG q x := by
    funext aid; simp only [GlueF4.logG, GlueF4.globalLogE, hl, hg]
  refine ⟨fun i v hv hne aid ha => ?_, fun a mb aid0 h0 h1 aid ha => ?_⟩
  · rw [hG]
    rcases hloc i v hv hne with h | h
    · exact hx.1 i v h hne aid ha
    · rw [h] at ha; cases ha
  · rw [hG] at h1 ⊢; rw [hm] at h0; exact hx.2 a mb aid0 h0 h1 aid ha

/-! ### `RootsF4` across a jump -/

section RootsJump
open Equiv.Corr (VPhis phiIds)
open Equiv.Sim.TermF4 (atomValT4 phiVals4)

/-- In a scope whose named slots are distinct, a slot's level is the local's first index. -/
theorem idxOf?_of_slot {sc : Equiv.Corr.Scope} (hn : (sc.filterMap id).Nodup) {n : Nat}
    {z : local_id} (h : sc[n]? = some (some z)) : sc.idxOf? (some z) = some n := by
  induction sc generalizing n with
  | nil => simp at h
  | cons a sc ih =>
    rw [List.idxOf?_cons]
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; simp
    | succ n =>
      simp only [List.getElem?_cons_succ] at h
      have hne : (a == some z) = false := by
        cases a with
        | none => rfl
        | some a =>
          simp only [List.filterMap_cons, id, List.nodup_cons] at hn
          have : a ≠ z := fun e => hn.1 (e ▸ List.mem_filterMap.2 ⟨_, List.mem_of_getElem? h, rfl⟩)
          simpa using this
      simp only [List.filterMap_cons] at hn
      have hn' : (sc.filterMap id).Nodup := by
        cases a with
        | none => exact hn
        | some _ => exact (List.nodup_cons.1 hn).2
      rw [hne, ih hn' h]; rfl

theorem slot_of_idxOf? {sc : Equiv.Corr.Scope} {n : Nat} {z : local_id}
    (h : sc.idxOf? (some z) = some n) : sc[n]? = some (some z) := by
  obtain ⟨hl, he, -⟩ := List.idxOf?_eq_some_iff.1 h
  rw [List.getElem?_eq_getElem hl, he]

theorem phiVals4_fst (l : Vellvm.Semantics.Handlers.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (f : block_id) :
    ∀ (ps : VPhis) (vs : List (local_id × dvalue)), phiVals4 l genv f ps = some vs →
      vs.map Prod.fst = phiIds ps
  | [], vs, h => by cases h; rfl
  | ((id, Phi fm dt args), md) :: ps, vs, h => by
    unfold phiVals4 at h
    split at h
    · split at h
      · rename_i v vs' _ hvs
        cases h
        simp [phiIds, phiVals4_fst l genv f ps vs' hvs]
      · cases h
    · cases h

theorem phiVals4_getElem (l : Vellvm.Semantics.Handlers.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (f : block_id) :
    ∀ (ps : VPhis) (vs : List (local_id × dvalue)), phiVals4 l genv f ps = some vs →
      ∀ (i : Nat) x fm dt args md, ps[i]? = some ((x, Phi fm dt args), md) →
      ∃ e v, Vellvm.Utils.Assoc.assoc f args = some e ∧ vs[i]? = some (x, v) ∧
        atomValT4 l genv (some dt) e = some v
  | [], vs, h, i, _, _, _, _, _, hi => by simp at hi
  | ((id, Phi fm dt args), md) :: ps, vs, h, i, x, fm', dt', args', md', hi => by
    unfold phiVals4 at h
    split at h
    · rename_i op hop
      split at h
      · rename_i v vs' hv hvs
        cases h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, phi.Phi.injEq] at hi
          obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hi
          exact ⟨op, v, hop, rfl, hv⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at hi ⊢
          exact phiVals4_getElem l genv f ps vs' hvs i x fm' dt' args' md' hi
      · cases h
    · cases h

theorem mallocStepD_mono (bs : List VBlock) {S S' : List local_id} (hS : ∀ y ∈ S, y ∈ S')
    {x : local_id} (hx : x ∈ Equiv.Corr.mallocStepD bs S) : x ∈ Equiv.Corr.mallocStepD bs S' := by
  have hc : ∀ y, S.contains y = true → S'.contains y = true := fun y h =>
    List.contains_iff_mem.2 (hS y (List.contains_iff_mem.1 h))
  simp only [Equiv.Corr.mallocStepD, List.mem_flatMap, List.mem_append, List.mem_filterMap] at hx ⊢
  obtain ⟨b, hb, hx⟩ := hx
  refine ⟨b, hb, ?_⟩
  rcases hx with ⟨⟨⟨y, ph⟩, md⟩, hmem, hy⟩ | ⟨⟨⟨iid, ins⟩, md⟩, hmem, hy⟩
  · left
    refine ⟨_, hmem, ?_⟩
    obtain ⟨fm, dt, args⟩ := ph
    simp only at hy ⊢
    split at hy
    · rename_i hcond
      rw [if_pos]; exact hy
      simp only [Bool.and_eq_true, List.all_eq_true] at hcond ⊢
      refine ⟨hcond.1, fun a ha => ?_⟩
      have := hcond.2 a ha
      split at this
      · exact hc _ this
      · cases this
    · cases hy
  · right
    refine ⟨_, hmem, ?_⟩
    split at hy
    · exact hy
    · split at hy
      · rw [if_pos]; · exact hy
        rename_i hcond; simp only [Bool.and_eq_true] at hcond ⊢
        exact ⟨hc _ hcond.1, hc _ hcond.2⟩
      · cases hy
    · cases hy


theorem foldl_step_chain (bs : List VBlock) : ∀ (r : List Nat) (S : List local_id),
    (∀ y ∈ S, y ∈ Equiv.Corr.mallocStepD bs S) →
    let T := r.foldl (fun S _ => Equiv.Corr.mallocStepD bs S) S
    ∀ y ∈ T, y ∈ Equiv.Corr.mallocStepD bs T
  | [], _, h => h
  | _ :: r, _, h => foldl_step_chain bs r _ (fun _ hy => mallocStepD_mono bs h hy)

/-- **The roots are closed under one more step**: `mallocRootsD d` is `mallocStepD` of a list of
roots. -/
theorem mallocRootsD_step (d : VDef) : ∃ S, (∀ y ∈ S, y ∈ Equiv.Corr.mallocRootsD d) ∧
    Equiv.Corr.mallocRootsD d = Equiv.Corr.mallocStepD d.df_instrs.blks S := by
  unfold Equiv.Corr.mallocRootsD
  simp only
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact ⟨_, foldl_step_chain _ _ [] (fun _ h => by cases h), rfl⟩

theorem eq_of_mem_nodup_map {α β : Type} (f : α → β) (l : List α) (hn : (l.map f).Nodup)
    (a b : α) (ha : a ∈ l) (hb : b ∈ l) (he : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · exact h1.trans h2.symm
    · exact absurd (List.mem_map.2 ⟨b, h2, by rw [← he, h1]⟩) hn.1
    · exact absurd (List.mem_map.2 ⟨a, h1, by rw [he, h2]⟩) hn.1
    · exact ih hn.2 h1 h2

/-- **A root φ copies roots** (`mallocStepD`'s φ clause and SSA): every incoming value of a φ that
defines a root is a root local. -/
theorem rootPhi_args {m : Module} {w : FnWit} {d : VDef} {fn : Func} (hR : FuncRel m w d fn)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) {x : local_id} {fm : List fast_math} {dt : dtyp}
    {args : List (block_id × exp dtyp)} {md : List (metadata dtyp)}
    (hm : ((x, Phi fm dt args), md) ∈ vb.blk_phis) (hx : x ∈ Equiv.Corr.mallocRootsD d) :
    ∀ a ∈ args, ∃ y, a.2 = EXP_Ident (ID_Local y) ∧ y ∈ Equiv.Corr.mallocRootsD d := by
  obtain ⟨S, hS, heq⟩ := mallocRootsD_step d
  rw [heq] at hx
  obtain ⟨-, hnd, -, hdis⟩ := Equiv.Whole.Scope.ssa hR
  have hxv : x ∈ Equiv.Corr.blockDefs vb := by
    simp only [Equiv.Corr.blockDefs, List.mem_append]
    exact .inl (List.mem_map.2 ⟨_, hm, rfl⟩)
  simp only [Equiv.Corr.mallocStepD, List.mem_flatMap, List.mem_append, List.mem_filterMap] at hx
  obtain ⟨b, hb, hx⟩ := hx
  rcases hx with ⟨⟨⟨y, ph⟩, md'⟩, hmem, hy⟩ | ⟨⟨⟨iid, ins⟩, md'⟩, hmem, hy⟩
  · obtain ⟨fm', dt', args'⟩ := ph
    simp only at hy
    split at hy
    · rename_i hcond
      cases hy
      have hxb : x ∈ Equiv.Corr.blockDefs b := by
        simp only [Equiv.Corr.blockDefs, List.mem_append]
        exact .inl (List.mem_map.2 ⟨_, hmem, rfl⟩)
      by_cases hbv : b = vb
      · subst hbv
        have hnp : (b.blk_phis.map (fun p : (local_id × phi dtyp) × List (metadata dtyp) => p.1.1)).Nodup :=
          (List.nodup_append.1 (hnd b hb)).1
        have he := eq_of_mem_nodup_map _ _ hnp _ _ hmem hm rfl
        simp only [Prod.mk.injEq, phi.Phi.injEq] at he
        obtain ⟨⟨-, -, -, rfl⟩, -⟩ := he
        simp only [Bool.and_eq_true, List.all_eq_true] at hcond
        intro a ha
        have h2 := hcond.2 a ha
        obtain ⟨k, e⟩ := a
        cases e with
        | EXP_Ident i =>
          cases i with
          | ID_Local y' => exact ⟨y', rfl, hS _ (List.contains_iff_mem.1 h2)⟩
          | ID_Global _ => cases h2
        | _ => cases h2
      · exact absurd hxv (hdis b hb vb hvb hbv x hxb)
    · cases hy
  · -- a code slot of `b` is `x`, but `x` is a φ of `vb`
    have hxc : x ∈ (Equiv.Corr.codeSlots b.blk_code).filterMap id := by
      simp only [Equiv.Corr.codeSlots, List.mem_filterMap, List.mem_map]
      refine ⟨some x, ⟨_, hmem, ?_⟩, rfl⟩
      split at hy
      · split at hy
        · cases hy; simp_all [Equiv.Corr.slotOf]
        · cases hy
      · split at hy
        · cases hy; simp_all [Equiv.Corr.slotOf]
        · cases hy
      · cases hy
    by_cases hbv : b = vb
    · subst hbv
      have := List.nodup_append.1 (hnd b hb)
      exact absurd rfl (this.2.2 x (List.mem_map.2 ⟨_, hm, rfl⟩) x hxc)
    · exact absurd hxv (hdis b hb vb hvb hbv x (by
        simp only [Equiv.Corr.blockDefs, List.mem_append]; exact .inr hxc))

/-- **In a block, F4**: `RootsF4` across a jump: inherited slots keep their values, and a φ that
defines a root copies a root local (`rootPhi_args`), whose slot the jump pushes (`JumpSrc`). -/
theorem rootsF4_jump {m : Module} {w : FnWit} {d : VDef} {fn : Func} (hR : FuncRel m w d fn)
    {μ : MemMap} {s : St} {sc : Equiv.Corr.Scope} {dead : List local_id}
    {l : Vellvm.Semantics.Handlers.local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {ρ ρ' : Env} {src : block_id} {k : Nat} {vbt : VBlock} {vs : List (local_id × dvalue)}
    (hvbt : vbt ∈ d.df_instrs.blks) (hlen : sc.length = ρ.size)
    (hn : (sc.filterMap id).Nodup)
    (hnd : ((sc.take k).filterMap id ++ phiIds vbt.blk_phis).Nodup)
    (hφ : phiVals4 l genv src vbt.blk_phis = some vs)
    (hJ : Equiv.Sim.TermF4Edge.JumpSrc (maskSc dead sc) ρ src k vbt.blk_phis ρ')
    (hRoots : RootsF4 μ d sc l ρ s) :
    RootsF4 μ d (sc.take k ++ (phiIds vbt.blk_phis).map some) (addAll l vs) ρ' s := by
  obtain ⟨ws, rfl, hwl, hsrc⟩ := hJ
  have hfst := phiVals4_fst l genv src _ vs hφ
  have hpn : (phiIds vbt.blk_phis).Nodup := (List.nodup_append.1 hnd).2.1
  have htn : ((sc.take k ++ (phiIds vbt.blk_phis).map some).filterMap id).Nodup := by
    rw [List.filterMap_append, List.filterMap_map]; simpa using hnd
  have htl : (sc.take k).length = min k ρ.size := by rw [List.length_take, hlen]
  intro x hx v q hv hq
  simp only [llF4] at hq
  cases hi : (sc.take k ++ (phiIds vbt.blk_phis).map some).idxOf? (some x) with
  | none => rw [hi] at hq; cases hq
  | some n =>
    rw [hi] at hq
    have hsl := slot_of_idxOf? hi
    dsimp only at hq
    rw [LLVM2Lean.IR.Env.getElem?_jump] at hq
    by_cases hlt : n < (sc.take k).length
    · -- an inherited slot
      rw [List.getElem?_append_left hlt, List.getElem?_take] at hsl
      have hnk : n < k := by rw [List.length_take] at hlt; omega
      rw [if_pos hnk] at hsl
      rw [if_pos (by omega)] at hq
      have hxs : x ∉ phiIds vbt.blk_phis := fun hm =>
        (List.nodup_append.1 hnd).2.2 x (List.mem_filterMap.2 ⟨some x, by
          rw [List.mem_iff_getElem?]; exact ⟨n, by rw [List.getElem?_take, if_pos hnk]; exact hsl⟩,
          rfl⟩) x hm rfl
      have hl : Maps.lookup x (addAll l vs) = Maps.lookup x l :=
        Equiv.Sim.Term.lookup_addAll_not x vs l (by rw [hfst]; exact hxs)
      have hv' : lvF4 l x = some v := by simpa only [lvF4, hl] using hv
      refine hRoots x hx v q hv' ?_
      simp only [llF4, idxOf?_of_slot hn hsl]; exact hq
    · -- a φ slot
      have hge : (sc.take k).length ≤ n := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hge, List.getElem?_map] at hsl
      rw [if_neg (by omega)] at hq
      obtain ⟨j, hj⟩ : ∃ j, n - (sc.take k).length = j := ⟨_, rfl⟩
      have hj' : n - min k ρ.size = j := by rw [← hj, htl]
      rw [hj'] at hq
      rw [hj] at hsl
      cases hpj : (phiIds vbt.blk_phis)[j]? with
      | none => rw [hpj] at hsl; cases hsl
      | some x' =>
        rw [hpj] at hsl
        simp only [Option.map_some, Option.some.injEq] at hsl
        subst hsl
        simp only [phiIds, List.getElem?_map] at hpj
        cases hp : vbt.blk_phis[j]? with
        | none => rw [hp] at hpj; cases hpj
        | some p =>
          rw [hp] at hpj
          obtain ⟨⟨x0, ph⟩, md⟩ := p
          obtain ⟨fm, dt, args⟩ := ph
          simp only [Option.map_some, Option.some.injEq] at hpj
          subst hpj
          obtain ⟨e, v0, hae, hvj, hav⟩ := phiVals4_getElem l genv src _ vs hφ j x0 fm dt args md hp
          obtain ⟨kk, hke⟩ := RelF3.assoc_mem _ _ _ hae
          have hpm : ((x0, Phi fm dt args), md) ∈ vbt.blk_phis := List.mem_of_getElem? hp
          obtain ⟨y, hye, hyr⟩ := rootPhi_args hR hvbt hpm hx _ hke
          simp only at hye; subst hye
          obtain ⟨lvl, hsy, hwj⟩ := hsrc j x0 fm dt args md y hp hae
          have hsy' := (maskSc_getElem? hsy).1
          have hlx : Maps.lookup x0 (addAll l vs) = Maps.lookup y l := by
            rw [Equiv.Sim.Term.lookup_addAll_mem x0 v0 vs l (by rw [hfst]; exact hpn)
              (List.mem_of_getElem? hvj)]
            simpa [atomValT4, Equiv.Sim.AtomF3.atomValT3, Equiv.Sim.InstrF2.atomVal2, atomVal]
              using hav.symm
          have hv' : lvF4 l y = some v := by simpa only [lvF4, hlx] using hv
          refine hRoots y hyr v q hv' ?_
          simp only [llF4, idxOf?_of_slot hn hsy', ← hwj]; exact hq

end RootsJump

/-- **At a block's entry, F4**: `RelF3.AtBlockF3` with the environments related on the scope with
`dead`'s slots masked (D-0019). -/
def AtBlockF4 (q : mcfg dtyp) (μ : MemMap) (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit)
    (d : VDef) (dead : List local_id) (cv : SegV) (cl : SegL) (inv : Env → Mem → Prop := fun _ _ => True)
    (x? : Option VPos := none) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (vs : List (local_id × dvalue))
      (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    cv.seg = denote_block vb cv.fr cv.va ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    Equiv.Sim.TermF4.phiVals4 (locals cv.st) (globals cv.st) cv.fr vb.blk_phis = some vs ∧
    EnvRel μ.ι (maskSc dead sc0) (cl.fn.inCtx lb ++ b.params.toArray) (addAll (locals cv.st) vs) ρ ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 cv.st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ cv.st.1 s.mem ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = blockL m o cl.f cl.fn (lb, ρ) s (GlueF4.declFix m X)) ∧
    Equiv.Whole.RelF1.nCalls vb.blk_code ≤ cl.fuel ∧
    RelF3.PosAt x? vb.blk_id vb.blk_code vb.blk_term (withLocals cv.st (addAll (locals cv.st) vs)) ∧
    RootsF4 μ d sc0 (addAll (locals cv.st) vs) ρ s ∧ ActsF4 s ∧
    (∀ x, x? = some x → LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x) ∧
    GlueF4.ConstGlobals μ q genv s.mem

/-- **In a block, F4**: `RelF3.MidBlockF3` with the environments related on the scope with
`dead`'s slots masked (D-0019). The code relation keeps the unmasked scope. As in `AtBlockF4` and
`AtTermF4`, LLVM2Lean's global address table at the current state is the segment entry's
(`s.addrs.globals = cl.s0.addrs.globals`): `InvF4`'s `NoFrag4` is read at
`cl.s0.setMem mem`, and this moves it to the current state (`RelF4Walk.noFrag4_walk4`). Only
`initModule` writes `addrs`, so each code step keeps it (`AddrsKeep.addrs_of_instsB_eq'`).
Likewise `μ.pad = padF4 m`: the initialiser padding is the module's, from `MemInvInitF4.post_init`
at the entries (the locks' premise), kept by every step since `MemMap.Le.pad`;
`WalkLibF4.padOf_padF4` turns it into the `PadOf (gsF4 m)` the library sites take. -/
def MidBlockF4 (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id) (cv : SegV)
    (cl : SegL) (inv : Env → Mem → Prop := fun _ _ => True) (x? : Option VPos := none) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (pre rest : code dtyp)
      (isp isr : List Inst) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    vb.blk_code = pre ++ rest ∧ b.insts = isp ++ isr ∧
    Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre) rest isr ∧
    EnvRel μ.ι (maskSc dead (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code rest cv.va) (fun _ => denote_terminator vb.blk_term)) k)
          st)) ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ st.1 s.mem ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ isr)).run o s) ∧
    Equiv.Whole.RelF1.nCalls rest ≤ cl.fuel ∧ RelF3.PosAt x? vb.blk_id rest vb.blk_term st ∧
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s ∧ ActsF4 s ∧
    (∀ x, x? = some x → LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x) ∧
    GlueF4.ConstGlobals μ q genv s.mem

/-! ### `AtBlockF4` and `MidBlockF4` at pinned witnesses

The same facts with the witnesses LLVM2Lean's cursor names (`lb b ρ s`, and `isp isr` mid-block) as
parameters; `atBlockF4_iff`, `midBlockF4_iff` give back the originals. -/

/-- **`RelF4.AtBlockF4` at pinned `lb b ρ s`** (the other witnesses stay existential). -/
def AtBlockF4At (q : mcfg dtyp) (μ : MemMap) (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit)
    (d : VDef) (dead : List local_id) (cv : SegV) (cl : SegL) (inv : Env → Mem → Prop)
    (x? : Option VPos) (lb : Label) (b : Block) (ρ : Env) (s : St) : Prop :=
  ∃ (vb : VBlock) (sc0 : Equiv.Corr.Scope) (vs : List (local_id × dvalue)),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    cv.seg = denote_block vb cv.fr cv.va ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    Equiv.Sim.TermF4.phiVals4 (locals cv.st) (globals cv.st) cv.fr vb.blk_phis = some vs ∧
    EnvRel μ.ι (maskSc dead sc0) (cl.fn.inCtx lb ++ b.params.toArray) (addAll (locals cv.st) vs) ρ ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 cv.st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ cv.st.1 s.mem ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = blockL m o cl.f cl.fn (lb, ρ) s (GlueF4.declFix m X)) ∧
    Equiv.Whole.RelF1.nCalls vb.blk_code ≤ cl.fuel ∧
    RelF3.PosAt x? vb.blk_id vb.blk_code vb.blk_term (withLocals cv.st (addAll (locals cv.st) vs)) ∧
    RootsF4 μ d sc0 (addAll (locals cv.st) vs) ρ s ∧ ActsF4 s ∧
    (∀ x, x? = some x → LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x) ∧
    GlueF4.ConstGlobals μ q genv s.mem

theorem atBlockF4_iff (q : mcfg dtyp) (μ : MemMap) (m : Module) (o : Orc) (genv : rmap dvalue)
    (w : FnWit) (d : VDef) (dead : List local_id) (cv : SegV) (cl : SegL)
    (inv : Env → Mem → Prop) (x? : Option VPos) :
    AtBlockF4 q μ m o genv w d dead cv cl inv x? ↔
      ∃ lb b ρ s, AtBlockF4At q μ m o genv w d dead cv cl inv x? lb b ρ s :=
  ⟨fun ⟨lb, b, vb, sc0, vs, ρ, s, h⟩ => ⟨lb, b, ρ, s, vb, sc0, vs, h⟩,
   fun ⟨lb, b, ρ, s, vb, sc0, vs, h⟩ => ⟨lb, b, vb, sc0, vs, ρ, s, h⟩⟩

/-- **`RelF4.MidBlockF4` at pinned `lb b isp isr ρ s`** (the other witnesses stay existential). -/
def MidBlockF4At (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id)
    (cv : SegV) (cl : SegL) (inv : Env → Mem → Prop) (x? : Option VPos)
    (lb : Label) (b : Block) (isp isr : List Inst) (ρ : Env) (s : St) : Prop :=
  ∃ (vb : VBlock) (sc0 : Equiv.Corr.Scope) (pre rest : code dtyp) (st : FusedS),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    vb.blk_code = pre ++ rest ∧ b.insts = isp ++ isr ∧
    Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre) rest isr ∧
    EnvRel μ.ι (maskSc dead (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code rest cv.va) (fun _ => denote_terminator vb.blk_term)) k)
          st)) ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ st.1 s.mem ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ isr)).run o s) ∧
    Equiv.Whole.RelF1.nCalls rest ≤ cl.fuel ∧ RelF3.PosAt x? vb.blk_id rest vb.blk_term st ∧
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s ∧ ActsF4 s ∧
    (∀ x, x? = some x → LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x) ∧
    GlueF4.ConstGlobals μ q genv s.mem

theorem midBlockF4_iff (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id)
    (cv : SegV) (cl : SegL) (inv : Env → Mem → Prop) (x? : Option VPos) :
    MidBlockF4 q μ F m o genv w d dead cv cl inv x? ↔
      ∃ lb b isp isr ρ s, MidBlockF4At q μ F m o genv w d dead cv cl inv x? lb b isp isr ρ s :=
  ⟨fun ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h⟩ =>
      ⟨lb, b, isp, isr, ρ, s, vb, sc0, pre, rest, st, h⟩,
   fun ⟨lb, b, isp, isr, ρ, s, vb, sc0, pre, rest, st, h⟩ =>
      ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h⟩⟩

/-! ### The block relations with LLVM2Lean's OS state unstarted

A library output call writes to `Libc.outTarget fd` (llvm2lean `IR/Sem/Libc/Base.lean:232-234`),
which is stream `fd` exactly when `s.os.started = false` (`OutTo.ofState_unstarted`, :222-224); once
the OS table is started, a write to fd 1 goes through the table instead.
`R_F4` therefore names the state its block relation is at and pins `started = false`
there (condition C1: on the block state `s`, not on `cl.s0`). The fact comes from `St.init`
(`os := .init {}`, llvm2lean `IR/Sem/State.lean:481`; `started := false`, fvm
`Libraries/OS/State.lean:267`) and is kept by every step of a module without system calls
(`Module.call_keepsOs`, `keepsOs_fstep`, `keepsOs_resume`, llvm2lean `IR/Spec/KeepsOs.lean:42-113`;
condition C2, `m.noOsCalls = true` from the setting). The wrappers sit above `AtBlockF4At` and
`MidBlockF4At`, whose texts do not change. -/

/-- **`AtBlockF4` with the OS state unstarted at its block state**: `AtBlockF4At` at some
`lb b ρ s` with `s.os.started = false`. -/
def AtBlockF4Os (q : mcfg dtyp) (μ : MemMap) (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit)
    (d : VDef) (dead : List local_id) (cv : SegV) (cl : SegL) (inv : Env → Mem → Prop)
    (x? : Option VPos) : Prop :=
  ∃ lb b ρ s, AtBlockF4At q μ m o genv w d dead cv cl inv x? lb b ρ s ∧ s.os.started = false

/-- **`MidBlockF4` with the OS state unstarted at its block state**: `MidBlockF4At` at some
`lb b isp isr ρ s` with `s.os.started = false`. -/
def MidBlockF4Os (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id)
    (cv : SegV) (cl : SegL) (inv : Env → Mem → Prop) (x? : Option VPos) : Prop :=
  ∃ lb b isp isr ρ s, MidBlockF4At q μ F m o genv w d dead cv cl inv x? lb b isp isr ρ s ∧
    s.os.started = false

/-- `AtBlockF4Os` forgets to `AtBlockF4`. -/
theorem AtBlockF4Os.toAt {q : mcfg dtyp} {μ : MemMap} {m : Module} {o : Orc} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {inv : Env → Mem → Prop} {x? : Option VPos}
    (h : AtBlockF4Os q μ m o genv w d dead cv cl inv x?) :
    AtBlockF4 q μ m o genv w d dead cv cl inv x? :=
  let ⟨lb, b, ρ, s, h, _⟩ := h
  (atBlockF4_iff q μ m o genv w d dead cv cl inv x?).2 ⟨lb, b, ρ, s, h⟩

/-- `MidBlockF4Os` forgets to `MidBlockF4`. -/
theorem MidBlockF4Os.toMid {q : mcfg dtyp} {μ : MemMap}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {inv : Env → Mem → Prop} {x? : Option VPos}
    (h : MidBlockF4Os q μ F m o genv w d dead cv cl inv x?) :
    MidBlockF4 q μ F m o genv w d dead cv cl inv x? :=
  let ⟨lb, b, isp, isr, ρ, s, h, _⟩ := h
  (midBlockF4_iff q μ F m o genv w d dead cv cl inv x?).2 ⟨lb, b, isp, isr, ρ, s, h⟩

/-- **The keep-os wrapper**: a run of a computation that keeps the OS state (`FVM.Fixes StG.os`, fvm
`Core/Effects/Fixes.lean:34-45`; the instances are llvm2lean `IR/Spec/KeepsOs.lean`'s and
`IR/Spec/KeepsOs/Fn.lean`'s `keepsOs_*`) leaves an unstarted OS state unstarted. -/
theorem os_of_run {α : Type} {x : M α} (h : FVM.Fixes StG.os x) {o : Orc} {s s' : St}
    {l : List Event} {r : Except Outcome α} (hr : x.run o s = .ret l (r, s'))
    (hos : s.os.started = false) : s'.os.started = false := by
  rw [h.run hr]; exact hos

/-- **The setting makes no system call** (condition C2): a module
related to an F4 program (`CorrWith`, `f4frD?`) with F4's bodies (`bodyL4?`) has
`Module.noOsCalls` (llvm2lean `IR/Syntax/Builtin.lean:625-631`). Its declarations are the four
pinned built-ins (`declsBuiltin_of_corr5`: `malloc`, `free`, `puts`, `putchar`), none of them a POSIX
entry (`Libc.Fn.callsOs`, :595-597); `callL4` admits only `memcpy`/`memmove`/`memset` among the
intrinsics (none is `syscall`, `Intrinsic.callsOs`, :609-611); `termL4` admits no `invoke`. So
every call keeps the OS state (`Module.call_keepsOs`, `IR/Spec/KeepsOs.lean:113`). -/
theorem noOsCalls_of_setting {ws : List Equiv.Corr.FnWit} {q : Equiv.Corr.VProg} {m : Module} {fr : Bool}
    (hC : Equiv.Corr.CorrWith ws q m) (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true) :
    m.noOsCalls = true := by
  have hds : q.m_declarations.all Equiv.Corr.declOkD = true := by
    simp only [Equiv.Corr.f4frD?, Bool.and_eq_true] at hD; exact hD.1.1.1.1.2
  have hB := Equiv.Corr.declsBuiltin_of_corr5 ⟨ws, hC⟩ hds
  unfold Module.noOsCalls
  rw [Bool.and_eq_true]
  constructor
  · rw [Array.all_eq_true_iff_forall_mem]
    intro dc hdc
    obtain ⟨d, hd⟩ := Array.getElem?_of_mem hdc
    obtain ⟨f, hb, hf⟩ := hB d dc hd
    rw [hb]; rcases hf with rfl | rfl | rfl | rfl <;> rfl
  · simp only [Equiv.Corr.bodyL4?, Bool.and_eq_true] at hL
    rw [Array.all_eq_true_iff_forall_mem]
    intro fn hfn
    have h1 := Array.all_eq_true_iff_forall_mem.mp hL.2 fn hfn
    rw [Array.all_eq_true_iff_forall_mem]
    intro b hb
    obtain ⟨l, hl⟩ := Array.getElem?_of_mem hb
    simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true] at h1
    have h2 := h1.1.2 (b, l) (by
      rw [List.mem_iff_getElem?]; refine ⟨l, ?_⟩
      simp [List.getElem?_zipIdx, Array.getElem?_toList, hl])
    simp only [Equiv.Corr.blockL4, Bool.and_eq_true, List.all_eq_true] at h2
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro i hi
      have h3 := h2.1.2 i hi
      cases i with
      | call c =>
        simp only [Equiv.Corr.instL4, Equiv.Corr.callL4, Bool.and_eq_true] at h3
        have h4 := h3.1.1.1.1.1.1.1.1.1.1
        simp only [Call.callsOs]
        split
        · next i hc =>
          rw [hc] at h4
          cases i <;> simp_all [Intrinsic.callsOs]
        · rfl
      | _ => rfl
    · have h5 := h2.2
      split <;> simp_all [Equiv.Corr.termL4]

/-! ### F4's block invariant

`RelF3.InvF3` is false on F4 programs: its `LocalsLive` lets a local's allocation be only `argv`'s
(`GlobalAid`) or a logged stack block, and `ArgvOnly` forbids a global block in every other local.
F4's locals also hold `malloc` results (heap blocks, possibly `freed` later: a dangling pointer is
legal until it is used), `@g` (a block of kind `global` or `const`) and `getelementptr`s off both.
`InvF4` is `InvF3` with the locals clause widened accordingly; it is aligned with
`Equiv.Sim.LocalsLive4`: a non-`argv` local's leaf is a logged live stack pointer
(`LiveStackPtr`), a heap pointer (`HeapAid`, `LocalsLive4.HeapPtr`'s block facts, no liveness), a
live visible unpadded global/const pointer (`ArgvOnly4`, `LocalsLive4.GlobalPtr`'s), or has empty
provenance. `StackLogged`, `PadG`, `AlignInv`, `StackKept` and `FixedKept` are `InvF3`'s unchanged:
`free` changes only a heap record's `live`, so `FixedKept` (size, alignment, address, kind) and
`StackKept` (stack records) still hold. `invF4_of_invF3` shows the widening. -/

/-- `aid` is mapped to a block of kind `global` or `const`: `argv`'s blocks (`RelF3.GlobalAid`) or a
module global's (`@g`, `const` for a `constant` global). -/
def GlobalConstAid (μ : MemMap) (mem : Mem) (aid : N) : Prop :=
  ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧ (k.kind = .global ∨ k.kind = .const)

/-- `aid` is mapped to a heap block (any family) without initialiser padding: `LocalsLive4.HeapPtr`'s
block facts. No liveness conjunct (`free` may have made it `freed`). The block is in Vellvm's log
`x.log`: `malloc` logs it (`GlueF4.logAfterLib`) and every later
step keeps it (`LogExt`), so `RunF3On4`'s `BadAlign`/`BadAllocEnd`/`BadInboundsLog` read it and
`LogMatch` relates it to LLVM2Lean's block. -/
def HeapAid (μ : MemMap) (x : VPos) (mem : Mem) (aid : N) : Prop :=
  ∃ (b : BlockId) (r : Z) (k : BlockMeta) (fam : Fam), μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧ k.kind = .heap fam ∧
    (∀ o, μ.pad b o = false) ∧ (x.log aid).isSome = true

/-- **F4's `LocalsLive`**: `RelF3.LocalsLive` whose allocation clause (L1) also admits global/const
blocks (`GlobalConstAid`, which contains `RelF3.GlobalAid`) and heap blocks (`HeapAid`). (L0), (L4),
the stack disjunct (L3) and `LogMatch` (L2) are `RelF3.LocalsLive`'s. -/
def LocalsLiveF4 (μ : MemMap) (x : VPos) (ρ : Env) (mem : Mem) : Prop :=
  (∀ i v, Maps.lookup i (locals x.st) = some v → ∀ p ∈ RelF3.dvPtrs v,
    (∃ aid, p.2 = some [aid]) ∨ p.2 = some []) ∧
  (∀ w ∈ ρ.toList, RelF3.valNoprov w = false) ∧
  (∀ i v, Maps.lookup i (locals x.st) = some v → ∀ aid ∈ RelF3.dvAids v,
    GlobalConstAid μ mem aid ∨ HeapAid μ x mem aid ∨
    ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
      k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧
      (∃ fr ∈ mem.frames, b ∈ fr.blks) ∧ ∀ o, μ.pad b o = false) ∧
  RelF3.LogMatch μ x mem

/-- **F4's `ArgvOnly`**: a global/const allocation held by a local other than `ex` (`argv`) is
alive, visible and unpadded (`LocalsLive4.GlobalPtr`). In F3 there is none (`RelF3.ArgvOnly`);
in F4 it is `@g` or a `getelementptr` off it (`argv`'s own blocks are reached only through `ex`,
`FragX.argvUnused`). -/
def ArgvOnly4 (μ : MemMap) (ex : Option local_id) (x : VPos) (mem : Mem) : Prop :=
  ∀ i v, Maps.lookup i (locals x.st) = some v → ex ≠ some i → ∀ aid ∈ RelF3.dvAids v,
    GlobalConstAid μ mem aid →
    ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧ k.live = .alive ∧
      k.hidden = false ∧ ∀ o, μ.pad b o = false

/-- **Every mapped heap allocation is logged** (`RelF3.StackLogged` for heap blocks):
an allocation that `μ` maps to a block of kind `heap` is in
`x.log`. `malloc` logs its block (`GlueF4.logAfterLib`), no other step makes a heap block, and the
log only grows (`LogExt`). It is what lets a step re-establish `HeapAid`'s log conjunct for a heap
pointer that reaches a new local through memory (a `load ptr`). -/
def HeapLogged (μ : MemMap) (x : VPos) (mem : Mem) : Prop :=
  ∀ aid b base k fam, μ.ι.blockOf aid = some (b, base) → mem.meta? b = some k →
    k.kind = .heap fam → (x.log aid).isSome = true ∧ k.hidden = false ∧ 0 < k.align ∧
      μ.size aid ≤ k.size

/-- **`R_F4`'s invariant at the block's environment and memory** (`RelF3.LiveF3` with
`LocalsLiveF4`, `HeapLogged` and `ArgvOnly4`). -/
def LiveF4 (μ : MemMap) (ex : Option local_id) (x : VPos) (ρ : Env) (mem : Mem) : Prop :=
  LocalsLiveF4 μ x ρ mem ∧ RelF3.StackLogged μ x mem ∧ HeapLogged μ x mem ∧ ArgvOnly4 μ ex x mem ∧
    PadG μ mem ∧ RelF3.AlignInv μ x mem

/-- **`R_F4`'s block invariant** (`RelF3.InvF3` with `LiveF4`): the caller's stack and every block's
fixed fields are kept from the segment's entry state, and LLVM2Lean's memory has no fragment byte in
a block a non-`argv` local points into or a global's block (`InstrF4Mem.NoFrag4`):
`load_sim4`'s `hNF`. `NoFrag4` is read at the segment's entry state
`cl.s0` with the current memory: the address table `addrs`, which it also reads, is `initModule`'s
and is not changed by a code step. The locals are Vellvm's (`x.st`), whose pointer leaves are
mapped by `μ`. The 5th conjunct is what the segment keeps from its entry
state (`GlueF4.CalleeKeep4`: no new fragment byte, the global blocks alive and visible): at the
segment's `ret` it is `StepF3G`'s `keepG cl.s0 s'` at F4, which the caller's resume reads. The 6th
conjunct is
`BlockSane4.BlockSane4 μ mem`: every block `μ` maps has a positive alignment and a heap block is
not hidden (`memIntr_sim4`'s `hBK`). It reads `μ` and LLVM2Lean's memory only; F3/F3fr do not
have it and are unchanged. -/
def InvF4 (μ : MemMap) (ex : Option local_id) (x : VPos) (cl : SegL) (ρ : Env) (mem : Mem) : Prop :=
  LiveF4 μ ex x ρ mem ∧ Equiv.Whole.GlueF3.StackKept cl.s0.mem mem ∧
    Equiv.Whole.GlueF3.FixedKept cl.s0.mem mem ∧
    Equiv.Sim.InstrF4Mem.NoFrag4 μ (cl.s0.setMem mem) ex (locals x.st) ∧
    GlueF4.CalleeKeep4 cl.s0 (cl.s0.setMem mem) ∧ Equiv.Sim.BlockSane4.BlockSane4 μ mem

/-- **A call's pointer arguments, F4** (`RelF3.ArgsLive` with `LocalsLiveF4`'s allocation clause):
an argument may also be a heap or a global/const pointer (`puts(@str)`, `f(malloc(..))`). The
caller's `LiveF4` gives it at a call site whose pointer operands are locals, `@g` or `null`. -/
def ArgsLiveF4 (μ : MemMap) (x : VPos) (mem : Mem) (args : List (dtyp × dvalue)) (vs : List Val) :
    Prop :=
  (∀ a ∈ args, ∀ p ∈ RelF3.dvPtrs a.2, (∃ aid, p.2 = some [aid]) ∨ p.2 = some []) ∧
  (∀ w ∈ vs, RelF3.valNoprov w = false) ∧
  (∀ a ∈ args, ∀ aid ∈ RelF3.dvAids a.2,
    (GlobalConstAid μ mem aid → ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧
      k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ.pad b o = false) ∧
    (GlobalConstAid μ mem aid ∨ HeapAid μ x mem aid ∨
    ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
      k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧
      (∃ fr ∈ mem.frames, b ∈ fr.blks) ∧ ∀ o, μ.pad b o = false))

/-- **`InvF3` gives `InvF4`**: F4's invariant only widens F3's (a const-kind allocation in a
non-`argv` local is excluded by F3's (L1), whose stack disjunct pins the kind), given `NoFrag4`, the
conjunct F3 does not have, `CalleeKeep4` and `BlockSane4`. -/
theorem invF4_of_invF3 {μ : MemMap} {ex : Option local_id} {x : VPos} {cl : SegL} {ρ : Env}
    {mem : Mem} (h : RelF3.InvF3 μ ex x cl ρ mem) (hHL : HeapLogged μ x mem)
    (hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ (cl.s0.setMem mem) ex (locals x.st))
    (hCK : GlueF4.CalleeKeep4 cl.s0 (cl.s0.setMem mem))
    (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ mem) :
    InvF4 μ ex x cl ρ mem := by
  obtain ⟨⟨⟨l0, l4, l1, lm⟩, sl, ao, pg, ai⟩, sk, fk⟩ := h
  refine ⟨⟨⟨l0, l4, fun i v hv aid ha => ?_, lm⟩, sl, hHL, fun i v hv hex aid ha hg => ?_, pg, ai⟩,
    sk, fk, hNF, hCK, hBK⟩
  · rcases l1 i v hv aid ha with ⟨b, r, k, hb, hk, hg⟩ | hs
    · exact .inl ⟨b, r, k, hb, hk, .inl hg⟩
    · exact .inr (.inr hs)
  · exfalso
    obtain ⟨b, r, k, hb, hk, hgc⟩ := hg
    rcases hgc with hgk | hck
    · exact ao i v hv hex aid ha ⟨b, r, k, hb, hk, hgk⟩
    · rcases l1 i v hv aid ha with ⟨b', r', k', hb', hk', hg'⟩ | ⟨le, b', k', _, hb', hk', _, _, _, hs, _⟩
      · rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hck] at hg'; cases hg'
      · rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hck] at hs; cases hs

/-- **The F4 block relation** (module docstring): `R_F3` with `GlobalsInv` and `LibTable`.
`GlobalsInv` reads only LLVM2Lean's `addrs`, which `initModule` fixes, so it is stated at the
function's entry state `cl.s0` rather than at the current state named inside `AtBlockF3` and
`MidBlockF3` (`globalsInv_of_addrs`). The position `x` of F4's run machine is where `cv` starts
(`SegAt`), as in `R_F3`. The block invariant is `InvF4 μ (argvOf d) x cl` at `some x`: `R_F3`'s
`InvF3` widened to F4's heap and global pointers in locals (`invF4_of_invF3`). The block relation
is the pinned one with LLVM2Lean's OS state unstarted at the block state (`AtBlockF4Os`,
`MidBlockF4Os`), which the library
output calls need (`LibIOF4.outTarget_run`). -/
def R_F4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  SegAt F cv x ∧
  ∃ (d : VDef) (w : FnWit), HeadF1 q ws m F genv w d cv cl ∧
    GlobalsInv μ q genv cl.s0 ∧ GlueF4.GlobalsLogInv μ q genv cl.s0.mem ∧ LibTable q F genv ∧
    (AtBlockF4Os q μ m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) ∨
      MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))

/-- `PtrRel` is monotone in the map (only `alloc` reads it). -/
theorem ptrRel_mono {μ μ' : MemMap} (h : μ.Le μ') {pv : Equiv.Bridge.VPtr} {pl : LLVM2Lean.IR.PPtr}
    (hp : PtrRel μ.ι pv pl) : PtrRel μ'.ι pv pl := by
  cases hp with
  | alloc a aid b base hb => exact .alloc a aid b base (h.ι _ _ hb)
  | nullBlock a => exact .nullBlock a
  | noprovNil a res sole st => exact .noprovNil a res sole st
  | noprovWild a res sole st => exact .noprovWild a res sole st
  | nullBlockWild a => exact .nullBlockWild a

/-- `GlobalsInv` is monotone in the map. -/
theorem globalsInv_mono {μ μ' : MemMap} (h : μ.Le μ') {q : mcfg dtyp} {genv : rmap dvalue}
    {s : St} (hg : GlobalsInv μ q genv s) : GlobalsInv μ' q genv s := by
  intro i g hi
  obtain ⟨pv, pl, hf, ha, hp⟩ := hg i g hi
  exact ⟨pv, pl, hf, ha, ptrRel_mono h hp⟩

/-- `GlobalsInv` reads only `addrs`, which no step changes after `initModule`. -/
theorem globalsInv_of_addrs {μ : MemMap} {q : mcfg dtyp} {genv : rmap dvalue} {s s' : St}
    (ha : s'.addrs = s.addrs) (hg : GlobalsInv μ q genv s) : GlobalsInv μ q genv s' := by
  intro i g hi
  rw [ha]
  exact hg i g hi

/-- `enterSt` keeps the block records and the address table, so it keeps `GlobalsLive4`. -/
theorem globalsLive4_enterSt {μ : MemMap} {m : Module} {genv : rmap dvalue} {s : St}
    (a : SemCfg) (g : FnId) (fa : FnAttrs) (h : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s) :
    Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv (haveI : Who := Who.main; enterSt a g fa s) :=
  h.mono (MemMap.Le.refl μ)
    (Equiv.Sim.LocalsLive4.MetaKeep4.of_eq fun bk k hk => by
      simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk)
    (by simp [enterSt, pushMem, Mem.pushFrame, StG.setMem])

/-- `NoFrag4` at a callee's entry: entering a function (`enterSt`) pushes a frame and writes no
byte, and the segment's entry state is the caller's `s1` (`entryL`'s `s0`). -/
theorem noFrag4_enterSt [Who] {μ : MemMap} {s1 : St} {ex : Option local_id} {l : Vellvm.Semantics.Handlers.Local.local_env}
    {cfg : SemCfg} {g : FnId} {a : FnAttrs} (h : Equiv.Sim.InstrF4Mem.NoFrag4 μ s1 ex l) :
    Equiv.Sim.InstrF4Mem.NoFrag4 μ (s1.setMem (enterSt cfg g a s1).mem) ex l := by
  intro b o q j as hf
  exact h b o q j as (by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.byteAt] using hf)

/-- `CalleeKeep4` at a function's entry: entering a function (`enterSt`) pushes a frame, writes no
byte and changes no block record, and keeps the address table. -/
theorem calleeKeep4_enterSt [Who] {s1 : St} {cfg : SemCfg} {g : FnId} {a : FnAttrs} :
    GlueF4.CalleeKeep4 s1 (s1.setMem (enterSt cfg g a s1).mem) := by
  refine ⟨fun b o q j as hf => ?_, rfl, fun b k hk _ hl hh => ⟨k, ?_, rfl, hl, hh⟩⟩
  · simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.byteAt] using hf
  · simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk

/-- `NoFrag4` at `@main`'s entry (no local: only `NoFragG`'s clause). -/
theorem noFrag4_of_noFragG {μ : MemMap} {s : St} {ex : Option local_id} {l : Vellvm.Semantics.Handlers.Local.local_env}
    (hG : GlueF4.NoFragG s) (hl : ∀ i v, Maps.lookup i l ≠ some v) :
    Equiv.Sim.InstrF4Mem.NoFrag4 μ s ex l :=
  fun b o q j as hf => ⟨hG b o q j as hf, fun i v hv => (hl i v hv).elim⟩

/-! ## Entries -/

/-- **The callee's entries are related, F4, at named witnesses**: `R_F4_callee_entry` (derived from
this one), with `R_F4`'s `AtBlockF4` disjunct given at the witnesses its proof uses: block 0
(some `b`), `enterFn`'s environment `vs.toArray`, and the state `enterSt {} g (fng.attrs.meet {}) s1`,
which are the ones `LibOkExactReachCurL.curL_enter` pins LLVM2Lean's cursor at. -/
theorem R_F4_callee_entry_atBlock (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (hC : CorrWith ws q m) (hT : FunTable q F genv)
    {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock}
    (hg : m.funcs[g]? = some fng) (hd : q.m_definitions[g]? = some dfg)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (dt : dtyp) (hty : TyRel dt fng.ty.ret)
    (args : List (dtyp × dvalue)) (vs : List Val) (hA : ArgsRel μ.ι args fng.ty.params vs)
    (st1 : FusedS) (hgl : globals st1 = genv) (s1 : St) (ha : activeOK m s1)
    (hMF : MemF3 μ st1.1 s1.mem)
    (hfa : Equiv.Corr.inertAttrsL fng.attrs = true) (hAF : s1.accessFree = true)
    (hG : GlobalsInv μ q genv s1) (hGLog : GlueF4.GlobalsLogInv μ q genv s1.mem)
    (hLib : LibTable q F genv)
    (x : VPos) (hx : x.top = Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st1)))
    (hxs : x.st = callSt st1 dfg args)
    (hLM : RelF3.LogMatch μ x s1.mem) (hAL : ArgsLiveF4 μ x s1.mem args vs)
    (hSL : RelF3.StackLogged μ x s1.mem) (hHL : HeapLogged μ x s1.mem)
    (hAO : ArgvOnly4 μ (Equiv.Corr.argvOf dfg) x s1.mem) (hPG : PadG μ s1.mem)
    (hAI : RelF3.AlignInv μ x s1.mem) (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s1)
    (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf dfg)) (hMLG : GlueF4.MemInLogG q x)
    (hCG : GlueF4.ConstGlobals μ q genv s1.mem)
    (hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ s1 (Equiv.Corr.argvOf dfg) (locals x.st))
    (hAc : ActsF4 s1) (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ s1.mem) :
    ∃ n, SegAt F (entryV dfg b0 dt args st1) x ∧ ∃ (d : VDef) (w : FnWit) (b : Block),
      HeadF1 q ws m F genv w d (entryV dfg b0 dt args st1) (GlueF4.entryL4 m o g fng vs s1 n) ∧
      GlobalsInv μ q genv s1 ∧ GlueF4.GlobalsLogInv μ q genv s1.mem ∧ LibTable q F genv ∧
      AtBlockF4At q μ m o genv w d (Equiv.Corr.deadF4 q d) (entryV dfg b0 dt args st1)
        (GlueF4.entryL4 m o g fng vs s1 n) (InvF4 μ (Equiv.Corr.argvOf d) x (GlueF4.entryL4 m o g fng vs s1 n))
        (some x) 0 b vs.toArray (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s1) := by
  -- F3's entry at the empty-argument liveness, then `InvF4` at the arguments' F4 liveness: the
  -- invariant is the only part of `R_F3_callee_entry`'s conclusion that reads `ArgsLive`/`ArgvOnly`.
  letI : Who := Who.main
  obtain ⟨d, w, hd', hw, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  rw [hd] at hd'; cases hd'
  obtain ⟨b, vb, sc0, hb, hvb, hid, hsc, hE⟩ := Equiv.Whole.RelEntry.R_callee_entry μ.ι hR hW st1 hA
  have hphi : vb.blk_phis = [] := by
    obtain ⟨b', vb', hb', hvb', -, -, hp, -⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'; exact hp
  have hfind : Equiv.Corr.findBlock dfg.df_instrs.init dfg.df_instrs.blks = some vb := by
    have h := hvb
    simp only [Equiv.Whole.Scope.vblockOf, hR.label0, Option.bind_some] at h
    exact h
  have hvb0 : vb = b0 := by
    have := Equiv.Whole.Rel.find_ocfg_map hfind
    rw [hb0] at this; cases this; rfl
  subst hvb0
  have hmeta : ∀ bk, (enterSt {} g (fng.attrs.meet {}) s1).mem.meta? bk = s1.mem.meta? bk := by
    intro bk; simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?]
  refine ⟨Equiv.Whole.RelF1.nCalls vb.blk_code, ⟨by rw [hx]; rfl, by rw [hx]; rfl, ?_⟩, dfg, w, b,
    ⟨hg, hd, hw, hR, rfl, hty, hT⟩, hG, hGLog, hLib, ?_⟩
  · intro T O r hr k
    rw [hx, hxs]
    simp only [entryV, Equiv.Whole.RunHypF3.entryFrm, denote_block_eq, hphi]
    simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l,
      Vellvm.Utils.ListUtil.map_monad]
    exact TauTo.refl _
  have hp := hMF.inv.push
  refine ⟨vb, sc0, [],
    hb, hvb, hid, rfl, hsc, by simp [hphi, Equiv.Sim.TermF4.phiVals4], ?_, ?_, ?_, ?_,
    globalsLive4_enterSt _ _ _ hGL, rfl, hPd, ?_,
    fun _ => rfl, Nat.le_refl _, ?_, ?_, actsF4_enter {} g hfa hAc,
    fun _ h => by cases h; exact ⟨hLG, hMLG⟩, ?_⟩
  · exact EnvRel.mask _ (by simpa [addAll, GlueF4.entryL4, entryL, entryV] using hE)
  · exact ⟨⟨⟨_, rfl⟩, rfl⟩, hgl, hgl⟩
  · refine ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ?_, ?_, ?_⟩
    · intro x hx
      simp only [enterSt_active, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact (Array.getElem?_eq_some_iff.1 hg).1
      · exact ha x hx
    · exact RelF3.accessFree_enterSt_empty _ _ _ hfa hAF
    · exact fun _ _ _ => Equiv.Whole.CallGlue.topFrameEmpty_enterSt {} _ _ _
  · refine ⟨RelF3.memInv_setUsed _ _ ⟨Equiv.Bridge.MemRel.of_memory_stack
        (s := Equiv.Bridge.VState.push st1.1) rfl hp.rel,
      hp.prov.of_counter (Nat.le_of_lt (Equiv.Ops.next_provenance_toNat_gt _)),
      ⟨hp.vframes.bytes, hp.vframes.disj⟩, ⟨hp.vheap.nonempty, hp.vheap.bytes, hp.vheap.cover⟩,
      hp.wf, hp.heapNotDead, hp.globs, hp.copyStack⟩, RelF3.sizeBound_setUsed _ _ (SizeBound.push hMF.sb),
      Equiv.Ops.LiveBound.NoCopy.push hMF.nc, RelF3.ptrFragCanon_setUsed _ _ hMF.canon,
      ⟨hMF.vab.pushFrame.base, hMF.vab.zero⟩, MemF3.nofrag_pushFrame hMF.nofrag,
      fun b o hp => by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hMF.padG b o hp⟩
  · obtain ⟨h0, h4, h1⟩ := hAL
    have hloc : ∀ i v, Maps.lookup i (locals x.st) = some v → ∃ a ∈ args, a.2 = v := by
      intro i v hv
      rw [hxs] at hv
      exact RelF3.lookup_argFrame dfg args i v hv
    refine ⟨⟨⟨fun i v hv p hp => ?_, fun w hw => ?_, fun i v hv aid ha => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩,
      RelF3.stackKept_enterSt _ _ _ _, RelF3.fixedKept_enterSt _ _ _ _, noFrag4_enterSt hNF,
      calleeKeep4_enterSt, fun aid b base k hb hk => hBK aid b base k hb (by rw [hmeta] at hk; exact hk)⟩
    · obtain ⟨a, ha, rfl⟩ := hloc i v hv; exact h0 a ha p hp
    · exact h4 w (by simpa using hw)
    · obtain ⟨a, ha', rfl⟩ := hloc i v hv
      rcases (h1 a ha' aid ha).2 with ⟨b, r, k, hb, hk, hgk⟩ | ⟨b, r, k, fam, hb, hk, hh, hpd⟩ |
          ⟨le, b, k, h1, h2, h3, h4, h5, h6, h7, ⟨fr, hfr, hb⟩, h8⟩
      · exact Or.inl ⟨b, r, k, hb, by rw [hmeta]; exact hk, hgk⟩
      · exact Or.inr (Or.inl ⟨b, r, k, fam, hb, by rw [hmeta]; exact hk, hh, hpd⟩)
      · exact Or.inr (Or.inr ⟨le, b, k, h1, h2, by rw [hmeta]; exact h3, h4, h5, h6, h7,
          ⟨fr, by simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, hfr], hb⟩, h8⟩)
    · exact hLM
    · intro aid b base k hb hk hs
      exact hSL aid b base k hb (by rw [hmeta] at hk; exact hk) hs
    · intro aid b base k fam hb hk hs
      exact hHL aid b base k fam hb (by rw [hmeta] at hk; exact hk) hs
    · intro i v hv hex aid ha hGC
      obtain ⟨b, r, k, hb, hk, hgk⟩ := hGC
      obtain ⟨b', r', k', hb', hk', hl, hh, hpd⟩ :=
        hAO i v hv hex aid ha ⟨b, r, k, hb, by rw [hmeta] at hk; exact hk, hgk⟩
      exact ⟨b', r', k', hb', by rw [hmeta]; exact hk', hl, hh, hpd⟩
    · intro b o hp
      obtain ⟨k, hk, hs⟩ := hPG b o hp
      exact ⟨k, by rw [hmeta]; exact hk, hs⟩
    · refine ⟨fun aid b base k hb hk hs => hAI.1 aid b base k hb ?_ hs, hAI.2⟩
      rw [hmeta] at hk; exact hk
  · rintro _ ⟨⟩
    refine ⟨?_, by rw [hx]; rfl, by rw [hx]; rfl, ?_⟩
    · rw [hx, hid]; rfl
    · rw [hxs]; rfl
  · -- No root has a slot at the entry scope (the arguments, `RelInit.entry_block`).
    obtain ⟨b', vb', hb', hvb', -, -, -, -, -, -, -, -, hsc'⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'
    rw [hsc] at hsc'
    have e0 : sc0 = dfg.df_args.map some := List.append_cancel_right (Option.some.inj hsc')
    subst e0
    exact rootsF4_entry hR
  · exact GlueF4.constGlobals_of_meta hCG hmeta

/-- **The callee's entries are related, F4** (`RelF3.R_F3_callee_entry` with the two global
invariants, at the caller's state `s1`). Unlike F3's (no fragment premise), it takes `hNF`:
the callee's argument frame has no fragment at the caller's memory `s1` (InvF4's `NoFrag4`
conjunct), discharged by `call_step4` from the
caller's own `NoFrag4`. It takes F3's position `x` (`hx`/`hxs`) and F3's run-log premises at `x`
(`LogMatch`, `StackLogged`, `PadG`, `AlignInv`, as
`RelF3.R_F3_callee_entry`), with `ArgsLive`/`ArgvOnly` in their F4 forms `ArgsLiveF4`/`ArgvOnly4`
(heap and global pointer arguments). Derived from `R_F4_callee_entry_atBlock`
(the pinned form, whose `AtBlockF4At` gives `R_F4`'s disjunct by `atBlockF4_iff`). -/
theorem R_F4_callee_entry (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (hC : CorrWith ws q m) (hT : FunTable q F genv)
    {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock}
    (hg : m.funcs[g]? = some fng) (hd : q.m_definitions[g]? = some dfg)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (dt : dtyp) (hty : TyRel dt fng.ty.ret)
    (args : List (dtyp × dvalue)) (vs : List Val) (hA : ArgsRel μ.ι args fng.ty.params vs)
    (st1 : FusedS) (hgl : globals st1 = genv) (s1 : St) (ha : activeOK m s1)
    (hMF : MemF3 μ st1.1 s1.mem)
    (hfa : Equiv.Corr.inertAttrsL fng.attrs = true) (hAF : s1.accessFree = true)
    (hG : GlobalsInv μ q genv s1) (hGLog : GlueF4.GlobalsLogInv μ q genv s1.mem)
    (hLib : LibTable q F genv)
    (x : VPos) (hx : x.top = Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st1)))
    (hxs : x.st = callSt st1 dfg args)
    (hLM : RelF3.LogMatch μ x s1.mem) (hAL : ArgsLiveF4 μ x s1.mem args vs)
    (hSL : RelF3.StackLogged μ x s1.mem) (hHL : HeapLogged μ x s1.mem)
    (hAO : ArgvOnly4 μ (Equiv.Corr.argvOf dfg) x s1.mem) (hPG : PadG μ s1.mem)
    (hAI : RelF3.AlignInv μ x s1.mem) (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s1)
    (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf dfg)) (hMLG : GlueF4.MemInLogG q x)
    (hCG : GlueF4.ConstGlobals μ q genv s1.mem)
    (hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ s1 (Equiv.Corr.argvOf dfg) (locals x.st))
    (hAc : ActsF4 s1) (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ s1.mem)
    (hos : s1.os.started = false) :
    ∃ n, R_F4 q ws m F genv o μ x (entryV dfg b0 dt args st1) (GlueF4.entryL4 m o g fng vs s1 n) := by
  obtain ⟨n, hSA, d, w, b, hH, hG', hGL', hLib', hAt⟩ :=
    R_F4_callee_entry_atBlock q ws m F genv o μ hC hT hg hd hb0 dt hty args vs hA st1 hgl s1 ha hMF hfa hAF hG
      hGLog hLib x hx hxs hLM hAL hSL hHL hAO hPG hAI hGL hPd hLG hMLG hCG hNF hAc hBK
  exact ⟨n, hSA, d, w, hH, hG', hGL', hLib', Or.inl ⟨0, b, _, _, hAt, hos⟩⟩

/-- **`@main()`'s entry pair at named witnesses**: `R_F4_main_entry0_a` (derived from this one),
with `R_F4`'s `AtBlockF4` disjunct given at the witnesses its proof uses: block 0 (some `b`), the
empty environment `#[]`, and the state `enterSt {} f (fn.attrs.meet {}) s1`. Those are where
`LibOkExactF4Entry.curL_start` pins LLVM2Lean's cursor. -/
theorem R_F4_main_entry0_atBlock (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩)
    (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
    (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
    (μ0 : MemMap) (hT : FunTable q F s0.2.2) (hact : s1.active = [])
    (hσ : σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f')
    (hMF : MemF3 μ0 σ2 s1.mem.pushFrame) (hfa : Equiv.Corr.inertAttrsL fn.attrs = true) (hAF : s1.accessFree = true)
    (hNS : Equiv.Ops.MemInvInitMain.NoStack s1.mem) (hNH : Equiv.Ops.NoHeap s1.mem) (hPG : PadG μ0 s1.mem)
    (hLib : LibTable q F s0.2.2) (hG : GlobalsInv μ0 q s0.2.2 s1)
    (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1)
    (hGLog : GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem)
    (hMLG : GlueF4.MemInLogG q (mainPos0 df b0 s0 σ2 va))
    (hCG : GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem) (hNFG : GlueF4.NoFragG s1)
    (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem)
    (hPd : μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m) (hacts : s1.acts = []) :
    ∃ n, SegAt F (entryMainV df b0 s0 σ2 va) (mainPos0 df b0 s0 σ2 va) ∧ ∃ (d : VDef) (w : FnWit) (b : Block),
      HeadF1 q ws m F s0.2.2 w d (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n) ∧
      GlobalsInv μ0 q s0.2.2 s1 ∧ GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem ∧ LibTable q F s0.2.2 ∧
      AtBlockF4At q μ0 m o s0.2.2 w d (Equiv.Corr.deadF4 q d) (entryMainV df b0 s0 σ2 va)
        (GlueF4.entryL4 m o f fn [] s1 n)
        (InvF4 μ0 (Equiv.Corr.argvOf d) (mainPos0 df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n))
        (some (mainPos0 df b0 s0 σ2 va)) 0 b ([] : List Val).toArray
        (haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1) := by
  letI : Who := Who.main
  obtain ⟨d, w, hd', hw, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hdf] at hd'; cases hd'
  obtain ⟨b, vb, sc0, hb, hvb, hid, hsc, hE⟩ :=
    Equiv.Whole.RelInit.R_init0 μ0.ι hR hW hargs (by rw [hty]) s0 σ2
  have hphi : vb.blk_phis = [] := by
    obtain ⟨b', vb', hb', hvb', -, -, hp, -⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'; exact hp
  have hfind : Equiv.Corr.findBlock df.df_instrs.init df.df_instrs.blks = some vb := by
    have h := hvb
    simp only [Equiv.Whole.Scope.vblockOf, hR.label0, Option.bind_some] at h
    exact h
  have hvb0 : vb = b0 := by
    have := Equiv.Whole.Rel.find_ocfg_map hfind
    rw [hb0] at this; cases this; rfl
  subst hvb0
  have hty' : TyRel (DTYPE_Base (DTYPE_I 32)) fn.ty.ret := by
    rw [hty]; exact TyRel.int 32
  refine ⟨Equiv.Whole.RelF1.nCalls vb.blk_code, ⟨rfl, rfl, ?_⟩, df, w, b, ⟨hf, hdf, hw, hR, rfl, hty', hT⟩,
    hG, hGLog, hLib, ?_⟩
  · intro T O r hr k
    simp only [entryMainV, mainPos0, Equiv.Whole.RunHypF3.entryFrm, denote_block_eq, hphi]
    simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l,
      Vellvm.Utils.ListUtil.map_monad]
    exact TauTo.refl _
  refine ⟨vb, sc0, [],
    hb, hvb, hid, rfl, hsc, by simp [hphi, Equiv.Sim.TermF4.phiVals4], ?_, ?_, ?_, ?_,
    globalsLive4_enterSt _ _ _ hGL, rfl, hPd, ?_, fun _ => rfl, Nat.le_refl _, ?_, ?_,
    actsF4_enter {} f hfa (actsF4_nil hacts), ?_, ?_⟩
  · exact EnvRel.mask _ (by simpa [addAll, GlueF4.entryL4, entryMainV, entryL] using hE)
  · exact ⟨⟨⟨f', hσ⟩, rfl⟩, rfl, rfl⟩
  · refine ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ?_, ?_, ?_⟩
    · intro x hx
      simp only [enterSt_active, List.mem_cons, hact] at hx
      rcases hx with rfl | hx
      · exact (Array.getElem?_eq_some_iff.1 hf).1
      · exact absurd hx List.not_mem_nil
    · exact RelF3.accessFree_enterSt_empty _ _ _ hfa hAF
    · exact fun _ _ _ => Equiv.Whole.CallGlue.topFrameEmpty_enterSt {} _ _ _
  · exact RelF3.memF3_setUsed _ _ hMF
  · have hnl : ∀ i v, Maps.lookup i (locals (mainPos0 df vb s0 σ2 va).st) ≠ some v := by
      intro i v hv
      have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
        unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
      simp only [mainPos0, Equiv.Sim.VInstr.callStV, locals, List.map_nil, List.foldr_nil] at hv
      rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
    refine invF4_of_invF3 ⟨⟨RelF3.localsLive_of_noPtr _ _ _ (fun _ => rfl) (fun i v hv => (hnl i v hv).elim),
      ?_, ?_, ?_, ?_⟩, RelF3.stackKept_enterSt _ _ _ _, RelF3.fixedKept_enterSt _ _ _ _⟩ ?_ ?_ ?_ ?_
    · intro aid b base k _ hk hs
      exact (hNS b k (by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk) hs).elim
    · intro i v hv; exact (hnl i v hv).elim
    · intro b o hp
      obtain ⟨k, hk, hs⟩ := hPG b o hp
      exact ⟨k, by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk, hs⟩
    · refine ⟨fun aid b base k _ hk hs => (hNS b k (by
          simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk) hs).elim,
        fun aid le h => by simp [mainPos0] at h, fun aid le h => by simp [mainPos0] at h⟩
    · intro aid b base k fam _ hk hs
      exact (hNH b k fam (by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk) hs).elim
    · exact noFrag4_enterSt (noFrag4_of_noFragG hNFG hnl)
    · exact calleeKeep4_enterSt
    · exact fun aid b base k hb hk => hBK aid b base k hb
        (by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk)
  · rintro _ ⟨⟩
    refine ⟨?_, rfl, rfl, rfl⟩
    rw [hid]; rfl
  · -- No root is bound at `@main`'s entry: the locals are `callStV`'s empty map.
    refine rootsF4_of_lv fun i _ => ?_
    have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
      unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
    simp [lvF4, addAll, locals, entryMainV, mainPos0, Equiv.Sim.VInstr.callStV, Maps.lookup, Maps.empty, h0]
  · -- `@main()` has no locals at entry
    rintro _ ⟨⟩
    refine ⟨fun i v hv => ?_, hMLG⟩
    have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
      unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
    simp only [mainPos0, Equiv.Sim.VInstr.callStV, locals, List.map_nil, List.foldr_nil] at hv
    rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
  · exact GlueF4.constGlobals_of_meta hCG (fun bk => by
      simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?])

/-- `R_F4_main_entry0` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `R_F4_main_entry0` is the case `sigL4a?_of_sigL4?`. Derived from
`R_F4_main_entry0_atBlock` (the pinned form) by `atBlockF4_iff`. -/
theorem R_F4_main_entry0_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩)
    (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
    (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
    (μ0 : MemMap) (hT : FunTable q F s0.2.2) (hact : s1.active = [])
    (hσ : σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f')
    (hMF : MemF3 μ0 σ2 s1.mem.pushFrame) (hfa : Equiv.Corr.inertAttrsL fn.attrs = true) (hAF : s1.accessFree = true)
    (hNS : Equiv.Ops.MemInvInitMain.NoStack s1.mem) (hNH : Equiv.Ops.NoHeap s1.mem) (hPG : PadG μ0 s1.mem)
    (hLib : LibTable q F s0.2.2) (hG : GlobalsInv μ0 q s0.2.2 s1)
    (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1)
    (hGLog : GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem)
    (hMLG : GlueF4.MemInLogG q (mainPos0 df b0 s0 σ2 va))
    (hCG : GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem) (hNFG : GlueF4.NoFragG s1)
    (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem)
    (hPd : μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m) (hacts : s1.acts = [])
    (hos : s1.os.started = false) :
    ∃ n, R_F4 q ws m F s0.2.2 o μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n) := by
  obtain ⟨n, hSA, d, w, b, hH, hG', hGL', hLib', hAt⟩ :=
    R_F4_main_entry0_atBlock q ws m hC hD hL df b0 f fn hdf hf hb0 hargs hty o F s0 σ2 va f' s1 μ0 hT hact
      hσ hMF hfa hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hNFG hBK hPd hacts
  exact ⟨n, hSA, d, w, hH, hG', hGL', hLib', Or.inl ⟨0, b, _, _, hAt, hos⟩⟩

/-- **`@main`'s entry pair is in `R_F4`**, at `@main`'s entry position, from the invariant after
both pushes of `@main`'s frame (`MemF3 μ0 σ2 s1.mem.pushFrame` with `NoStack`/`PadG`,
`RelF3.R_F3_main_entry0`'s form); the glue gets it from the pre-call pair through the Vellvm-only varargs
frame (`MemInv.main_varargs`), at the `μ0` it picks. The proof is
`RelF3.R_F3_main_entry0`'s, with `GlobalsLive4` carried from `s1` through `enterSt`
(`globalsLive4_enterSt`). `hacts`: `@main` is entered from a state with no activation
(`ActsF4`). -/
theorem R_F4_main_entry0 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩)
    (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
    (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
    (μ0 : MemMap) (hT : FunTable q F s0.2.2) (hact : s1.active = [])
    (hσ : σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f')
    (hMF : MemF3 μ0 σ2 s1.mem.pushFrame) (hfa : Equiv.Corr.inertAttrsL fn.attrs = true) (hAF : s1.accessFree = true)
    (hNS : Equiv.Ops.MemInvInitMain.NoStack s1.mem) (hNH : Equiv.Ops.NoHeap s1.mem) (hPG : PadG μ0 s1.mem)
    (hLib : LibTable q F s0.2.2) (hG : GlobalsInv μ0 q s0.2.2 s1)
    (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1)
    (hGLog : GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem)
    (hMLG : GlueF4.MemInLogG q (mainPos0 df b0 s0 σ2 va))
    (hCG : GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem) (hNFG : GlueF4.NoFragG s1)
    (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem)
    (hPd : μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m) (hacts : s1.acts = [])
    (hos : s1.os.started = false) :
    ∃ n, R_F4 q ws m F s0.2.2 o μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n) :=
  R_F4_main_entry0_a (q := q) (ws := ws) (m := m) (hC := hC) (hD := hD)
    (hL := Equiv.Corr.inF4aL_of_inF4L hL) (df := df) (b0 := b0) (f := f) (fn := fn) (hdf := hdf)
    (hf := hf) (hb0 := hb0) (hargs := hargs) (hty := hty) (o := o) (F := F) (s0 := s0) (σ2 := σ2)
    (va := va) (f' := f') (s1 := s1) (μ0 := μ0) (hT := hT) (hact := hact) (hσ := hσ) (hMF := hMF)
    (hfa := hfa) (hAF := hAF) (hNS := hNS) (hNH := hNH) (hPG := hPG) (hLib := hLib) (hG := hG)
    (hGL := hGL) (hGLog := hGLog) (hMLG := hMLG) (hCG := hCG) (hNFG := hNFG) (hBK := hBK)
    (hPd := hPd) (hacts := hacts) (hos := hos)

/-- `inF4L_attrs` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `inF4L_attrs` is the case `sigL4a?_of_sigL4?`. -/
theorem inF4L_attrs_a {m : Module} {fr : Bool} (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.inertAttrsL fn.attrs = true := by
  obtain ⟨hb, -⟩ := hL
  simp only [Equiv.Corr.bodyL4?, Bool.and_eq_true] at hb
  have := Array.all_eq_true.mp hb.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1.1.1.1

/-- An F4 function's attributes are inert (`funcL4`'s `inertAttrsL`), with `nofree` admitted (as
`RelF3.inF3L_attrs`), so its entry keeps `accessFree`
(`RelF3.accessFree_enterSt_empty`). -/
theorem inF4L_attrs {m : Module} {fr : Bool} (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.inertAttrsL fn.attrs = true :=
  inF4L_attrs_a (m := m) (fr := fr) (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩) (g := g)
    (fn := fn) (hg := hg)

/-! ## The block lock

F4's block lock follows F3's (`RelF3Lock.blockLockF3_of_sim`): (a) a block entry is the middle of
the block (`RelF3.atBlock_mid3`, generic in the invariant); (b) a stretch of code without a *user
call* (a call whose callee is not one of Vellvm's intrinsics) by code steps (`walk_step4`), where
`malloc`, `free` and `llvm.mem*` are code steps (`GlueF4.LibCallStep.intr`); (c)+(d) a user call,
of a defined function or of `puts`/`putchar` (`call_step4`); (e) the terminator (`atTerm_step4`).
`stepF4_pre` moves a step from a later position of the same frame back to the stretch's start.

The step lemmas `walk_step4` and `call_step4` are the named gaps (`sorry`) of this assembly;
`atTerm_step4` is proved (by `Sim.TermF4Edge.term_sim_edge4` and `liveF4_jump`);
everything else here is proved. -/

/-- **A user call**: a `call` whose callee is not one of Vellvm's intrinsics (`intrinsic_exp`:
`malloc`, `free`, `llvm.*`). Intrinsic calls run inside the block (`GlueF4.LibCallStep.intr`); a
user call is a call of a defined function (`StepF3G`'s alternative 4) or of `puts`/`putchar`
(`GlueF4.LibStep`). -/
def isUCall (i : Equiv.Whole.RunHypF3.VInstrT) : Bool :=
  match i.1.2 with
  | .INSTR_Call (_, f) _ _ _ => (Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp f).isNone
  | _ => false

/-- The number of user calls in a code. -/
def nUCalls (c : code dtyp) : Nat := (c.filter isUCall).length

/-- **At the terminator, F4** (`RelF3.AtTermF3` with `InvF4` and `dead`'s slots masked, D-0019). -/
def AtTermF4 (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id) (x : VPos) (cv : SegV)
    (cl : SegL) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    EnvRel μ.ι (maskSc dead (sc0 ++ Equiv.Corr.codeSlots vb.blk_code)) (cl.fn.endCtx lb)
      (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (denote_terminator vb.blk_term) k) st)) ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ st.1 s.mem ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
    InvF4 μ (Equiv.Corr.argvOf d) x cl ρ s.mem ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (termB {} m (GlueF4.declFix m X) cl.f cl.fn ρ b.term)).run o s) ∧
    SegAt F cv x ∧ RelF3.PosAt (some x) vb.blk_id [] vb.blk_term st ∧
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) (locals st) ρ s ∧ ActsF4 s ∧
    LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x ∧ GlueF4.ConstGlobals μ q genv s.mem ∧
    s.os.started = false

/-- **A step from a later position of the same frame is a step from `x`, F4** (`RelF3.stepF3_pre`
over F4's machine, with the library alternatives). -/
theorem stepF4_pre {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
    {o : Orc} {R : MemMap → VPos → SegV → SegL → Prop} {μ μ' : MemMap} {x x' : VPos} {cv : SegV}
    {cl : SegL} (hxx : GlueF4.VSteps4 q F x x') (hc : x'.callers = x.callers)
    (hlx : Equiv.Whole.RunHypF3.LogExt x.log x'.log)
    (hμ : μ.Le μ') (h : StepF4 F m o q R μ' x' cv cl) : StepF4 F m o q R μ x cv cl := by
  rcases h with h | ⟨y, hy, hs, hb⟩ | h | h | h
  · refine .inl ?_
    rcases h with ⟨v, w, st', s', μ'', hV, hRF, hg, hrun, hFB, hle, hval, hmem, hSK, hFK, hKG, hAF', y, hy,
        hyc, hcode, hruns, hly, hLM, hSL, hAI, hLK⟩ |
      hub |
      ⟨tgt, b, st', j', s', μ'', hf, hV, hrun, hle, x'', n, hs, hcc, hlj, hR⟩ |
      ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, h1, h2, h3, h4, h5, h6, h7, h8,
        h9, h10, h11, h12, h13, h14, h15, hle, x1, hs, hlen, hl1, hent, hres⟩ |
      ⟨y, hy, hs, hb⟩
    · exact .inl ⟨v, w, st', s', μ'', hV, hRF, hg, hrun, hFB, hμ.trans hle, hval, hmem, hSK, hFK, hKG, hAF',
        y, hxx.trans hy, hyc.trans hc, hcode, hruns, hlx.trans hly, hLM, hSL, hAI, hLK⟩
    · exact .inr (.inl hub)
    · exact .inr (.inr (.inl ⟨tgt, b, st', j', s', μ'', hf, hV, hrun, hμ.trans hle, x'', n,
        hxx.trans hs, hcc.trans hc, hlx.trans hlj, hR⟩))
    · exact .inr (.inr (.inr (.inl ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hμ.trans hle, x1,
        hxx.trans hs, by rw [hlen, hc], hlx.trans hl1, hent,
        fun μ' v w st2 fm s2 y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 => by
            obtain ⟨x2, hx2, hcx2, hr⟩ :=
              hres μ' v w st2 fm s2 y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
            exact ⟨x2, hx2, hcx2.trans hc, hr⟩⟩)))
    · exact .inr (.inr (.inr (.inr ⟨y, hxx.trans hy, hs, hb⟩)))
  · exact .inr (.inl ⟨y, hxx.trans hy, hs, hb⟩)
  · obtain ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL, h1, h2,
      h3, h4, h5, h6, h7, μ'', x'', hle, hs, hcc, hl, hR⟩ := h
    exact .inr (.inr (.inl ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1,
      s2, kL, h1, h2, h3, h4, h5, h6, h7, μ'', x'', hμ.trans hle, hxx.trans hs, hcc.trans hc,
      hlx.trans hl, hR⟩))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-! ### `call_step4_def`'s static facts -/

/-- `inF4L_func` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `inF4L_func` is the case `sigL4a?_of_sigL4?`. -/
theorem inF4L_func_a {m : Module} {fr : Bool} (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    Equiv.Corr.funcL4 fr fn = true := by
  obtain ⟨hb, -⟩ := hL
  simp only [Equiv.Corr.bodyL4?, Bool.and_eq_true] at hb
  have := Array.all_eq_true.mp hb.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rwa [(Array.getElem?_eq_some_iff.mp hg).2] at this

/-- An F4 function's `funcL4` clause. -/
theorem inF4L_func {m : Module} {fr : Bool} (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    Equiv.Corr.funcL4 fr fn = true :=
  inF4L_func_a (m := m) (fr := fr) (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩) (g := g)
    (fn := fn) (hg := hg)

/-- `hM_of_InF4L` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `hM_of_InF4L` is the case `sigL4a?_of_sigL4?`. -/
theorem hM_of_InF4L_a {m : Module} {fr : Bool} (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true) : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
    fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} := by
  intro g fn hg
  have := inF4L_func_a hL hg
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.1.1.1.2⟩
  simpa using this.1.1.2

/-- An F4 function has no parameter or return attributes (`funcL4`; `RelF3.hM_of_InF3L`). -/
theorem hM_of_InF4L {m : Module} {fr : Bool} (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true) : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
    fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} :=
  hM_of_InF4L_a (m := m) (fr := fr) (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩)

/-- `hcb_of_InF4L` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `hcb_of_InF4L` is the case `sigL4a?_of_sigL4?`. -/
theorem hcb_of_InF4L_a {m : Module} {fr : Bool} (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true) {f : FnId} {caller : Func}
    (hf : m.funcs[f]? = some caller) : caller.paramAttrs.all (·.byval.isNone) = true := by
  have hp := (hM_of_InF4L_a hL f caller hf).1
  rw [List.all_eq_true] at hp ⊢
  intro a ha
  have := hp a ha
  simp only [beq_iff_eq] at this
  subst this; rfl

/-- An F4 caller has no `byval` parameter (`RelF3.hcb_of_InF3L`). -/
theorem hcb_of_InF4L {m : Module} {fr : Bool} (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true) {f : FnId} {caller : Func}
    (hf : m.funcs[f]? = some caller) : caller.paramAttrs.all (·.byval.isNone) = true :=
  hcb_of_InF4L_a (m := m) (fr := fr) (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩) (f := f)
    (caller := caller) (hf := hf)

/-- **The declaration, definition and global names of an F4 program are distinct** (by name, not
by projection of `f4frD?`). -/
theorem _root_.Equiv.Corr.InF4D.namesNodup {q : mcfg dtyp} (hD : InF4D q) :
    (Equiv.Corr.declNamesD q ++ Equiv.Corr.defNamesD q ++ Equiv.Corr.globNamesD q).Nodup := by
  simp only [InF4D, Equiv.Corr.f4frD?, Bool.and_eq_true] at hD
  simp_all

/-- An F4 definition has no parameter attributes and inert function attributes
(`RelF3.inF3D_hA`). -/
theorem inF4D_hA {q : mcfg dtyp} {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) : ∀ d ∈ q.m_definitions,
    (dc_param_attrs (df_prototype d)).1 = [] ∧ (dc_param_attrs (df_prototype d)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype d)).all Equiv.Fragment.inertFnAttr = true := by
  intro d hd
  have h := Equiv.Corr.defOkD4_of_f4frD hD hd
  simp only [Equiv.Corr.defOkD4, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2⟩

/-- An F4 function returns an F2 scalar or `void` (`sigL4? = sigL3?`; `RelF3.inF3L_ret`). -/
theorem inF4L_ret {m : Module} {fr : Bool} (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.tyL2 fn.ty.ret = true ∨ fn.ty.ret = .void := by
  obtain ⟨-, hs⟩ := hL
  simp only [Equiv.Corr.sigL4?, Equiv.Corr.sigL3?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  split at this
  · left
    simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at this
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.2

/-- `inF4L_ret` over `Corr.sigL4a?` (aggregate and vector parameters):
`sigL4a?` keeps `sigL4?`'s return clause word for word. -/
theorem inF4L_ret_a {m : Module} {fr : Bool} (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.tyL2 fn.ty.ret = true ∨ fn.ty.ret = .void := by
  obtain ⟨-, hs⟩ := hL
  simp only [Equiv.Corr.sigL4a?, Equiv.Corr.sigL3a?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  split at this
  · left
    simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at this
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.2

/-- **`inF4L_params` over `Corr.sigL4a?`**: every parameter is `aggTyL` (`ptr 0`
or an F2 register type: an integer, an integer vector, an array or a non-packed struct of those),
where `inF4L_params` has `scalarTyL`. `main`'s parameters are `scalarTyL` (`mainSigL`), so
`aggTyL`. -/
theorem inF4L_params_a {m : Module} {fr : Bool} (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : fn.ty.params.all Equiv.Corr.aggTyL = true := by
  obtain ⟨-, hs⟩ := hL
  simp only [Equiv.Corr.sigL4a?, Equiv.Corr.sigL3a?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  split at this
  · simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at this
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [Bool.and_eq_true] at this
    exact this.1.2

/-- An F4 function's parameters are scalar (`sigL4? = sigL3?`; `RelF3.inF3L_params`). -/
theorem inF4L_params {m : Module} {fr : Bool} (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : fn.ty.params.all Equiv.Corr.scalarTyL = true := by
  obtain ⟨-, hs⟩ := hL
  simp only [Equiv.Corr.sigL4?, Equiv.Corr.sigL3?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  split at this
  · simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at this
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [Bool.and_eq_true] at this
    exact this.1.2

/-- `inF4L_norec` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `inF4L_norec` is the case `sigL4a?_of_sigL4?`. -/
theorem inF4L_norec_a {m : Module} {fr : Bool} (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true) :
    m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
  rw [List.all_eq_true]
  intro fn hfn
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hfn
  rw [Array.getElem?_toList] at hg
  simp [Equiv.Corr.inertAttrsL.norecurse (inF4L_attrs_a hL hg)]

/-- No F4 function is `norecurse` (`inertAttrsL`; `RelF3.inF3L_norec`). -/
theorem inF4L_norec {m : Module} {fr : Bool} (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true) :
    m.funcs.toList.all (fun g => !g.attrs.norecurse) = true :=
  inF4L_norec_a (m := m) (fr := fr) (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩)

/-- **A defined function is not a declaration's callee** (`call_sim4`'s `hnd`): `f4frD?`'s names are
distinct, and every declaration of `m` is a kept declaration of `q` with its name (`DeclRel`). -/
theorem hnd_of_defName {ws : List FnWit} {q : mcfg dtyp} {m : Module} (hC : CorrWith ws q m)
    {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) {f : function_id} (hf : f ∈ Equiv.Corr.defNamesD q) :
    ∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      (.EXP_Ident (.ID_Global f) : exp dtyp) ≠ .EXP_Ident (.ID_Global (.Name (string.ofString dc.name))) := by
  intro d dc hd heq
  obtain ⟨vd, hvd, hrel⟩ := hC.decl_at hd
  have hfe : f = vd.dc_name := by
    rw [hrel.1]; injection heq with h; injection h
  have hvm : vd ∈ q.m_declarations := (List.mem_filter.1 hvd).1
  have hN := Equiv.Corr.f4frD?_nodup hD
  have hl : f ∈ Equiv.Corr.declNamesD q := by
    rw [hfe]; exact List.mem_map.2 ⟨vd, hvm, rfl⟩
  have h2 := (List.nodup_append.1 hN).1
  exact (List.nodup_append.1 h2).2.2 f hl f hf rfl

/-- `Forall2` relates the elements of the two lists at each index of the left one. -/
theorem forall2_getElem?_left {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β},
    Equiv.Corr.Forall2 R as bs → ∀ {j : Nat} {a : α}, as[j]? = some a → ∃ b, bs[j]? = some b ∧ R a b
  | _, _, .nil, _, _, ha => by simp at ha
  | _, _, .cons hr _, 0, _, ha => by simp at ha; subst ha; exact ⟨_, rfl, hr⟩
  | _, _, .cons _ hrs, j + 1, _, ha => by simpa using forall2_getElem?_left hrs (j := j) (by simpa using ha)

/-- **`GlobalsLive4` gives `GlobalsInv`** at the same state (`CorrWith`'s globals: global `i` of `q`
is global `i` of `m`, of the same name). -/
theorem globalsInv_of_globalsLive4 {ws : List FnWit} {q : mcfg dtyp} {m : Module} {μ : MemMap}
    {genv : rmap dvalue} {s : St} (hC : CorrWith ws q m)
    (h : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s) : GlobalsInv μ q genv s := by
  intro i g hi
  obtain ⟨gl, hgl, hrel⟩ := forall2_getElem?_left hC.globals hi
  rw [Array.getElem?_toList] at hgl
  obtain ⟨pv, pl, hf, ha, hp, -⟩ := h i gl hgl
  refine ⟨pv, pl, ?_, ha, hp⟩
  rw [hrel.1]; exact hf

/-- **From `R_F4`'s invariant to the code step's** (`WalkSideF4.instrLive4_of_liveF4`, which imports
this file). -/
theorem localsLive4_of_liveF4 {μ : MemMap} {ex : Option local_id} {x : VPos} {ρ : Env}
    {mem : Mem} (h : LiveF4 μ ex x ρ mem) :
    Equiv.Sim.LocalsLive4.LocalsLive4 μ mem ex (locals x.st) ρ := by
  obtain ⟨⟨h0, h4, h1, -⟩, -, -, hAO, -⟩ := h
  refine ⟨fun i v hv hex p hp => ?_, h4⟩
  have hpm := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hp
  rcases h0 i v hv p hpm with ⟨aid, ha⟩ | ha
  · obtain ⟨addr, pr⟩ := p
    simp only at ha
    subst ha
    have haid := Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs (p := (addr, some [aid])) rfl hpm
    rcases h1 i v hv aid haid with hG | ⟨b, r, k, fam, hb, hk, hkind, hpad⟩ |
        ⟨le, b, k, -, hb, hk, hl, hh, -, hs, hfr, hpad⟩
    · obtain ⟨b, r, k, hb, hk, hgc⟩ := hG
      obtain ⟨b', r', k', hb', hk', hl, hh, hpad⟩ := hAO i v hv hex aid haid ⟨b, r, k, hb, hk, hgc⟩
      rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
      exact .inr (.inr (.inl ⟨addr, aid, b, r, k, rfl, hb, hk, hgc, hl, hh, hpad⟩))
    · exact .inr (.inl ⟨addr, aid, b, r, k, fam, rfl, hb, hk, hkind, hpad.1⟩)
    · exact .inl ⟨addr, aid, b, le.base, k, rfl, hb, hk, hs, hl, hh, hfr, hpad⟩
  · exact .inr (.inr (.inr ha))

section ArgLogG
open Equiv.Whole.RelF3 (dvPtrs dvAids PtrOrigin)

/-- A module global's genv pointer has a `logG` entry (`GlueF4.globalLogE`). -/
theorem logG_global {q : mcfg dtyp} {x : VPos} {g : global_id} {pv : Equiv.Bridge.VPtr} {aid : N}
    (hg : g ∈ Equiv.Corr.globNamesD q)
    (hv : Maps.lookup g (globals x.st) = some (DVALUE_Base (DVALUE_Pointer pv)))
    (ha : aid ∈ dvAids (DVALUE_Base (DVALUE_Pointer pv))) :
    (GlueF4.logG q x aid).isSome = true := by
  obtain ⟨gl, hgl, rfl⟩ := List.mem_map.1 hg
  obtain ⟨a, o⟩ := pv
  have hpa : o = some [aid] := by
    simp only [dvAids, Equiv.Bridge.VPtr.aid?] at ha
    split at ha <;> simp_all
  subst hpa
  have hs : (GlueF4.globalLogE q x aid).isSome = true := by
    rw [GlueF4.globalLogE, List.isSome_findSome?, List.any_eq_true]
    exact ⟨gl, hgl, by simp [hv, Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?]⟩
  simp only [GlueF4.logG]
  cases x.log aid <;> simp [hs]

/-- An F3 atom whose value is a pointer got it from `null` or a local it mentions (`PtrOrigin`). -/
theorem ptrOrigin_atomVal3_ptr (l : Vellvm.Semantics.Handlers.local_env) (t : Option dtyp) (e : exp dtyp)
    (a : Equiv.Bridge.VPtr) (h : Equiv.Sim.InstrF3.atomVal3 l t e = some (Equiv.Ops.vptr a)) :
    PtrOrigin l e (Equiv.Ops.vptr a) := by
  cases e with
  | EXP_Null =>
    simp only [Equiv.Sim.InstrF3.atomVal3, Option.some.injEq] at h
    intro p hp; simp only [Equiv.Ops.vptr, dvPtrs, List.mem_singleton] at hp h; subst hp
    injection h with h; injection h with h; rw [← h]; exact .inl rfl
  | EXP_Struct es =>
    simp only [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, Option.map_eq_some_iff] at h
    obtain ⟨vs, -, h⟩ := h
    unfold canonicalize_agg at h; split at h <;> (try split at h) <;> simp_all
  | EXP_Array es =>
    simp only [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, Option.map_eq_some_iff] at h
    obtain ⟨vs, -, h⟩ := h
    unfold canonicalize_agg at h; split at h <;> (try split at h) <;> simp_all
  | EXP_Vector es =>
    simp only [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, Option.map_eq_some_iff] at h
    obtain ⟨vs, -, h⟩ := h
    unfold canonicalize_agg at h; split at h <;> (try split at h) <;> simp_all
  | EXP_Cstring es =>
    simp only [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, Option.map_eq_some_iff] at h
    obtain ⟨vs, -, h⟩ := h
    cases h
  | _ =>
    exact RelF3.ptrOrigin_atomVal2 l t _ _ (by simpa [Equiv.Sim.InstrF3.atomVal3] using h)
      (fun fs => ⟨nofun, nofun, nofun, nofun⟩)


/-- **A call argument's aids are in `logG`** (`LocalsInLogG` at a callee's entry):
an argument with source `ArgSrc4` (a caller's local other than `argv`, an address that is `null`, poison
or a local's pointer, or an F2 constant) or `@g` carries only aids of the caller's `logG`. -/
theorem argLogG_of_src {μ : MemMap} {q : mcfg dtyp} {x : VPos} {ex : Option local_id}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {mem : Mem} {ρ : Env}
    {dt : dtyp} {e : exp dtyp} {dv : dvalue} {w : Val}
    (hLG : LocalsInLogG q x ex) (hglx : globals x.st = genv)
    (hgp : ∀ g, e = EXP_Ident (ID_Global g) →
      g ∈ Equiv.Corr.globNamesD q ∧ ∃ pv, Maps.lookup g genv = some (DVALUE_Base (DVALUE_Pointer pv)))
    (hxm : ∀ y, ex = some y → Equiv.Corr.mentionsD y e = false)
    (hv : Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) genv (some dt) e = some dv)
    (hS : Equiv.Sim.CallF4.ArgSrc4 μ mem (locals x.st) ρ dt e dv w) (hV : ValRel μ.ι dt dv w) :
    ∀ aid ∈ dvAids dv, (GlueF4.logG q x aid).isSome = true := by
  intro aid ha
  by_cases hg : ∃ g, e = EXP_Ident (ID_Global g)
  · obtain ⟨g, rfl⟩ := hg
    obtain ⟨hgm, pv, hlk⟩ := hgp g rfl
    simp only [Equiv.Sim.LocalsLive4.atomVal4, hlk, Option.some.injEq] at hv
    subst hv
    exact logG_global hgm (by rw [hglx]; exact hlk) ha
  · have hng : Equiv.Sim.LocalsLive4.isGlobalD e = false := by
      cases e <;> try rfl
      rename_i i; cases i <;> first | rfl | exact absurd ⟨_, rfl⟩ hg
    rw [Equiv.Sim.CallF4.atomVal4_of_not_global _ _ _ hng] at hv
    rcases hS with ⟨i, he, hi, -⟩ | ⟨q', rfl, hc, -⟩ | ht
    · exact hLG i dv hi (fun h => by have := hxm i h; subst he; simp [Equiv.Corr.mentionsD] at this) aid ha
    · rcases hc with ⟨rfl, -⟩ | ⟨addr, rfl, -⟩ | ⟨addr, aid', b, base, rfl, -, -, -⟩
      · simp [dvAids] at ha
      · simp [dvAids, Equiv.Bridge.VPtr.aid?] at ha
      · obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
        rcases ptrOrigin_atomVal3_ptr _ _ _ _ hv p hp with h | ⟨y, v', hy, hl, hp'⟩
        · rw [hpa] at h; cases h
        · refine hLG y v' hl (fun hey => ?_) aid
            (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp')
          rw [hxm y hey] at hy; cases hy
    · simp only [Equiv.Corr.tatomD2, Bool.and_eq_true] at ht
      obtain ⟨hp, -⟩ := Equiv.Whole.RelF3.plain_of_tyD2 hV ht.1
      rw [Equiv.Whole.RelF3.dvAids_nil_of_dvPtrs (by simp [hp])] at ha
      cases ha

end ArgLogG

/-- **One argument's liveness, F4** (`ArgsLiveF4`'s three clauses at one argument): an argument whose
source is a caller's local (not `argv`), an address (`AddrCase4`: poison, `null`, or a live stack,
heap or global pointer) or an F2 constant (`ArgSrc4`) has the liveness `ArgsLiveF4` asks of it,
from the caller's `LiveF4`. -/
theorem argLive4_of_src {μ : MemMap} {ex : Option local_id} {x : VPos} {ρ : Env} {mem : Mem}
    (hLv : LiveF4 μ ex x ρ mem) {l : Vellvm.Semantics.Handlers.local_env} (hl : locals x.st = l)
    {dt : dtyp} {e : exp dtyp} {dv : dvalue} {w : Val}
    (hS : Equiv.Sim.CallF4.ArgSrc4 μ mem l ρ dt e dv w) (hV : ValRel μ.ι dt dv w)
    (hxa : Equiv.Sim.InstrF3.NotArgv ex e) :
    (∀ p ∈ RelF3.dvPtrs dv, (∃ aid, p.2 = some [aid]) ∨ p.2 = some []) ∧ RelF3.valNoprov w = false ∧
    ∀ aid ∈ RelF3.dvAids dv,
      (GlobalConstAid μ mem aid → ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧
        k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ.pad b o = false) ∧
      (GlobalConstAid μ mem aid ∨ HeapAid μ x mem aid ∨
      ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
        k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧
        (∃ fr ∈ mem.frames, b ∈ fr.blks) ∧ ∀ o, μ.pad b o = false) := by
  subst hl
  obtain ⟨⟨h0, h4, h1, -⟩, -, -, hAO, -, -⟩ := hLv
  rcases hS with ⟨i, he, hi, hw⟩ | hc | ht
  · have hex : ex ≠ some i := fun h => hxa i h he
    exact ⟨h0 i dv hi, h4 w hw, fun aid ha => ⟨hAO i dv hi hex aid ha, h1 i dv hi aid ha⟩⟩
  · obtain ⟨q, rfl, hc, hgp⟩ := hc
    unfold Equiv.Sim.InstrF4Mem.AddrCase4 at hc
    rcases hc with ⟨hd, hq⟩ | ⟨addr, hd, hq⟩ | ⟨addr, aid, b, base, hd, hb, hq, -⟩
    · subst_vars
      exact ⟨by simp [RelF3.dvPtrs], rfl, by simp [RelF3.dvAids]⟩
    · subst_vars
      exact ⟨by simp [RelF3.dvPtrs, Equiv.Ops.vptr], rfl,
        by simp [RelF3.dvAids, Equiv.Ops.vptr, Equiv.Bridge.VPtr.aid?]⟩
    · subst_vars
      refine ⟨by simp [RelF3.dvPtrs, Equiv.Ops.vptr], rfl, fun aid' ha => ?_⟩
      have : aid' = aid := by
        simpa [RelF3.dvAids, Equiv.Ops.vptr, Equiv.Bridge.VPtr.aid?] using ha
      subst this
      -- an address argument with an allocation's provenance is `@g` (`ArgSrc4`'s global clause)
      obtain ⟨a0, aid0, b0, base0, k, heq, hb0, hk, hgc, hlive, hhid, hpad⟩ := hgp addr aid' rfl
      simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨fun _ => ⟨b0, base0, k, hb0, hk, hlive, hhid, hpad⟩, .inl ⟨b0, base0, k, hb0, hk, hgc⟩⟩
  · have ht' := ht
    simp only [Equiv.Corr.tatomD2, Bool.and_eq_true] at ht'
    obtain ⟨hp, hn⟩ := Equiv.Whole.RelF3.plain_of_tyD2 hV ht'.1
    have hp' : ∀ p ∈ RelF3.dvPtrs dv, p.2 = some [] := by simp [hp]
    refine ⟨by simp [hp], hn, fun aid ha => ?_⟩
    rw [Equiv.Whole.RelF3.dvAids_nil_of_dvPtrs hp'] at ha
    cases ha

/-! ### `GlobalOpd` at a call's arguments

`RelF4Walk.globalOpd_of_mem`, here under its own names, so that
`call_step4_def`/`call_step4_putchar`/`call_step4_puts` (which `RelF4Walk` imports) can use
it: an `@g` with `g` among the module's global names is related at `ptr` only to the global
variable's address, since names are unique across globals, declarations and definitions
(`CorrWith`'s `Nodup` conjunct). -/

theorem forall2_left_call {α β} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Equiv.Corr.Forall2 R as bs) {a : α} (ha : a ∈ as) : ∃ b ∈ bs, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hr⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- **`@g` of a global name is a global variable's address** (`GlobalOpd`). -/
theorem globalOpd_of_globName {ws : List FnWit} {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hC : CorrWith ws q m) {g : raw_id} (hs : g ∈ Equiv.Corr.globNamesD q) :
    Equiv.Sim.InstrF4Mem.GlobalOpd m (EXP_Ident (ID_Global g)) := by
  intro _ c hc
  simp only [Equiv.Corr.globNamesD, List.mem_map] at hs
  obtain ⟨vg, hvg, hid⟩ := hs
  obtain ⟨gl, hgl, hr⟩ := forall2_left_call hC.globals hvg
  have hgn := hr.1; rw [hid] at hgn; subst hgn
  have hs' : string.ofString gl.name = string.ofString gl.name := rfl
  have hnd := hC.2.2.2.2.2.2.1
  have hgm : gl.name ∈ m.globals.toList.map (·.name) := List.mem_map.2 ⟨gl, hgl, rfl⟩
  cases hc with
  | global _ _ => exact ⟨_, rfl⟩
  | @func _ f fn hf hn =>
    have heq : fn.name = gl.name := Equiv.Corr.ofString_inj (hn.trans hs'.symm)
    have hfm : fn.name ∈ m.funcs.toList.map (·.name) :=
      List.mem_map.2 ⟨fn, Array.mem_toList_iff.2 (Array.mem_of_getElem? hf), rfl⟩
    rw [heq] at hfm
    rw [List.nodup_append] at hnd
    exact absurd rfl (hnd.2.2 _ (List.mem_append_left _ hgm) _ hfm)
  | @decl _ d dc hd hn _ =>
    have heq : dc.name = gl.name := Equiv.Corr.ofString_inj (hn.trans hs'.symm)
    have hdm : dc.name ∈ m.decls.toList.map (·.name) :=
      List.mem_map.2 ⟨dc, Array.mem_toList_iff.2 (Array.mem_of_getElem? hd), rfl⟩
    rw [heq] at hdm
    rw [List.nodup_append, List.nodup_append] at hnd
    exact absurd rfl (hnd.1.2.2 _ hgm _ hdm)

/-- **A typed F4 atom satisfies `GlobalOpd`**: an `@g` atom names a global of the module
(`atomD4`), and any other atom is not a global name. -/
theorem globalOpd_of_tatomD4 {ws : List FnWit} {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hC : CorrWith ws q m) {a : dtyp × exp dtyp}
    (ha : Equiv.Corr.tatomD4 (Equiv.Corr.globNamesD q) a = true) :
    Equiv.Sim.InstrF4Mem.GlobalOpd m a.2 := by
  obtain ⟨t, e⟩ := a
  cases e
  case EXP_Ident i =>
    cases i
    case ID_Global g =>
      have hg : Equiv.Corr.tyD3 t = true ∧ g ∈ Equiv.Corr.globNamesD q := by
        simpa [Equiv.Corr.tatomD4, Equiv.Corr.atomD4] using ha
      exact globalOpd_of_globName hC hg.2
    all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
  all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h

/-- **`GlobalOpd` at every argument of an F4 direct call** (`callOkD4`'s typed F4 atoms). Closes
`GAP(globalopd)` of `call_step4_def`, `call_step4_putchar` and `call_step4_puts`. -/
theorem globalOpd_of_callOkD4 {ws : List FnWit} {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hC : CorrWith ws q m) {names libs : List function_id} {ha : Bool} {id : instr_id} {dt : dtyp}
    {f : function_id} {args : List ((dtyp × exp dtyp) × List param_attr)}
    {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)}
    (hok : Equiv.Corr.callOkD4 names libs (Equiv.Corr.globNamesD q) ha id
      (.INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs) = true) :
    ∀ p ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m p.1.2 := by
  intro p hp
  simp only [Equiv.Corr.callOkD4, Bool.and_eq_true, List.all_eq_true] at hok
  exact globalOpd_of_tatomD4 hC (hok.1.1.1.1.1.2 p hp).1

/-- `FixedKept` keeps a block's kind. -/
theorem kind_of_fixedKept {m1 m2 : Mem} (hFK : Equiv.Whole.GlueF3.FixedKept m1 m2) {b : BlockId}
    {k : BlockMeta} (hk : m1.meta? b = some k) : ∃ k', m2.meta? b = some k' ∧ k'.kind = k.kind := by
  obtain ⟨k', hk', hf⟩ := hFK b k hk
  exact ⟨k', hk', by have : k'.fixed.kind = k.fixed.kind := by rw [hf]
                     exact this⟩

/-- **`GlobalsLogInv` across `FixedKept`**: the globals' blocks keep their size and alignment. -/
theorem globalsLogInv_of_fixedKept {μ : MemMap} {q : mcfg dtyp} {genv : rmap dvalue} {m1 m2 : Mem}
    (hFK : Equiv.Whole.GlueF3.FixedKept m1 m2) (h : GlueF4.GlobalsLogInv μ q genv m1) :
    GlueF4.GlobalsLogInv μ q genv m2 := by
  obtain ⟨hL, hA, hI⟩ := h
  refine ⟨fun g hg pv hpv => ?_, hA, hI⟩
  obtain ⟨aid, b, k, ha, hb, hk, hs, hal, hks⟩ := hL g hg pv hpv
  obtain ⟨k', hk', hf⟩ := hFK b k hk
  refine ⟨aid, b, k', ha, hb, hk', hs, fun al h => ?_, ?_⟩
  · have : k'.fixed.align = k.fixed.align := by rw [hf]
    exact this ▸ hal al h
  · have : k'.fixed.size = k.fixed.size := by rw [hf]
    exact this.trans hks

/-- **A global's LLVM2Lean block has Vellvm's object size**: at a
state `s` of the segment that starts at `cl.s0`, the block `b` of global `g`'s allocation `aid`
has `k.size = μ.size aid`, Vellvm's `Store_size g_typ`. `GlobalsLogInv`'s `GlobalsLog` gives it at
`cl.s0.mem` (from `GlobalsNoTail` at the entry: no tail padding), and `FixedKept` keeps the
block's size. `call_step4_puts` uses it to show that a `puts` read past the global is UB on both
sides. -/
theorem globalSize_at {μ : MemMap} {q : mcfg dtyp} {genv : rmap dvalue} {m1 m2 : Mem}
    (hGLog : GlueF4.GlobalsLogInv μ q genv m1) (hFK : Equiv.Whole.GlueF3.FixedKept m1 m2)
    {g : global dtyp} (hg : g ∈ q.m_globals) {pv : Equiv.Bridge.VPtr}
    (hpv : RM.find g.g_ident genv = some (DVALUE_Base (DVALUE_Pointer pv)))
    {aid : N} {b : BlockId} {k : BlockMeta} (haid : Equiv.Bridge.VPtr.aid? pv = some aid)
    (hb : μ.ι.blockOf aid = some (b, pv.1)) (hk : m2.meta? b = some k) :
    k.size = μ.size aid := by
  obtain ⟨aid', b', k', ha', hb', hk', -, -, hks⟩ :=
    (globalsLogInv_of_fixedKept hFK hGLog).1 g hg pv hpv
  rw [haid] at ha'; cases ha'
  rw [hb] at hb'; cases hb'
  rw [hk] at hk'; cases hk'
  exact hks

/-- **`LiveF4` after the resume** (`RelF3Lock.liveF3_resume` for F4): the caller's locals and a
pointer-free result, at the map `μ' ≥ μ` and LLVM2Lean's memory after the callee's pop. Heap and
global/const allocations keep their kind (`FixedKept`); global/const blocks stay alive and
visible (`GlobsKept`). -/
theorem liveF4_resume {μ μ' : MemMap} {ex : Option local_id} {x x2 : VPos} {ρ : Env} {m1 m2 : Mem}
    {v : dvalue} {wr : Val}
    (hold : LiveF4 μ ex x ρ m1) (hle : μ.Le μ')
    (hlocs : ∀ i u, Maps.lookup i (locals x2.st) = some u →
      Maps.lookup i (locals x.st) = some u ∨ u = v)
    (hvp : RelF3.dvPtrs v = []) (hva : RelF3.dvAids v = []) (hw : RelF3.valNoprov wr = false)
    (hlog : Equiv.Whole.RunHypF3.LogExt x.log x2.log)
    (hSK : Equiv.Whole.GlueF3.StackKept m1 m2) (hFK : Equiv.Whole.GlueF3.FixedKept m1 m2)
    (hGK : Equiv.Whole.GlueF4.GlobsKept m1 m2) (hfr : m2.frames = m1.frames)
    (hLM : RelF3.LogMatch μ' x2 m2) (hSL : RelF3.StackLogged μ' x2 m2) (hAI : RelF3.AlignInv μ' x2 m2)
    (hPG : PadG μ' m2) (hHL : HeapLogged μ' x2 m2) :
    LiveF4 μ' ex x2 (ρ.push wr) m2 := by
  obtain ⟨⟨h0, h4, h1, -⟩, -, -, hAO, -, -⟩ := hold
  have hGC : ∀ aid, GlobalConstAid μ m1 aid → GlobalConstAid μ' m2 aid := by
    rintro aid ⟨b, r, k, hb, hk, hg⟩
    obtain ⟨k', hk', hkk⟩ := kind_of_fixedKept hFK hk
    exact ⟨b, r, k', hle.ι _ _ hb, hk', hkk ▸ hg⟩
  have hL1 : ∀ i u, Maps.lookup i (locals x.st) = some u → ∀ aid ∈ RelF3.dvAids u,
      GlobalConstAid μ' m2 aid ∨ HeapAid μ' x2 m2 aid ∨
      ∃ le b k, x2.log aid = some le ∧ μ'.ι.blockOf aid = some (b, le.base) ∧ m2.meta? b = some k ∧
        k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧
        (∃ fr ∈ m2.frames, b ∈ fr.blks) ∧ ∀ o, μ'.pad b o = false := by
    intro i u hu aid ha
    rcases h1 i u hu aid ha with hG | ⟨b, r, k, fam, hb, hk, hkind, hpad⟩ |
        ⟨le, b, k, hle', hb, hk, hl, hh, -, hs, ⟨fr, hfr1, hbf⟩, hpad⟩
    · exact .inl (hGC aid hG)
    · obtain ⟨k', hk', hkk⟩ := kind_of_fixedKept hFK hk
      obtain ⟨le, hle'⟩ := Option.isSome_iff_exists.1 hpad.2
      exact .inr (.inl ⟨b, r, k', fam, hle.ι _ _ hb, hk', hkk.trans hkind,
        fun o => by rw [hle.pad]; exact hpad.1 o, by rw [hlog _ _ hle']; rfl⟩)
    · obtain ⟨k', hk', hl', hh', hf⟩ := hSK fr hfr1 b hbf k hk hl hh hs
      have hs' : k'.kind = .stack := by
        have : k'.fixed.kind = k.fixed.kind := by rw [hf]
        exact this.trans hs
      refine .inr (.inr ⟨le, b, k', hlog _ _ hle', hle.ι _ _ hb, hk', hl', hh', ?_, hs',
        ⟨fr, hfr ▸ hfr1, hbf⟩, fun o => by rw [hle.pad]; exact hpad o⟩)
      simp [LLVM2Lean.IR.BlockMeta.readOnly, hs']
  refine ⟨⟨fun i u hu p hp => ?_, fun w' hw' => ?_, fun i u hu aid ha => ?_, hLM⟩, hSL, hHL, ?_, hPG, hAI⟩
  · rcases hlocs i u hu with h | rfl
    · exact h0 i u h p hp
    · rw [hvp] at hp; cases hp
  · rcases Array.mem_push.1 (Array.mem_toList_iff.1 hw') with h | rfl
    · exact h4 w' (Array.mem_toList_iff.2 h)
    · exact hw
  · rcases hlocs i u hu with h | rfl
    · exact hL1 i u h aid ha
    · rw [hva] at ha; cases ha
  · intro i u hu hex aid ha hG2
    rcases hlocs i u hu with h | rfl
    · obtain ⟨b2, r2, k2, hb2, hk2, hg2⟩ := hG2
      rcases h1 i u h aid ha with hG | ⟨b, r, k, fam, hb, hk, hkind, -⟩ |
          ⟨le, b, k, -, hb, hk, -, -, -, hs, -, -⟩
      · obtain ⟨b, r, k, hb, hk, hl, hh, hpad⟩ := hAO i u h hex aid ha hG
        obtain ⟨b0, r0, k0, hb0, hk0, hg0⟩ := hG
        rw [hb] at hb0; cases hb0; rw [hk] at hk0; cases hk0
        obtain ⟨k', hk', -, hl', hh'⟩ := hGK b k hk hg0 hl hh
        exact ⟨b, r, k', hle.ι _ _ hb, hk', hl', hh', fun o => by rw [hle.pad]; exact hpad o⟩
      · exfalso
        obtain ⟨k', hk', hkk⟩ := kind_of_fixedKept hFK hk
        rw [hle.ι _ _ hb] at hb2; cases hb2; rw [hk'] at hk2; cases hk2
        rcases hg2 with e | e <;> rw [hkk, hkind] at e <;> cases e
      · exfalso
        obtain ⟨k', hk', hkk⟩ := kind_of_fixedKept hFK hk
        rw [hle.ι _ _ hb] at hb2; cases hb2; rw [hk'] at hk2; cases hk2
        rcases hg2 with e | e <;> rw [hkk, hs] at e <;> cases e
    · rw [hva] at ha; cases ha

/-- **`GlobalsLive4` after the resume**: the address table is LLVM2Lean's `initModule`'s, global
blocks keep their kind (`FixedKept`) and stay alive and visible (`GlobsKept`). -/
theorem globalsLive4_resume {μ μ' : MemMap} {m : Module} {genv : rmap dvalue} {s s2 : St}
    (h : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s) (hle : μ.Le μ')
    (hFK : Equiv.Whole.GlueF3.FixedKept s.mem s2.mem) (hGK : Equiv.Whole.GlueF4.GlobsKept s.mem s2.mem)
    (ha : s2.addrs.globals = s.addrs.globals) : Equiv.Sim.LocalsLive4.GlobalsLive4 μ' m genv s2 := by
  intro g gl hg
  obtain ⟨pv, pl, hv, hl, hr, hG⟩ := h g gl hg
  refine ⟨pv, pl, hv, ha ▸ hl, ?_, ?_⟩
  · cases hr with
    | alloc a aid b base hb => exact .alloc a aid b base (hle.ι _ _ hb)
    | nullBlock a => exact .nullBlock a
    | nullBlockWild a => exact .nullBlockWild a
  · obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hs, hl', hh, hp⟩ := hG
    obtain ⟨k', hk', hkk⟩ := kind_of_fixedKept hFK hk
    obtain ⟨k'', hk'', -, hl'', hh''⟩ := hGK b k hk hs hl' hh
    rw [hk'] at hk''; cases hk''
    exact ⟨addr, aid, b, base, k', rfl, hle.ι _ _ hb, hk', hkk ▸ hs, hl'', hh'',
      fun o => by rw [hle.pad]; exact hp o⟩

theorem idxOf?_append_ne {sc : Equiv.Corr.Scope} {a b : Option local_id} (h : a ≠ b) :
    (sc ++ [a]).idxOf? b = sc.idxOf? b := by
  induction sc with
  | nil => simp [List.idxOf?_cons, h]
  | cons c sc ih => simp [List.idxOf?_cons, ih]

/-- A memory whose every block keeps its fixed record has at least as many blocks. -/
theorem blocks_le_of_fixedKept {m m' : LLVM2Lean.IR.Mem} (h : Equiv.Whole.GlueF3.FixedKept m m') :
    m.blocks.size ≤ m'.blocks.size := by
  rcases Nat.eq_zero_or_pos m.blocks.size with h0 | hp
  · rw [h0]; exact Nat.zero_le _
  · have hlt : m.blocks.size - 1 < m.blocks.size := Nat.sub_lt hp Nat.one_pos
    have hk : m.meta? (m.blocks.size - 1) = some m.blocks[m.blocks.size - 1] := by
      simp [LLVM2Lean.IR.Mem.meta?, hlt]
    obtain ⟨k', hk', -⟩ := h _ _ hk
    exact Nat.le_of_pred_lt (LLVM2Lean.IR.Mem.meta?_lt hk')

/-- **`ActsF4` across a call that returns** (the resume of `call_step4_def`): the callee restores
the caller's activations (`FrameBack`'s `acts`) and keeps every block (`FixedKept`). -/
theorem actsF4_resume {s s' : St} (h : ActsF4 s) (ha : s'.acts = s.acts)
    (hk : Equiv.Whole.GlueF3.FixedKept s.mem s'.mem) : ActsF4 s' :=
  ⟨by rw [ha]; exact h.1, (haveI : Who := Who.main; Equiv.Ops.HeapSite.liveMarks_mono h.2 ha (blocks_le_of_fixedKept hk))⟩

theorem rootsF4_resume {μ μ' : MemMap} {d : VDef} {sc : Equiv.Corr.Scope} {st : FusedS} {ρ : Env}
    {s s' : St} {id : instr_id} {v : dvalue} {w : Val}
    (h : RootsF4 μ d sc (locals st) ρ s)
    (hv : ∀ a, v ≠ DVALUE_Base (DVALUE_Pointer a)) (hw : (∀ q, w ≠ .ptr (.val q)) ∨ sc.length = ρ.size)
    (hle : μ.Le μ') (hk : Equiv.Whole.GlueF3.FixedKept s.mem s'.mem) (ha : s'.acts = s.acts) :
    RootsF4 μ' d (sc ++ [Equiv.Corr.slotOf id]) (locals (Equiv.Sim.Call.callWrite id v st))
      (ρ.push w) s' := by
  intro y hy v' q' hv' hq'
  have hnew : ∀ x, id = .IId x → y ≠ x := by
    intro x hid hyx
    subst hid; subst hyx
    simp only [Equiv.Whole.RelF1.locals_callWrite, lvF4, Equiv.Sim.RMLaw.lookup_add] at hv'
    split at hv'
    · rename_i a he
      cases he; exact hv a rfl
    · cases hv'
  have hlv : lvF4 (locals st) y = some v' := by
    rw [Equiv.Whole.RelF1.locals_callWrite] at hv'
    cases id with
    | IId x =>
      simp only [lvF4, Equiv.Sim.RMLaw.lookup_add] at hv'
      rw [if_neg (fun e => hnew x rfl e.symm)] at hv'
      exact hv'
    | IVoid _ => exact hv'
  have hne : Equiv.Corr.slotOf id ≠ some y := by
    cases id with
    | IId x => simp only [Equiv.Corr.slotOf, ne_eq, Option.some.injEq]; exact fun e => hnew x rfl e.symm
    | IVoid _ => simp [Equiv.Corr.slotOf]
  have hll : llF4 sc ρ y = some q' := by
    simp only [llF4, idxOf?_append_ne hne] at hq' ⊢
    cases hi : sc.idxOf? (some y) with
    | none => rw [hi] at hq'; cases hq'
    | some n =>
      rw [hi] at hq'
      dsimp only at hq' ⊢
      rw [Array.getElem?_push] at hq'
      split at hq'
      · rename_i q0 heq
        cases hq'
        split at heq
        · rename_i hn
          cases heq
          rcases hw with hw | hw
          · exact absurd rfl (hw _)
          · have := (List.idxOf?_eq_some_iff.1 hi).1; omega
        · rw [heq]
      · cases hq'
  obtain ⟨aid, h1, h2, h3, h4, ⟨⟨k, hk0, hkind⟩, hy⟩⟩ := h y hy v' q' hlv hll
  obtain ⟨k', hk', hkk⟩ := kind_of_fixedKept hk hk0
  exact ⟨aid, h1, hle.ι _ _ h2, h3, h4, ⟨⟨k', hk', hkk.trans hkind⟩, by rw [ha]; exact hy⟩⟩

/-- **No library call at a call of a defined function** (`VStep4`'s guard): the
callee `f` is not an intrinsic (`hni`) and, being a definition of `q`, is not declared
(`InF4D.nodup`), so the head is not a `libIO?` call either. -/
theorem noLibHead_call_def {q : mcfg dtyp} {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) {x : VPos} {id : instr_id} {dt : dtyp}
    {f : function_id} {args : List ((dtyp × exp dtyp) × List param_attr)}
    {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd}
    {rest' : code dtyp}
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD q) : GlueF4.NoLibHead q x := by
  intro i c hc
  rw [hcode] at hc; cases hc
  refine ⟨by simpa [GlueF4.libIntr?] using hni, ?_⟩
  cases f with
  | Name n =>
    have hN := (List.nodup_append.1 (Equiv.Corr.f4frD?_nodup hD)).1
    have hany : q.m_declarations.any (fun d => decide (dc_name d = Name n)) = false := by
      rw [List.any_eq_false]
      intro d hd h
      exact (List.nodup_append.1 hN).2.2 _ (List.mem_map.2 ⟨d, hd, rfl⟩) _ hf (by simpa using h)
    simp only [GlueF4.libIO?, hany, Bool.and_false]
  | Anon _ => rfl
  | Raw _ => rfl

section NoFragResume
open Equiv.Sim.InstrF4Mem (NoFrag4)
open Equiv.Sim.LocalsLive4 (LocalsLive4)
open Vellvm.Semantics.Handlers.Local

-- (so that call_step4_def's resume can use them)
/-- **Proved (ret pop)**: the caller's `NoFrag4` survives the
callee's run from `s1` (the call) to `s2` (the resume) given `StepF3G`'s resume premise
`keepG s1 s2` at F4 (`GlueF4.CalleeKeep4`: no new fragment byte, the globals' table kept) and the
caller's `LocalsLive4` at the call. No premise on newly mapped allocations is needed (contrast
`NoFrag4Call.noFrag4_resume`'s `hfresh`): every pointer leaf of a caller local other than `ex` is
`LivePtr4`, so its allocation is already mapped by `μ` (or its provenance is empty), and `μ.Le μ'`
keeps that block. The caller's locals are unchanged across the call (`retSt`). -/
theorem noFrag4_resume4 {μ μ' : MemMap} {s1 s2 : St} {ex : Option local_id} {l : local_env}
    {m : Mem} {ρ : Env} (hN : NoFrag4 μ s1 ex l) (hLL : LocalsLive4 μ m ex l ρ) (hle : μ.Le μ')
    (hK : GlueF4.CalleeKeep4 s1 s2) : NoFrag4 μ' s2 ex l := by
  intro b o q j as hf
  obtain ⟨hG, hL⟩ := hN b o q j as (hK.1 b o q j as hf)
  refine ⟨fun g pl hpl => hG g pl (hK.2.1 ▸ hpl), ?_⟩
  rintro x v hx hex p hp addr aid base rfl hab
  have hmapped : ∃ e, μ.ι.blockOf aid = some e := by
    rcases hLL.1 x v hx hex _ hp with
      ⟨a', aid', b', base', k, he, hb, -⟩ | ⟨a', aid', b', base', k, fam, he, hb, -⟩ |
      ⟨a', aid', b', base', k, he, hb, -⟩ | he
    · cases he; exact ⟨_, hb⟩
    · cases he; exact ⟨_, hb⟩
    · cases he; exact ⟨_, hb⟩
    · cases he
  obtain ⟨e, he⟩ := hmapped
  have he' := hle.ι aid e he
  rw [hab] at he'
  cases he'
  exact hL x v hx hex _ hp addr aid base rfl he

/-- **The resume in `call_step4_def`'s shape**: the caller's locals after the resume
`L'` are the call's locals `L` or the result `v` (`callWrite id v (retSt …)`), and `v` is
pointer-free (`RelF3.plain_of_ret3`'s `dvPtrs v = []`). `noFrag4_resume4` plus the result's leaf. -/
theorem noFrag4_resume4_of {μ μ' : MemMap} {s1 s2 : St} {ex : Option local_id} {L L' : local_env}
    {m : Mem} {ρ : Env} {v : dvalue} (hN : NoFrag4 μ s1 ex L) (hLL : LocalsLive4 μ m ex L ρ)
    (hle : μ.Le μ') (hK : GlueF4.CalleeKeep4 s1 s2) (hv : Equiv.Whole.RelF3.dvPtrs v = [])
    (hu : ∀ i u, Maps.lookup i L' = some u → Maps.lookup i L = some u ∨ u = v) :
    NoFrag4 μ' s2 ex L' := by
  have h := noFrag4_resume4 hN hLL hle hK
  intro b o q j as hf
  obtain ⟨hG, hL⟩ := h b o q j as hf
  refine ⟨hG, fun x u hx hex p hp => ?_⟩
  rcases hu x u hx with hx' | rfl
  · exact hL x u hx' hex p hp
  · have := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hp
    rw [hv] at this
    cases this

end NoFragResume

/-- `call_step4_def_gen` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `call_step4_def_gen` is the case `sigL4a?_of_sigL4?`. -/
theorem call_step4_def_gen_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {Ss S1 : VPos → VPos → Prop} (hSs : ∀ {a b : VPos}, GlueF4.VStep4 q F a b → Ss a b)
    (hS1 : ∀ {a b : VPos}, GlueF4.VStep4 q F a b → S1 a b)
    (hSg : ∀ {a b : VPos}, Ss a b → b.st.2.2 = a.st.2.2)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD q) :
    Equiv.Whole.GlueF3.StepF3G Ss S1 F m o (R_F4 q ws m F genv o) μ x cv cl (GlueF4.declFix m)
      GlueF4.CalleeKeep4Os (GlueF4.HeapRetLog4 q F) := by
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRt0, hAc0, hLGx, hCG⟩, hos⟩ := hM
  have hRoots := And.intro hRt0 (And.intro hAc0 hAd)
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest' :=
    hpcode.symm.trans hcode
  subst hrest
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hfn
    exact hW
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hw0 := hfacts.insts
  have hCR0 := hCR
  cases hCR0 with
  | @cons _ _ _ _ _ ic isr2 hI _ hCR2 =>
  rw [hins] at hw0
  obtain ⟨-, hw1⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  obtain ⟨hwc, -⟩ := wfList_cons hw1
  have hI0 := hI
  cases hI0 with
  | @call _ _ _ _ _ _ _ c hCRel =>
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := Equiv.Corr.callOkD4_of_f4frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩
  -- the call at the masked scope: its arguments mention no dead local (`noDead_of_f4frD`)
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 q d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.noDead_of_f4frD hD hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hIm : Equiv.Corr.InstRel m (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre)) id
      (.INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs) md (.call c) :=
    .call (callRel_mask hnmD hCRel)
  have hxa : ∀ p ∈ args, Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) p.1.2 := by
    intro p hp y hy
    have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 p hp)
  have hpo : ∀ p ∈ args, Equiv.Corr.opdPtrOkD p.1 = true := by
    intro p hp
    have h := Equiv.Corr.ptrConstOkD_of_f4frD hD hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.all_eq_true, List.mem_map] at h2
    exact h2 _ ⟨p, hp, rfl⟩
  -- `GlobalOpd m` at the arguments: `callOkD4`'s typed F4 atoms
  have hgo : ∀ p ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m p.1.2 := globalOpd_of_callOkD4 hC hcall
  have hLL : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := localsLive4_of_liveF4 hInv.1
    rwa [hpst] at this
  obtain ⟨sN, g, fng, dvs, vsL, post, hfe, hobs, hcal, hg, hnm, htyr, hnmt, htha, hdvs, hdl, hwl, hfty,
    hpar, hva, hpw, hCF, hVev, hVpost, hLnt, hLt⟩ :=
    Equiv.Sim.CallF4.call_sim4 (o := o) hE hLL hGL hMF.inv.wf.nonnull hIm hcall hpo hgo hxa hwc
      (hM_of_InF4L_a hL) (hnd_of_defName hC hD hf) hni
  injection hfe with hfe; injection hfe with hfe
  subst hfe; subst hobs
  obtain ⟨dfg, wg, fv, hdg, hwg, hFRg, hdgm, hnmg, hfv, hlk, hccv, hpa1, hpa2, hfa, hargl, hb0⟩ :=
    Equiv.Whole.CallGlue.callee_defn hC hT hg (inF4D_hA hD)
  obtain ⟨-, -, -, -, -, -, hchk⟩ := Equiv.Whole.CallGlue.callee_of_site hC hT hg hnm (hnm ▸ hfv)
  obtain ⟨-, -, -, -, -, hAR, -, hccs, -⟩ := hCRel
  have hcl_len : c.args.length = args.length := Equiv.Whole.RelF1.argsRel_len hAR
  have hca_len : (Equiv.Sim.Call.callArgs args dvs).length = args.length := by
    simp [Equiv.Sim.Call.callArgs, hdl]
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  obtain ⟨-, -, -, -, -, hWg⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  obtain ⟨bg, hbg⟩ := Equiv.Whole.RelInit.entry_exists hWg
  obtain ⟨b0, hb0'⟩ := hb0 bg hbg
  -- (tail-hide): a `tail` call is only in a function without `alloca` (`callOkD4`'s `ANN_tail`)
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := htha ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hR
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact hFL.2.2.2.2.2.2 cl.fn hfn hhl
  -- LLVM2Lean: the call step, `tail` or not, under the oracle `declFix m X`
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m X cl.f cl.fn lb ρ
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) (.call c))).run o s =
        Equiv.Sim.Call.thenK ((X ⟨.fn g, vsL, c.args.map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), Equiv.Sim.CallF3.PlainVS (o := o) s₂ w → FrameBack s s₂ →
        kL (.ret w) s₂ = (blockStep (instsB {} m X cl.f cl.fn lb b.term (ρ.push w) isr2)).run o s₂ := by
    intro X
    by_cases ht : c.tail = .tail
    · obtain ⟨kL, h1, h2⟩ := hLt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) (hcb_of_InF4L_a hL hfn)
      have hte := htfe ht
      rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty hte] at h1
      refine ⟨kL, h1, fun w s₂ hw hfb => ?_⟩
      obtain ⟨tf, tfs, htf, hte'⟩ := hte
      have ht2 : LLVM2Lean.IR.TopFrameEmpty s₂.mem := ⟨tf, tfs, hfb.2.2.2.trans htf, hte'⟩
      have h3 := h2 w s₂
      rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty ht2] at h3
      exact h3 hw
    · obtain ⟨kL, h1, h2⟩ := hLnt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2)
      exact ⟨kL, h1, fun w s₂ hw _ => h2 w s₂ hw⟩
  have hfv' : Maps.lookup (Name sN) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst, ← hnm]; exact hfv
  -- the run machine's call step
  have hstep : Equiv.Whole.RunHypF3.VStep q F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
    refine Equiv.Whole.RunHypF3.VStep.call x.top _ rest' x.callers x.st st x.log dt (anns_cconv anns) fv
      (Equiv.Sim.Call.callArgs args dvs) post dfg b0 hcode rfl ?_ hlk hdgm ?_ hb0'
    · intro T O r hr k
      rw [hpst]
      exact hVev r x.top.va k st fv rfl hgst hfv'
    · rw [hpst, hnmg]
      show RM.find _ (globals st) = _
      rw [hgst]; exact hfv
  refine (.inr (.inr (.inr (.inl ⟨dt, anns_cconv anns, fv, Equiv.Sim.Call.callArgs args dvs,
    fun y => ITree.bind (post y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term)),
    st, dfg, b0, g, fng, vsL, c.args.map (·.ty), s, μ,
    fun X => Classical.choose (hLc (GlueF4.declFix m X)), ?_, hlk, hchk, ?_, hpa1, hpa2, hfa, ?_, hb0', hg,
    ?_, ?_, ?_, ?_, ?_, Equiv.Bridge.MemMap.Le.refl μ, _, hSs ⟨.inl ⟨hstep, noLibHead_call_def hD hcode hni hf⟩,
      by rw [hpst]; rfl⟩, by simp,
    Equiv.Whole.RunHypF3.LogExt.refl _, ?_, ?_⟩))))
  · -- Vellvm up to the call event
    intro T O r hr k
    refine (hV r hr k).trans ?_
    rw [bind_bind, denote_code_cons, bind_bind]
    refine (hVev r cv.va _ st fv rfl hgst hfv').trans ?_
    simp only [bind_bind]
    exact TauTo.refl _
  · rw [hccs]; exact hccv
  · rw [hargl, hfty, hpar, List.length_map, hcl_len, hca_len]
  · -- `entryOKr`: inert attributes, the arity, no varargs
    have hsp := Equiv.Corr.inertAttrsL.meet_speculatable (inF4L_attrs_a hL hg)
    have hlen : vsL.length = fng.ty.params.length := by rw [hwl, hfty, hpar, List.length_map]
    simp [entryOKr, FnAttrs.unchecked, hsp, hlen, hfty ▸ hva]
  · exact Equiv.Whole.RelF3.rootsNeeded_F3 fng vsL (inF4L_attrs_a hL hg) (hM_of_InF4L_a hL g fng hg).1
  · -- `argsOKr`: every argument passes its (attribute-free) entry check in `s.mem`
    refine Equiv.Whole.RelF3.argsOKrP_aggP (hM_of_InF4L_a hL g fng hg).1 (fun v hv => ?_)
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    have hjc : j < c.args.length := hwl ▸ hj
    have hja : j < args.length := hcl_len ▸ hjc
    have hjd : j < dvs.length := hdl ▸ hja
    obtain ⟨hT, hV, -, -, -, hP, -⟩ := hpw j args[j] c.args[j] dvs[j] v (List.getElem?_eq_getElem hja)
      (List.getElem?_eq_getElem hjc) (List.getElem?_eq_getElem hjd) (hjv ▸ List.getElem?_eq_getElem hj)
    have hsc : Equiv.Corr.aggTyL c.args[j].ty = true := by
      have h := inF4L_params_a hL hg
      rw [hfty, hpar] at h
      exact List.all_eq_true.1 h _ (List.mem_map.2 ⟨_, List.getElem_mem hjc, rfl⟩)
    rcases Equiv.Whole.RelF3.agg_shape hsc hT hV hP with h | h
    · exact .inl h
    · exact .inr h.1
  · exact NorecOK.of_module (inF4L_norec_a hL) hFL.2.2.2.2.1
  · intro X
    rw [hrun]
    exact (Classical.choose_spec (hLc (GlueF4.declFix m X))).1
  · -- the callee's entry: `R_F4_callee_entry` at `μ`; each argument's liveness from its source
    -- (`ArgSrc4`: a caller's local, an address, or an F2 constant) and the caller's `LiveF4`
    have hsrc := Equiv.Whole.RelF3.callArgs_index (cas := c.args) (ws := vsL)
      (fun p dv w =>
        ((∀ p ∈ RelF3.dvPtrs dv, (∃ aid, p.2 = some [aid]) ∨ p.2 = some []) ∧ RelF3.valNoprov w = false ∧
        ∀ aid ∈ RelF3.dvAids dv,
          (GlobalConstAid μ s.mem aid → ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ s.mem.meta? b = some k ∧
            k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ.pad b o = false) ∧
          (GlobalConstAid μ s.mem aid ∨ HeapAid μ x s.mem aid ∨
          ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ s.mem.meta? b = some k ∧
            k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧
            (∃ fr ∈ s.mem.frames, b ∈ fr.blks) ∧ ∀ o, μ.pad b o = false)))
      hdl (by rw [hwl]) hcl_len (fun j p a dv w h1 h2 h3 h4 => by
        obtain ⟨-, hV', -, -, -, -, hS'⟩ := hpw j p a dv w h1 h2 h3 h4
        exact argLive4_of_src hInv.1 (by rw [hpst]) hS' hV' (hxa p (List.mem_of_getElem? h1)))
    refine R_F4_callee_entry q ws m F genv o μ hC hT hg hdg hb0' dt (hfty ▸ htyr) _ vsL ?_ st hgst s
      hFL.2.2.2.2.1 hMF (inF4L_attrs_a hL hg) hFL.2.2.2.2.2.1 (globalsInv_of_globalsLive4 hC hGL) ?_ hLib
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩
      rfl rfl hInv.1.1.2.2.2 ?_ hInv.1.2.1 hInv.1.2.2.1 ?_ hInv.1.2.2.2.2.1 hInv.1.2.2.2.2.2 hGL hPd ?_ ?_ hCG ?_ ?_ hInv.2.2.2.2.2 hos
    · refine ⟨by rw [hca_len, hwl, hcl_len], by rw [hwl, hfty, hpar, List.length_map], ?_⟩
      intro j a t v ha ht hv
      simp only [Equiv.Sim.Call.callArgs] at ha
      obtain ⟨ha1, ha2⟩ := List.getElem?_zip_eq_some.1 ha
      rw [List.getElem?_map] at ha1
      obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.1 ha1
      rw [hfty, hpar, List.getElem?_map] at ht
      obtain ⟨a', ha', hae⟩ := Option.map_eq_some_iff.1 ht
      have := (hpw j p a' a.2 v hp ha' ha2 hv); replace this := And.intro this.1 this.2.1
      rw [← hpe, ← hae]; exact this
    · -- `GlobalsLogInv` at the call's memory: the blocks' size and alignment are fixed (`FixedKept`)
      exact globalsLogInv_of_fixedKept hInv.2.2.1 hGLog
    · refine ⟨fun a ha => ?_, fun w hw => ?_, fun a ha => ?_⟩
      · obtain ⟨p, -, w, h, -⟩ := hsrc.1 a ha; exact h
      · obtain ⟨p, dv, -, h, -⟩ := hsrc.2 w hw; exact h
      · obtain ⟨p, -, w, -, -, h⟩ := hsrc.1 a ha; exact h
    · -- `ArgvOnly4` at the callee's entry: its locals are the arguments
      intro i v hv _ aid hai hgc
      obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ i v hv
      obtain ⟨p, -, w, -, -, h⟩ := hsrc.1 a ha
      exact (h aid hai).1 hgc
    · -- `LocalsInLogG` at the callee's entry: its locals are the arguments, each of whose aids is
      -- in `logG` (`argLogG_of_src`: a caller's local by the caller's `LocalsInLogG`, `@g` by
      -- `logG`'s globals overlay); `logG` is the caller's (`callSt` keeps globals and the log)
      obtain ⟨hLG0, -⟩ := hLGx x rfl
      have hL : GlueF4.logG q ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
          ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
          callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ = GlueF4.logG q x := by
        funext aid; simp only [GlueF4.logG, GlueF4.globalLogE, hpst]; rfl
      have hlg := Equiv.Whole.RelF3.callArgs_index (cas := c.args) (ws := vsL)
        (fun _ dv _ => ∀ aid ∈ RelF3.dvAids dv, (GlueF4.logG q x aid).isSome = true)
        hdl (by rw [hwl]) hcl_len (fun j p a dv w h1 h2 h3 h4 => by
          obtain ⟨-, hV', -, hv', -, -, hS'⟩ := hpw j p a dv w h1 h2 h3 h4
          have hpm := List.mem_of_getElem? h1
          refine argLogG_of_src (ex := Equiv.Corr.argvOf d) (genv := genv) (mem := s.mem) (ρ := ρ) hLG0
            (by rw [hpst]; exact hgst) (fun g hg => ?_) (fun y hy => ?_)
            (by rw [hpst]; exact hv') (by rw [hpst]; exact hS') hV'
          · have h := hcall
            simp only [Equiv.Corr.callOkD4, Bool.and_eq_true, List.all_eq_true] at h
            have ht := (h.1.1.1.1.1.2 p hpm).1
            obtain ⟨⟨t0, e0⟩, at0⟩ := p
            simp only at hg; subst hg
            simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at ht
            have hgm := Equiv.Sim.TermF4Edge.mem_of_atomD4_glob ht.2
            obtain ⟨pv, hlk, -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL hgm
            exact ⟨hgm, pv, hlk⟩
          · have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy
              hmem hci
            simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
            simpa using h0.2 p hpm)
      intro i v hv _ aid hai
      rw [hL]
      obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ i v hv
      obtain ⟨p, -, w, h⟩ := hlg.1 a ha
      exact h aid hai
    · -- `MemInLogG` at the callee's entry: `callSt` keeps Vellvm's byte map (`pushMS`, `allocaSt`)
      -- and the global environment, and the log is the caller's, so `logG` is the caller's
      obtain ⟨-, hMLG0⟩ := hLGx x rfl
      have hL : GlueF4.logG q ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
          ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
          callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ = GlueF4.logG q x := by
        funext aid; simp only [GlueF4.logG, GlueF4.globalLogE, hpst]; rfl
      intro a mb aid0 hr h0 aid ha
      rw [hL] at h0 ⊢
      exact hMLG0 a mb aid0 (by rw [hpst]; exact hr) h0 aid ha
    · -- `NoFrag4` at the callee's entry: the caller's (`InvF4`, read at `s` via `hAd`) and each
      -- argument's block (`NoFrag4Boundary.noFrag4_callEntry4`, from `args_sim4`'s premises)
      have hcall' := hcall
      simp only [Equiv.Corr.callOkD4, Bool.and_eq_true] at hcall'
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hFa⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hcall'
      have hFt : args.all (fun p => Equiv.Corr.tatomD4 (Equiv.Corr.globNamesD q) p.1 &&
          Equiv.Corr.opdPtrOkD p.1) = true := by
        rw [List.all_eq_true] at hFa ⊢
        intro p hp'
        have := hFa p hp'
        simp only [Bool.and_eq_true] at this ⊢
        exact ⟨this.1, hpo p hp'⟩
      obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hwc
      have hc : ∀ a ∈ c.args, Opd.check m _ a.val a.ty = .ok () := fun a ha =>
        hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
      have hN1 := hInv.2.2.2.1
      rw [hpst] at hN1
      have hN0 : Equiv.Sim.InstrF4Mem.NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
        intro b' o' q' j' as' h'
        obtain ⟨h1, h2⟩ := hN1 b' o' q' j' as' h'
        exact ⟨by rw [hAd]; exact h1, h2⟩
      exact Equiv.Whole.NoFrag4Boundary.noFrag4_callEntry4 hE hLL hGL hN0 (argsRel_mask hnmD hAR) hFt
        hgo hxa hc hdvs st dfg
    · -- `ActsF4` at the call's state: the caller's (`hRoots.2.1`)
      exact hRoots.2.1
  · -- the resume after the callee's `ret`
    intro μ' v wr st2 fm s2 y hle hv hSy hcy hcy0 hterm hfs hls hgl hfb hAF2 hMF2 hSK hFK hKp hlx hLM2 hSL2 hAI2 hKV2
    obtain ⟨ytop, ycs, yst, ylog⟩ := y
    simp only at hcy hcy0 hterm hlx hLM2 hSL2 hAI2
    subst hcy
    have hret : Equiv.Whole.RunHypF3.VStep q F ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩
        ⟨{ x.top with code := rest' }, x.callers,
          Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ := by
      refine Equiv.Whole.RunHypF3.VStep.ret ytop ⟨{ x.top with code := rest' }, post, st⟩ x.callers yst st2
        _ ylog v fm hcy0 hterm hfs ?_
      intro T O r hr k
      exact hVpost r k _ v
    have hfuel' : Equiv.Whole.RelF1.nCalls rest' < cl.fuel := by
      have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt (EXP_Ident (ID_Global (Name sN))) args anns [] md
      simp only [List.nil_append] at hfn
      omega
    -- the callee keeps every global/const block alive and visible, and the address table
    -- (`GlueF4.CalleeKeep4`, the resume's `keepG`)
    have hGK : Equiv.Whole.GlueF4.GlobsKept s.mem s2.mem ∧ s2.addrs.globals = s.addrs.globals :=
      ⟨hKp.1.2.2, hKp.1.2.1⟩
    have hgy : yst.2.2 = st.2.2 := hSg hSy
    refine ⟨_, hS1 ⟨.inl ⟨hret, fun i c hc => by simp only at hc; rw [hcy0] at hc; cases hc⟩,
      by cases id <;> exact hgl.trans hgy.symm⟩, rfl,
      Equiv.Whole.RunHypF3.LogExt.refl _, Equiv.Whole.RelF1.nCalls rest', hfuel', ?_,
      d, w, hH, globalsInv_mono hle hG, GlueF4.globalsLogInv_mono hle hGLog, hLib, Or.inr ?_⟩
    · -- `SegAt` after the resume
      refine ⟨hS.1, hS.2.1, fun r hr k => ?_⟩
      simp only [bind_bind]
      rw [hpt, ← hS.2.1]
      exact hVpost r _ _ v
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hR hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    refine ⟨lb, b, isp ++ [.call c], isr2, ρ.push wr, s2, ⟨vb, sc0,
      pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)], rest',
      Equiv.Sim.Call.callWrite id v (retSt st st2 fm),
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, ?_, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL hfb hAF2, ?_,
      globalsLive4_resume hGL hle hFK hGK.1 hGK.2, ?_, hle.pad.trans hPd, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun X => ?_, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_⟩, ?hos2⟩
    case hos2 =>
      -- the callee keeps the OS state unstarted (`CalleeKeep4Os`'s second part, `hKp`)
      exact hKp.2 hos
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · have hE' := Equiv.Whole.RelF3.envRel_mono hle.ι hE
      rw [Equiv.Whole.RelF1.locals_callWrite, locals_retSt]
      cases id with
      | IId x' =>
        have := EnvRel.mask (Equiv.Corr.deadF4 q d)
          (EnvRel.push hE' (not_mem_maskSc (hx x' rfl)) htyr hv)
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy] using this
      | IVoid n =>
        have := EnvRel.push_none (ι := μ'.ι) (t := c.fty.ret) (w := wr) hE'
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc] using this
    · intro T O r hr k
      simp only [bind_bind]
      exact hVpost r _ _ v
    · exact (Equiv.Whole.RelF1.framesV_resume (s0 := cv.s0) (st1 := st) ⟨hFV0, hgst, hgs0⟩ hgl id v).1
    · cases id <;> exact hMF2
    · -- the address table: the callee keeps it (`CalleeKeep4`'s `keepG`, `hKp.1.2.1`), and the caller's
      -- `s` has the segment entry
      exact hKp.1.2.1.trans hAd
    · -- `LiveF4` after the resume (the caller's locals and the result, at `μ'`)
      obtain ⟨hvp, hva', hwn⟩ := Equiv.Whole.RelF3.plain_of_ret3 htyr hv (hfty ▸ inF4L_ret_a hL hg)
      refine liveF4_resume hInv.1 hle ?_ hvp hva' hwn hlx hSK hFK hGK.1 hfb.2.2.2
        (fun aid le h => hLM2 aid le h) (fun aid b base k h1 h2 h3 => hSL2 aid b base k h1 h2 h3) hAI2
        hMF2.padG
        -- `HeapLogged` at the resume: `StepF3G`'s `logK` resume premise at F4 (`HeapRetLog4`'s
        -- first half)
        (fun aid b base k fam h1 h2 h3 => hKV2.1 aid b base k fam h1 h2 h3)
      intro i u hu
      simp only [Equiv.Whole.RelF1.locals_callWrite, locals_retSt] at hu
      rw [hpst]
      cases id with
      | IId x' =>
        simp only [Equiv.Sim.RMLaw.lookup_add] at hu
        split at hu
        · exact .inr (Option.some.inj hu).symm
        · exact .inl hu
      | IVoid _ => exact .inl hu
    · obtain ⟨⟨fr0, hfr0⟩, -⟩ := hFL
      refine Equiv.Whole.GlueF3.StackKept.trans hInv.2.1 hSK fun fr hfr bb hbb => ⟨fr, ?_, hbb⟩
      rw [hfr0]; exact List.mem_cons_of_mem _ hfr
    · exact Equiv.Whole.GlueF3.FixedKept.trans hInv.2.2.1 hFK
    · -- `NoFrag4` after the resume: `noFrag4_resume4_of`,
      -- from the caller's `NoFrag4` (`InvF4`), `LocalsLive4` at the call and `keepG` (`hKp`)
      have hN0 := hInv.2.2.2.1
      rw [hpst] at hN0
      have hK' : GlueF4.CalleeKeep4 (cl.s0.setMem s.mem) (cl.s0.setMem s2.mem) :=
        ⟨hKp.1.1, rfl, hKp.1.2.2⟩
      obtain ⟨hvp, -, -⟩ := Equiv.Whole.RelF3.plain_of_ret3 htyr hv (hfty ▸ inF4L_ret_a hL hg)
      refine noFrag4_resume4_of hN0 hLL hle hK' hvp ?_
      intro i u hu
      simp only [Equiv.Whole.RelF1.locals_callWrite, locals_retSt] at hu
      cases id with
      | IId x' =>
        simp only [Equiv.Sim.RMLaw.lookup_add] at hu
        split at hu
        · exact .inr (Option.some.inj hu).symm
        · exact .inl hu
      | IVoid _ => exact .inl hu
    · -- `CalleeKeep4` from the segment's start: the caller's part, then the callee's (`keepG`)
      obtain ⟨hf1, -, hg1⟩ := hInv.2.2.2.2.1
      exact ⟨fun bk o' q' j as h => hf1 bk o' q' j as (hKp.1.1 bk o' q' j as h), rfl,
        Equiv.Whole.GlueF4.GlobsKept.trans hg1 hKp.1.2.2⟩
    · -- `BlockSane4` after the callee's run: `logK`'s fourth part (`HeapRetLog4`),
      -- at `μ'` on the callee's memory after its pop
      exact hKV2.2.2.2
    · have hpl : Equiv.Sim.CallF3.PlainVS (o := o) s2 wr :=
        Equiv.Sim.CallF3.plainVS_of_plainV
          (Equiv.Whole.RelF3.plainV_of_ret3 htyr hv (hfty ▸ inF4L_ret_a hL hg))
      exact (Classical.choose_spec (hLc (GlueF4.declFix m X))).2 wr s2 hpl hfb
    · intro x2 hx2
      cases hx2
      exact ⟨hpc, rfl, hpt, rfl⟩
    · -- `RootsF4` after the resume: the caller's roots across the callee's run (`FixedKept` keeps
      -- each root block's kind, `FrameBack` the activations), the result slot a non-pointer
      -- (`plain_of_ret3`) or past every old slot; `ActsF4` likewise (`actsF4_resume`)
      obtain ⟨hvp, -, -⟩ := Equiv.Whole.RelF3.plain_of_ret3 htyr hv (hfty ▸ inF4L_ret_a hL hg)
      have e : sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)]) =
          (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := by
        simp [Equiv.Corr.codeSlots]
      rw [e]
      exact rootsF4_resume hRoots.1 (fun a ha => by rw [ha] at hvp; simp [RelF3.dvPtrs] at hvp)
        (.inr (by have := hE.1; simpa using this)) hle hFK hfb.2.1
    · exact actsF4_resume hRoots.2.1 hfb.2.1 hFK
    · -- `LocalsInLogG` after the resume: the caller's locals plus a pointer-free result, read over
      -- the callee's grown log (`hlx`) with the caller's globals (`hgl`), so `logG` only grows
      intro x2 hx2; cases hx2
      obtain ⟨hLG0, -⟩ := hLGx x rfl
      obtain ⟨-, hva', -⟩ := Equiv.Whole.RelF3.plain_of_ret3 htyr hv (hfty ▸ inF4L_ret_a hL hg)
      have hgl' : globals (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)) = globals x.st := by
        rw [hpst]; cases id <;> exact hgl
      have hLx : ∀ aid, (GlueF4.logG q x aid).isSome = true →
          (GlueF4.logG q ⟨{ x.top with code := rest' }, x.callers,
            Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ aid).isSome = true := by
        intro aid h
        simp only [GlueF4.logG, GlueF4.globalLogE] at h ⊢
        rw [hgl']
        cases hxl : x.log aid with
        | some le => rw [hlx aid le hxl]; rfl
        | none =>
          rw [hxl] at h
          cases hyl : ylog aid <;> simp_all
      refine ⟨fun i u hu hi aid ha => hLx aid ?_, ?_⟩
      · rw [Equiv.Whole.RelF1.locals_callWrite, locals_retSt] at hu
        cases id with
        | IId y =>
          simp only [Equiv.Sim.RMLaw.lookup_add] at hu
          split at hu
          · cases hu; rw [hva'] at ha; cases ha
          · exact hLG0 i u (by rw [hpst]; exact hu) hi aid ha
        | IVoid _ => exact hLG0 i u (by rw [hpst]; exact hu) hi aid ha
      · -- `MemInLogG` after the resume: Vellvm's memory is the callee's
        -- after its `ret` (`st2`, where `logK`'s `RetMemInLogG` half gives `MemInLogG`) with the frame
        -- freed (`read_free_frame_memory`: a read is `none` or `st2`'s); the log is `y`'s and the
        -- globals are `st2`'s (`globals_retSt`, `callWrite` writes a local)
        have hKV := hKV2.2.1 v st2 hterm
        have hgl2 : globals (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)) = globals st2 := by
          cases id <;> rfl
        intro a mb aid0 hr h0 aid ha
        have hr' : read_byte_raw_mem st2.1.state_memory_stack.Memory_stack_memory a =
            some (mb, some aid0) := by
          have hm2 : (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)).1 = (retSt st st2 fm).1 := by
            cases id <;> rfl
          rw [hm2] at hr
          simp only [retSt] at hr
          rw [Equiv.Bridge.read_free_frame_memory] at hr
          split at hr
          · cases hr
          · exact hr
        simp only [GlueF4.logG, GlueF4.globalLogE, hgl2] at h0 ⊢
        exact hKV a mb aid0 hr' h0 aid ha
    · -- `ConstGlobals` after the resume: the callee's `ret` gives it
      -- at `μ'` on `s2.mem` in the globals of the state `st2` its run ends in (`logK`'s
      -- `RetConstGlobals` third part), and those are the caller's (`hgl`, `hgst`)
      have hCG2 := hKV2.2.2.1 v st2 hterm
      have hg2 : globals st2 = genv := by
        have e : globals st2 = globals st := hgl
        rw [e, hgst]
      rw [hg2] at hCG2
      exact hCG2

/-- **(d) A call of a defined function, F4** (`RelF3Lock.call_step3` with `@g` arguments; named gap):
`StepF3G`'s alternative 4, through `R_F4_callee_entry`, and the resume after the callee's `ret`, or
UB, or excused. The callee `f` is a definition of `q` (`callOkD4`'s name clause, `call_step4`). -/
theorem call_step4_def_gen (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {Ss S1 : VPos → VPos → Prop} (hSs : ∀ {a b : VPos}, GlueF4.VStep4 q F a b → Ss a b)
    (hS1 : ∀ {a b : VPos}, GlueF4.VStep4 q F a b → S1 a b)
    (hSg : ∀ {a b : VPos}, Ss a b → b.st.2.2 = a.st.2.2)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD q) :
    Equiv.Whole.GlueF3.StepF3G Ss S1 F m o (R_F4 q ws m F genv o) μ x cv cl (GlueF4.declFix m)
      GlueF4.CalleeKeep4Os (GlueF4.HeapRetLog4 q F) :=
  call_step4_def_gen_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (o := o) (Ss := Ss)
    (S1 := S1) (hSs := hSs) (hS1 := hS1) (hSg := hSg) (hC := hC) (fr := fr) (hD := hD)
    (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩) (μ := μ) (x := x) (w := w) (d := d) (cv := cv)
    (cl := cl) (hH := hH) (hS := hS) (hG := hG) (hGLog := hGLog) (hLib := hLib) (hM := hM)
    (id := id) (dt := dt) (f := f) (args := args) (anns := anns) (obs := obs) (md := md)
    (rest' := rest') (hcode := hcode) (hni := hni) (hf := hf)


/-- `call_step4_def` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `call_step4_def` is the case `sigL4a?_of_sigL4?`. -/
theorem call_step4_def_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD q) :
    StepF4 F m o q (R_F4 q ws m F genv o) μ x cv cl :=
  .inl (call_step4_def_gen_a q ws m F genv o (fun h => GlueF4.VSteps4.single h) (fun h => h)
    (fun h => GlueF4.VSteps4.genv_eq h) hC hD hL hH hS hG hGLog hLib hM id dt f args anns obs md rest'
    hcode hni hf)

/-- `call_step4_def_gen` over F4's machine: `StepF4`'s first alternative. -/
theorem call_step4_def (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD q) :
    StepF4 F m o q (R_F4 q ws m F genv o) μ x cv cl :=
  call_step4_def_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (o := o) (hC := hC)
    (fr := fr) (hD := hD) (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩) (μ := μ) (x := x)
    (w := w) (d := d) (cv := cv) (cl := cl) (hH := hH) (hS := hS) (hG := hG) (hGLog := hGLog)
    (hLib := hLib) (hM := hM) (id := id) (dt := dt) (f := f) (args := args) (anns := anns)
    (obs := obs) (md := md) (rest' := rest') (hcode := hcode) (hni := hni) (hf := hf)

/-- **The declared callees of F4 that are not Vellvm intrinsics** are `puts` and `putchar`:
`declOkD` admits only `libDecls`' names, and the others (`malloc`, `free`, `llvm.mem*`) are
intrinsics (`lookup_intrinsic`). -/
theorem libName_of_decl {q : mcfg dtyp} {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) {f : function_id}
    (hf : f ∈ Equiv.Corr.declNamesD q)
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp (.EXP_Ident (.ID_Global f) : exp dtyp) = none) :
    f = Equiv.FragX.nm "puts" ∨ f = Equiv.FragX.nm "putchar" := by
  obtain ⟨dcl, hdm, rfl⟩ := List.mem_map.1 hf
  have hok := List.all_eq_true.1 (Equiv.Corr.f4frD?_declOk hD) dcl hdm
  simp only [Equiv.Corr.declOkD, Bool.and_eq_true, List.contains_iff_mem] at hok
  have hl := hok.1.1.1.1
  simp only [Equiv.FragX.libDecls, List.map, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hni ⊢
  all_goals first | exact .inl rfl | exact .inr rfl | (exfalso; exact absurd hni (by decide +kernel))

/-- No library function of LLVM2Lean replaces `puts`/`putchar` (`Libc.Fn.defaultCalls` and
`pairedAllocs` are empty for them), whatever the module. -/
theorem replaces_putchar (m : Module) : m.replaces? .putchar = none := rfl
theorem replaces_puts (m : Module) : m.replaces? .puts = none := rfl

/-- **An F4 module runs no other thread** (`Module.mayRunThreads = false`): the target is x86-64
(`CorrWith`), no declaration is `pthread_create` (`declOkD`'s names) and every declaration is a
built-in (`DeclRel`'s `heapDeclOk`), so none is an environment frame. -/
theorem mayRunThreads_F4 {ws : List FnWit} {q : mcfg dtyp} {m : Module} (hC : CorrWith ws q m)
    {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) : m.mayRunThreads = false := by
  unfold LLVM2Lean.IR.Module.mayRunThreads
  rw [hC.target]
  simp only [Bool.or_eq_false_iff, List.any_eq_false]
  refine ⟨by decide, fun dc hdc => ?_⟩
  obtain ⟨vd, hvk, hr⟩ := Equiv.Corr.Forall2.exists_left hC.decls hdc
  have hvm := List.mem_filter.1 hvk
  have hok := List.all_eq_true.1 (Equiv.Corr.f4frD?_declOk hD) vd hvm.1
  simp only [Equiv.Corr.declOkD, Bool.and_eq_true, List.contains_iff_mem] at hok
  have hl := hok.1.1.1.1
  have hn := hr.1
  have hb := fun f => @Equiv.Corr.DeclRel.builtin vd dc f hr
  have hf := hvm.2
  simp only [Equiv.FragX.libDecls, List.map, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with e | e | e | e | e | e | e | e | e | e <;> rw [e] at hn hf <;>
    have hn' := (Equiv.Corr.ofString_inj (by injection hn)).symm
  all_goals first
    | (exfalso; revert hf; decide +kernel)
    | (have hbi := hb _ (by rw [hn']; rfl)
       simp only [LLVM2Lean.IR.Decl.isEnvFrame, hbi, hn', Option.isNone_some, Bool.false_and, Bool.or_false]; decide)

theorem i32_inv {ι : PtrMap} {t : dtyp} {v : dvalue} {w : Val} (hT : TyRel t (.int 32))
    (hV : ValRel ι t v w) :
    (∃ x32 : Vellvm.Numeric.Integers.bit_int 32,
      v = .DVALUE_Base (.DVALUE_I 32 x32) ∧ w = .int 32 (.val (Equiv.Bridge.Int.toBV 32 x32))) ∨
    (v = .DVALUE_Base .DVALUE_Poison ∧ w = Val.poisonOf (.int 32)) := by
  generalize hn : (Ty.int 32) = u at hT
  cases hT <;> try (cases hn; done)
  injection hn with hn
  rename_i sz
  have : sz = 32 := Pos.toNat_inj hn.symm
  subst this
  cases hV with
  | int _ x => exact .inl ⟨x, rfl, rfl⟩
  | poison _ _ h => injection h with h; subst h; exact .inr ⟨rfl, rfl⟩

theorem putchar_spec (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue)
    (hl : lookup_defn fv F = some Vellvm.Semantics.Libraries.putchar_denotation)
    (hnull : Vellvm.Utils.IntMaps.lookup (ptr_to_int null) F = none)
    (dt dt0 : dtyp) (cc : cconv) (x : Vellvm.Numeric.Integers.bit_int 32) (st : FusedS) :
    CallOutSpec (mcfg_ctx F) (Call dt cc fv [(dt0, DVALUE_Base (DVALUE_I 32 x))]) st
      [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x)]
      (.inr (DVALUE_Base (DVALUE_I 8 (Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x))))) st := by
  refine callOutSpec_of_reach _ _ _ _ _ _ fun k => ?_
  rw [mcfg_ctx_internal _ _ _ _ _ _ hl, Equiv.Whole.CallGlue.check_callee_of_lookup hl hnull, bind_bind]
  refine .of_eq ?_
  have := Equiv.Sim.VInstr.VRun_EOU_ret (VRunner (mcfg_ctx F) _) () (fun _ => ITree.bind
    (Vellvm.Semantics.Libraries.putchar_denotation cc dt [(dt0, DVALUE_Base (DVALUE_I 32 x))]) k) st
  refine this.trans ?_
  show VRun _ _ _ = _
  rw [Equiv.Whole.LibIOF4.V.putchar_tree]
  simp only [ITree.fmap_eq, ITree.map_eq_bind, bind_bind, ITree.pure_eq, bind_ret_l]
  show VRun _ (ITree.bind (ITree.bind _ _) _) _ = _
  rw [bind_bind]; simp only [bind_ret_l]

/-- **`putchar(poison)` is UB in Vellvm, inside the call** (`CallUbSpec`): `putchar_body`'s
non-integer branch raises UB behind the call event. The other UB branch of `putchar_body` (an
integer of a width other than 32, `isFalse`) is excluded by typing: the argument is `TyRel`-related
to LLVM2Lean's `i32`, so `i32_inv` leaves only `DVALUE_I 32` or `poison`. -/
theorem putchar_poison_ub (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue)
    (hl : lookup_defn fv F = some Vellvm.Semantics.Libraries.putchar_denotation)
    (hnull : Vellvm.Utils.IntMaps.lookup (ptr_to_int null) F = none)
    (dt dt0 : dtyp) (cc : cconv) (st : FusedS) :
    CallUbSpec (mcfg_ctx F) (Call dt cc fv [(dt0, DVALUE_Base DVALUE_Poison)]) st
      (string% "putc got non-i32 argument " ++ show_dvalue (DVALUE_Base DVALUE_Poison)) := by
  intro T k
  show TauTo (VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call dt cc fv [(dt0, DVALUE_Base DVALUE_Poison)])) k) st) _
  rw [mcfg_ctx_internal _ _ _ _ _ _ hl, Equiv.Whole.CallGlue.check_callee_of_lookup hl hnull, bind_bind]
  refine (TauTo.of_eq (Equiv.Sim.VInstr.VRun_EOU_ret (VRunner (mcfg_ctx F) _) () (fun _ => ITree.bind
    (Vellvm.Semantics.Libraries.putchar_denotation cc dt [(dt0, DVALUE_Base DVALUE_Poison)]) k) st)).trans ?_
  have : (ITree.bind (Vellvm.Semantics.Libraries.putchar_denotation cc dt [(dt0, DVALUE_Base DVALUE_Poison)]) k :
      CFGtop T) = raiseUB (string% "putc got non-i32 argument " ++ show_dvalue (DVALUE_Base DVALUE_Poison)) := by
    show ITree.bind (Sum.inr <$> raiseUB _) k = _
    simp only [ITree.fmap_eq, ITree.map_eq_bind, bind_bind, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast']
    congr 1; funext x; exact nomatch x
  show TauTo (VRun _ _ _) _
  rw [this, VRun_raiseUB]; exact .refl _

/-- `puts`'s library entry as a call with output: `CallOutSpec` from the run of `puts_denotation`
to its `io_stdout` (`LibIOPutsPlainF4.puts_agree`'s Vellvm side). -/
theorem puts_spec (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue)
    (hl : lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation)
    (hnull : Vellvm.Utils.IntMaps.lookup (ptr_to_int null) F = none)
    (dt dt0 : dtyp) (cc : cconv) (addr : Z) (aid : N)
    (bs : List Vellvm.Semantics.VellvmIntegers.int8) (st : FusedS)
    (hreach : ∀ {T O : Type} (r : Runner T O) (K : dvalue ⊕ dvalue → CFGtop T),
      TauTo (r.run (ITree.bind (Vellvm.Semantics.Libraries.puts_denotation cc dt
          [(dt0, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))]) K) st)
        (r.run (ITree.bind (io_stdout bs) (fun _ =>
          K (Sum.inr (DVALUE_Base (DVALUE_I 8 (Vellvm.Numeric.Integers.zero 8)))))) st)) :
    CallOutSpec (mcfg_ctx F) (Call dt cc fv [(dt0, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))]) st
      bs (.inr (DVALUE_Base (DVALUE_I 8 (Vellvm.Numeric.Integers.zero 8)))) st := by
  refine callOutSpec_of_reach _ _ _ _ _ _ fun k => ?_
  rw [mcfg_ctx_internal _ _ _ _ _ _ hl, Equiv.Whole.CallGlue.check_callee_of_lookup hl hnull, bind_bind]
  refine (TauTo.of_eq (Equiv.Sim.VInstr.VRun_EOU_ret (VRunner (mcfg_ctx F) _) () (fun _ => ITree.bind
    (Vellvm.Semantics.Libraries.puts_denotation cc dt
      [(dt0, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))]) k) st)).trans ?_
  exact hreach (VRunner (mcfg_ctx F) _) k

/-- `EnvRel` ignores a local outside the scope. -/
theorem envRel_add_notin {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env}
    {x : local_id} (v : dvalue) (hE : EnvRel ι sc Γ l ρ) (hx : x ∉ sc.filterMap id) :
    EnvRel ι sc Γ (Maps.add x v l) ρ := by
  obtain ⟨h1, h2, h3⟩ := hE
  refine ⟨h1, h2, fun lvl y hy => ?_⟩
  obtain ⟨dv, w', t', hl', hρ, hΓ, dt', ht', hv'⟩ := h3 lvl y hy
  have hxy : x ≠ y := by
    rintro rfl; exact hx (List.mem_filterMap.2 ⟨some x, List.mem_of_getElem? hy, rfl⟩)
  exact ⟨dv, w', t', by rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hxy]; exact hl', hρ, hΓ, dt', ht', hv'⟩

/-- **The library alternatives of `StepF4`** (its disjuncts 5' to 8): what a `puts`/`putchar` call
step gives (`call_step4_putchar`, `call_step4_puts`). `StepF4` is `StepF3G … ∨ StepF4Lib …`
(`stepF4_of_lib`); F4fr reads each disjunct over `Good` runners (`RelF4frCall`). -/
def StepF4Lib (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc) (q : mcfg dtyp)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) :
    Prop :=
  GlueF4.ExcusedV4 q F x cv ∨ GlueF4.LibStep q F m o R μ x cv cl ∨ GlueF4.ExcusedL4 o cl ∨
    GlueF4.CallUb4 F cv cl

theorem stepF4_of_lib {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc} {q : mcfg dtyp}
    {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : StepF4Lib F m o q R μ x cv cl) : StepF4 F m o q R μ x cv cl := .inr h

/-- **`LibStep` with its output bytes named**: `GlueF4.LibStep`'s fields
with the bytes `bs` a parameter instead of an existential, so that a caller knows what the call
writes. `LibStepBs.libStep` forgets `bs` (and weakens the relation). -/
def LibStepBs (q : mcfg dtyp) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL)
    (bs : List Vellvm.Semantics.VellvmIntegers.int8) : Prop :=
  ∃ (dt' : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 st2 : FusedS)
      (ld : function_denotation) (v : dvalue)
      (d : DeclId) (dc : Decl) (vs : List Val) (tys : List Ty) (site : FnAttrs) (w : Val)
      (s1 s2 : St)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1) ∧
      ∃ k' : Unit → MCFGbot O,
        TauTo (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)
          (Vis (.inl1 (IO_stdout bs)) k') ∧
        TauTo (k' ()) (r.run (ITree.bind (kV (.inr v)) k) st2)) ∧
    lookup_defn fv F = some ld ∧
    (ld = Vellvm.Semantics.Libraries.puts_denotation ∨
      ld = Vellvm.Semantics.Libraries.putchar_denotation) ∧
    m.decls[d]? = some dc ∧
    (dc.builtin? = some .puts ∨ dc.builtin? = some .putchar) ∧
    (∀ X, cl.run X = Equiv.Whole.GlueF1.thenL ((haveI : Who := Who.main; Module.call {} m ⟨.decl d, vs, tys, site⟩).run o s1) (kL X)) ∧
    (haveI : Who := Who.main;
      (Module.call {} m ⟨.decl d, vs, tys, site⟩).run o s1 =
        .ret [Event.out 1 (Equiv.V.bytes bs)] (.ok (.ret w), s2)) ∧
    ∃ (μ' : MemMap) (x' : VPos), μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧
      ∃ n < cl.fuel, R μ' x' { cv with seg := kV (.inr v), st := st2 }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n }

/-- `LibStepBs` gives `GlueF4.LibStep`, at any weaker relation. -/
theorem LibStepBs.libStep {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
    {o : Orc} {R R' : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    {bs : List Vellvm.Semantics.VellvmIntegers.int8} (h : LibStepBs q F m o R μ x cv cl bs)
    (hR : ∀ μ x cv cl, R μ x cv cl → R' μ x cv cl) : GlueF4.LibStep q F m o R' μ x cv cl := by
  obtain ⟨dt', cc, fv, args, kV, st1, st2, ld, v, d, dc, vs, tys, site, w, s1, s2, kL, h1, h2, h3, h4,
    h5, h6, h7, μ', x', h8, h9, h10, h11, n, hn, hr⟩ := h
  exact ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL, h1, h2, h3,
    h4, h5, h6, h7, μ', x', h8, h9, h10, h11, n, hn, hR _ _ _ _ hr⟩

/-- `call_step4_putchar_bs` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `call_step4_putchar_bs` is the case `sigL4a?_of_sigL4?`. -/
theorem call_step4_putchar_bs_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar"))) args anns obs), md) :: rest')
    (hf : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.declNamesD q) :
    GlueF4.ExcusedL4 o cl ∨
      (args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some p.1.1) p.1.2) =
          some [DVALUE_Base DVALUE_Poison] ∧ GlueF4.CallUb4 F cv cl) ∨
      ∃ x32 : Vellvm.Numeric.Integers.bit_int 32,
        args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some p.1.1) p.1.2) =
          some [DVALUE_Base (DVALUE_I 32 x32)] ∧
        LibStepBs q F m o (fun μ' x' cv' cl' => R_F4 q ws m F genv o μ' x' cv' cl' ∧
            x'.top = { x.top with code := rest' }) μ x cv cl
          [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)] := by
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRoots, hActs, hLGx, hCG⟩, hos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar"))) args anns obs), md) :: rest' :=
    hpcode.symm.trans hcode
  subst hrest
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hfn
    exact hW
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hw0 := hfacts.insts
  have hCR0 := hCR
  cases hCR0 with
  | @cons _ _ _ _ _ ic isr2 hI _ hCR2 =>
  rw [hins] at hw0
  obtain ⟨-, hw1⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  obtain ⟨hwc, -⟩ := wfList_cons hw1
  have hI0 := hI
  cases hI0 with
  | @call _ _ _ _ _ _ _ c hCRel =>
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar"))) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := Equiv.Corr.callOkD4_of_f4frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩
  obtain ⟨sN, hfe, hcno, hcal, hcty, hAR, hobs, hcc, hccs, hfaR, hrs, hmdv, hmd, htail⟩ := hCRel
  injection hfe with hfe; injection hfe with hfe; injection hfe with hfe
  subst hobs
  by_cases hx : GlueF4.ExcusedL4 o cl
  · exact .inl hx
  have h0 : ∀ n, o.env n = 0 := by
    intro n; exact Classical.byContradiction fun hn => hx (.inr ⟨n, hn⟩)
  -- the callee is the declaration `putchar`
  obtain ⟨dI, dc, hcE, hdI, hdn⟩ : ∃ dI dc, c.callee = .external dI ∧ m.decls[dI]? = some dc ∧
      string.ofString dc.name = string.ofString "putchar" := by
    clear hAR hrs hcty hcno
    generalize c.callee = ce at hcal ⊢
    cases hcal with
    | @defined g fn hg hnm =>
      exfalso
      obtain ⟨dfg, -, -, -, -, -, hdgm, hnmg, -⟩ :=
        Equiv.Whole.CallGlue.callee_defn hC hT hg (inF4D_hA hD)
      have hdef : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.defNamesD q :=
        List.mem_map.2 ⟨dfg, hdgm, by rw [hnmg, hnm, ← hfe]; rfl⟩
      have h2 := (List.nodup_append.1 (Equiv.Corr.f4frD?_nodup hD)).1
      exact (List.nodup_append.1 h2).2.2 _ hf _ hdef rfl
    | external hd hn => exact ⟨_, _, rfl, hd, hn.trans hfe.symm⟩
    | intrinsic hi =>
      exfalso
      have h0 : Equiv.Corr.memIntr? (string.ofString "putchar") = none := by decide +kernel
      rw [← hfe, h0] at hi; cases hi
  -- the declaration's facts
  have hname : dc.name = "putchar" := Equiv.Corr.ofString_inj hdn
  obtain ⟨vd, hvd, hrel⟩ := hC.decl_at hdI
  have hvdm : vd ∈ q.m_declarations := (List.mem_filter.1 hvd).1
  have hpin : Equiv.Corr.pinnedFn? dc.name = some .putchar := by rw [hname]; rfl
  have hbi : dc.builtin? = some .putchar := hrel.builtin hpin
  have hdty : dc.ty = LLVM2Lean.IR.Libc.Fn.putchar.ty := hrel.ty_eq hpin
  have hdok := List.all_eq_true.1 (Equiv.Corr.f4frD?_declOk hD) vd hvdm
  simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hdok
  obtain ⟨⟨⟨⟨⟨-, hpa1⟩, hpa2⟩, hinert⟩, -⟩, -⟩ := hdok
  have hplain := LibIOPlainF4.declRel_plain hrel hinert
  have hlsE : vd.dc_param_attrs.2.all List.isEmpty = true := by
    rw [List.all_eq_true] at hpa2 ⊢
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hit : i < dc.ty.params.length := Nat.lt_of_lt_of_le hi hrel.2.2.1.2.1
    have hr := hrel.2.2.1.1 i _ (List.getElem?_eq_getElem hit)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr
    rw [Equiv.Sim.CallF4.pattr_immarg_nil hr (hpa2 _ hl)]; rfl
  have hpaE : ∀ a ∈ dc.paramAttrs, a = {} := by
    have := hrel.2.2.1.all_empty hlsE
    simpa [List.all_eq_true] using this
  have hraE : dc.retAttrs = {} := by
    have h := hrel.2.1
    rw [List.isEmpty_iff.1 hpa1] at h
    exact h.nil_eq
  -- the call's facts (as `CallF4.call_sim4`)
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hwc
  have hcall' := hcall
  simp only [Equiv.Corr.callOkD4, Bool.and_eq_true] at hcall'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hFa⟩, hann⟩, -⟩, -⟩, -⟩, -⟩ := hcall'
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hann
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 q d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.noDead_of_f4frD hD hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hARm := argsRel_mask hnmD hAR
  have hpa0 : args.all (fun p => p.2.isEmpty) = true := by
    refine Equiv.Sim.CallF4.args_immarg_nil hAR ?_
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hxa : ∀ p ∈ args, Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) p.1.2 := by
    intro p hp y hy
    have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 p hp)
  have hpo : ∀ p ∈ args, Equiv.Corr.opdPtrOkD p.1 = true := by
    intro p hp
    have h := Equiv.Corr.ptrConstOkD_of_f4frD hD hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.all_eq_true, List.mem_map] at h2
    exact h2 _ ⟨p, hp, rfl⟩
  -- `GlobalOpd m` at the arguments: `callOkD4`'s typed F4 atoms
  have hgo : ∀ p ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m p.1.2 := globalOpd_of_callOkD4 hC hcall
  have hLL : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := localsLive4_of_liveF4 hInv.1
    rwa [hpst] at this
  have hFt : args.all (fun p => Equiv.Corr.tatomD4 (Equiv.Corr.globNamesD q) p.1 && Equiv.Corr.opdPtrOkD p.1) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this ⊢
    exact ⟨this.1, hpo p hp'⟩
  have hc : ∀ a ∈ c.args, Opd.check m _ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
  obtain ⟨dvs, vsL, hvs, hl1, hl2, hp⟩ :=
    Equiv.Sim.CallF4.args_sim4 (o := o) hE hLL hGL hMF.inv.wf.nonnull hARm hFt hgo hxa hc
  obtain ⟨hpa, hat, hlen⟩ := Equiv.Sim.Call.ArgsRel.attrs hAR hpa0
  have hra0 : ann_ret_attributes anns = [] := Equiv.Sim.Call.ann_ret_attributes_tail anns hann'
  have hfa : ann_fun_attributes anns = [] := Equiv.Sim.Call.ann_fun_attributes_tail anns hann'
  have hattrs : c.attrs = {} := by
    rw [hfa] at hfaR; exact Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  have hra : (ann_ret_attributes anns).isEmpty = true := by simp [hra0]
  rw [hra0] at hrs
  have hrattrs : c.retAttrs = {} := hrs.nil_eq.1
  have hmt : c.tail ≠ .musttail := htail ▸ Equiv.Sim.Call.tailTr_ne_musttail anns hann'
  have hfty : dc.ty = c.fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hcE, hdI, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == c.fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  have hva : c.fty.varargs = false := by rw [← hfty, hdty]; rfl
  have hcty' := hcty
  unfold Equiv.Corr.CallTyRel at hcty'
  rw [hva] at hcty'
  simp only [Bool.false_eq_true, ↓reduceIte] at hcty'
  obtain ⟨htyr, hpar⟩ := hcty'
  -- the single `i32` argument
  have hpars : c.args.map (·.ty) = [.int 32] := by rw [← hpar, ← hfty, hdty]; rfl
  obtain ⟨a0, ha0, ha0t⟩ : ∃ a0, c.args = [a0] ∧ a0.ty = .int 32 := by
    cases hca : c.args with
    | nil => rw [hca] at hpars; cases hpars
    | cons a0 t =>
      rw [hca] at hpars
      cases t with
      | nil => exact ⟨a0, rfl, by simpa using hpars⟩
      | cons _ _ => simp at hpars
  have hal : args.length = 1 := by rw [← hlen, ha0]; rfl
  obtain ⟨p0, rfl⟩ : ∃ p0, args = [p0] := by
    match args, hal with
    | [p0], _ => exact ⟨p0, rfl⟩
  obtain ⟨dv0, rfl⟩ : ∃ dv0, dvs = [dv0] := by
    match dvs, hl1 with
    | [dv0], _ => exact ⟨dv0, rfl⟩
  obtain ⟨w0, rfl⟩ : ∃ w0, vsL = [w0] := by
    rw [ha0] at hl2
    match vsL, hl2 with
    | [w0], _ => exact ⟨w0, rfl⟩
  obtain ⟨hev0, hT0, hV0, hpl0, hO0, hat0, hps0, hsrc0⟩ := hp 0 p0 a0 dv0 w0 rfl (by rw [ha0]; rfl) rfl rfl
  rw [ha0t] at hT0
  -- (tail-hide): a `tail` call is only in a function without `alloca`
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := by
      rcases Equiv.Corr.tail_ok3 hann with h | ⟨_, h⟩ | h
      · rw [← htail, h] at ht; cases ht
      · exact h
      · rw [← htail, h] at ht; cases ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hR
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact hFL.2.2.2.2.2.2 cl.fn hfn hhl
  obtain ⟨cE, cfty, cargs, cat, crat, ctk, cmd, ccc⟩ := c
  simp only at hcE hattrs hrattrs hmd hccs ha0 hfty hva hmt htfe
  subst hcE hattrs hrattrs hmd hccs ha0
  have hpaB : dc.paramAttrs.all (· == {}) = true := List.all_eq_true.2 fun a ha => by simp [hpaE a ha]
  have hev : ∀ p ∈ [a0].zip [w0],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ LibCallL4.PlainVAt o s p.2 := by
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact ⟨Equiv.Sim.CallF4.evalsTo_run hev0, hpl0⟩
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ
        (fun v => instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push v) isr2)
        (.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩))).run o s =
        Equiv.Sim.Call.thenK ((Module.call {} m ⟨.decl dI, [w0],
          [a0].map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), LibCallL4.PlainVAt o s₂ w → (ctk = .tail → LLVM2Lean.IR.TopFrameEmpty s₂.mem) →
        kL (.ret w) s₂ = (blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push w) isr2)).run o s₂ := by
    intro X
    exact LibCallL4.blockStep_declCall_k hdI hfty hva hat hpaB hraE hplain.returnsTwice hmt
      (fun ht => ⟨hcb_of_InF4L_a hL hfn, htfe ht⟩) rfl hev
  -- Vellvm: `putchar`'s library entry, bound at `fv`
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  have hmemL : (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "putchar"),
      Vellvm.Semantics.Libraries.putchar_denotation) ∈
      Vellvm.Semantics.Libraries.library_functions q.m_declarations := by
    unfold Vellvm.Semantics.Libraries.library_functions
    refine List.mem_filter.2 ⟨List.mem_cons_of_mem _ (List.mem_singleton.2 (Prod.ext (by decide +kernel) rfl)), ?_⟩
    refine List.any_eq_true.2 ⟨_, hf, ?_⟩
    simp only [decide_eq_true_eq]; rfl
  obtain ⟨fv, hfvg, hlk⟩ := hLib _ hmemL
  have hfv : Maps.lookup (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "putchar")) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst]; exact hfvg
  -- LLVM2Lean: `putchar`'s run
  -- every live action of `s` is kinds-free (`hK`): `ActsF4`'s `PlainActs`
  have hK : s.acts.all (·.kindsFree) = true := Equiv.Ops.HeapSite.hK_of_plain hActs.1
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string.ofString "putchar") = none := by
    decide +kernel
  -- the argument is an `i32` or `poison` (`i32_inv`; an integer of another width, `putchar_body`'s
  -- `isFalse` UB branch, is excluded by `TyRel`)
  rcases i32_inv hT0 hV0 with ⟨x32, rfl, rfl⟩ | ⟨rfl, rfl⟩
  rotate_left
  · -- putchar-poison: UB on both sides inside the call (`GlueF4.CallUb4`, StepF4's alternative 8):
    -- Vellvm's `putchar_body` raises UB at a non-integer (`putchar_poison_ub`, a `CallUbSpec`, reached
    -- under `CallUbLaw`), LLVM2Lean's `Libc.prelude` at a poison argument (`L.putchar_call_poison`)
    have hdvsP : [p0].mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
        some [DVALUE_Base DVALUE_Poison] := by rw [hgst]; exact hvs
    refine .inr (.inl ⟨by rw [hpst]; exact hdvsP,
      string% "putc got non-i32 argument " ++ show_dvalue (DVALUE_Base DVALUE_Poison),
      "poison argument to a library function", s, ?_, ?_⟩)
    · intro T O r hr _ _ hcu k
      refine (hV r hr k).trans ?_
      rw [bind_bind, denote_code_cons, bind_bind]
      refine (Equiv.Sim.CallF4.VRun_call_to_event4 r id dt (string.ofString "putchar") [p0] anns md cv.va hint
        hpa hfa _ st _ fv hdvsP hfv).trans ?_
      exact hcu _ _ st _ (by rw [hr]; exact putchar_poison_ub F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) st)
    · intro X
      obtain ⟨kL, hkL, -⟩ := hLc X
      rw [hrun X]
      show (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ _ _)).run o s = _
      rw [hkL, Equiv.Whole.LibIOF4.L.putchar_call_poison m dI dc _ {} o s hdI hbi hpaE]
      rfl
  obtain ⟨s', hs', hm', hac', hav', hat', haf', had'⟩ :=
    Equiv.Whole.LibIOPlainF4.putchar_call m dI dc (Bridge.Int.toBV 32 x32) ([a0].map (·.ty)) {} o s h0 hdI hbi
      (replaces_putchar m) hplain.meet_empty hpaE hK (mayRunThreads_F4 hC hD) hos
  -- Vellvm: the call instruction up to its call event, `putchar`'s output, and the call's write
  have hdvs : [p0].mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
      some [DVALUE_Base (DVALUE_I 32 x32)] := by rw [hgst]; exact hvs
  let v8 : dvalue := DVALUE_Base (DVALUE_I 8 (Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)))
  let kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue) := fun y =>
    ITree.bind (Equiv.Sim.Call.callPost id dt anns md y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term))
  have hVc : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))]))
          (fun y => ITree.bind (kV y) k)) st) ∧
      ∃ k' : Unit → MCFGbot O,
        TauTo (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))]))
          (fun y => ITree.bind (kV y) k)) st) (Vis (.inl1 (IO_stdout [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)])) k') ∧
        TauTo (k' ()) (r.run (ITree.bind (kV (.inr v8)) k) st) := by
    intro T O r hr hlaw k
    refine ⟨(hV r hr k).trans ?_, ?_⟩
    · rw [bind_bind, denote_code_cons, bind_bind]
      refine (Equiv.Sim.CallF4.VRun_call_to_event4 r id dt (string.ofString "putchar") [p0] anns md cv.va hint
        hpa hfa _ st _ fv hdvs hfv).trans (.of_eq ?_)
      simp only [kV, bind_bind]; rfl
    · refine hlaw _ _ st _ (.inr v8) st ?_
      rw [hr]; exact putchar_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) x32 st
  have hpw : Equiv.Sim.InstrF2.PlainV (.int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256)))) :=
    fun what _ => by
      unfold checkAttrsAll
      simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl, ValMd.applyLeaf]
      intro h; exact absurd rfl h
  have hfuel' : Equiv.Whole.RelF1.nCalls rest' < cl.fuel := by
    have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt
      (EXP_Ident (ID_Global (Equiv.FragX.nm "putchar"))) [p0] anns [] md
    simp only [List.nil_append] at hfn
    omega
  refine .inr (.inr ⟨x32, by rw [hpst]; exact hdvs, dt, anns_cconv anns, fv,
    [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))], kV, st, st,
    Vellvm.Semantics.Libraries.putchar_denotation, v8, dI, dc,
    [Val.int 32 (.val (Bridge.Int.toBV 32 x32))], [a0].map (·.ty), {},
    .int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256))), s, s',
    fun X => Classical.choose (hLc X), hVc, hlk, .inr rfl, hdI, .inr hbi, ?_, ?_, μ,
    ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩,
    Equiv.Bridge.MemMap.Le.refl μ, ?_, rfl, Equiv.Whole.RunHypF3.LogExt.refl _,
    Equiv.Whole.RelF1.nCalls rest', hfuel', ?_, rfl⟩)
  · intro X
    rw [hrun X, Equiv.Whole.GlueF1.thenL_eq_thenK]
    exact (Classical.choose_spec (hLc X)).1
  · rw [hs', Equiv.Whole.LibIOF4.V.putchar_bytes]; rfl
  · -- F4's run machine: the `putchar` call as one `LibCallStep.io`
    obtain ⟨xtop, xcs, xst, xlog⟩ := x
    simp only at hpst hcode
    subst hpst
    refine GlueF4.VSteps4.single ⟨.inr ⟨GlueF4.LibCallStep.io xtop _ rest' xcs xst xst
      (Equiv.Sim.Call.callWrite id v8 xst) xlog dt (anns_cconv anns) fv
      [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))] (Equiv.Sim.Call.callPost id dt anns md) _
      [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)] hcode ?_
      (by simp only [GlueF4.libIntr?]; decide +kernel) hlk (.inr rfl),
      GlueF4.LibHeadOK.of_io hcode (GlueF4.libIO?_putchar hf)⟩, by cases id <;> rfl⟩
    intro T O r hr hlaw k
    refine ⟨(Equiv.Sim.CallF4.VRun_call_to_event4 r id dt (string.ofString "putchar") [p0] anns md xtop.va hint
        hpa hfa _ xst _ fv hdvs hfv), ?_⟩
    obtain ⟨k', h1, h2⟩ := hlaw _ _ xst _ (.inr v8) xst (by
      rw [hr]; exact putchar_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) x32 xst)
    exact ⟨k', h1, h2.trans (Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k xst v8)⟩
  · -- the resumed pair: `R_F4` mid-block after the call, the result slot dead (D-0019)
    have hpost : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind (kV (.inr v8)) k) st)
          (r.run (ITree.bind (ITree.bind (denote_code rest' cv.va) (fun _ => denote_terminator vb.blk_term)) k)
            (Equiv.Sim.Call.callWrite id v8 st)) := by
      intro T O r _ k
      simp only [kV, bind_bind]
      exact Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv _ st v8
    have hdead : ∀ x', id = .IId x' → x' ∈ Equiv.Corr.deadF4 q d := by
      intro x' hid
      subst hid
      refine List.mem_flatMap.2 ⟨vb, hmem, List.mem_filterMap.2 ⟨_, hci, ?_⟩⟩
      have hc : (Equiv.Corr.declNamesD q).contains (Equiv.FragX.nm "putchar") = true :=
        List.contains_iff_mem.2 hf
      simp only [hc, Bool.and_true]
      rw [ite_cond_eq_true _ _ (by decide +kernel)]
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hR hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    have hGK : GlueF4.GlobsKept s.mem s'.mem := by
      rw [hm']; exact GlueF4.GlobsKept.refl _
    have hFK : Equiv.Whole.GlueF3.FixedKept s.mem s'.mem := by
      rw [hm']; exact Equiv.Whole.GlueF3.FixedKept.refl _
    refine ⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, hH, hG, hGLog, hLib, Or.inr ?_⟩
    · rw [hpt, ← hS.2.1]
      exact hpost r hr k
    refine ⟨lb, b, isp ++ [.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩], isr2,
      ρ.push (.int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256)))), s', ⟨vb, sc0,
      pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Equiv.FragX.nm "putchar"))) [p0] anns []), md)], rest',
      Equiv.Sim.Call.callWrite id v8 st,
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, hpost, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL ⟨hav', hac', hat', by rw [hm']⟩ (haf'.trans hFL.2.2.2.2.2.1), ?_,
      globalsLive4_resume hGL (Equiv.Bridge.MemMap.Le.refl μ) hFK hGK (by rw [had']), by rw [had']; exact hAd,
      hPd, ⟨?_, ?_, ?_, ?_, ?_, by rw [hm']; exact hInv.2.2.2.2.2⟩, fun X => ?_, Nat.le_refl _, ?_⟩, ?hosL⟩
    case hosL =>
      -- `putchar` keeps the OS state: the module makes no system call (`noOsCalls_of_setting`, C2)
      exact os_of_run (Module.call_keepsOs {} m (noOsCalls_of_setting hC hD hL.1) _) hs' hos
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · rw [Equiv.Whole.RelF1.locals_callWrite]
      have hE' := EnvRel.push_none (t := cfty.ret)
        (w := .int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256)))) hE
      cases id with
      | IId x' =>
        have hmx : (Equiv.Corr.deadF4 q d).contains x' = true := List.contains_iff_mem.2 (hdead x' rfl)
        have := envRel_add_notin v8 hE' (by
          simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.append_nil,
            List.mem_append, not_or]
          exact ⟨not_mem_maskSc (hx x' rfl), by simp⟩)
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc, hdead x' rfl] using this
      | IVoid n =>
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc] using hE'
    · exact ⟨by cases id <;> exact hFV0, by cases id <;> exact hgst, hgs0⟩
    · rw [hm']; cases id <;> exact hMF
    · rw [hm']
      refine liveF4_resume (v := v8) hInv.1 (Equiv.Bridge.MemMap.Le.refl μ) ?_ rfl rfl rfl
        (Equiv.Whole.RunHypF3.LogExt.refl _) (Equiv.Whole.GlueF3.StackKept.refl _)
        (Equiv.Whole.GlueF3.FixedKept.refl _) (GlueF4.GlobsKept.refl _) rfl
        hInv.1.1.2.2.2 hInv.1.2.1 hInv.1.2.2.2.2.2 hInv.1.2.2.2.2.1 hInv.1.2.2.1
      intro i u hu
      simp only [Equiv.Whole.RelF1.locals_callWrite] at hu
      rw [hpst]
      cases id with
      | IId x' =>
        simp only [Equiv.Sim.RMLaw.lookup_add] at hu
        split at hu
        · exact .inr (Option.some.inj hu).symm
        · exact .inl hu
      | IVoid _ => exact .inl hu
    · rw [hm']; exact hInv.2.1
    · rw [hm']; exact hInv.2.2.1
    · rw [hm', Equiv.Whole.RelF1.locals_callWrite, ← hpst]
      cases id with
      | IId x' =>
        intro b o q' j as hf
        obtain ⟨hG0, hL0⟩ := hInv.2.2.2.1 b o q' j as hf
        refine ⟨hG0, fun y u hy hey p hp => ?_⟩
        rw [Equiv.Sim.RMLaw.lookup_add] at hy
        split at hy
        · cases hy; simp only [v8] at hp; cases hp
        · exact hL0 y u hy hey p hp
      | IVoid _ => exact hInv.2.2.2.1
    · rw [hm']; exact hInv.2.2.2.2.1
    · exact (Classical.choose_spec (hLc X)).2 _ s' (LibCallL4.plainVAt_of hpw o s')
        (fun ht => hm' ▸ htfe ht)
    · refine ⟨fun x2 hx2 => ?_, ?_,
        ⟨hac' ▸ hActs.1, Equiv.Ops.HeapSite.liveMarks_mono hActs.2 hac' (by rw [hm']; exact Nat.le_refl _)⟩,
        ?_, by rw [hm']; exact hCG⟩
      · cases hx2
        exact ⟨hpc, rfl, hpt, rfl⟩
      · -- putchar-roots: closed by `rootsF4_push_nonptr` (an `i8` result is no root)
        have hsc : ∀ c, sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, c), md)]) =
            (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := fun c => by
          simp [Equiv.Corr.codeSlots, List.append_assoc]
        rw [hsc]
        refine rootsF4_push_nonptr hRoots (fun _ h => by cases h) (fun i => ?_) hm' hac'
        rw [Equiv.Whole.RelF1.locals_callWrite]
        cases id with
        | IId x' =>
          simp only [Equiv.Corr.slotOf, Option.some.injEq, lvF4, Equiv.Sim.RMLaw.lookup_add]
          by_cases h : x' = i
          · simp only [h, if_true, v8]
          · simp only [h, if_false]
        | IVoid _ => simp [Equiv.Corr.slotOf]
      · -- putchar-loglocals: `LocalsInLogG`/`MemInLogG` after `putchar` (the new local is an
        -- `i8`, the log, globals and Vellvm memory unchanged; closed by `inLogG_of`)
        intro x2 hx2
        cases hx2
        refine inLogG_of (hLGx x rfl) rfl (by rw [← hpst]; cases id <;> rfl)
          (by rw [← hpst]; cases id <;> rfl) fun i u hu _ => ?_
        rw [Equiv.Whole.RelF1.locals_callWrite] at hu
        rw [hpst]
        cases id with
        | IId x' =>
          rw [Equiv.Sim.RMLaw.lookup_add] at hu
          split at hu
          · cases hu; exact .inr rfl
          · exact .inl hu
        | IVoid _ => exact .inl hu

/-- **(c) `putchar(x)`, F4, with the outcome per argument**: the proof of
`call_step4_putchar`, keeping what it knows. Unless the oracle excuses the call (`ExcusedL4`), the
argument evaluates (`atomVal4`) to `poison`, and the call is UB on both sides (`CallUb4`), or to an
`i32` `x32`, and the call is a `LibStepBs` writing the byte `repr 8 (unsigned 32 x32)`, to a position
whose frame is `x.top` with the call removed. -/
theorem call_step4_putchar_bs (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar"))) args anns obs), md) :: rest')
    (hf : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.declNamesD q) :
    GlueF4.ExcusedL4 o cl ∨
      (args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some p.1.1) p.1.2) =
          some [DVALUE_Base DVALUE_Poison] ∧ GlueF4.CallUb4 F cv cl) ∨
      ∃ x32 : Vellvm.Numeric.Integers.bit_int 32,
        args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some p.1.1) p.1.2) =
          some [DVALUE_Base (DVALUE_I 32 x32)] ∧
        LibStepBs q F m o (fun μ' x' cv' cl' => R_F4 q ws m F genv o μ' x' cv' cl' ∧
            x'.top = { x.top with code := rest' }) μ x cv cl
          [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)] :=
  call_step4_putchar_bs_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (o := o) (hC := hC)
    (fr := fr) (hD := hD) (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩) (μ := μ) (x := x)
    (w := w) (d := d) (cv := cv) (cl := cl) (hH := hH) (hS := hS) (hG := hG) (hGLog := hGLog)
    (hLib := hLib) (hM := hM) (id := id) (dt := dt) (args := args) (anns := anns) (obs := obs)
    (md := md) (rest' := rest') (hcode := hcode) (hf := hf)

/-- `call_step4_putchar` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `call_step4_putchar` is the case `sigL4a?_of_sigL4?`. -/
theorem call_step4_putchar_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar"))) args anns obs), md) :: rest')
    (hf : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.declNamesD q) :
    StepF4Lib F m o q (R_F4 q ws m F genv o) μ x cv cl := by
  rcases call_step4_putchar_bs_a q ws m F genv o hC hD hL hH hS hG hGLog hLib hM id dt args anns obs md rest' hcode hf with h | ⟨-, h⟩ | ⟨_, -, h⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact .inr (.inl (LibStepBs.libStep h fun _ _ _ _ h => h.1))

/-- **(c) `putchar(x)`, F4**: `GlueF4.LibStep` (`LibIOF4.V.putchar_call_bytes` on LLVM2Lean's side,
`LibIOF4.V.putchar_tree` on Vellvm's), the result slot dead (D-0019). Proved. A `poison` argument is
UB on both sides inside the call (`GlueF4.CallUb4`, StepF4's alternative 8: `putchar_poison_ub`,
`LibIOF4.L.putchar_call_poison`). `hgo` is `globalOpd_of_callOkD4`, `hK` comes from `ActsF4`
and the resume's log and root conjuncts from `inLogG_of`/`rootsF4_push_nonptr`. -/
theorem call_step4_putchar (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar"))) args anns obs), md) :: rest')
    (hf : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.declNamesD q) :
    StepF4Lib F m o q (R_F4 q ws m F genv o) μ x cv cl :=
  call_step4_putchar_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (o := o) (hC := hC)
    (fr := fr) (hD := hD) (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩) (μ := μ) (x := x)
    (w := w) (d := d) (cv := cv) (cl := cl) (hH := hH) (hS := hS) (hG := hG) (hGLog := hGLog)
    (hLib := hLib) (hM := hM) (id := id) (dt := dt) (args := args) (anns := anns) (obs := obs)
    (md := md) (rest' := rest') (hcode := hcode) (hf := hf)

/-- **`puts`'s string has no zero within its object** (the third case; the
handoff from `puts_string_cases` to the UB case): the argument is the block pointer of `aid`'s
object, and its bytes from the argument up to the object's end, `xs`, none zero, load as `i8`s on
both sides. The object's end is the same on both sides (`μ.size aid` for Vellvm, `kk.size` for
LLVM2Lean; global-size agreement at the producer). -/
def PutsStrNoZero (μ : MemMap) (s : St) (st : FusedS) (dv0 : dvalue) (w0 : Val) : Prop :=
  ∃ (addr : Z) (aid : N) (bk : LLVM2Lean.IR.BlockId) (base : Z) (xs : List (BitVec 8))
      (aa : BitVec 64) (kk : LLVM2Lean.IR.BlockMeta),
    dv0 = DVALUE_Base (DVALUE_Pointer (addr, some [aid])) ∧
    w0 = .ptr (.val (Equiv.Ops.blockPtr bk addr base)) ∧ μ.ι.blockOf aid = some (bk, base) ∧
    (∀ y ∈ xs, y ≠ 0#8) ∧
    Equiv.Whole.LibIOF4.Puts.Loads st.1 addr (some [aid]) 0 (xs.map (fun y : BitVec 8 => Equiv.Bridge.Int.ofBV 8 y)) ∧
    addr.toInt - base.toInt + xs.length = (μ.size aid : Int) ∧
    (∀ i < xs.length, s.mem.loadU (.int 8) (.val ((Equiv.Ops.blockPtr bk addr base).add i)) 1 =
      .ok (.int 8 (.val (xs.getD i 0#8)))) ∧
    (LLVM2Lean.IR.PPtr.val (Equiv.Ops.blockPtr bk addr base)).addr? s.mem = some aa ∧
    s.mem.meta? bk = some kk ∧ s.mem.hiddenAt bk = false ∧
    s.mem.check (Equiv.Ops.blockPtr bk addr base) 1 1 .read = .ok kk ∧ kk.live ≠ .dead ∧
    (Equiv.Ops.blockPtr bk addr base).off.toNat + xs.length = kk.size ∧
    s.accessFree = true

/-- A block pointer at its base, moved by `i < 2 ^ 64`, has offset `i`. -/
theorem blockPtr_self_add_off (bk : BlockId) (addr : Z) (i : Nat) (hi : i < 2 ^ 64) :
    ((Equiv.Ops.blockPtr bk addr addr).add i).off.toNat = i := by
  simp [Ptr.add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

/-- **Each byte of a global's object is a covered `i8` read** (part of
`hstrF`): a live, visible, unpadded global/const block of positive size `μ.size aid`, aligned
(`0 < k.align`), inside the address space (`Mem.Wf.fits`), with no fragment byte, read through its
base pointer by an access-free state. -/
theorem global_str_facts {μ : MemMap} {s : St} {addr : Z} {aid : N} {bk : BlockId} {k : BlockMeta}
    (hb0 : bk ≠ 0) (hk : s.mem.meta? bk = some k) (hlive : k.live = .alive) (hhid : k.hidden = false)
    (hkind : k.kind = .global ∨ k.kind = .const) (hpad : ∀ o, μ.pad bk o = false)
    (hsz : k.size = μ.size aid) (hpos : 0 < k.size) (hal : 0 < k.align)
    (hfit : k.addr.toNat + k.size < 2 ^ 64)
    (hnf : ∀ o q j as, s.mem.byteAt bk o ≠ .frag q j as) (hA : s.accessFree = true) :
    ∃ aa : BitVec 64, 0 < k.size ∧ addr.toInt - addr.toInt + k.size = (μ.size aid : Int) ∧
      (Equiv.Ops.blockPtr bk addr addr).off.toNat + k.size = k.size ∧
      (∀ i < k.size,
        (0 ≤ addr.toInt + i - addr.toInt ∧ addr.toInt + i - addr.toInt < 2 ^ 64) ∧
        Equiv.Ops.AccessOk s.mem ((Equiv.Ops.blockPtr bk addr addr).add i) 1 1 (μ.size aid) false ∧
        μ.pad bk ((Equiv.Ops.blockPtr bk addr addr).add i).off.toNat = false ∧
        (∀ p j as, Byte.frag p j as ∉
          s.mem.readBytes bk ((Equiv.Ops.blockPtr bk addr addr).add i).off.toNat 1) ∧
        s.mem.check ((Equiv.Ops.blockPtr bk addr addr).add i) 1 1 .read = .ok k) ∧
      (PPtr.val (Equiv.Ops.blockPtr bk addr addr)).addr? s.mem = some aa ∧
      s.mem.meta? bk = some k ∧ s.mem.hiddenAt bk = false ∧ k.live ≠ .dead ∧
      s.accessFree = true := by
  have hoff0 : (Equiv.Ops.blockPtr bk addr addr).off.toNat = 0 := by
    have := blockPtr_self_add_off bk addr 0 (Nat.two_pow_pos 64); simpa only [Ptr.add_zero] using this
  have hld : k.live ≠ .dead := by rw [hlive]; decide
  refine ⟨k.addr + (Equiv.Ops.blockPtr bk addr addr).off, hpos, by rw [← hsz]; omega, by omega,
    fun i hi => ?_, Mem.addrOf_eq hk, hk, by simp [Mem.hiddenAt, hk, hhid], hld,
    hA⟩
  have hi64 : i < 2 ^ 64 := by omega
  have ho := blockPtr_self_add_off bk addr i hi64
  have hkb : ∀ k', s.mem.meta? ((Equiv.Ops.blockPtr bk addr addr).add i).blk = some k' → k' = k := by
    intro k' hk'
    simp only [Ptr.add_blk] at hk'
    rw [hk] at hk'; cases hk'; rfl
  have hacc : Equiv.Ops.AccessOk s.mem ((Equiv.Ops.blockPtr bk addr addr).add i) 1 1 (μ.size aid) false :=
    { notDead := fun k' hk' => (hkb k' hk') ▸ hld
      notHidden := fun k' hk' _ => (hkb k' hk') ▸ hhid
      aligned := fun k' hk' _ => (hkb k' hk') ▸ ⟨hal, Nat.mod_one _, Nat.mod_one _⟩
      writable := fun _ _ _ h => by cases h
      size := fun k' hk' _ => by rw [ho]; omega
      notFunc := fun k' hk' => by
        rw [hkb k' hk']; rcases hkind with h | h <;> rw [h] <;> decide }
  refine ⟨⟨by omega, by omega⟩, hacc, hpad _, ?_, ?_⟩
  · intro p j as hm
    simp [Mem.readBytes] at hm
    exact hnf _ _ _ _ hm.symm
  · rw [Mem.check_eq_ok_iff]
    refine ⟨hb0, hk, ?_, hhid, ?_, ?_, ⟨hal, .inl (Nat.mod_one _)⟩, .inl (Nat.mod_one _), ?_⟩
    · rw [hlive]; decide
    · intro h; cases h
    · rw [ho]; omega
    · intro _; exact Mem.reused_of_live_ne hld

/-- **`puts(@g)`'s argument facts** (`hstrF` of `call_step4_puts`):
`@g`'s pointer (`GlobalsInv`, `ArgSrc4`'s address case) is the base of the global's block (`GlobalsLog`:
`blockOf aid = (b, pv.1)`), whose `k.size = μ.size aid > 0` bytes (`memTyD_storeSize_pos`) are covered
`i8` reads (`global_str_facts`: `GlobalPtr`, `MemInv`, `BlockSane4`, `NoFrag4`'s global clause). -/
theorem puts_global_arg {q : Vellvm.Syntax.CFG.mcfg dtyp}
    {μ : MemMap} {genv : rmap dvalue} {s0 s : St} {σ : Equiv.Bridge.VState} {ex : Option local_id}
    {l l' : Vellvm.Semantics.Handlers.local_env} {ρ : Env}
    {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    (hG : Equiv.Whole.GlueF4.GlobalsInv μ q genv s0) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv s0.mem)
    (hFK : Equiv.Whole.GlueF3.FixedKept s0.mem s.mem)
    (hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ (s0.setMem s.mem) ex l')
    (hinv : Equiv.Ops.MemInv μ σ s.mem) (hBS : Equiv.Sim.BlockSane4.BlockSane4 μ s.mem)
    (hA : s.accessFree = true)
    {g : raw_id} (hgn : g ∈ Equiv.Corr.globNamesD q) {dt : dtyp} {dv0 : dvalue} {w0 : Val}
    (hat : Equiv.Sim.LocalsLive4.atomVal4 l genv (some dt) (EXP_Ident (ID_Global g)) = some dv0)
    (hsrc : Equiv.Sim.CallF4.ArgSrc4 μ s.mem l ρ dt (EXP_Ident (ID_Global g)) dv0 w0) :
    ∃ (addr : Z) (aid : N) (bk : LLVM2Lean.IR.BlockId) (base : Z) (aa : BitVec 64)
        (kk : LLVM2Lean.IR.BlockMeta) (n : Nat),
        dv0 = DVALUE_Base (DVALUE_Pointer (addr, some [aid])) ∧
        w0 = .ptr (.val (Equiv.Ops.blockPtr bk addr base)) ∧ μ.ι.blockOf aid = some (bk, base) ∧
        0 < n ∧ addr.toInt - base.toInt + n = (μ.size aid : Int) ∧
        (Equiv.Ops.blockPtr bk addr base).off.toNat + n = kk.size ∧
        (∀ i < n,
          (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
          Equiv.Ops.AccessOk s.mem ((Equiv.Ops.blockPtr bk addr base).add i) 1 1 (μ.size aid) false ∧
          μ.pad bk ((Equiv.Ops.blockPtr bk addr base).add i).off.toNat = false ∧
          (∀ p j as, LLVM2Lean.IR.Byte.frag p j as ∉
            s.mem.readBytes bk ((Equiv.Ops.blockPtr bk addr base).add i).off.toNat 1) ∧
          s.mem.check ((Equiv.Ops.blockPtr bk addr base).add i) 1 1 .read = .ok kk) ∧
        (LLVM2Lean.IR.PPtr.val (Equiv.Ops.blockPtr bk addr base)).addr? s.mem = some aa ∧
        s.mem.meta? bk = some kk ∧ s.mem.hiddenAt bk = false ∧ kk.live ≠ .dead ∧
        s.accessFree = true := by
  -- the global `vg` named `g`, its pointer in `genv` and its block
  simp only [Equiv.Corr.globNamesD, List.mem_map] at hgn
  obtain ⟨vg, hvg, rfl⟩ := hgn
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hvg
  obtain ⟨pv, pl, hpv, hpl, hr⟩ := hG i vg hi
  have hdv : dv0 = DVALUE_Base (DVALUE_Pointer pv) := by
    have : Maps.lookup vg.g_ident genv = some dv0 := by simpa [Equiv.Sim.LocalsLive4.atomVal4] using hat
    rw [show Maps.lookup vg.g_ident genv = RM.find vg.g_ident genv from rfl, hpv] at this
    cases this; rfl
  subst hdv
  obtain ⟨aid, b, k, haid, hb, hk, hst, -, hks⟩ := (globalsLogInv_of_fixedKept hFK hGLog).1 vg hvg pv hpv
  obtain ⟨addr, pr⟩ := pv
  have hpr : pr = some [aid] := by
    simp only [Equiv.Bridge.VPtr.aid?] at haid; split at haid <;> simp_all
  subst hpr
  simp only at hb
  -- LLVM2Lean's value: `ArgSrc4`'s address case
  rcases hsrc with ⟨_, he, -⟩ | ⟨q', rfl, hac, hgp⟩ | ht
  · cases he
  rotate_left
  · simp [Equiv.Corr.tatomD2, Equiv.Corr.atomD2, Equiv.Corr.atomD] at ht
  rcases hac with ⟨h, -⟩ | ⟨a', h, -⟩ | ⟨a', aid', b', base', h, hb', rfl, -⟩
  · cases h
  · cases h
  cases h
  rw [hb] at hb'; cases hb'
  obtain ⟨a2, aid2, b2, base2, k2, he2, hb2, hk2, hkind, hlive, hhid, hpad⟩ := hgp _ _ rfl
  cases he2
  rw [hb] at hb2; cases hb2
  rw [hk] at hk2; cases hk2
  -- the block's facts
  have hpos : 0 < k.size := by
    have hok := List.all_eq_true.1 (Equiv.Corr.f4frD?_globalOk hD) vg hvg
    simp only [Equiv.Corr.globalOkD, Bool.and_eq_true] at hok
    have := Equiv.Whole.RelF3Excused.memTyD_storeSize_pos hok.1.1.1.2
    omega
  have hnf : ∀ o q j as, s.mem.byteAt b o ≠ .frag q j as := by
    intro o q j as hf
    have h1 := (hNF b o q j as hf).1 i pl hpl
    cases hr with
    | alloc _ _ _ _ hb3 => rw [hb] at hb3; cases hb3; exact h1 rfl
  obtain ⟨aa, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := global_str_facts (μ := μ) (s := s) (addr := addr)
    (hinv.rel.inj.1 _ _ _ hb) hk hlive hhid hkind hpad hks hpos (hBS.align_pos hb hk)
    (hinv.wf.fits hk) hnf hA
  exact ⟨addr, aid, b, addr, aa, k, k.size, rfl, rfl, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- `libArgsOkD` at `puts`: its argument is `@g` for a global `g`. -/
theorem puts_arg_global {libs : List function_id} {gl : List global_id} {e : exp dtyp}
    (hf : Equiv.FragX.nm "puts" ∈ libs)
    (h : Equiv.Corr.libArgsOkD libs gl (Equiv.FragX.nm "puts") [e] = true) :
    ∃ g, e = EXP_Ident (ID_Global g) ∧ g ∈ gl := by
  have hc : libs.contains (Equiv.FragX.nm "puts") = true := List.elem_iff.2 hf
  have hne : (Equiv.FragX.nm "puts" == Equiv.FragX.nm "malloc") = false := by decide +kernel
  have hpp : (Equiv.FragX.nm "puts" == Equiv.FragX.nm "puts") = true := beq_self_eq_true _
  simp only [Equiv.Corr.libArgsOkD, hc, hne, hpp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g => exact ⟨g, rfl, List.elem_iff.1 h⟩
    | ID_Local _ => cases h
  | _ => cases h

/-- An access-free state with plain activations passes an untagged read. -/
theorem passes_nil_of_plain {s : St} (hA : s.accessFree = true)
    (hP : Equiv.Ops.HeapSite.PlainActs s.acts) : s.passes [] false = true := by
  simp only [StG.passes, List.all_nil, Bool.true_and, List.all_eq_true]
  intro a ha
  rw [Act.passes_nil]
  have h1 := ((Equiv.Ops.accessFree_iff s).1 hA).2.1 a ha
  have h2 := (hP a ha).1
  simp [Act.passesNone, h1, h2, Access.allows]

/-- `call_step4_puts` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `call_step4_puts` is the case `sigL4a?_of_sigL4?`. -/
theorem call_step4_puts_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "puts"))) args anns obs), md) :: rest')
    (hf : Equiv.FragX.nm "puts" ∈ Equiv.Corr.declNamesD q) :
    StepF4Lib F m o q (R_F4 q ws m F genv o) μ x cv cl := by
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRoots, hActs, hLGx, hCG⟩, hos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "puts"))) args anns obs), md) :: rest' :=
    hpcode.symm.trans hcode
  subst hrest
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hfn
    exact hW
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hw0 := hfacts.insts
  have hCR0 := hCR
  cases hCR0 with
  | @cons _ _ _ _ _ ic isr2 hI _ hCR2 =>
  rw [hins] at hw0
  obtain ⟨-, hw1⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  obtain ⟨hwc, -⟩ := wfList_cons hw1
  have hI0 := hI
  cases hI0 with
  | @call _ _ _ _ _ _ _ c hCRel =>
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "puts"))) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := Equiv.Corr.callOkD4_of_f4frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩
  obtain ⟨sN, hfe, hcno, hcal, hcty, hAR, hobs, hcc, hccs, hfaR, hrs, hmdv, hmd, htail⟩ := hCRel
  injection hfe with hfe; injection hfe with hfe; injection hfe with hfe
  subst hobs
  by_cases hx : GlueF4.ExcusedL4 o cl
  · exact .inr (.inr (.inl hx))
  have h0 : ∀ n, o.env n = 0 := by
    intro n; exact Classical.byContradiction fun hn => hx (.inr ⟨n, hn⟩)
  -- the callee is the declaration `puts`
  obtain ⟨dI, dc, hcE, hdI, hdn⟩ : ∃ dI dc, c.callee = .external dI ∧ m.decls[dI]? = some dc ∧
      string.ofString dc.name = string.ofString "puts" := by
    clear hAR hrs hcty hcno
    generalize c.callee = ce at hcal ⊢
    cases hcal with
    | @defined g fn hg hnm =>
      exfalso
      obtain ⟨dfg, -, -, -, -, -, hdgm, hnmg, -⟩ :=
        Equiv.Whole.CallGlue.callee_defn hC hT hg (inF4D_hA hD)
      have hdef : Equiv.FragX.nm "puts" ∈ Equiv.Corr.defNamesD q :=
        List.mem_map.2 ⟨dfg, hdgm, by rw [hnmg, hnm, ← hfe]; rfl⟩
      have h2 := (List.nodup_append.1 (Equiv.Corr.f4frD?_nodup hD)).1
      exact (List.nodup_append.1 h2).2.2 _ hf _ hdef rfl
    | external hd hn => exact ⟨_, _, rfl, hd, hn.trans hfe.symm⟩
    | intrinsic hi =>
      exfalso
      have h0 : Equiv.Corr.memIntr? (string.ofString "puts") = none := by decide +kernel
      rw [← hfe, h0] at hi; cases hi
  -- the declaration's facts
  have hname : dc.name = "puts" := Equiv.Corr.ofString_inj hdn
  obtain ⟨vd, hvd, hrel⟩ := hC.decl_at hdI
  have hvdm : vd ∈ q.m_declarations := (List.mem_filter.1 hvd).1
  have hpin : Equiv.Corr.pinnedFn? dc.name = some .puts := by rw [hname]; rfl
  have hbi : dc.builtin? = some .puts := hrel.builtin hpin
  have hdty : dc.ty = LLVM2Lean.IR.Libc.Fn.puts.ty := hrel.ty_eq hpin
  have hdok := List.all_eq_true.1 (Equiv.Corr.f4frD?_declOk hD) vd hvdm
  simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hdok
  obtain ⟨⟨⟨⟨⟨-, hpa1⟩, hpa2⟩, hinert⟩, -⟩, -⟩ := hdok
  have hplain := LibIOPlainF4.declRel_plain hrel hinert
  have hlsE : vd.dc_param_attrs.2.all List.isEmpty = true := by
    rw [List.all_eq_true] at hpa2 ⊢
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hit : i < dc.ty.params.length := Nat.lt_of_lt_of_le hi hrel.2.2.1.2.1
    have hr := hrel.2.2.1.1 i _ (List.getElem?_eq_getElem hit)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr
    rw [Equiv.Sim.CallF4.pattr_immarg_nil hr (hpa2 _ hl)]; rfl
  have hpaE : ∀ a ∈ dc.paramAttrs, a = {} := by
    have := hrel.2.2.1.all_empty hlsE
    simpa [List.all_eq_true] using this
  have hraE : dc.retAttrs = {} := by
    have h := hrel.2.1
    rw [List.isEmpty_iff.1 hpa1] at h
    exact h.nil_eq
  -- the call's facts (as `CallF4.call_sim4`)
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hwc
  have hcall' := hcall
  simp only [Equiv.Corr.callOkD4, Bool.and_eq_true] at hcall'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hlibA⟩, -⟩, hFa⟩, hann⟩, -⟩, -⟩, -⟩, -⟩ := hcall'
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hann
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 q d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.noDead_of_f4frD hD hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hARm := argsRel_mask hnmD hAR
  have hpa0 : args.all (fun p => p.2.isEmpty) = true := by
    refine Equiv.Sim.CallF4.args_immarg_nil hAR ?_
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hxa : ∀ p ∈ args, Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) p.1.2 := by
    intro p hp y hy
    have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 p hp)
  have hpo : ∀ p ∈ args, Equiv.Corr.opdPtrOkD p.1 = true := by
    intro p hp
    have h := Equiv.Corr.ptrConstOkD_of_f4frD hD hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.all_eq_true, List.mem_map] at h2
    exact h2 _ ⟨p, hp, rfl⟩
  -- `GlobalOpd m` at the arguments: `callOkD4`'s typed F4 atoms
  have hgo : ∀ p ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m p.1.2 := globalOpd_of_callOkD4 hC hcall
  have hLL : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := localsLive4_of_liveF4 hInv.1
    rwa [hpst] at this
  have hFt : args.all (fun p => Equiv.Corr.tatomD4 (Equiv.Corr.globNamesD q) p.1 && Equiv.Corr.opdPtrOkD p.1) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this ⊢
    exact ⟨this.1, hpo p hp'⟩
  have hc : ∀ a ∈ c.args, Opd.check m _ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
  obtain ⟨dvs, vsL, hvs, hl1, hl2, hp⟩ :=
    Equiv.Sim.CallF4.args_sim4 (o := o) hE hLL hGL hMF.inv.wf.nonnull hARm hFt hgo hxa hc
  obtain ⟨hpa, hat, hlen⟩ := Equiv.Sim.Call.ArgsRel.attrs hAR hpa0
  have hra0 : ann_ret_attributes anns = [] := Equiv.Sim.Call.ann_ret_attributes_tail anns hann'
  have hfa : ann_fun_attributes anns = [] := Equiv.Sim.Call.ann_fun_attributes_tail anns hann'
  have hattrs : c.attrs = {} := by
    rw [hfa] at hfaR; exact Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  have hra : (ann_ret_attributes anns).isEmpty = true := by simp [hra0]
  rw [hra0] at hrs
  have hrattrs : c.retAttrs = {} := hrs.nil_eq.1
  have hmt : c.tail ≠ .musttail := htail ▸ Equiv.Sim.Call.tailTr_ne_musttail anns hann'
  have hfty : dc.ty = c.fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hcE, hdI, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == c.fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  have hva : c.fty.varargs = false := by rw [← hfty, hdty]; rfl
  have hcty' := hcty
  unfold Equiv.Corr.CallTyRel at hcty'
  rw [hva] at hcty'
  simp only [Bool.false_eq_true, ↓reduceIte] at hcty'
  obtain ⟨htyr, hpar⟩ := hcty'
  -- the single `ptr` argument
  have hpars : c.args.map (·.ty) = [.ptr 0] := by rw [← hpar, ← hfty, hdty]; rfl
  obtain ⟨a0, ha0, ha0t⟩ : ∃ a0, c.args = [a0] ∧ a0.ty = .ptr 0 := by
    cases hca : c.args with
    | nil => rw [hca] at hpars; cases hpars
    | cons a0 t =>
      rw [hca] at hpars
      cases t with
      | nil => exact ⟨a0, rfl, by simpa using hpars⟩
      | cons _ _ => simp at hpars
  have hal : args.length = 1 := by rw [← hlen, ha0]; rfl
  obtain ⟨p0, rfl⟩ : ∃ p0, args = [p0] := by
    match args, hal with
    | [p0], _ => exact ⟨p0, rfl⟩
  obtain ⟨dv0, rfl⟩ : ∃ dv0, dvs = [dv0] := by
    match dvs, hl1 with
    | [dv0], _ => exact ⟨dv0, rfl⟩
  obtain ⟨w0, rfl⟩ : ∃ w0, vsL = [w0] := by
    rw [ha0] at hl2
    match vsL, hl2 with
    | [w0], _ => exact ⟨w0, rfl⟩
  obtain ⟨hev0, hT0, hV0, hpl0, hO0, hat0, hps0, hsrc0⟩ := hp 0 p0 a0 dv0 w0 rfl (by rw [ha0]; rfl) rfl rfl
  -- Vellvm: `puts`'s library entry, bound at `fv`
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  have hmemL : (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "puts"),
      Vellvm.Semantics.Libraries.puts_denotation) ∈
      Vellvm.Semantics.Libraries.library_functions q.m_declarations := by
    unfold Vellvm.Semantics.Libraries.library_functions
    refine List.mem_filter.2 ⟨List.mem_cons.2 (.inl (Prod.ext (by decide +kernel) rfl)), ?_⟩
    refine List.any_eq_true.2 ⟨_, hf, ?_⟩
    simp only [decide_eq_true_eq]; rfl
  obtain ⟨fv, hfvg, hlk⟩ := hLib _ hmemL
  have hfv : Maps.lookup (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "puts")) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst]; exact hfvg
  -- GAP(puts-string): the string read by `puts(@g)`. Three cases:
  -- (i) the argument is a pointer into the block of an allocation `aid` (`@g`'s, `libArgsOkD`)
  -- whose bytes from it, up to and including the first zero, are `i8`s readable on LLVM2Lean's side
  -- (`MemInv` at `@g`'s initialised, unpadded, fragment-free block; `RunHypF4.PutsDefined` for the
  -- bytes); (ii) the segment is excused (`ExcusedV4`: `PutsPoisonV`, D-0049, or F3's `Bad`);
  -- (iii) UB on both sides inside the call (`GlueF4.CallUb4`, StepF4's alternative 8): no zero within
  -- `@g`'s object (an unterminated global, or its last zero overwritten), so Vellvm's `i8` load past
  -- the object in `i8_str_index` is UB (`Read_byte`/`access_allowed`) and LLVM2Lean's `readCStr` is
  -- `Mem.ub`. Not `StepF3G`'s alternative 2: its runners need not have
  -- the call-UB law.
  have hstr3 : (∃ (addr : Z) (aid : N) (bk : LLVM2Lean.IR.BlockId) (base : Z) (xs : List (BitVec 8))
      (aa : BitVec 64) (kk : LLVM2Lean.IR.BlockMeta),
      dv0 = DVALUE_Base (DVALUE_Pointer (addr, some [aid])) ∧
      w0 = .ptr (.val (Equiv.Ops.blockPtr bk addr base)) ∧ μ.ι.blockOf aid = some (bk, base) ∧
      (∀ y ∈ xs, y ≠ 0#8) ∧
      (∀ i ≤ xs.length,
        (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
        Equiv.Ops.AccessOk s.mem ((Equiv.Ops.blockPtr bk addr base).add i) 1 1 (μ.size aid) false ∧
        μ.pad bk ((Equiv.Ops.blockPtr bk addr base).add i).off.toNat = false ∧
        (∀ p j as, LLVM2Lean.IR.Byte.frag p j as ∉
          s.mem.readBytes bk ((Equiv.Ops.blockPtr bk addr base).add i).off.toNat 1) ∧
        s.mem.loadU (.int 8) (.val ((Equiv.Ops.blockPtr bk addr base).add i)) 1 =
          .ok (.int 8 (.val ((xs ++ [0#8]).getD i 0#8)))) ∧
      (LLVM2Lean.IR.PPtr.val (Equiv.Ops.blockPtr bk addr base)).addr? s.mem = some aa ∧
      s.mem.meta? bk = some kk ∧ s.mem.hiddenAt bk = false ∧
      s.mem.check (Equiv.Ops.blockPtr bk addr base) 1 1 .read = .ok kk ∧ kk.live ≠ .dead ∧
      xs.length ≤ kk.size ∧ s.accessFree = true) ∨
      GlueF4.ExcusedV4 q F x cv ∨ PutsStrNoZero μ s st dv0 w0 := by
    -- `hstrF` (proved, `puts_global_arg`): the argument is `@g` (`libArgsOkD`), its value is the base
    -- pointer of `@g`'s block (`GlobalsInv`, `ArgSrc4`'s `AddrCase4`, `GlobalsLog`), its object has
    -- `n > 0` bytes, the same on both sides (`μ.size aid = kk.size`, global-size
    -- agreement), and each of them is a covered `i8` access (`AccessOk` with `kk.align > 0` by
    -- `BlockSane4`, no padding by `GlobalPtr`, no fragment by `NoFrag4` at a global's block, the read
    -- check), and the read passes `s`'s actions (`PlainActs`, `accessFree`).
    have hstrF : ∃ (addr : Z) (aid : N) (bk : LLVM2Lean.IR.BlockId) (base : Z) (aa : BitVec 64)
        (kk : LLVM2Lean.IR.BlockMeta) (n : Nat),
        dv0 = DVALUE_Base (DVALUE_Pointer (addr, some [aid])) ∧
        w0 = .ptr (.val (Equiv.Ops.blockPtr bk addr base)) ∧ μ.ι.blockOf aid = some (bk, base) ∧
        0 < n ∧ addr.toInt - base.toInt + n = (μ.size aid : Int) ∧
        (Equiv.Ops.blockPtr bk addr base).off.toNat + n = kk.size ∧
        (∀ i < n,
          (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
          Equiv.Ops.AccessOk s.mem ((Equiv.Ops.blockPtr bk addr base).add i) 1 1 (μ.size aid) false ∧
          μ.pad bk ((Equiv.Ops.blockPtr bk addr base).add i).off.toNat = false ∧
          (∀ p j as, LLVM2Lean.IR.Byte.frag p j as ∉
            s.mem.readBytes bk ((Equiv.Ops.blockPtr bk addr base).add i).off.toNat 1) ∧
          s.mem.check ((Equiv.Ops.blockPtr bk addr base).add i) 1 1 .read = .ok kk) ∧
        (LLVM2Lean.IR.PPtr.val (Equiv.Ops.blockPtr bk addr base)).addr? s.mem = some aa ∧
        s.mem.meta? bk = some kk ∧ s.mem.hiddenAt bk = false ∧ kk.live ≠ .dead ∧
        s.accessFree = true := by
      have hlibA' : Equiv.Corr.libArgsOkD (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q)
          (Equiv.FragX.nm "puts") [p0.1.2] = true := by simpa using hlibA
      obtain ⟨g, hge, hgn⟩ := puts_arg_global hf hlibA'
      have hat0' := hat0
      rw [hge] at hat0'
      rw [hge] at hsrc0
      exact puts_global_arg hD hG hGLog hInv.2.2.1 hInv.2.2.2.1 hMF.inv hInv.2.2.2.2.2
        hFL.2.2.2.2.2.1 hgn hat0' hsrc0
    obtain ⟨addr, aid, bk, base, aa, kk, n, rfl, rfl, hι, hn0, hvsz, hksz, hbyte, haa, hkk, hhid,
      hkl, hpass⟩ := hstrF
    have hck0 : s.mem.check (Equiv.Ops.blockPtr bk addr base) 1 1 .read = .ok kk := by
      have := (hbyte 0 hn0).2.2.2.2
      rwa [LLVM2Lean.IR.Ptr.add_zero] at this
    rcases Equiv.Whole.PutsStrF4.puts_string_cases F μ st s.mem hMF.inv.rel addr aid bk base hι kk n
        hbyte with ⟨xs, hl, hnz, hP⟩ | ⟨k, hk, hj, dk, hdk, hbad⟩ | ⟨xs, hl, hnz, hLd, hP⟩
    · exact .inl ⟨addr, aid, bk, base, xs, aa, kk, rfl, rfl, hι, hnz, hP, haa, hkk, hhid, hck0, hkl,
        by omega, hpass⟩
    · -- (ii) a non-`i8` byte before any zero: `PutsPoisonV` at `x` itself (D-0049)
      refine .inr (.inl (GlueF4.putsPoisonV_excused ⟨x, .refl x, hS, ?_⟩))
      have hat0' : Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some p0.1.1) p0.1.2 =
          some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
        rw [hpst, hgst]; exact hat0
      refine ⟨id, dt, _, p0.1.1, p0.1.2, p0.2, anns, _, md, rest', fv, (addr, some [aid]), k, dk,
        hcode, Equiv.Whole.PutsStrF4.evalTo_global (hpst ▸ hfv), hlk,
        fun r _ kk' => Equiv.Sim.InstrF4Mem.VRun_atom4 r _ _ kk' _ _ hat0', ?_, ?_, hbad⟩
      · intro j hjk; rw [hpst]; exact hj j hjk
      · rw [hpst]; exact hdk
    · exact .inr (.inr ⟨addr, aid, bk, base, xs, aa, kk, rfl, rfl, hι, hnz, hLd, by omega,
        fun i hi => hP i (by omega), haa, hkk, hhid, hck0, hkl, by omega, hpass⟩)
  -- (tail-hide): a `tail` call is only in a function without `alloca`
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := by
      rcases Equiv.Corr.tail_ok3 hann with h | ⟨_, h⟩ | h
      · rw [← htail, h] at ht; cases ht
      · exact h
      · rw [← htail, h] at ht; cases ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hR
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact hFL.2.2.2.2.2.2 cl.fn hfn hhl
  obtain ⟨cE, cfty, cargs, cat, crat, ctk, cmd, ccc⟩ := c
  simp only at hcE hattrs hrattrs hmd hccs ha0 hfty hva hmt htfe
  subst hcE hattrs hrattrs hmd hccs ha0
  have hpaB : dc.paramAttrs.all (· == {}) = true := List.all_eq_true.2 fun a ha => by simp [hpaE a ha]
  have hev : ∀ p ∈ [a0].zip [w0],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ LibCallL4.PlainVAt o s p.2 := by
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact ⟨Equiv.Sim.CallF4.evalsTo_run hev0, hpl0⟩
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ
        (fun v => instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push v) isr2)
        (.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩))).run o s =
        Equiv.Sim.Call.thenK ((Module.call {} m ⟨.decl dI, [w0],
          [a0].map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), LibCallL4.PlainVAt o s₂ w → (ctk = .tail → LLVM2Lean.IR.TopFrameEmpty s₂.mem) →
        kL (.ret w) s₂ = (blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push w) isr2)).run o s₂ := by
    intro X
    exact LibCallL4.blockStep_declCall_k hdI hfty hva hat hpaB hraE hplain.returnsTwice hmt
      (fun ht => ⟨hcb_of_InF4L_a hL hfn, htfe ht⟩) rfl hev
  -- LLVM2Lean: `puts`'s run
  -- every live action of `s` is kinds-free (`hK`): `ActsF4`'s `PlainActs`
  have hK : s.acts.all (·.kindsFree) = true := Equiv.Ops.HeapSite.hK_of_plain hActs.1
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string.ofString "puts") = none := by
    decide +kernel
  rcases hstr3 with ⟨addr, aid, bk, base, xs, aa, kk, rfl, rfl, hι, hnz, hacc, hpa', hkk, hhid, hck, hkl,
    hsz, hpass⟩ | hxv | hnzc
  rotate_left
  · exact .inl hxv
  · -- (iii) no zero within `@g`'s object: UB on both sides inside the call (`GlueF4.CallUb4`, StepF4's
    -- alternative 8). Vellvm: the `i8` load past the object in `i8_str_index` is UB
    -- (`Puts.puts_callUbSpec_past`), reached under `CallUbLaw`; LLVM2Lean: `readCStr` past the block
    -- is UB (`PutsUbF4L.puts_call_past`: call lift with `readCStr_ub_of_loads`).
    obtain ⟨addr, aid, bk, base, xs, aa, kk, rfl, rfl, hι, hnz, hlv, hend, hlL, haa, hkk, hhid, hck,
      hkl, hszk, hpass⟩ := hnzc
    have hdvsU : [p0].mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
        some [DVALUE_Base (DVALUE_Pointer (addr, some [aid]))] := by rw [hgst]; exact hvs
    obtain ⟨msg, hcus⟩ := Equiv.Whole.LibIOF4.Puts.puts_callUbSpec_past F fv hlk hT.1 dt p0.1.1
      (anns_cconv anns) μ s.mem st hMF.inv.rel addr aid bk base hι (xs.map (fun y : BitVec 8 => Equiv.Bridge.Int.ofBV 8 y))
      (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact Equiv.Whole.LibIOF4.Puts.ne_zero_eq z (hnz z hz))
      hlv (by rw [List.length_map]; exact hend)
    obtain ⟨msg', s', hL⟩ := Equiv.Whole.PutsUbF4L.puts_call_past m dI dc (Equiv.Ops.blockPtr bk addr base)
      xs ([a0].map (·.ty)) {} o s hdI hbi (replaces_puts m) hplain.meet_empty hpaE hK aa haa hMF.inv.wf kk
      hkk hck hkl hnz hlL hszk
    refine .inr (.inr (.inr ⟨msg, msg', s', ?_, ?_⟩))
    · intro T O r hr _ _ hcu k
      refine (hV r hr k).trans ?_
      rw [bind_bind, denote_code_cons, bind_bind]
      refine (Equiv.Sim.CallF4.VRun_call_to_event4 r id dt (string.ofString "puts") [p0] anns md cv.va hint
        hpa hfa _ st _ fv hdvsU hfv).trans ?_
      exact hcu _ _ st _ (by rw [hr]; exact hcus)
    · intro X
      obtain ⟨kL, hkL, -⟩ := hLc X
      rw [hrun X]
      show (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ _ _)).run o s = _
      rw [hkL, hL]
      rfl
  -- both sides of `puts` on the string (`LibIOPutsPlainF4.puts_agree`)
  let bsV : List Vellvm.Semantics.VellvmIntegers.int8 :=
    xs.map (fun y : BitVec 8 => Equiv.Bridge.Int.ofBV 8 y) ++ [Vellvm.Numeric.Integers.repr 8 10]
  have hagree := fun {T O : Type} (r : Runner T O) (K : dvalue ⊕ dvalue → CFGtop T) =>
    Equiv.Whole.LibIOPutsPlainF4.puts_agree r (anns_cconv anns) dt p0.1.1 K μ st s.mem hMF.inv addr aid
      bk base hι xs hnz hacc m dI dc aa ([a0].map (·.ty)) {} o s rfl h0 hdI hbi (replaces_puts m)
      hplain.meet_empty hpaE hK (mayRunThreads_F4 hC hD) hpa' kk hkk hhid hck hkl hsz hpass hos
  obtain ⟨s', hs', hm', hac', hav', hat', haf', had'⟩ :=
    (hagree (VRunner (mcfg_ctx F) Unit) (fun _ => Ret ())).2
  -- Vellvm: the call instruction up to its call event, `puts`'s output, and the call's write
  have hdvs : [p0].mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
      some [DVALUE_Base (DVALUE_Pointer (addr, some [aid]))] := by rw [hgst]; exact hvs
  let v8 : dvalue := DVALUE_Base (DVALUE_I 8 (Vellvm.Numeric.Integers.zero 8))
  let kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue) := fun y =>
    ITree.bind (Equiv.Sim.Call.callPost id dt anns md y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term))
  have hVc : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv [(p0.1.1, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))]))
          (fun y => ITree.bind (kV y) k)) st) ∧
      ∃ k' : Unit → MCFGbot O,
        TauTo (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv [(p0.1.1, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))]))
          (fun y => ITree.bind (kV y) k)) st) (Vis (.inl1 (IO_stdout bsV)) k') ∧
        TauTo (k' ()) (r.run (ITree.bind (kV (.inr v8)) k) st) := by
    intro T O r hr hlaw k
    refine ⟨(hV r hr k).trans ?_, ?_⟩
    · rw [bind_bind, denote_code_cons, bind_bind]
      refine (Equiv.Sim.CallF4.VRun_call_to_event4 r id dt (string.ofString "puts") [p0] anns md cv.va hint
        hpa hfa _ st _ fv hdvs hfv).trans (.of_eq ?_)
      simp only [kV, bind_bind]; rfl
    · refine hlaw _ _ st _ (.inr v8) st ?_
      rw [hr]; exact puts_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) addr aid bsV st fun r K => (hagree r K).1
  have hpw : Equiv.Sim.InstrF2.PlainV (.int 32 (.val (BitVec.ofNat 32 1))) :=
    fun what _ => by
      unfold checkAttrsAll
      simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl, ValMd.applyLeaf]
      intro h; exact absurd rfl h
  have hfuel' : Equiv.Whole.RelF1.nCalls rest' < cl.fuel := by
    have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt
      (EXP_Ident (ID_Global (Equiv.FragX.nm "puts"))) [p0] anns [] md
    simp only [List.nil_append] at hfn
    omega
  refine .inr (.inl ⟨dt, anns_cconv anns, fv, [(p0.1.1, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))], kV, st, st,
    Vellvm.Semantics.Libraries.puts_denotation,
    bsV, v8, dI, dc,
    [Val.ptr (.val (Equiv.Ops.blockPtr bk addr base))], [a0].map (·.ty), {},
    .int 32 (.val (BitVec.ofNat 32 1)), s, s',
    fun X => Classical.choose (hLc X), hVc, hlk, .inl rfl, hdI, .inl hbi, ?_, ?_, μ,
    ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩,
    Equiv.Bridge.MemMap.Le.refl μ, ?_, rfl, Equiv.Whole.RunHypF3.LogExt.refl _,
    Equiv.Whole.RelF1.nCalls rest', hfuel', ?_⟩)
  · intro X
    rw [hrun X, Equiv.Whole.GlueF1.thenL_eq_thenK]
    exact (Classical.choose_spec (hLc X)).1
  · exact hs'
  · -- F4's run machine: the `puts` call as one `LibCallStep.io`
    obtain ⟨xtop, xcs, xst, xlog⟩ := x
    simp only at hpst hcode
    subst hpst
    refine GlueF4.VSteps4.single ⟨.inr ⟨GlueF4.LibCallStep.io xtop _ rest' xcs xst xst
      (Equiv.Sim.Call.callWrite id v8 xst) xlog dt (anns_cconv anns) fv
      [(p0.1.1, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))] (Equiv.Sim.Call.callPost id dt anns md) _
      bsV hcode ?_
      (by simp only [GlueF4.libIntr?]; decide +kernel) hlk (.inl rfl),
      GlueF4.LibHeadOK.of_io hcode (GlueF4.libIO?_puts hf)⟩, by cases id <;> rfl⟩
    intro T O r hr hlaw k
    refine ⟨(Equiv.Sim.CallF4.VRun_call_to_event4 r id dt (string.ofString "puts") [p0] anns md xtop.va hint
        hpa hfa _ xst _ fv hdvs hfv), ?_⟩
    obtain ⟨k', h1, h2⟩ := hlaw _ _ xst _ (.inr v8) xst (by
      rw [hr]; exact puts_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) addr aid bsV xst fun r K => (hagree r K).1)
    exact ⟨k', h1, h2.trans (Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k xst v8)⟩
  · -- the resumed pair: `R_F4` mid-block after the call, the result slot dead (D-0019)
    have hpost : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind (kV (.inr v8)) k) st)
          (r.run (ITree.bind (ITree.bind (denote_code rest' cv.va) (fun _ => denote_terminator vb.blk_term)) k)
            (Equiv.Sim.Call.callWrite id v8 st)) := by
      intro T O r _ k
      simp only [kV, bind_bind]
      exact Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv _ st v8
    have hdead : ∀ x', id = .IId x' → x' ∈ Equiv.Corr.deadF4 q d := by
      intro x' hid
      subst hid
      refine List.mem_flatMap.2 ⟨vb, hmem, List.mem_filterMap.2 ⟨_, hci, ?_⟩⟩
      have hc : (Equiv.Corr.declNamesD q).contains (Equiv.FragX.nm "puts") = true :=
        List.contains_iff_mem.2 hf
      simp only [hc, Bool.and_true]
      rw [ite_cond_eq_true _ _ (by decide +kernel)]
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hR hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    have hGK : GlueF4.GlobsKept s.mem s'.mem := by
      rw [hm']; exact GlueF4.GlobsKept.refl _
    have hFK : Equiv.Whole.GlueF3.FixedKept s.mem s'.mem := by
      rw [hm']; exact Equiv.Whole.GlueF3.FixedKept.refl _
    refine ⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, hH, hG, hGLog, hLib, Or.inr ?_⟩
    · rw [hpt, ← hS.2.1]
      exact hpost r hr k
    refine ⟨lb, b, isp ++ [.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩], isr2,
      ρ.push (.int 32 (.val (BitVec.ofNat 32 1))), s', ⟨vb, sc0,
      pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Equiv.FragX.nm "puts"))) [p0] anns []), md)], rest',
      Equiv.Sim.Call.callWrite id v8 st,
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, hpost, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL ⟨hav', hac', hat', by rw [hm']⟩ (haf'.trans hFL.2.2.2.2.2.1), ?_,
      globalsLive4_resume hGL (Equiv.Bridge.MemMap.Le.refl μ) hFK hGK (by rw [had']), by rw [had']; exact hAd,
      hPd, ⟨?_, ?_, ?_, ?_, ?_, by rw [hm']; exact hInv.2.2.2.2.2⟩, fun X => ?_, Nat.le_refl _, ?_⟩, ?hosL⟩
    case hosL =>
      -- `puts` keeps the OS state: the module makes no system call (`noOsCalls_of_setting`, C2)
      exact os_of_run (Module.call_keepsOs {} m (noOsCalls_of_setting hC hD hL.1) _) hs' hos
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · rw [Equiv.Whole.RelF1.locals_callWrite]
      have hE' := EnvRel.push_none (t := cfty.ret)
        (w := .int 32 (.val (BitVec.ofNat 32 1))) hE
      cases id with
      | IId x' =>
        have hmx : (Equiv.Corr.deadF4 q d).contains x' = true := List.contains_iff_mem.2 (hdead x' rfl)
        have := envRel_add_notin v8 hE' (by
          simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.append_nil,
            List.mem_append, not_or]
          exact ⟨not_mem_maskSc (hx x' rfl), by simp⟩)
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc, hdead x' rfl] using this
      | IVoid n =>
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc] using hE'
    · exact ⟨by cases id <;> exact hFV0, by cases id <;> exact hgst, hgs0⟩
    · rw [hm']; cases id <;> exact hMF
    · rw [hm']
      refine liveF4_resume (v := v8) hInv.1 (Equiv.Bridge.MemMap.Le.refl μ) ?_ rfl rfl rfl
        (Equiv.Whole.RunHypF3.LogExt.refl _) (Equiv.Whole.GlueF3.StackKept.refl _)
        (Equiv.Whole.GlueF3.FixedKept.refl _) (GlueF4.GlobsKept.refl _) rfl
        hInv.1.1.2.2.2 hInv.1.2.1 hInv.1.2.2.2.2.2 hInv.1.2.2.2.2.1 hInv.1.2.2.1
      intro i u hu
      simp only [Equiv.Whole.RelF1.locals_callWrite] at hu
      rw [hpst]
      cases id with
      | IId x' =>
        simp only [Equiv.Sim.RMLaw.lookup_add] at hu
        split at hu
        · exact .inr (Option.some.inj hu).symm
        · exact .inl hu
      | IVoid _ => exact .inl hu
    · rw [hm']; exact hInv.2.1
    · rw [hm']; exact hInv.2.2.1
    · rw [hm', Equiv.Whole.RelF1.locals_callWrite, ← hpst]
      cases id with
      | IId x' =>
        intro b o q' j as hf
        obtain ⟨hG0, hL0⟩ := hInv.2.2.2.1 b o q' j as hf
        refine ⟨hG0, fun y u hy hey p hp => ?_⟩
        rw [Equiv.Sim.RMLaw.lookup_add] at hy
        split at hy
        · cases hy; simp only [v8] at hp; cases hp
        · exact hL0 y u hy hey p hp
      | IVoid _ => exact hInv.2.2.2.1
    · rw [hm']; exact hInv.2.2.2.2.1
    · exact (Classical.choose_spec (hLc X)).2 _ s' (LibCallL4.plainVAt_of hpw o s')
        (fun ht => hm' ▸ htfe ht)
    · refine ⟨fun x2 hx2 => ?_, ?_,
        ⟨hac' ▸ hActs.1, Equiv.Ops.HeapSite.liveMarks_mono hActs.2 hac' (by rw [hm']; exact Nat.le_refl _)⟩,
        ?_, by rw [hm']; exact hCG⟩
      · cases hx2
        exact ⟨hpc, rfl, hpt, rfl⟩
      · -- puts-roots: closed by `rootsF4_push_nonptr` (an `i32` result is no root)
        have hsc : ∀ c, sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, c), md)]) =
            (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := fun c => by
          simp [Equiv.Corr.codeSlots, List.append_assoc]
        rw [hsc]
        refine rootsF4_push_nonptr hRoots (fun _ h => by cases h) (fun i => ?_) hm' hac'
        rw [Equiv.Whole.RelF1.locals_callWrite]
        cases id with
        | IId x' =>
          simp only [Equiv.Corr.slotOf, Option.some.injEq, lvF4, Equiv.Sim.RMLaw.lookup_add]
          by_cases h : x' = i
          · simp only [h, if_true, v8]
          · simp only [h, if_false]
        | IVoid _ => simp [Equiv.Corr.slotOf]
      · -- puts-loglocals: `LocalsInLogG`/`MemInLogG` after `puts` (the new local is an
        -- `i32`, the log, globals and Vellvm memory unchanged; closed by `inLogG_of`)
        intro x2 hx2
        cases hx2
        refine inLogG_of (hLGx x rfl) rfl (by rw [← hpst]; cases id <;> rfl)
          (by rw [← hpst]; cases id <;> rfl) fun i u hu _ => ?_
        rw [Equiv.Whole.RelF1.locals_callWrite] at hu
        rw [hpst]
        cases id with
        | IId x' =>
          rw [Equiv.Sim.RMLaw.lookup_add] at hu
          split at hu
          · cases hu; exact .inr rfl
          · exact .inl hu
        | IVoid _ => exact .inl hu

/-- **(c) `puts(@g)`, F4**: `GlueF4.LibStep` through `LibIOPutsPlainF4.puts_agree` (the string's
bytes read from the argument's block under `MemInv`), `ExcusedV4` (`PutsPoisonV`, a non-`i8`
byte, D-0049), or UB on both sides inside the call (`GlueF4.CallUb4`, StepF4's alternative 8: no
zero within the object, so Vellvm's load past it, `Puts.puts_callUbSpec_past`, and LLVM2Lean's
`readCStr`, `PutsUbF4L.puts_call_past`, are both UB). Proved by the same steps as `call_step4_putchar`:
`hstrF` inside `hstr3` (the argument is `@g`'s
block pointer and each byte of its object from it is a covered `i8` access) is `puts_global_arg`.
`hstr3` (the string's facts on both sides, the excused segment, or `PutsStrNoZero`) follows from
it by `PutsStrF4.puts_string_cases`.
`hgo` is `globalOpd_of_callOkD4`. At the resume, `LocalsInLogG`/`MemInLogG` come
from `inLogG_of` and `RootsF4` from `rootsF4_push_nonptr` (the `i32` result is no pointer). -/
theorem call_step4_puts (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "puts"))) args anns obs), md) :: rest')
    (hf : Equiv.FragX.nm "puts" ∈ Equiv.Corr.declNamesD q) :
    StepF4Lib F m o q (R_F4 q ws m F genv o) μ x cv cl :=
  call_step4_puts_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (o := o) (hC := hC)
    (fr := fr) (hD := hD) (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩) (μ := μ) (x := x)
    (w := w) (d := d) (cv := cv) (cl := cl) (hH := hH) (hS := hS) (hG := hG) (hGLog := hGLog)
    (hLib := hLib) (hM := hM) (id := id) (dt := dt) (args := args) (anns := anns) (obs := obs)
    (md := md) (rest' := rest') (hcode := hcode) (hf := hf)

/-- `call_step4_lib` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `call_step4_lib` is the case `sigL4a?_of_sigL4?`. -/
theorem call_step4_lib_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.declNamesD q) :
    StepF4Lib F m o q (R_F4 q ws m F genv o) μ x cv cl := by
  rcases libName_of_decl hD hf hni with rfl | rfl
  · exact call_step4_puts_a q ws m F genv o hC hD hL hH hS hG hGLog hLib hM id dt args anns obs md rest' hcode hf
  · exact call_step4_putchar_a q ws m F genv o hC hD hL hH hS hG hGLog hLib hM id dt args anns obs md rest' hcode hf

/-- **(c) A call of a declaration, F4**: `puts` (`call_step4_puts`) or `putchar`
(`call_step4_putchar`). The callee `f` is a declaration of `q` that is not one of Vellvm's
intrinsics (`hni`), so `puts` or `putchar` (`libName_of_decl`). -/
theorem call_step4_lib (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.declNamesD q) :
    StepF4Lib F m o q (R_F4 q ws m F genv o) μ x cv cl :=
  call_step4_lib_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (o := o) (hC := hC)
    (fr := fr) (hD := hD) (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩) (μ := μ) (x := x)
    (w := w) (d := d) (cv := cv) (cl := cl) (hH := hH) (hS := hS) (hG := hG) (hGLog := hGLog)
    (hLib := hLib) (hM := hM) (id := id) (dt := dt) (f := f) (args := args) (anns := anns)
    (obs := obs) (md := md) (rest' := rest') (hcode := hcode) (hni := hni) (hf := hf)

/-- `call_step4` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `call_step4` is the case `sigL4a?_of_sigL4?`. -/
theorem call_step4_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp) (fe : exp dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code = ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none) :
    StepF4 F m o q (R_F4 q ws m F genv o) μ x cv cl := by
  have hM' := hM
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE,
    hV, hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, -⟩, hos⟩ := hM'
  obtain ⟨-, hpcode, -, -⟩ := hpos x rfl
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hH.2.1
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hci : ((id, INSTR_Call (dt, fe) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0, ← hpcode, hcode]; simp
  have hok := Equiv.Corr.callOkD4_of_f4frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩
  match fe, hok with
  | .EXP_Ident (.ID_Global f), hok =>
    simp only [Equiv.Corr.callOkD4, Bool.and_eq_true, List.contains_iff_mem, List.mem_append] at hok
    rcases hok.1.1.1.1.1.1.1.1 with hfd | hfl
    · exact call_step4_def_a q ws m F genv o hC hD hL hH hS hG hGLog hLib hM id dt f args anns obs md rest'
        hcode hni hfd
    · exact stepF4_of_lib (call_step4_lib_a q ws m F genv o hC hD hL hH hS hG hGLog hLib hM id dt f args anns
        obs md rest' hcode hni hfl)

/-- **(c)+(d) A user call, F4** (`RelF3Lock.call_step3` with `puts`/`putchar`). The head
instruction calls a non-intrinsic callee `@f` (`callOkD4`: a direct call of a name of `q`): a
defined function (`call_step4_def`), or a declaration, `puts`/`putchar` (`call_step4_lib`). -/
theorem call_step4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp) (fe : exp dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code = ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none) :
    StepF4 F m o q (R_F4 q ws m F genv o) μ x cv cl :=
  call_step4_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (o := o) (hC := hC) (fr := fr)
    (hD := hD) (hL := ⟨hL.1, Equiv.Corr.sigL4a?_of_sigL4? hL.2⟩) (μ := μ) (x := x) (w := w) (d := d)
    (cv := cv) (cl := cl) (hH := hH) (hS := hS) (hG := hG) (hGLog := hGLog) (hLib := hLib)
    (hM := hM) (id := id) (dt := dt) (fe := fe) (args := args) (anns := anns) (obs := obs)
    (md := md) (rest' := rest') (hcode := hcode) (hni := hni)

/-- `HeapLogged` survives `popFrame`: the pop only marks the frame's blocks dead
(`Mem.meta?_popFrame`), so kinds, visibility, alignments and sizes stay, and the log does not
change (`RelF3.stackLogged_popFrame` for heap blocks). -/
theorem heapLogged_popFrame {μ : MemMap} {x : VPos} {m m' : Mem} (h : GlueF4.HeapLogged μ x m)
    (hp : m.popFrame = .ok m') : GlueF4.HeapLogged μ x m' := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hp
  intro aid b base k fam hb hk hs
  rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hp] at hk
  obtain ⟨k0, hk0, rfl⟩ := Option.map_eq_some_iff.1 hk
  by_cases hm : b ∈ fr.blks
  · simp only [hm, if_true] at hs ⊢; exact h aid b base k0 fam hb hk0 hs
  · simp only [hm, if_false] at hs ⊢; exact h aid b base k0 fam hb hk0 hs

/-- **`ret`, F4** (`RelF3Lock.atTerm_ret3` with `InvF4`): a block that returns `w` on LLVM2Lean's
side and `v` on Vellvm's makes `StepF3G`'s alternative 1 over F4's machine, at `μ' = μ` and `y = x`. -/
theorem atTerm_ret4 {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {R : MemMap → VPos → SegV → SegL → Prop}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {ex : Option local_id}
    {st : FusedS} {ρ : Env} {s : St} {dt : dtyp} {v : dvalue} {w : Val}
    (hTy : TyRel cv.dt cl.fn.ty.ret) (hty : TyRel dt cl.fn.ty.ret) (hv : ValRel μ.ι dt v w)
    (hva : cl.fn.ty.varargs = false) (hnr : cl.fn.attrs.noreturn = false)
    (hpa : cl.fn.paramAttrs.all (· == {}) = true) (hra : cl.fn.retAttrs = {})
    (hV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st))
    (hruns : Equiv.Whole.RunHypF3.RunsTo F (denote_terminator x.top.term) x.st (.inr v) st)
    (hcode : x.top.code = [])
    (hFV : Equiv.Whole.RelF1.FramesV genv cv.s0 st) (hFL : RelF3.FramesF3 m cl.f cl.s0 s)
    (hMF : MemF3 μ st.1 s.mem)
    (hInv : InvF4 μ ex x cl ρ s.mem) (hAd : s.addrs.globals = cl.s0.addrs.globals)
    (hMLG : GlueF4.MemInLogG q { x with st := st }) (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hL : ∀ X, cl.run X = (haveI : Who := Who.main; blockStep (leaveB cl.fn ρ (.ret w))).run o s)
    (hos : s.os.started = false) :
    StepF4 F m o q R μ x cv cl := by
  letI : Who := Who.main
  obtain ⟨⟨fr, hfr⟩, hac, ⟨a, hxs⟩, hat, -, hAF, -⟩ := hFL
  obtain ⟨s', hlv, hm', h1, h2, h3, h4⟩ :=
    Equiv.Sim.L.leaveU_ret_F1 (fn := cl.fn) (o := o) (ρ := ρ) (v := w) hva hnr hpa hra hfr hac hxs
  have hp : s.mem.popFrame = .ok s'.mem := by
    rw [hm']; simp only [Mem.popFrame, hfr]
  have hs' : ((s.setMem s'.mem).setActive (s.setMem s'.mem).active.tail).setActs
      (s.setMem s'.mem).acts.tail = s' := by
    have hlv' := Equiv.Sim.L.run_leaveU_ret (fn := cl.fn) (ρ := ρ) (v := w) (o := o) hva hnr
      (Equiv.Sim.L.exitParams_plain _ _ hpa)
      (by rw [Func.outerWhy?_isSome, Equiv.Sim.L.retViol_plain _ _ hpa, hra]; rfl)
      (by rw [Equiv.Sim.L.capRestr_plain _ hpa]; rfl) hp
    rw [hlv'] at hlv
    exact (Prod.mk.inj (FVM.T.ret.inj hlv).2).2
  have hCK' : GlueF4.CalleeKeep4Os cl.s0 s' := by
    obtain ⟨hCb, hCa, hCg⟩ := hInv.2.2.2.2.1
    refine ⟨⟨fun b o' q' j as h => ?_, ?_, ?_⟩, fun _ => by rw [← hs']; exact hos⟩
    · apply hCb b o' q' j as
      have hby : s'.mem.byteAt b o' = s.mem.byteAt b o' := by
        have hp' := hp
        unfold LLVM2Lean.IR.Mem.popFrame at hp'; rw [hfr] at hp'
        simp only [Except.ok.injEq] at hp'; rw [← hp']
        simp [LLVM2Lean.IR.Mem.byteAt]
      simpa [StG.setMem, ← hby] using h
    · -- the address table at `s` is the segment entry's (`AtTermF4`'s last conjunct);
      -- popping the frame keeps it
      rw [← hs']; exact hAd
    · intro b k hk hg hl hh
      obtain ⟨k1, hk1, hkk, hl1, hh1⟩ := hCg b k hk hg hl hh
      have hnf : b ∉ fr.blks := by
        intro hb
        obtain ⟨k2, hk2, hst, -⟩ := hMF.inv.wf.owned fr (by rw [hfr]; simp) b hb
        have : k1 = k2 := by
          have := hk1; simp only [StG.setMem] at this; rw [this] at hk2; exact Option.some.inj hk2
        subst this; rw [hkk] at hst; rcases hg with hg | hg <;> rw [hg] at hst <;> cases hst
      refine ⟨k1, ?_, hkk, hl1, hh1⟩
      rw [LLVM2Lean.IR.Mem.meta?_popFrame hfr hp, show s.mem.meta? b = some k1 by simpa using hk1]
      simp [hnf]
  have hAF' : s'.accessFree = true := by
    rw [← hs']
    exact Equiv.Ops.accessFree_of_acts hAF rfl rfl fun a ha =>
      .inl (List.mem_of_mem_tail (show a ∈ s.acts.tail from ha))
  have hdt : dt = cv.dt := TyRel.inj hty hTy
  subst hdt
  obtain ⟨hRF, hg1, hg0⟩ := hFV
  refine .inl (.inl ⟨v, w, st, s', μ, hV, hRF, ?_, fun X => ?_, ⟨h2, h3, h4.trans hat, h1⟩,
    Equiv.Bridge.MemMap.Le.refl μ, hv, fun fm hfs => ?_, ?_,
    Equiv.Whole.GlueF3.FixedKept.pop hInv.2.2.1 hfr hp, hCK', hAF', x, .refl x, rfl, hcode, hruns,
    Equiv.Whole.RunHypF3.LogExt.refl _, RelF3.logMatch_popFrame hInv.1.1.2.2.2 hp,
    RelF3.stackLogged_popFrame hInv.1.2.1 hp, RelF3.alignInv_popFrame hInv.1.2.2.2.2.2 hp,
    ⟨heapLogged_popFrame hInv.1.2.2.1 hp,
      fun v' st'' h => by obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h; exact hMLG,
      fun v' st'' h => by
        obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h
        rw [hg1]; exact GlueF4.constGlobals_popFrame hCG hp,
      GlueF4.blockSane4_popFrame hInv.2.2.2.2.2 hp⟩⟩)
  · simp only [globals] at hg1 hg0; rw [hg1, hg0]
  · rw [hL X]
    simp only [leaveB, FVM.blockStep_lift_bind, FVM.blockStep_pure]
    rw [run_bind_ret hlv]; rfl
  · obtain ⟨σ', hpop, hI⟩ := Equiv.Ops.MemInv.pop hMF.inv hp
    have hσ := Equiv.Ops.runMemE_pop_ret _ _ hpop
    rw [RelF3.vpop_memAfter hfs] at hσ
    cases hσ
    exact Equiv.Ops.MemF3.pop hMF hp (RelF3.vpop_memAfter hfs) hI
  · exact Equiv.Whole.GlueF3.StackKept.pop hInv.2.1 hMF.inv.wf hfr hp

/-! ### `LiveF4` across a jump (`RelF3Lock.liveF3_jump` with `@g`) -/

section JumpLive4
open Equiv.Corr (mentionsD)
open Equiv.Sim.TermF4 (atomValT4 phiVals4)
open Equiv.Whole.RelF3 (dvPtrs dvAids)
open Equiv.Sim.LocalsLive4 (GlobalPtr)

/-- `RelF3Lock.phiVals3_mem` over `phiVals4`. -/
theorem phiVals4_mem (l : Vellvm.Semantics.Handlers.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (f : block_id) :
    ∀ (ps : List ((local_id × phi dtyp) × List (metadata dtyp))) (vs : List (local_id × dvalue)),
    phiVals4 l genv f ps = some vs → ∀ iv ∈ vs, ∃ fm dt args md k e,
      ((iv.1, Phi fm dt args), md) ∈ ps ∧ (k, e) ∈ args ∧ atomValT4 l genv (some dt) e = some iv.2
  | [], vs, h, iv, hiv => by cases h; cases hiv
  | ((id, Phi fm dt args), md) :: ps, vs, h, iv, hiv => by
    unfold phiVals4 at h
    split at h
    · rename_i op hop
      split at h
      · rename_i v vs' hv hvs
        cases h
        rcases List.mem_cons.1 hiv with rfl | hiv
        · obtain ⟨k, hk⟩ := RelF3.assoc_mem _ _ _ hop
          exact ⟨fm, dt, args, md, k, op, List.mem_cons_self .., hk, hv⟩
        · obtain ⟨fm', dt', args', md', k, e, hm, hk, he⟩ := phiVals4_mem l genv f ps vs' hvs iv hiv
          exact ⟨fm', dt', args', md', k, e, List.mem_cons_of_mem _ hm, hk, he⟩
      · cases h
    · cases h

/-- `RelF3Lock.ptr_of_phis` over `phiVals4`: a pointer leaf of a φ-extended local is also a global's
pointer (`GlobalPtr`) when the φ operand is `@g`. -/
theorem ptr_of_phis4 {μ : MemMap} {mem : Mem} {l : Vellvm.Semantics.Handlers.local_env}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {f : block_id}
    {ps : List ((local_id × phi dtyp) × List (metadata dtyp))} {vs : List (local_id × dvalue)}
    (hφ : phiVals4 l genv f ps = some vs)
    (hgl : ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps → ∀ a ∈ args, ∀ g,
      a.2 = EXP_Ident (ID_Global g) →
      ∃ pv, Maps.lookup g genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧ GlobalPtr μ mem pv)
    {i : raw_id} {v : dvalue} (hv : Maps.lookup i (addAll l vs) = some v) :
    Maps.lookup i l = some v ∨ ∀ p ∈ dvPtrs v, p.2 = some [] ∨ GlobalPtr μ mem p ∨
      ∃ y v' fm dt args md k e, ((i, Phi fm dt args), md) ∈ ps ∧ (k, e) ∈ args ∧
        mentionsD y e = true ∧ Maps.lookup y l = some v' ∧ p ∈ dvPtrs v' := by
  rcases RelF3.lookup_addAll_cases i v vs l hv with hm | hl
  · obtain ⟨fm, dt, args, md, k, e, hps, hk, he⟩ := phiVals4_mem l genv f ps vs hφ (i, v) hm
    refine .inr fun p hp => ?_
    by_cases hg : ∃ g, e = EXP_Ident (ID_Global g)
    · obtain ⟨g, rfl⟩ := hg
      obtain ⟨pv, hlk, hP⟩ := hgl i fm dt args md hps (k, _) hk g rfl
      simp only [atomValT4, hlk, Option.some.injEq] at he
      subst he
      simp only [dvPtrs, List.mem_singleton] at hp
      subst hp
      exact .inr (.inl hP)
    · rw [Equiv.Sim.TermF4.atomValT4_of_ne _ _ _ _ (fun g hge => hg ⟨g, hge⟩)] at he
      rcases RelF3.ptrOrigin_atomT3 l (some dt) e v he p hp with h | ⟨y, v', hy, hl, hp'⟩
      · exact .inl h
      · exact .inr (.inr ⟨y, v', fm, dt, args, md, k, e, hps, hk, hy, hl, hp'⟩)
  · exact .inl hl

/-- `HeapAid` reads only the position's log. -/
theorem heapAid_of_log {μ : MemMap} {x x' : VPos} {mem : Mem} {aid : N} (h : x'.log = x.log)
    (ha : HeapAid μ x mem aid) : HeapAid μ x' mem aid := by
  obtain ⟨b, r, k, fam, h1, h2, h3, h4, h5⟩ := ha
  exact ⟨b, r, k, fam, h1, h2, h3, h4, h ▸ h5⟩

/-- **`LiveF4` across a jump** (`RelF3Lock.liveF3_jump` with `phiVals4`): a φ value's pointer leaf
is `null`'s, a source local's, or a global's (`hgl`, from `GlobalsLive4`), whose block is
`global`/`const`, alive, visible and unpadded (`GlobalPtr`): (L0), (L1)'s `GlobalConstAid` and
`ArgvOnly4` hold for it. -/
theorem liveF4_jump {μ : MemMap} {ex : Option local_id} {x x' : VPos} {ρ' : Env} {ρ : Env}
    {mem : Mem} {genv : Vellvm.Semantics.Handlers.Global.global_env} {f : block_id}
    {ps : List ((local_id × phi dtyp) × List (metadata dtyp))} {vs : List (local_id × dvalue)}
    (hL : LiveF4 μ ex x ρ mem) (hφ : phiVals4 (locals x.st) genv f ps = some vs)
    (hgl : ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps → ∀ a ∈ args, ∀ g,
      a.2 = EXP_Ident (ID_Global g) →
      ∃ pv, Maps.lookup g genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧ GlobalPtr μ mem pv)
    (hxa : ∀ y, ex = some y → ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps →
      ∀ a ∈ args, mentionsD y a.2 = false)
    (hN : ∀ u ∈ ρ'.toList, RelF3.valNoprov u = false)
    (hlog : x'.log = x.log) (hst : locals x'.st = addAll (locals x.st) vs) :
    LiveF4 μ ex x' ρ' mem := by
  obtain ⟨⟨hL0, -, hL1, hLM⟩, hSL, hHL, hAO, hPG, hAI⟩ := hL
  refine ⟨⟨fun i v hv p hp => ?_, hN, fun i v hv aid ha => ?_, fun aid le h => hLM aid le (hlog ▸ h)⟩,
    fun aid b base k h1 h2 h3 => hlog ▸ hSL aid b base k h1 h2 h3,
    fun aid b base k fam h1 h2 h3 => hlog ▸ hHL aid b base k fam h1 h2 h3, fun i v hv hi aid ha hgc => ?_,
    hPG, ⟨hAI.1, hlog ▸ hAI.2.1, hlog ▸ hAI.2.2⟩⟩
  · rw [hst] at hv
    rcases ptr_of_phis4 hφ hgl hv with hv | h
    · exact hL0 i v hv p hp
    · rcases h p hp with h | hP | ⟨y, v', -, -, -, -, -, -, -, -, -, hl, hp'⟩
      · exact .inr h
      · obtain ⟨addr, aid, -, -, -, rfl, -⟩ := hP; exact .inl ⟨aid, rfl⟩
      · exact hL0 y v' hl p hp'
  · rw [hst] at hv
    rw [hlog]
    rcases ptr_of_phis4 hφ hgl hv with hv | h
    · exact (hL1 i v hv aid ha).imp_right (Or.imp_left (heapAid_of_log hlog))
    · obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      rcases h p hp with h | hP | ⟨y, v', -, -, -, -, -, -, -, -, -, hl, hp'⟩
      · rw [hpa] at h; cases h
      · obtain ⟨addr, aid', b, base, k, rfl, hb, hk, hkind, -⟩ := hP
        obtain rfl : aid' = aid := by simpa using hpa
        exact .inl ⟨b, base, k, hb, hk, hkind⟩
      · exact (hL1 y v' hl aid (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp')).imp_right
          (Or.imp_left (heapAid_of_log hlog))
  · rw [hst] at hv
    rcases ptr_of_phis4 hφ hgl hv with hv | h
    · exact hAO i v hv hi aid ha hgc
    · obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      rcases h p hp with h | hP | ⟨y, v', fm, dt, args, md, k, e, hps, hk, hy, hl, hp'⟩
      · rw [hpa] at h; cases h
      · obtain ⟨addr, aid', b, base, k, rfl, hb, hk, -, hlv, hh, hpad⟩ := hP
        obtain rfl : aid' = aid := by simpa using hpa
        exact ⟨b, base, k, hb, hk, hlv, hh, hpad⟩
      · refine hAO y v' hl (fun hey => ?_) aid
          (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp') hgc
        have := hxa y hey i fm dt args md hps (k, e) hk
        rw [hy] at this; cases this

/-- **`LocalsInLogG`/`MemInLogG` across a jump**: the φs write
locals only, from a source local's value (not `argv`'s: `hxa`), `null`'s or a global's genv pointer
(`hgl`, in `logG` by `logG_global`); memory, globals and the log are unchanged. -/
theorem localsInLogG_jump {q : mcfg dtyp} {ex : Option local_id} {x x' : VPos}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {f : block_id}
    {ps : List ((local_id × phi dtyp) × List (metadata dtyp))} {vs : List (local_id × dvalue)}
    (hLG : LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x)
    (hφ : phiVals4 (locals x.st) genv f ps = some vs)
    (hgl : ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps → ∀ a ∈ args, ∀ g,
      a.2 = EXP_Ident (ID_Global g) →
      ∃ pv, Maps.lookup g genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
        ∀ aid ∈ dvAids (DVALUE_Base (DVALUE_Pointer pv)), (GlueF4.logG q x aid).isSome = true)
    (hxa : ∀ y, ex = some y → ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps →
      ∀ a ∈ args, mentionsD y a.2 = false)
    (hlog : x'.log = x.log) (hglob : globals x'.st = globals x.st) (hmem : x'.st.1 = x.st.1)
    (hst : locals x'.st = addAll (locals x.st) vs) :
    LocalsInLogG q x' ex ∧ GlueF4.MemInLogG q x' := by
  have hL : GlueF4.logG q x' = GlueF4.logG q x := by
    funext aid; simp only [GlueF4.logG, GlueF4.globalLogE, hlog, hglob]
  refine ⟨fun i v hv hi aid ha => ?_, fun a mb aid0 hr h0 aid ha => ?_⟩
  · rw [hL]
    rw [hst] at hv
    rcases RelF3.lookup_addAll_cases i v vs _ hv with hm | hl
    · obtain ⟨fm, dt, args, md, k, e, hps, hk, he⟩ := phiVals4_mem _ genv f ps vs hφ (i, v) hm
      by_cases hg : ∃ g, e = EXP_Ident (ID_Global g)
      · obtain ⟨g, rfl⟩ := hg
        obtain ⟨pv, hlk, hP⟩ := hgl i fm dt args md hps (k, _) hk g rfl
        simp only [Equiv.Sim.TermF4.atomValT4, hlk, Option.some.injEq] at he
        subst he
        exact hP aid ha
      · rw [Equiv.Sim.TermF4.atomValT4_of_ne _ _ _ _ (fun g hge => hg ⟨g, hge⟩)] at he
        obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
        rcases RelF3.ptrOrigin_atomT3 _ (some dt) e v he p hp with h | ⟨y, v', hy, hl, hp'⟩
        · rw [hpa] at h; cases h
        · refine hLG y v' hl (fun hey => ?_) aid
            (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp')
          have := hxa y hey i fm dt args md hps (k, e) hk
          rw [hy] at this; cases this
    · exact hLG i v hl hi aid ha
  · rw [hL] at h0 ⊢
    rw [hmem] at hr
    exact hMLG a mb aid0 hr h0 aid ha

/-- **`NoFrag4` across a jump**: the φs write locals only; a φ value's pointer
into an allocation is a source local's (not `argv`'s: `hxa`), covered by `NoFrag4`'s locals clause, or
a global's genv pointer (`hgl`), whose block is a global's in LLVM2Lean's address table, so it has no
fragment by `NoFrag4`'s globals clause. Memory and the address table are unchanged. -/
theorem noFrag4_jump {μ : MemMap} {s : St} {ex : Option local_id} {l : Vellvm.Semantics.Handlers.local_env}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {f : block_id}
    {ps : List ((local_id × phi dtyp) × List (metadata dtyp))} {vs : List (local_id × dvalue)}
    (hN : Equiv.Sim.InstrF4Mem.NoFrag4 μ s ex l) (hφ : phiVals4 l genv f ps = some vs)
    (hgl : ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps → ∀ a ∈ args, ∀ g,
      a.2 = EXP_Ident (ID_Global g) →
      ∃ pv, Maps.lookup g genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
        ∀ addr aid b base, pv = (addr, some [aid]) → μ.ι.blockOf aid = some (b, base) →
          ∃ (gi : Nat) (pl : LLVM2Lean.IR.Ptr), s.addrs.globals[gi]? = some pl ∧ pl.blk = b)
    (hxa : ∀ y, ex = some y → ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps →
      ∀ a ∈ args, mentionsD y a.2 = false) :
    Equiv.Sim.InstrF4Mem.NoFrag4 μ s ex (addAll l vs) := by
  intro b o q j as hf
  obtain ⟨h1, h2⟩ := hN b o q j as hf
  refine ⟨h1, fun y v hv hey p hp addr aid base hpe hb => ?_⟩
  rcases RelF3.lookup_addAll_cases y v vs l hv with hm | hl
  · obtain ⟨fm, dt, args, md, k, e, hps, hk, he⟩ := phiVals4_mem l genv f ps vs hφ (y, v) hm
    by_cases hg : ∃ g, e = EXP_Ident (ID_Global g)
    · obtain ⟨g, rfl⟩ := hg
      obtain ⟨pv, hlk, hP⟩ := hgl y fm dt args md hps (k, _) hk g rfl
      simp only [atomValT4, hlk, Option.some.injEq] at he
      subst he
      have hm' := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hp
      simp only [dvPtrs, List.mem_singleton] at hm'
      subst hm'
      obtain ⟨gi, pl, hpl, hblk⟩ := hP addr aid b base hpe hb
      exact absurd hblk (h1 gi pl hpl)
    · rw [Equiv.Sim.TermF4.atomValT4_of_ne _ _ _ _ (fun g hge => hg ⟨g, hge⟩)] at he
      rcases RelF3.ptrOrigin_atomT3 l (some dt) e v he p
          (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hp) with h | ⟨y', v', hy, hl', hp'⟩
      · rw [hpe] at h; cases h
      · refine h2 y' v' hl' (fun hey' => ?_) p (Equiv.Whole.LiveBridgeF3.ptrIn_of_mem_dvPtrs hp')
          addr aid base hpe hb
        have := hxa y' hey' y fm dt args md hps (k, e) hk
        rw [hy] at this; cases this
  · exact h2 y v hl hey p hp addr aid base hpe hb

end JumpLive4

/-- Masking only drops names: the masked scope's names are a sublist of the scope's. -/
theorem maskSc_filterMap_sublist (dead : List local_id) (sc : Equiv.Corr.Scope) :
    ((maskSc dead sc).filterMap id).Sublist (sc.filterMap id) := by
  induction sc with
  | nil => simp
  | cons o sc ih =>
    cases o with
    | none => simpa [maskSc] using ih
    | some x =>
      by_cases h : dead.contains x = true
      · simp only [maskSc, List.map_cons, Option.bind_some, h, if_true, List.filterMap_cons,
          id] at ih ⊢
        exact ih.cons _
      · simp only [maskSc, List.map_cons, Option.bind_some, h, if_false, List.filterMap_cons,
          id] at ih ⊢
        exact ih.cons₂ _

/-- `atTerm_step4` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `atTerm_step4` is the case `sigL4a?_of_sigL4?`. -/
theorem atTerm_step4_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hA : AtTermF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) x cv cl) :
    StepF4 F m o q (R_F4 q ws m F genv o) μ x cv cl := by
  letI : Who := Who.main
  obtain ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩ := hH
  obtain ⟨lb, b, vb, sc0, st, ρ, s, hb, hvb, hcur, hsc, hE, hV, hFV, hFL, hMF, hGL4, hAd, hPd, hInv, hrun,
    hS, hpos, hRoots, hActs, hLGx, hMLG, hCG, hos⟩ := hA
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  obtain ⟨d', w', hd', -, -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hd] at hd'; cases hd'
  obtain ⟨vb', hvb', sc0', -, -, -, -, hsc', hterm⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0 = sc0' := List.append_cancel_right (Option.some.inj hsc')
  subst e0
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  -- F4's fragment facts of `d`
  have hdef := Equiv.Corr.defOkD4_of_f4frD hD hdm
  simp only [Equiv.Corr.defOkD4, Bool.and_eq_true] at hdef
  obtain ⟨⟨⟨⟨⟨⟨hpa0, hpa1⟩, hfa⟩, -⟩, hblks⟩, -⟩, -⟩ := hdef
  have hblk := List.all_eq_true.1 hblks
  have hok := hblk vb hmem
  have hokt : Equiv.Corr.termOkD4 (Equiv.Corr.globNamesD q) vb.blk_term.1.2 = true := by
    simp only [Equiv.Corr.blockOkD4, Bool.and_eq_true] at hok; simpa using hok.2.1
  have hφall : ∀ v ∈ d.df_instrs.blks,
      v.blk_phis.all (fun p => Equiv.Corr.phiOkD4 (Equiv.Corr.globNamesD q) p.1.2) = true := by
    intro v hv
    have h := hblk v hv
    simp only [Equiv.Corr.blockOkD4, Bool.and_eq_true, List.all_eq_true] at h ⊢
    intro y hy; exact (h.1.1 y hy).1
  have hpc0 := List.all_eq_true.1 (Equiv.Corr.ptrConstOkD_of_f4frD hD hdm)
  have hφP : ∀ v ∈ d.df_instrs.blks, ∀ y fm t args md, ((y, Phi fm t args), md) ∈ v.blk_phis →
      ∀ a ∈ args, Equiv.Corr.opdPtrOkD (t, a.2) = true := by
    intro v hv y fm t args md hm a ha
    have h := hpc0 v hv
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have h1 := h.1.1 _ hm
    simp only [List.all_eq_true] at h1
    exact h1 a ha
  have hFP : (Equiv.Corr.termOpdsD vb.blk_term.1.2).all Equiv.Corr.opdPtrOkD = true := by
    have h := hpc0 vb hmem
    simp only [Bool.and_eq_true] at h
    exact h.2
  have hGl : ∀ g ∈ Equiv.Corr.globNamesD q, Equiv.Sim.InstrF4Mem.GlobalOpd m (EXP_Ident (ID_Global g)) :=
    fun g hg => Equiv.Sim.TermF4Edge.globalOpd_of_mem hC hg
  have hva := hR.va
  have hra := hR.retAttrs_empty (List.isEmpty_iff.1 hpa0)
  have hpa' : cl.fn.paramAttrs.all (· == {}) = true := by
    simpa [List.all_eq_true] using hR.paramAttrs_empty hpa1
  have hnr : cl.fn.attrs.noreturn = false := Equiv.Corr.inertAttrsL.noreturn (hR.attrs_inert hfa)
  have hLX : ∀ X, cl.run X =
      (blockStep (termB {} m (Module.call {} m) cl.f cl.fn ρ b.term)).run o s :=
    fun X => by rw [hrun X, Equiv.Whole.RelF1.termB_indep (Y := Module.call {} m) hterm]
  -- the terminator on the masked scope (D-0019)
  have hnd0 := noDead_term_phis hD hdm hmem
  have hterm' := termRel_mask hnd0.1 hnd0.2 hterm
  rcases Equiv.Sim.TermF4Edge.term_sim_edge4 (cfg := {}) (call := Module.call {} m) (f := cl.f)
      (iid := vb.blk_term.1.1) (md := vb.blk_term.2) (genv := genv) hE hterm' hokt hFP hφall hφP hGl
      hra hfacts.term o s hGL4
      (fun _ _ hp => Equiv.Sim.TermF3.ptrAddr_of_memRel hMF.inv.rel hMF.inv.wf.nonnull hp) with
    ⟨dt, v, xv, hty, hv, hV', hL'⟩ | ⟨hvt0, hvoid, hV', ht⟩ | ⟨msg, why, hV', hL'⟩ |
    ⟨tgt, vbt, jj, tb, vs', ρ'', hft, hlab, htb, hV', hL', hφ', hEnv, hN4, hedge, hJS⟩
  · -- ret
    refine atTerm_ret4 hTy hty hv hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans (hV' r k _ rfl hFV.2.1)) ?_ hpcode hFV hFL hMF
      hInv hAd (by rw [← hpst]; exact hMLG) hCG (fun X => (hLX X).trans hL') hos
    intro T O r hr k
    rw [hpt, hpst]
    exact hV' r k _ rfl hFV.2.1
  · -- ret void
    have hvt : vb.blk_term = ((vb.blk_term.1.1, TERM_Ret_void), vb.blk_term.2) := by
      rw [← hvt0]
    refine atTerm_ret4 hTy (hvoid ▸ TyRel.void) Equiv.Bridge.ValRel.none hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans ?_) ?_ hpcode hFV hFL hMF hInv hAd (by rw [← hpst]; exact hMLG) hCG
      (fun X => by rw [hrun X, ht]; rfl) hos
    · rw [hvt, VRun_term_ret_void]; exact .refl _
    · intro T O r hr k
      rw [hpt, hpst, hvt, VRun_term_ret_void]; exact .refl _
  · -- UB in the terminator
    exact .inl (.inr (.inl ⟨msg, why, s, fun r hr _ _ k => (hV r hr k).trans (hV' r k _ rfl),
      fun X => (hLX X).trans hL'⟩))
  · -- jump: `VStep.jump`, `R_F4` at the target's entry with the same `μ`
    obtain ⟨tt, htt, hne, -, -, -, p, hp, hdom⟩ := LLVM2Lean.IR.Edge.wf_ok hedge
    have htt' : cl.fn.blocks[jj.target]? = some tt := htt
    rw [htb] at htt'; cases htt'
    have hvbt : Equiv.Whole.Scope.vblockOf w d jj.target = some vbt := by
      simp [Equiv.Whole.Scope.vblockOf, hlab, hft]
    have hid : vbt.blk_id = tgt := by simpa [Equiv.Corr.findBlock] using List.find?_some hft
    obtain ⟨vb2, hvb2, hsc2⟩ := Equiv.Whole.Scope.jump_scope hR hW hsc htb hp hdom
    rw [hvbt] at hvb2; cases hvb2
    obtain ⟨vb3, hvb3, sc3, hhead3, -⟩ := Equiv.Whole.Scope.blockRel_at hR htb
    rw [hvbt] at hvb3; cases hvb3
    simp only [hne, ↓reduceIte] at hhead3
    obtain ⟨-, -, -, -, -, hpp, -⟩ := hhead3
    have hnd := Equiv.Whole.Scope.jump_nodup hR hW hsc htb hvbt hp hdom
    have hnd' : (((maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots vb.blk_code)).take
        tb.inherit).filterMap id ++ Equiv.Corr.phiIds vbt.blk_phis).Nodup := by
      rw [← maskSc_take]
      exact hnd.sublist ((maskSc_filterMap_sublist _ _).append_right _)
    have hEj := EnvRel.mask (Equiv.Corr.deadF4 q d) (hEnv hpp hnd')
    rw [Equiv.Whole.Scope.jump_ctx hW htb hp hdom] at hEj
    simp only [maskSc_append, maskSc_take, maskSc_idem] at hEj
    have hfind : RM.find tgt cv.bmap = some vbt := by
      rw [hbmap]; exact Equiv.Whole.Rel.find_ocfg_map hft
    have hφc : Equiv.Sim.TermF4.phiVals4 (locals st) (globals st) cv.cur vbt.blk_phis = some vs' := by
      rw [← hcur, hFV.2.1]; exact hφ'
    have hφg : Equiv.Sim.TermF4.phiVals4 (locals x.st) genv x.top.cur vbt.blk_phis = some vs' := by
      rw [hpst, hpc]; exact hφ'
    have hφx : Equiv.Sim.TermF4.phiVals4 (locals x.st) (globals x.st) x.top.cur vbt.blk_phis =
        some vs' := by
      rw [hpst, hFV.2.1, hpc]; exact hφ'
    have hvbt_mem : vbt ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hft
    let x' : VPos := ⟨⟨x.top.bmap, x.top.va, tgt, vbt.blk_code, vbt.blk_term⟩, x.callers,
      withLocals st (addAll (locals st) vs'), x.log⟩
    have hstep : Equiv.Whole.RunHypF3.VStep q F x x' := by
      have hfind' : RM.find tgt x.top.bmap = some vbt := by rw [← hS.1]; exact hfind
      have h := Equiv.Whole.RunHypF3.VStep.jump (q := q) (F := F) x.top x.callers x.st x.st
        (withLocals x.st (addAll (locals x.st) vs')) x.log tgt vbt hpcode
        (fun r hr k => by rw [hpt]; exact hV' r k _ (by rw [hpst])) hfind'
        (fun r hr k => Equiv.Sim.TermF4.VRun_phis4 r _ _ k x.st vs' hφx)
      show Equiv.Whole.RunHypF3.VStep q F ⟨x.top, x.callers, x.st, x.log⟩
        ⟨⟨x.top.bmap, x.top.va, tgt, vbt.blk_code, vbt.blk_term⟩, x.callers,
          withLocals st (addAll (locals st) vs'), x.log⟩
      rw [← hpst]; exact h
    refine .inl (.inr (.inr (.inl ⟨tgt, vbt, st, (jj.target, ρ''), s, μ, hfind,
      fun r hr k => (hV r hr k).trans (hV' r k _ rfl), fun X => (hLX X).trans hL',
      Equiv.Bridge.MemMap.Le.refl μ, x', Equiv.Whole.RelF1.nCalls vbt.blk_code,
      .step ⟨.inl ⟨hstep, fun i c hc => by rw [hpcode] at hc; cases hc⟩, by rw [hpst]; rfl⟩ (.refl _), rfl, Equiv.Whole.RunHypF3.LogExt.refl _, ?_⟩)))
    refine ⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩, hG, hGLog,
      hLib, Or.inl ?_⟩
    · show TauTo (r.run (ITree.bind (denote_block vbt cv.cur cv.va) k) st) _
      rw [denote_block_eq, bind_bind, ← hS.2.1]
      refine (Equiv.Sim.TermF4.VRun_phis4 r cv.cur _ _ st vs' hφc).trans ?_
      simp only [bind_bind]; exact .refl _
    · refine ⟨jj.target, tb, ρ'', s, ⟨vbt, _, vs', htb, hvbt, hid, rfl, hsc2, hφc, ?_,
        hFV, hFL, hMF, hGL4, hAd, hPd, ⟨?_, hInv.2.1, hInv.2.2.1, ?_, hInv.2.2.2.2.1, hInv.2.2.2.2.2⟩, fun _ => rfl,
        Nat.le_refl _, ?_, ?_, hActs, ?_, hCG⟩, hos⟩
      · simpa only [maskSc_append, maskSc_take, Equiv.Whole.GlueF1.jumpV] using hEj
      · refine liveF4_jump (x := x) hInv.1 hφg ?_ ?_ (hN4 hInv.1.1.2.1) rfl (by rw [hpst]; rfl)
        · intro i fm dt args md hps a ha g hg
          have h := List.all_eq_true.1 (hφall vbt hvbt_mem) _ hps
          simp only [Equiv.Corr.phiOkD4, Bool.and_eq_true, List.all_eq_true] at h
          have hat := h.2 a ha
          obtain ⟨k0, e0⟩ := a
          simp only at hg hat; subst hg
          exact Equiv.Sim.TermF4Edge.genv_global hC hGL4
            (Equiv.Sim.TermF4Edge.mem_of_atomD4_glob hat)
        · intro y hy i fm dt args md hps a ha
          have hnm := Equiv.Corr.argvUnusedD_of (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy
          rw [List.any_eq_false] at hnm
          have hb : Equiv.Corr.blockMentionsD y vbt = false := by
            cases h : Equiv.Corr.blockMentionsD y vbt
            · rfl
            · exact absurd h (by simpa using hnm vbt hvbt_mem)
          unfold Equiv.Corr.blockMentionsD at hb
          simp only [Bool.or_eq_false_iff, List.any_eq_false] at hb
          have h1 := hb.1.1 _ hps
          simp only [List.any_eq_true, not_exists, not_and] at h1
          cases hc : Equiv.Corr.mentionsD y a.2
          · rfl
          · exact absurd hc (h1 a ha)
      · -- `NoFrag4` over the target's locals `addAll (locals st) vs'` (`noFrag4_jump`): each φ value
        -- is a source local's (covered at `x`) or `@g`'s, a global's block (`GlobalsLive4`'s address)
        have hN1 := hInv.2.2.2.1
        rw [hpst] at hN1
        show Equiv.Sim.InstrF4Mem.NoFrag4 μ (cl.s0.setMem s.mem) (Equiv.Corr.argvOf d)
          (addAll (locals st) vs')
        refine noFrag4_jump hN1 (by rw [← hpst]; exact hφg) ?_ ?_
        · intro i fm dt args md hps a ha g hg
          have h := List.all_eq_true.1 (hφall vbt hvbt_mem) _ hps
          simp only [Equiv.Corr.phiOkD4, Bool.and_eq_true, List.all_eq_true] at h
          have hat := h.2 a ha
          obtain ⟨k0, e0⟩ := a
          simp only at hg hat; subst hg
          obtain ⟨gi, gl, hgi, rfl⟩ := Equiv.Sim.TermF4Edge.global_of_mem hC
            (Equiv.Sim.TermF4Edge.mem_of_atomD4_glob hat)
          obtain ⟨pv, pl, hlk, hpl, hr, -⟩ := hGL4 gi gl hgi
          refine ⟨pv, hlk, fun addr aid b base hpe hb => ?_⟩
          subst hpe
          cases hr with
          | alloc _ _ b' base' hb' =>
            rw [hb] at hb'; cases hb'
            exact ⟨gi, _, (show cl.s0.addrs.globals[gi]? = _ by rw [← hAd]; exact hpl), rfl⟩
        · intro y hy i fm dt args md hps a ha
          have hnm := Equiv.Corr.argvUnusedD_of (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy
          rw [List.any_eq_false] at hnm
          have hb : Equiv.Corr.blockMentionsD y vbt = false := by
            cases h : Equiv.Corr.blockMentionsD y vbt
            · rfl
            · exact absurd h (by simpa using hnm vbt hvbt_mem)
          unfold Equiv.Corr.blockMentionsD at hb
          simp only [Bool.or_eq_false_iff, List.any_eq_false] at hb
          have h1 := hb.1.1 _ hps
          simp only [List.any_eq_true, not_exists, not_and] at h1
          cases hc : Equiv.Corr.mentionsD y a.2
          · rfl
          · exact absurd hc (h1 a ha)
      · intro y hy
        cases hy
        exact ⟨hid.symm, rfl, rfl, rfl⟩
      · have hn0 := Equiv.Whole.Scope.scope_nodup hR hW hsc
        have hlen0 : (sc0 ++ Equiv.Corr.codeSlots vb.blk_code).length = ρ.size := by
          simpa only [maskSc_length] using hE.1
        exact rootsF4_jump hR hvbt_mem hlen0 hn0 hnd hφc (by rw [← hcur]; exact hJS) hRoots
      · intro y hy
        cases hy
        have hglx : globals x.st = genv := by rw [hpst]; exact hFV.2.1
        refine localsInLogG_jump (x := x) (x' := x') hLGx hMLG hφx ?_ ?_ rfl
          (by show globals (withLocals st _) = _; rw [hpst]; rfl)
          (by show (withLocals st _).1 = _; rw [hpst]; rfl)
          (by show locals (withLocals st _) = _; rw [hpst]; rfl)
        · intro i fm dt args md hps a ha g hg
          have h := List.all_eq_true.1 (hφall vbt hvbt_mem) _ hps
          simp only [Equiv.Corr.phiOkD4, Bool.and_eq_true, List.all_eq_true] at h
          have hat := h.2 a ha
          obtain ⟨k0, e0⟩ := a
          simp only at hg hat; subst hg
          have hgm := Equiv.Sim.TermF4Edge.mem_of_atomD4_glob hat
          obtain ⟨pv, hlk, -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL4 hgm
          rw [← hglx] at hlk
          exact ⟨pv, hlk, fun aid ha => logG_global hgm hlk ha⟩
        · intro y hy i fm dt args md hps a ha
          have hnm := Equiv.Corr.argvUnusedD_of (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy
          rw [List.any_eq_false] at hnm
          have hb : Equiv.Corr.blockMentionsD y vbt = false := by
            cases h : Equiv.Corr.blockMentionsD y vbt
            · rfl
            · exact absurd h (by simpa using hnm vbt hvbt_mem)
          unfold Equiv.Corr.blockMentionsD at hb
          simp only [Bool.or_eq_false_iff, List.any_eq_false] at hb
          have h1 := hb.1.1 _ hps
          simp only [List.any_eq_true, not_exists, not_and] at h1
          cases hc : Equiv.Corr.mentionsD y a.2
          · rfl
          · exact absurd hc (h1 a ha)

/-- **(e) At the terminator, F4** (`RelF3Lock.atTerm_step3` with `InvF4` and the two global
invariants carried to the jump's successor): return, jump or UB. The terminator's relation moves to
the masked scope (`termRel_mask`, D-0019); `ret @g` and a φ operand `@g` read `genv`, related by
`GlobalsLive4` (`TermF4Edge.term_sim_edge4`); the successor's `LiveF4` by `liveF4_jump`. -/
theorem atTerm_step4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hA : AtTermF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) x cv cl) :
    StepF4 F m o q (R_F4 q ws m F genv o) μ x cv cl :=
  atTerm_step4_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (o := o) (hC := hC) (hD := hD)
    (hL := Equiv.Corr.inF4aL_of_inF4L hL) (μ := μ) (x := x) (w := w) (d := d) (cv := cv) (cl := cl)
    (hH := hH) (hG := hG) (hGLog := hGLog) (hLib := hLib) (hA := hA)

/-! ## Rule 6 for `InvF4`

A local holding a `malloc` result (a heap block) or `@g` satisfies F4's locals clauses and breaks
F3's: `InvF3` would make `R_F4` false on F4 programs, `InvF4` does not. -/

/-- Instance: a single local holding a pointer into a heap block (any `live`, here unconstrained),
at an empty log, satisfies `LocalsLiveF4`. -/
theorem localsLiveF4_heapLocal (μ : MemMap) (x : VPos) (mem : Mem) (i : raw_id) (a : Z) (aid : N)
    (b : BlockId) (r : Z) (k : BlockMeta) (fam : Fam)
    (hv : Maps.lookup i (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hloc : ∀ j v, Maps.lookup j (locals x.st) = some v → j = i)
    (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k) (hs : k.kind = .heap fam)
    (hp : ∀ o, μ.pad b o = false) (le : Equiv.Whole.RunHypF3.LogE) (hle : x.log aid = some le)
    (hlog : ∀ aid', aid' ≠ aid → x.log aid' = none) (hr : r = le.base)
    (hsz : le.size.toNat = μ.size aid) (hal : ∀ al ∈ [1, 2, 4, 8], al ∣ le.align.toNat → al ∣ k.align) :
    LocalsLiveF4 μ x #[] mem := by
  have hv' : ∀ j v, Maps.lookup j (locals x.st) = some v →
      v = DVALUE_Base (DVALUE_Pointer (a, some [aid])) := by
    intro j v hj; have := hloc j v hj; subst this; rw [hv] at hj; cases hj; rfl
  refine ⟨fun j v hj p hp' => ?_, fun w hw => ?_, fun j v hj aid' ha => ?_, fun aid' le h => ?_⟩
  · rw [hv' j v hj] at hp'; simp [RelF3.dvPtrs] at hp'; subst hp'; exact .inl ⟨aid, rfl⟩
  · simp at hw
  · rw [hv' j v hj] at ha; simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at ha; subst ha
    exact .inr (.inl ⟨b, r, k, fam, hb, hk, hs, hp, by simp [hle]⟩)
  · by_cases ha : aid' = aid
    · subst ha; rw [hle] at h; cases h; subst hr; exact ⟨b, k, hb, hk, hsz, hal⟩
    · rw [hlog aid' ha] at h; cases h

/-- Mutation (`HeapAid`'s log conjunct (B)): the same heap local with
its allocation not in Vellvm's log breaks `LocalsLiveF4`, so a heap pointer that `RunF3On4`'s
log-reading clauses would not see is not related. -/
theorem not_localsLiveF4_heapUnlogged (μ : MemMap) (x : VPos) (ρ : Env) (mem : Mem) (i : raw_id)
    (a : Z) (aid : N) (b : BlockId) (r : Z) (k : BlockMeta) (fam : Fam)
    (hv : Maps.lookup i (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k) (hs : k.kind = .heap fam)
    (hlog : x.log aid = none) : ¬ LocalsLiveF4 μ x ρ mem := by
  intro ⟨_, _, h1, _⟩
  rcases h1 i _ hv aid (by simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?]) with
    ⟨b', r', k', hb', hk', hg⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨le, _, _, h, _⟩
  · rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; rcases hg with hg | hg <;> cases hg
  · rw [hlog] at h; cases h
  · rw [hlog] at h; cases h

/-- Mutation (the reason for `InvF4`): the same heap local breaks F3's `LocalsLive` (its
allocation is neither logged nor `argv`'s global block), so `InvF3` fails there. -/
theorem not_localsLive_heapLocal (μ : MemMap) (x : VPos) (ρ : Env) (mem : Mem) (i : raw_id) (a : Z)
    (aid : N) (b : BlockId) (r : Z) (k : BlockMeta) (fam : Fam)
    (hv : Maps.lookup i (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k) (hs : k.kind = .heap fam)
    (hlog : x.log aid = none) : ¬ RelF3.LocalsLive μ x ρ mem := by
  refine RelF3.not_localsLive_unlogged μ x ρ mem i a aid hv hlog ?_
  rintro ⟨b', r', k', hb', hk', hg⟩
  rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; cases hg

/-- Instance: a non-`argv` local holding `@g` (an alive, visible, unpadded `global` block)
satisfies `ArgvOnly4`. -/
theorem argvOnly4_globalLocal (μ : MemMap) (ex : Option local_id) (x : VPos) (mem : Mem)
    (i : raw_id) (a : Z) (aid : N) (b : BlockId) (r : Z) (k : BlockMeta)
    (hv : Maps.lookup i (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hloc : ∀ j v, Maps.lookup j (locals x.st) = some v → j = i)
    (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k) (hl : k.live = .alive)
    (hh : k.hidden = false) (hp : ∀ o, μ.pad b o = false) : ArgvOnly4 μ ex x mem := by
  intro j v hj _ aid' ha _
  have := hloc j v hj; subst this; rw [hv] at hj; cases hj
  simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at ha; subst ha
  exact ⟨b, r, k, hb, hk, hl, hh, hp⟩

/-- Mutation (the reason for `ArgvOnly4`): the same `@g` local breaks F3's `ArgvOnly`. -/
theorem not_argvOnly_globalLocal (μ : MemMap) (ex : Option local_id) (x : VPos) (mem : Mem)
    (i : raw_id) (a : Z) (aid : N) (b : BlockId) (r : Z) (k : BlockMeta)
    (hv : Maps.lookup i (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hex : ex ≠ some i) (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k)
    (hg : k.kind = .global) : ¬ RelF3.ArgvOnly μ ex x mem :=
  fun h => h i _ hv hex aid (by simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?]) ⟨b, r, k, hb, hk, hg⟩

/-- Mutation (`ArgvOnly4`): a non-`argv` local holding a pointer into a dead global block. -/
theorem not_argvOnly4_deadGlobal (μ : MemMap) (ex : Option local_id) (x : VPos) (mem : Mem)
    (i : raw_id) (a : Z) (aid : N) (b : BlockId) (r : Z) (k : BlockMeta)
    (hv : Maps.lookup i (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hex : ex ≠ some i) (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k)
    (hg : k.kind = .global) (hd : k.live ≠ .alive) : ¬ ArgvOnly4 μ ex x mem := by
  intro h
  obtain ⟨b', r', k', hb', hk', hl, -⟩ :=
    h i _ hv hex aid (by simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?]) ⟨b, r, k, hb, hk, .inl hg⟩
  rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'; exact hd hl

/-- Mutation (`LocalsLiveF4`): a pointer local whose allocation is unmapped and unlogged. -/
theorem not_localsLiveF4_unmapped (μ : MemMap) (x : VPos) (ρ : Env) (mem : Mem) (i : raw_id) (a : Z)
    (aid : N) (hv : Maps.lookup i (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hb : μ.ι.blockOf aid = none) (hlog : x.log aid = none) : ¬ LocalsLiveF4 μ x ρ mem := by
  intro ⟨_, _, h1, _⟩
  rcases h1 i _ hv aid (by simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?]) with
    ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨le, _, _, h, _⟩
  · rw [hb] at h; cases h
  · rw [hb] at h; cases h
  · rw [hlog] at h; cases h

end Equiv.Whole.RelF4
