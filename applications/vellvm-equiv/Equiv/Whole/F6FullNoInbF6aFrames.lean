import Equiv.Whole.F6FullNoInbF6a
import Equiv.Whole.ArgvSealedStepF6
import Equiv.Whole.F6TypingLibResIo

/-!
# The call/ret and env arms of `NoWildProv6`'s induction

The arms have `ArgvSealedStepF6`'s shape, with `NoWildProv6`'s
three clauses in place of `ArgvSealed`'s:
* `LocalsNW`/`MemNW`/`GlobNW`: the clauses of `NoWildProv6` (`noWildProv6_iff`, `Iff.rfl`);
* `NWHyps`: the hypotheses every arm gets at the step's source (F6a's headline hypotheses, the
  reached position and the invariant there);
* `nw_atom5_stmt`: an F5 atom (`atomD5`, every operand of an F6 instruction, φ and terminator)
  evaluates, at a position whose locals and globals satisfy the invariant, to a value with no
  provenance-`none` pointer at any depth (`ArgvSealedF6.sealed_atom5`'s twin; `null` is
  `(0, some [])`, literals carry no pointer);
* the locals clause across a call of a defined function (`locals_call_stmt`), a terminator
  (`locals_term_stmt`), `puts`/`putchar` (`locals_io_stmt`) and an intrinsic (`locals_intr_stmt`);
* the globals clause across any step (`globNW_step_stmt`);
* the coverage arms: the locals clause across
  `alloca` (`locals_alloca_stmt`) and a comment (`locals_comment_stmt`), and the memory clause
  across any step (`memNW_step_stmt`, through `F6MemTyping.memStep_bytes`), given the stored-value
  case `StoreNW` as a hypothesis. The load/store arm discharges `StoreNW` at a `store`
  head; at every other head it holds vacuously (`storeNW_nonstore_stmt`).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Syntax.RawIdMaps
open Equiv.Corr (CorrWith lower)
open Equiv.Whole.RunHypF3 (FTab VPos VFrm EvalTo isCall)
open Equiv.Whole.GlueF4 (libIntr? libIO?)
open Equiv.Whole.F6 (Reach6 VStep6 InF6a vmem)
open Equiv.Bridge (VPtr)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.F6FullNoInbF6a

/-! ## The three clauses and the arms' hypotheses -/

/-- `NoWildProv6`'s locals clause (every frame). -/
def LocalsNW (x : VPos) : Prop :=
  ∀ fs ∈ Equiv.Whole.UBFreeF4VecPadOnly.frames x, ∀ (y : raw_id) (v : dvalue),
    Maps.lookup y (Equiv.Sim.VInstr.locals fs.2) = some v → ∀ q ∈ dvPtrsDeep v, q.2 ≠ none

/-- `NoWildProv6`'s memory clause. -/
def MemNW (x : VPos) : Prop :=
  ∀ (a : Z) (mb : Vellvm.Semantics.MemoryBytes.memory_byte) (aid : Option N),
    read_byte_raw_mem (vmem x.st.1) a = some (mb, aid) →
    ∀ q ∈ Equiv.Whole.MemPtrsF6Defs.mbPtrs mb, q.2 ≠ none

/-- `NoWildProv6`'s globals clause. -/
def GlobNW (x : VPos) : Prop :=
  ∀ (g : raw_id) (v : dvalue), Maps.lookup g (Equiv.Sim.VInstr.globals x.st) = some v →
    ∀ q ∈ dvPtrsDeep v, q.2 ≠ none

theorem noWildProv6_iff {x : VPos} : NoWildProv6 x ↔ LocalsNW x ∧ MemNW x ∧ GlobNW x := Iff.rfl

/-- **The hypotheses of an arm** at the step's source `x`: the headline hypotheses
(`noWildProv6_reach6_stmt`'s premises), the reached position, and the invariant at `x`. No
`RunHypF6` (no arm used it; dropped). -/
structure NWHyps (p : Equiv.Fragment.Prog) (F : FTab) (x : VPos) : Prop where
  corr : ∃ (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module), CorrWith ws (lower p) m
  inF6a : InF6a p
  reach : Reach6 p F x
  inv : NoWildProv6 x

/-! ## Operands -/

/-- **An F5 atom evaluates to a value with no wildcard pointer** (`ArgvSealedF6.sealed_atom5`'s
twin). At a position whose top locals and globals have no provenance-`none` pointer, an
`atomD5` operand (a local, a global, a literal, `null`, `zeroinitializer`, `undef`/`poison` or an
aggregate of those) evaluates to such a value: `null` is `(0, some [])`, and the other literals carry
no pointer. -/
def nw_atom5_stmt : Prop :=
  ∀ (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : VPos), LocalsNW x → GlobNW x →
    ∀ (dt : dtyp) (e : exp dtyp), Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true →
    ∀ (s1 : FusedS) (v : dvalue),
      Equiv.Sim.VInstr.TauTo (Equiv.Sim.VInstr.VRun ctx (denote_exp' (some dt) e) x.st)
        (ITree.Ret (s1, v)) →
      ∀ r ∈ dvPtrsDeep v, r.2 ≠ none

/-! ## The arms -/

/-- **A call of a defined function** keeps the locals clause: the callee's frame binds the
arguments (`RelF3.lookup_argFrame`), F5 atoms evaluated at `x.st` (`nw_atom5`), and the other
frames are `x`'s. -/
def locals_call_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (F : FTab) (x y : VPos) (i : Equiv.Whole.RunHypF3.VInstrT)
    (c : code dtyp), NWHyps p F x → VStep6 (lower p) F x y → x.top.code = i :: c →
    isCall i = true → libIntr? i = none → libIO? (lower p) i = false → LocalsNW y

/-- **A terminator** keeps the locals clause: `jump` writes the target's φs, F5 atoms evaluated at
`x.st`; `ret` binds at most the returned value in the caller's frame (`KVPost`, through
`ArgvSealedTermF6.kvPost_of_reach6`), `ret`'s F5 operand or `NONE`. -/
def locals_term_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (F : FTab) (x y : VPos), NWHyps p F x → VStep6 (lower p) F x y →
    x.top.code = [] → LocalsNW y

/-- **`puts`/`putchar`** keep the locals clause: the result is an integer, and the other locals
are kept. -/
def locals_io_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (F : FTab) (x y : VPos) (i : Equiv.Whole.RunHypF3.VInstrT)
    (c : code dtyp), NWHyps p F x → VStep6 (lower p) F x y → x.top.code = i :: c →
    libIntr? i = none → libIO? (lower p) i = true → LocalsNW y

/-- **An intrinsic** keeps the locals clause: `malloc` returns `(addr, some [aid])`
(`RelF4.malloc_intr_aid`), the others return `NONE` (`ArgvSealedStepF6.intr_ret_none`). -/
def locals_intr_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (F : FTab) (x y : VPos) (i : Equiv.Whole.RunHypF3.VInstrT)
    (c : code dtyp) (n : string), NWHyps p F x → VStep6 (lower p) F x y →
    x.top.code = i :: c → libIntr? i = some n → LocalsNW y

/-- **Globals**: every `VStep6` keeps the global environment. -/
def globNW_step_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (F : FTab) (x y : VPos), NWHyps p F x → VStep6 (lower p) F x y →
    GlobNW y

/-! ## The coverage arms: `alloca`, comments, and memory -/

/-- **`%id = alloca t`** keeps the locals clause: the result is `(a, some [aid])`
(`RelF4.alloca_run_inv`, `AllocaAux.alloca_run`), and the other locals are kept
(`ArgvSealedStepF6.locals_alloca`'s twin). -/
def locals_alloca_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (F : FTab) (x y : VPos) (id : raw_id) (t : dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp),
    NWHyps p F x → VStep6 (lower p) F x y →
    x.top.code = ((.IId id, INSTR_Alloca t anns), md) :: c → LocalsNW y

/-- **A comment** keeps the locals clause: the state is kept (`RelF4.comment_run`;
`ArgvSealedStepF6.locals_comment`'s twin). -/
def locals_comment_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (F : FTab) (x y : VPos) (iid : instr_id) (str : string)
    (md : List (metadata dtyp)) (c : code dtyp),
    NWHyps p F x → VStep6 (lower p) F x y →
    x.top.code = ((iid, INSTR_Comment str), md) :: c → LocalsNW y

/-- **The stored-value case of the memory clause**: if `x`'s head is `store t ev, …` and `ev`
evaluates to `v` (`F6MemTyping.StoreSrc`), every byte of `v`'s serialisation has no
provenance-`none` pointer. This is the hypothesis `memNW_step_stmt` takes; the load/store arm
discharges it at a `store` head, and
`storeNW_nonstore_stmt` at every other head. -/
def StoreNW (F : FTab) (x : VPos) : Prop :=
  ∀ (t : dtyp) (ev : exp dtyp) (v : dvalue) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte),
    Equiv.Whole.F6MemTyping.StoreSrc F x t ev v →
    Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t v none = .raise_ret bs →
    ∀ mb ∈ bs, ∀ q ∈ Equiv.Whole.MemPtrsF6Defs.mbPtrs mb, q.2 ≠ none

/-- **The memory clause across any step**, given the stored-value case. Every byte of `y`'s
memory is kept, copied from a byte of `x`'s memory, a fill byte (`BYTE_I` or poison) or a byte of
the head's stored value (`F6MemTyping.memStep_bytes`'s `StepBytes`); the first two are `MemNW x`,
fill bytes carry no pointer, and the last is `StoreNW F x`. -/
def memNW_step_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (F : FTab) (x y : VPos), NWHyps p F x → VStep6 (lower p) F x y →
    StoreNW F x → MemNW y

/-- **A head that is not a `store`** (a call, `ret`/`br`, a library call, `alloca`, an `op`, a
comment, `load`) discharges `StoreNW` vacuously: `StoreSrc` asks for a `store` head. -/
def storeNW_nonstore_stmt : Prop :=
  ∀ (F : FTab) (x : VPos),
    (∀ (iid : instr_id) (te pa : dtyp × exp dtyp) (anns : List (annotation dtyp))
      (md : List (metadata dtyp)) (c : code dtyp),
      x.top.code ≠ ((iid, INSTR_Store te pa anns), md) :: c) →
    StoreNW F x

/-! ## Proofs: constants and atoms -/

section Atoms
open Vellvm.Semantics.EOU Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim.InstrF2 Equiv.Whole.RelF3 Vellvm.Semantics.VellvmIntegers Equiv.Whole.RelF4
open Equiv.Sim.VInstr Equiv.Whole.AidsDeep
set_option linter.unusedSimpArgs false

theorem mem_dvPtrsDeepL_iff {q : VPtr} : ∀ {vs : List dvalue},
    q ∈ dvPtrsDeep.dvPtrsDeepL vs ↔ ∃ v ∈ vs, q ∈ dvPtrsDeep v
  | [] => by simp [dvPtrsDeep.dvPtrsDeepL]
  | v :: vs => by simp [dvPtrsDeep.dvPtrsDeepL, mem_dvPtrsDeepL_iff]

theorem ptrs_canon {dt : dtyp} {vs : List dvalue} {q : VPtr}
    (h : q ∈ dvPtrsDeep (canonicalize_agg dt vs)) : ∃ v ∈ vs, q ∈ dvPtrsDeep v := by
  unfold canonicalize_agg at h
  split at h
  · simp [dvPtrsDeep, bvPtrs] at h
  · split at h <;> simp_all [dvPtrsDeep, mem_dvPtrsDeepL_iff]

theorem ptrsL_nil {vs : List dvalue} (h : ∀ v ∈ vs, dvPtrsDeep v = []) :
    dvPtrsDeep.dvPtrsDeepL vs = [] := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [dvPtrsDeep.dvPtrsDeepL, List.append_eq_nil_iff]
    exact ⟨h v List.mem_cons_self, ih fun w hw => h w (List.mem_cons_of_mem _ hw)⟩

theorem ptrs_empty (dt : dtyp) : dvPtrsDeep (empty_dvalue_of_dtyp dt) = [] := by
  induction dt using empty_dvalue_of_dtyp.induct with
  | case1 b => rw [empty_dvalue_of_dtyp]; rfl
  | case2 p fs ih =>
    rw [empty_dvalue_of_dtyp]; simp only [dvPtrsDeep]
    exact ptrsL_nil fun v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact ih x hx
  | case3 vc sz t ih =>
    rw [empty_dvalue_of_dtyp]; simp only [dvPtrsDeep]
    exact ptrsL_nil fun v hv => by rw [List.eq_of_mem_replicate hv]; exact ih

theorem ptrs_poison (dt : dtyp) : dvPtrsDeep (poison_of_dtyp dt) = [] := by
  unfold poison_of_dtyp; split
  · exact ptrs_empty dt
  · rfl

/-- Vellvm's `null` is `(0, some [])`: not a wildcard. -/
theorem null_nw : ∀ q ∈ dvPtrsDeep (DVALUE_Base (DVALUE_Pointer Vellvm.Semantics.Interfaces.Pointer.null)),
    q.2 ≠ none := by
  intro q hq
  simp only [dvPtrsDeep, List.mem_singleton] at hq
  subst hq; decide

theorem ptrs_default (dt : dtyp) : ∀ v, default_dvalue_of_dtyp dt = raise_ret v →
    ∀ q ∈ dvPtrsDeep v, q.2 ≠ none := by
  induction dt using default_dvalue_of_dtyp.induct with
  | case1 b =>
    intro v hv
    rw [default_dvalue_of_dtyp] at hv
    cases b with
    | DTYPE_FP fp =>
      cases fp <;> (cases hv <;> (intro q hq; cases (show q ∈ ([] : List VPtr) from hq)))
    | DTYPE_Pointer => cases hv; exact null_nw
    | _ => (cases hv <;> (intro q hq; cases (show q ∈ ([] : List VPtr) from hq)))
  | case2 pk fs ih =>
    intro v hv
    rw [default_dvalue_of_dtyp] at hv
    cases hm : Vellvm.Utils.ListUtil.map_monad default_dvalue_of_dtyp fs with
    | raise_ret vs =>
      rw [hm] at hv; cases hv
      intro q hq
      simp only [dvPtrsDeep] at hq
      obtain ⟨w, hw, hq⟩ := mem_dvPtrsDeepL_iff.1 hq
      obtain ⟨x, hx, hxw⟩ := Equiv.Whole.RelF3.map_monad_EOU_mem _ fs vs hm w hw
      exact ih x hx w hxw q hq
    | _ => rw [hm] at hv; cases hv
  | case3 vc sz t ih =>
    intro v hv
    rw [default_dvalue_of_dtyp] at hv
    cases hm : default_dvalue_of_dtyp t with
    | raise_ret w =>
      rw [hm] at hv; cases hv
      intro q hq
      simp only [dvPtrsDeep] at hq
      obtain ⟨u, hu, hq⟩ := mem_dvPtrsDeepL_iff.1 hq
      rw [Equiv.Sim.InstrF2.repeat_acc_eq] at hu
      rw [List.eq_of_mem_replicate hu] at hq; exact ih w hm q hq
    | _ => rw [hm] at hv; cases hv

theorem ptrs_float (dt : dtyp) (f : float_syntax) (v : dvalue)
    (h : denote_float_syntax_as_float dt f = raise_ret v) : dvPtrsDeep v = [] := by
  unfold denote_float_syntax_as_float at h
  eou_peel <;> subst h <;> rfl

theorem ptrs_int (dt : dtyp) (n : int_syntax) (v : dvalue)
    (h : denote_int_syntax_as_int dt n = raise_ret v) : dvPtrsDeep v = [] := by
  unfold denote_int_syntax_as_int at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h

mutual
theorem nw_atom5 (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : VPos) (hL : LocalsNW x)
    (hG : GlobNW x) (dt : dtyp) (e : exp dtyp)
    (h : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true) (s1 : FusedS) (v : dvalue)
    (hev : TauTo (VRun ctx (denote_exp' (some dt) e) x.st) (Ret (s1, v))) :
    ∀ r ∈ dvPtrsDeep v, r.2 ≠ none := by
  intro r ha
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      rw [Equiv.Sim.Call.denote_exp'_global] at hev
      exact hG g v (vrun_gread_ret hev) r ha
    | ID_Local y =>
      rw [denote_exp'_local] at hev
      exact hL (x.top.bmap, x.st) (by simp [Equiv.Whole.UBFreeF4VecPadOnly.frames]) y v
        (vrun_lread_ret hev) r ha
  | EXP_Integer n =>
    rw [denote_exp'_int] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    rw [ptrs_int _ _ _ hr] at ha; cases ha
  | EXP_Float f =>
    rw [Equiv.Sim.OpdF5.denote_exp'_float] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    rw [ptrs_float _ _ _ hr] at ha; cases ha
  | EXP_Bool b =>
    cases b
    · rw [denote_exp'_false] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; simp [dvPtrsDeep] at ha
    · rw [denote_exp'_true] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; simp [dvPtrsDeep] at ha
  | EXP_Null =>
    rw [Equiv.Sim.InstrF3.denote_exp'_null] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    exact null_nw r ha
  | EXP_Zero_initializer =>
    rw [denote_exp'_zero] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    exact ptrs_default _ _ hr r ha
  | EXP_Undef =>
    rw [denote_exp'_undef] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    rw [ptrs_poison] at ha; cases ha
  | EXP_Poison =>
    rw [denote_exp'_poison] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    rw [ptrs_poison] at ha; cases ha
  | EXP_Struct es =>
    rw [denote_exp'_struct] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    obtain ⟨w, hw, ha⟩ := ptrs_canon ha
    exact nw_atom5L ctx q x hL hG es (by simpa [Equiv.Corr.atomD5] using h) s' vs h1 w hw r ha
  | EXP_Array es =>
    rw [denote_exp'_array] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    obtain ⟨w, hw, ha⟩ := ptrs_canon ha
    exact nw_atom5L ctx q x hL hG es (by simpa [Equiv.Corr.atomD5] using h) s' vs h1 w hw r ha
  | EXP_Vector es =>
    rw [denote_exp'_vector] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    obtain ⟨w, hw, ha⟩ := ptrs_canon ha
    exact nw_atom5L ctx q x hL hG es (by simpa [Equiv.Corr.atomD5] using h) s' vs h1 w hw r ha
  | EXP_Cstring es =>
    rw [denote_exp'_cstring] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    simp only [dvPtrsDeep] at ha
    obtain ⟨w, hw, ha⟩ := mem_dvPtrsDeepL_iff.1 ha
    exact nw_atom5L ctx q x hL hG es (by simpa [Equiv.Corr.atomD5] using h) s' vs h1 w hw r ha
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at h
theorem nw_atom5L (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : VPos) (hL : LocalsNW x)
    (hG : GlobNW x) (es : List (dtyp × exp dtyp))
    (h : Equiv.Corr.atomD5L (Equiv.Corr.globNamesD q) es = true) (s1 : FusedS) (vs : List dvalue)
    (hev : TauTo (VRun ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es)
      x.st) (Ret (s1, vs))) :
    ∀ w ∈ vs, ∀ r ∈ dvPtrsDeep w, r.2 ≠ none := by
  match es, h with
  | [], _ =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq] at hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    intro w hw; cases hw
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq] at hev
    obtain ⟨s', a, h1, h2⟩ := vrun_bind_ret hev
    have hs' := Equiv.Whole.ArgvSealedF6.keepS_atom5 ctx _ t e h.1.2 _ _ _ h1; subst hs'
    obtain ⟨s'', as, h3, h4⟩ := vrun_bind_ret h2
    obtain ⟨rfl, -⟩ := vrun_ret_ret h4
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact nw_atom5 ctx q x hL hG t e h.1.2 _ _ h1
    · exact nw_atom5L ctx q x hL hG es h.2 _ _ h3 w hw
end

theorem nw_atom5_proof : nw_atom5_stmt := nw_atom5

end Atoms

/-! ## Proofs: globals -/

theorem globNW_step {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} (hH : NWHyps p F x)
    (hxy : VStep6 (lower p) F x y) : GlobNW y := by
  intro g v hv
  have hg : Equiv.Sim.VInstr.globals y.st = Equiv.Sim.VInstr.globals x.st := hxy.2
  rw [hg] at hv
  exact hH.inv.2.2 g v hv

theorem globNW_step_proof : globNW_step_stmt := fun _ _ _ _ hH hxy => globNW_step hH hxy

/-! ## Proofs: locals -/

/-! ## `puts`/`putchar`: the call's arguments keep the state

Private copies of `F6Typing.LibResIo`'s (and `ArgvSealedStepF6`'s) `StO` helpers. -/

section IoArgs
open Equiv.Whole.PrefixLockLibBodyRet (StO StO.of_NFS StO.bind NFS RetO RetO.bind RetO.ret RetO.true RetO.map RetO.raise RetO.raiseUB)
open Equiv.Whole.PrefixLockLibBodyTail (OutTo.tau_ret_inv OutTo.ret_ret)
open Equiv.Sim.VInstr (VRun VRun_ret VRun_bind lrE glE locals globals)
open Vellvm.Semantics.Handlers.Local Vellvm.Semantics.Handlers.Intrinsics
set_option linter.unusedSimpArgs false

private theorem stO_lread (ctx : CallE ~> CFGtop) (x : raw_id) : StO ctx (Vis (lrE x) Ret) := by
  intro s s1 v w h
  cases hl : Maps.lookup x (locals s) with
  | some u =>
    rw [Equiv.Sim.VInstr.VRun_read ctx x Ret s u hl, VRun_ret] at h
    cases OutTo.ret_ret (OutTo.tau_ret_inv (OutTo.tau_ret_inv (OutTo.tau_ret_inv h))); rfl
  | none =>
    obtain ⟨m, ⟨f, stk⟩, g⟩ := s
    simp only [locals] at hl
    simp only [VRun, lrE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
      interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_local, on_ls,
      Vellvm.Semantics.Handlers.Stack.handle_local_stack,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h
    simp only [handle_local_debug, update_locals_ref, handle_local, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, ITree.pure_eq, ITree.bind_eq, bind_ret_l, bind_vis, bind_bind,
      ITree.stateT_bind_app, ITree.stateT_pure_app] at h
    exact (Equiv.Whole.PrefixLockLibCallIo.not_outTo_empty _ _ h).elim

private theorem stO_gread (ctx : CallE ~> CFGtop) (x : raw_id) : StO ctx (Vis (glE (GlobalRead x)) Ret) := by
  intro s s1 v w h
  cases hl : Maps.lookup x (globals s) with
  | some u =>
    rw [Equiv.Sim.VInstr.VRun_gread ctx x Ret s u hl, VRun_ret] at h
    cases OutTo.ret_ret (OutTo.tau_ret_inv (OutTo.tau_ret_inv (OutTo.tau_ret_inv h))); rfl
  | none =>
    obtain ⟨m, ls, g⟩ := s
    simp only [globals] at hl
    simp only [VRun, glE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
      interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h
    simp only [Vellvm.Semantics.Handlers.handle_global_debug, Vellvm.Semantics.Handlers.handle_global,
      Vellvm.Semantics.Handlers.update_globals_ref, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, ITree.pure_eq, ITree.bind_eq,
      bind_ret_l, bind_vis, bind_bind, ITree.stateT_bind_app, ITree.stateT_pure_app] at h
    exact (Equiv.Whole.PrefixLockLibCallIo.not_outTo_empty _ _ h).elim

private theorem stO_ret (ctx : CallE ~> CFGtop) {X : Type} (x : X) : StO ctx (Ret x : CFGtop X) :=
  StO.of_NFS ctx (.ret x)

private theorem stO_eou (ctx : CallE ~> CFGtop) {X : Type} (r : Vellvm.Semantics.EOU.EOU X) :
    StO ctx (EOU_to_itree r : CFGtop X) :=
  StO.of_NFS ctx (Equiv.Whole.PrefixLockLibBodyRet.NFS.eou r)

open Equiv.Sim.InstrF2 Equiv.Sim.VInstr in
mutual
private theorem stO_atom5 (ctx : CallE ~> CFGtop) (gl : List global_id) (dt : dtyp) (e : exp dtyp)
    (h : Equiv.Corr.atomD5 gl e = true) : StO ctx (denote_exp' (some dt) e) := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g => rw [Equiv.Sim.Call.denote_exp'_global]; exact stO_gread ctx g
    | ID_Local x => rw [denote_exp'_local]; exact stO_lread ctx x
  | EXP_Integer n => rw [denote_exp'_int]; exact stO_eou ctx _
  | EXP_Float f => rw [Equiv.Sim.OpdF5.denote_exp'_float]; exact stO_eou ctx _
  | EXP_Bool b => cases b
                  · rw [denote_exp'_false]; exact stO_ret ctx _
                  · rw [denote_exp'_true]; exact stO_ret ctx _
  | EXP_Null => rw [Equiv.Sim.InstrF3.denote_exp'_null]; exact stO_ret ctx _
  | EXP_Zero_initializer => rw [denote_exp'_zero]; exact stO_eou ctx _
  | EXP_Undef => rw [denote_exp'_undef]; exact stO_ret ctx _
  | EXP_Poison => rw [denote_exp'_poison]; exact stO_ret ctx _
  | EXP_Struct es =>
    rw [denote_exp'_struct]
    exact StO.bind (stO_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => stO_ret ctx _
  | EXP_Array es =>
    rw [denote_exp'_array]
    exact StO.bind (stO_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => stO_ret ctx _
  | EXP_Vector es =>
    rw [denote_exp'_vector]
    exact StO.bind (stO_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => stO_ret ctx _
  | EXP_Cstring es =>
    rw [denote_exp'_cstring]
    exact StO.bind (stO_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => stO_ret ctx _
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at h
private theorem stO_atom5L (ctx : CallE ~> CFGtop) (gl : List global_id) (es : List (dtyp × exp dtyp))
    (h : Equiv.Corr.atomD5L gl es = true) :
    StO ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) := by
  match es, h with
  | [], _ => simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact stO_ret ctx _
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact StO.bind (stO_atom5 ctx gl t e h.1.2) fun _ =>
      StO.bind (stO_atom5L ctx gl es h.2) fun _ => stO_ret ctx _
end

private theorem stO_callArgs5 (ctx : CallE ~> CFGtop) (gl : List global_id) (msg : string) :
    ∀ (args : List ((dtyp × exp dtyp) × List param_attr)),
    args.all (fun p => Equiv.Corr.tatomD5 gl p.1 && p.2.all Equiv.Corr.immargD) = true →
    StO ctx (denote_call_args args msg)
  | [], _ => by
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact stO_ret ctx _
  | ((t, e), at') :: args, hA => by
    simp only [List.all_cons, Bool.and_eq_true] at hA
    obtain ⟨⟨hte, hat⟩, hA⟩ := hA
    have hat' : at'.all Equiv.Corr.memIntrAttrOk = true := by
      rw [List.all_eq_true] at hat ⊢; intro a ha; have := hat a ha
      cases a <;> simp_all [Equiv.Corr.immargD, Equiv.Corr.memIntrAttrOk]
    have ih := stO_callArgs5 ctx gl msg args hA
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind,
      Equiv.Sim.VIntr.apply_attrs_immarg _ hat', bind_ret_l] at ih ⊢
    exact StO.bind (stO_atom5 ctx gl t e
      (by simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at hte; exact hte.2)) fun _ =>
      StO.bind ih fun _ => stO_ret ctx _

end IoArgs

section Arms
open Equiv.Sim.VInstr Equiv.Whole.RelF4 Vellvm.Semantics.EOU
variable {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos}

theorem NWHyps.inF6 (hH : NWHyps p F x) : Equiv.Fragment.InF6 p := hH.inF6a.1

/-- An F5 atom's `EvalTo` value at `x.st` has no wildcard pointer (`nw_atom5` on the run). -/
theorem nw_eval {q : mcfg dtyp} {dt : dtyp} {e : exp dtyp} {v : dvalue} (hN : NoWildProv6 x)
    (ha : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true) (he : EvalTo F (some dt) e x.st v) :
    ∀ r ∈ dvPtrsDeep v, r.2 ≠ none :=
  nw_atom5 _ q x hN.1 hN.2.2 dt e ha _ v (Equiv.Whole.RunHypF3Reach.RunsTo.vrun he)

/-- **A step that changes only the top frame's locals** keeps `LocalsNW` when each new binding has
no wildcard pointer or is an old one (`ArgvSealedStepF6.localsSealed_top`'s twin). -/
theorem localsNW_top (hb : y.top.bmap = x.top.bmap) (hc : y.callers = x.callers)
    (hloc : ∀ z v, Maps.lookup z (locals y.st) = some v →
      (∀ r ∈ dvPtrsDeep v, r.2 ≠ none) ∨ Maps.lookup z (locals x.st) = some v)
    (h : LocalsNW x) : LocalsNW y := by
  intro fs hfs z v hz
  simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, hc, hb, List.mem_cons] at hfs
  rcases hfs with rfl | hfs
  · rcases hloc z v hz with hn | hold
    · exact hn
    · exact h (x.top.bmap, x.st) (by simp [Equiv.Whole.UBFreeF4VecPadOnly.frames]) z v hold
  · exact h fs (by simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, List.mem_cons]; exact .inr hfs) z v hz

/-- **A call of a defined function** (`ArgvSealedStepF6.locals_call`'s route): the callee's frame
binds the call's operand values (`lookup_argFrame`), F5 atoms at `x.st` (`atomD5_of_opd`), so
`nw_eval` applies; the caller frames are `x`'s frames. -/
theorem locals_call (hH : NWHyps p F x) (hxy : VStep6 (lower p) F x y)
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp}
    (hcode : x.top.code = i :: c) (hcall : isCall i = true) (hn : libIntr? i = none)
    (hio : libIO? (lower p) i = false) : LocalsNW y := by
  obtain ⟨⟨-, -, hpin⟩ | ⟨-, hok⟩, -⟩ := hxy
  case inr => exact absurd (hok i c hcode hn) (by rw [hio]; exact Bool.false_ne_true)
  obtain ⟨id, dt, argsE, anns, obs, md, dvs, dfg, b0, rfl, -, -, hargs, rfl⟩ := hpin _ c hcode hcall
  have hx4 := F6.reach4_of_reach6 hH.reach
  obtain ⟨d0, hd0, bc, pre0, hbc, hbcc⟩ := PrefixLockDefBmap.Reach4.head_in_def hx4 hcode
  have hbcd := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hbc
  have hic : ((id, INSTR_Call (dt, EXP_Ident (ID_Global (dc_name (df_prototype dfg)))) argsE anns obs),
      md) ∈ bc.blk_code := by
    rw [hbcc]; exact List.mem_append_right _ List.mem_cons_self
  have hval : ∀ pe ∈ argsE, ∀ dv, EvalTo F (some pe.1.1) pe.1.2 x.st dv →
      ∀ r ∈ dvPtrsDeep dv, r.2 ≠ none := by
    intro pe hpe dv hev
    have ho : pe.1 ∈ Equiv.Corr.instrOpdsD
        (INSTR_Call (dt, EXP_Ident (ID_Global (dc_name (df_prototype dfg)))) argsE anns obs) :=
      List.mem_map_of_mem hpe
    exact nw_eval hH.inv (Equiv.Whole.ArgvSealedF6.atomD5_of_opd hH.inF6 hd0 hbcd hic ho) hev
  have key : ∀ {l : List ((dtyp × exp dtyp) × List param_attr)} {ds : List dvalue},
      Equiv.Corr.Forall2 (fun (p : (dtyp × exp dtyp) × List param_attr) (dv : dvalue) =>
        EvalTo F (some p.1.1) p.1.2 x.st dv) l ds →
      (∀ pe ∈ l, ∀ dv, EvalTo F (some pe.1.1) pe.1.2 x.st dv → ∀ r ∈ dvPtrsDeep dv, r.2 ≠ none) →
      ∀ a ∈ List.zip (l.map (fun p => p.1.1)) ds, ∀ r ∈ dvPtrsDeep a.2, r.2 ≠ none := by
    intro l ds h
    induction h with
    | nil => simp
    | @cons pe dv as ds hr _ ih =>
      intro hv a ha
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hv pe List.mem_cons_self dv hr
      · exact ih (fun pe' hpe' => hv pe' (List.mem_cons_of_mem _ hpe')) a ha
  have hcallv : ∀ a ∈ Equiv.Sim.Call.callArgs argsE dvs, ∀ r ∈ dvPtrsDeep a.2, r.2 ≠ none :=
    key hargs hval
  intro fs hfs yv v hlook
  simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, List.map_cons, List.mem_cons] at hfs
  rcases hfs with rfl | rfl | hfs
  · obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ yv v hlook
    exact hcallv a ha
  · exact hH.inv.1 (x.top.bmap, x.st) List.mem_cons_self yv v hlook
  · exact hH.inv.1 fs (List.mem_cons_of_mem _ hfs) yv v hlook

theorem locals_call_proof : locals_call_stmt :=
  fun _ _ _ _ _ _ hH hxy hcode hcall hn hio => locals_call hH hxy hcode hcall hn hio

/-- **A terminator** (`ArgvSealedTermF6.locals_term_core`'s route): `jump` writes the target's φs,
F5 atoms read at `x.st` (`phis_read5`); `ret` binds at most the returned value in the caller's
frame (`kvPost_of_reach6`), `ret`'s F5 operand (`term_inr5`) or `NONE`. -/
theorem locals_term (hH : NWHyps p F x) (hxy : VStep6 (lower p) F x y)
    (hcode : x.top.code = []) : LocalsNW y := by
  have hp := hH.inF6
  have hx4 := F6.reach4_of_reach6 hH.reach
  have hS := hH.inv
  have hKV : ∀ c ∈ x.callers, UBFreeF4VecPadOnly.KVPost F c := fun c hc =>
    Equiv.Whole.ArgvSealedTermF6.kvPost_of_reach6 hp hH.reach hc
  obtain ⟨d, hd, hbm⟩ := (PrefixLockDefBmap.Reach4.defBmap hx4).1
  obtain ⟨b0, hb0, hfterm⟩ := (PrefixLockNoInvoke.Reach4.termInv hx4).1
  have hT : Equiv.Corr.termOkD5 (Equiv.Corr.globNamesD (lower p)) x.top.term.1.2 = true := by
    rw [hfterm]
    exact Equiv.Corr.FactsF6.termOkD5_of_inF6 hp hd (UBFreeF4VecPadOnly.blk_mem_of_find hb0 hbm)
  obtain ⟨⟨hV, -, -⟩ | ⟨hL, -⟩, -⟩ := hxy
  case inr =>
    cases hL with
    | intr fr i c cs s s' log log' n hc => exact absurd (hc.symm.trans hcode) (List.cons_ne_nil _ _)
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc =>
      exact absurd (hc.symm.trans hcode) (List.cons_ne_nil _ _)
  cases hV with
  | instr fr i c cs s s' log log' hc => exact absurd (hc.symm.trans hcode) (List.cons_ne_nil _ _)
  | call fr i c cs s s1 log dt cc fv args kV dfg b1 hc =>
    exact absurd (hc.symm.trans hcode) (List.cons_ne_nil _ _)
  | jump fr cs s s' s'' log tgt b hc hterm hb hphis =>
    have hs' : s' = s :=
      Equiv.Whole.ArgvSealedTermF6.keepS_term5 (mcfg_ctx F) _ fr.term hT s s' _
        (RunHypF3Reach.RunsTo.vrun hterm)
    rw [hs'] at hphis
    have hbd := UBFreeF4VecPadOnly.blk_mem_of_find hb hbm
    have hphok := Equiv.Corr.FactsF6.phiOkD5_of_inF6 hp hd b hbd
    rw [List.all_eq_true] at hphok
    have hrun := RunHypF3Reach.RunsTo.vrun hphis
    simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, VRun_bind] at hrun
    obtain ⟨⟨s1, vs⟩, hr1, hr2⟩ := RelF4.tauTo_bind_ret_inv4 hrun
    obtain ⟨e1, hvs⟩ :=
      Equiv.Whole.ArgvSealedTermF6.phis_read5 (mcfg_ctx F) _ fr.cur b.blk_phis hphok s s1 vs hr1
    subst e1
    have hw := VRun_phis_write (VRunner (mcfg_ctx F) Unit) vs (Ret ()) s1
    simp only [VRunner, VRun_ret] at hw
    have hs'' : s'' = withLocals s1 (addAll (locals s1) vs) := by
      have hr2' : TauTo (VRun (mcfg_ctx F) (ITree.bind (Vellvm.Utils.ListUtil.map_monad
          (fun (q : local_id × dvalue) => (lwrite q.1 q.2 : CFGtop Unit)) vs) (fun _ => Ret ())) s1)
          (Ret (s'', ())) := by
        rw [VRun_bind]; simpa only [VRun_ret] using hr2
      have := Equiv.Whole.GlueExamples.TauTo_ret_det hr2' hw
      simp only [Prod.mk.injEq] at this; exact this.1
    intro fs hfs z w hz
    simp only [UBFreeF4VecPadOnly.frames, List.mem_cons] at hfs
    rcases hfs with rfl | hfs
    · simp only [hs'', locals_withLocals] at hz
      rcases RelF3.lookup_addAll_cases z w vs (locals s1) hz with hin | hz0
      · obtain ⟨-, -, dt, e, hA, -, hev⟩ := hvs (z, w) hin
        exact nw_atom5 (mcfg_ctx F) (lower p) _ hS.1 hS.2.2 dt e hA s1 w hev
      · exact hS.1 _ List.mem_cons_self z w hz0
    · exact hS.1 fs (List.mem_cons_of_mem _ hfs) z w hz
  | ret fr c cs s s2 s3 log v fm hc hterm hfm hk =>
    have hK := hKV c List.mem_cons_self
    intro fs hfs z w hz
    simp only [UBFreeF4VecPadOnly.frames, List.mem_cons] at hfs
    rcases hfs with rfl | hfs
    · rcases (hK v _ _ hk).2 z w hz with hz0 | rfl
      · rw [locals_retSt] at hz0
        exact hS.1 (c.frm.bmap, c.st) (by simp [UBFreeF4VecPadOnly.frames]) z w hz0
      · rcases Equiv.Whole.ArgvSealedTermF6.term_inr5 fr.term hT hterm with ⟨dt, e, s1, he, hev⟩ | hN
        · refine nw_atom5 (mcfg_ctx F) (lower p) _ hS.1 hS.2.2 dt e ?_ s1 _ hev
          have h1 := hT
          rw [he] at h1
          simp only [Equiv.Corr.termOkD5, Equiv.Corr.tatomD5, Bool.and_eq_true] at h1
          exact h1.2
        · subst hN
          intro r hr
          simp [dvPtrsDeep, Vellvm.Semantics.Denotation.NONE] at hr
    · exact hS.1 fs (by simp [UBFreeF4VecPadOnly.frames, hfs]) z w hz

theorem locals_term_proof : locals_term_stmt :=
  fun _ _ _ _ hH hxy hcode => locals_term hH hxy hcode

/-- **An intrinsic** (`ArgvSealedStepF6.locals_intr`'s route): `malloc` returns
`(addr, some [aid])` (`RelF4.malloc_intr_aid`), the others `NONE` (`intr_ret_none`); the other
locals are kept (`callWrite_lookup6`). -/
theorem locals_intr (hH : NWHyps p F x) (hxy : VStep6 (lower p) F x y)
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} {n : string}
    (hcode : x.top.code = i :: c) (hn : libIntr? i = some n) : LocalsNW y := by
  have hS := hH.inv.1
  obtain ⟨d, hd, b, hbk, hi⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hH.reach) hcode
  obtain ⟨⟨-, hNL, -⟩ | ⟨hL, -⟩, -⟩ := hxy
  · rw [(hNL i c hcode).1] at hn; cases hn
  cases hL with
  | io fr i' c' cs s s1 s' log dt cc fv args kV ld bs hc hrun hn' =>
    simp only at hcode; rw [hc] at hcode; cases hcode; rw [hn] at hn'; cases hn'
  | intr fr i' c' cs s s' log log' n' hc hli hrun hlog =>
    simp only at hcode; rw [hc] at hcode; cases hcode
    rw [hn] at hli; cases hli
    obtain ⟨id, dt, args, anns, md, dvs, σ', v, rfl, -, -, hσ, rfl⟩ :=
      Equiv.Whole.F6MemTyping.libIntr_run_inv6 hH.inF6 F _ fr.va s _ n hn ⟨d, b, hd, hbk, hi⟩ hrun
    refine localsNW_top (x := ⟨fr, cs, s, log⟩) rfl rfl ?_ hS
    intro z w hz
    rcases Equiv.Whole.ArgvSealedStepF6.callWrite_lookup6 _ _ _ z w hz with rfl | hold
    · left
      by_cases hml : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc
      · obtain ⟨addr, rfl⟩ := Equiv.Whole.RelF4.malloc_intr_aid _ _ _ _ _ _ _ hml hσ
        intro r hr
        simp only [dvPtrsDeep, List.mem_singleton] at hr
        subst hr; simp
      · rw [Equiv.Whole.ArgvSealedStepF6.intr_ret_none _ _ _ _ _ _ _ hml hσ]
        intro r hr
        simp [dvPtrsDeep, Vellvm.Semantics.Implementations.Memory.NONE] at hr
    · exact .inr hold

theorem locals_intr_proof : locals_intr_stmt :=
  fun _ _ _ _ _ _ _ hH hxy hcode hn => locals_intr hH hxy hcode hn

/-- **`puts`/`putchar`** (`ArgvSealedStepF6.locals_io`'s route): the result is an `i8`
(`F6Typing.LibResIo.retO_i8_puts`/`_putchar`), which has no pointer; the call's arguments keep the
state (`stO_callArgs5`) and the library body keeps the top frame (`libBody_top`). -/
theorem locals_io (hH : NWHyps p F x) (hxy : VStep6 (lower p) F x y)
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp}
    (hcode : x.top.code = i :: c) (hn : libIntr? i = none) (hio : libIO? (lower p) i = true) :
    LocalsNW y := by
  have hS := hH.inv.1
  have hL := Equiv.Whole.PrefixLockRetResume.reach4_libTable (Equiv.Whole.F6.reach4_of_reach6 hH.reach)
  obtain ⟨d, hd, b, hbk, hi⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hH.reach) hcode
  obtain ⟨⟨-, hNL, -⟩ | ⟨hL', -⟩, -⟩ := hxy
  · rw [(hNL i c hcode).2] at hio; cases hio
  cases hL' with
  | intr fr i' c' cs s s' log log' n' hc hli hrun hlog =>
    simp only at hcode; rw [hc] at hcode; cases hcode; rw [hn] at hli; cases hli
  | io fr i' c' cs s s1 s' log dt cc fv args kV ld bs hc hrun hni hlk hld =>
    simp only at hcode hL ⊢; rw [hc] at hcode; cases hcode
    obtain ⟨h1, k', h2, h3⟩ := hrun (Equiv.Sim.VInstr.VRunner (mcfg_ctx F) Unit) rfl
      (Equiv.Sim.VInstr.libCallLaw_VRunner _ _) Ret
    simp only [Equiv.Sim.VInstr.VRunner, Equiv.Sim.VInstr.VRun_ret, bind_ret_r] at h1 h2 h3
    have hO := Equiv.Whole.GlueF4.OutTo.pre (h1.trans h2) (.out (Equiv.Whole.GlueF4.OutTo.of_TauTo h3))
    obtain ⟨pt, n, dt0, cargs, anns, obs, md, rfl, hpn, hdecl⟩ :=
      Equiv.Whole.PrefixLockLocalsStep.libIO?_inv hio
    have hie : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
        (EXP_Ident (ID_Global (Name n)) : exp dtyp) = none := hni
    simp only [denote_instr, hie, Equiv.Sim.Call.denote_exp'_global, Equiv.Sim.Call.call_eq,
      ITree.bind_eq, ITree.pure_eq] at hO
    have hGs := Equiv.Whole.PrefixLockLocalsStep.libTable_lib hL hpn hdecl
    obtain ⟨hc5, hmdp⟩ := Equiv.Whole.F6MemTyping.callOkD5_of_inF6' hH.inF6 hd hbk hi ⟨_, _, _, _, rfl⟩
    have hP := Equiv.Whole.InF5Facts.callOkD5_parts hc5
    have hobs : obs = [] := List.isEmpty_iff.1 hP.obsEmpty
    subst hobs
    have hanns : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true := by
      have h := hP.annsOk
      rw [List.all_eq_true] at h ⊢
      intro a ha; have h1 := h a ha
      cases a <;> first | rfl | (simp at h1) | skip
      all_goals (rename_i t; cases t <;> first | rfl | exact h1)
    have hfa := Equiv.Sim.Call.ann_fun_attributes_tail anns hanns
    have hra : (ann_ret_attributes anns).isEmpty = true := by
      rw [Equiv.Sim.Call.ann_ret_attributes_tail anns hanns]; rfl
    have hmd := Equiv.Whole.RelF4.LibInv.metadata_range_posOnly md hmdp
    rw [Equiv.Sim.Call.operand_bundles_nil, Equiv.Sim.VInstr.VRun_bind] at hO
    obtain ⟨⟨s2, vs⟩, w1, w2, h1, h2⟩ := Equiv.Whole.PrefixLockLibBodyTail.OutTo.bind_ret_inv hO
    have hs2 : s2.2 = s.2 := stO_callArgs5 _ _ _ cargs hP.argsOk s s2 vs w1 h1
    simp only [bind_ret_l] at h2
    simp only [hfa, Equiv.Sim.Call.check_call_return_args] at h2
    simp only [bind_vis, bind_ret_l] at h2
    obtain ⟨fv0, ld0, hfind, hld0, hlib⟩ := hGs
    have hg : Maps.lookup (Name n) (Equiv.Sim.VInstr.globals s2) = some fv0 := by
      simp only [Equiv.Sim.VInstr.globals, hs2]; exact hfind
    rw [Equiv.Sim.VInstr.VRun_gread _ _ _ s2 fv0 hg] at h2
    have h3 := Equiv.Whole.PrefixLockLibBodyTail.OutTo.tau_ret_inv
      (Equiv.Whole.PrefixLockLibBodyTail.OutTo.tau_ret_inv
        (Equiv.Whole.PrefixLockLibBodyTail.OutTo.tau_ret_inv h2))
    have hpin : Equiv.Whole.GlueF4.OutTo (Equiv.Sim.VInstr.VRun (mcfg_ctx F)
        (Vis (.inl1 (Call dt0 (anns_cconv anns) fv0 vs)) (Equiv.Sim.Call.callPost pt dt0 anns md)) s2)
        w2 (Ret (s', ())) := by
      refine Eq.mp (congrArg (fun (k : exc ⊕ dvalue → CFGtop Unit) => Equiv.Whole.GlueF4.OutTo
        (Equiv.Sim.VInstr.VRun (mcfg_ctx F) (Vis (.inl1 (Call dt0 (anns_cconv anns) fv0 vs)) k) s2) w2 (Ret (s', ()))) ?_) h3
      funext y
      unfold Equiv.Sim.Call.callPost
      simp only [hfa, ITree.pure_eq, bind_ret_l]
      cases pt <;> (congr 1; funext r; rcases r with e | r <;> rfl)
    obtain ⟨w', s'', v, hB, hs'⟩ := Equiv.Whole.PrefixLockLibIoHead.libIo_head_of_pin hfa hra hmd hld0 hpin
    have htop : s''.2.1.1 = s.2.1.1 := by
      rw [Equiv.Whole.PrefixLockLibBodyRet.libBody_top _ hlib _ _ _ hB, hs2]
    have hloc : Equiv.Sim.VInstr.locals s'' = Equiv.Sim.VInstr.locals s := congrArg (·.stack_vars) htop
    obtain ⟨k, rfl⟩ : ∃ k, v = DVALUE_Base (DVALUE_I 8 k) := by
      rcases hlib with rfl | rfl
      · exact Equiv.Whole.F6Typing.LibResIo.retO_i8_puts _ _ _ _ s2 s'' _ w' hB v rfl
      · exact Equiv.Whole.F6Typing.LibResIo.retO_i8_putchar _ _ _ _ s2 s'' _ w' hB v rfl
    subst hs'
    refine localsNW_top (x := ⟨fr, cs, s, log⟩) rfl rfl ?_ hS
    intro z w hz
    rcases Equiv.Whole.ArgvSealedStepF6.callWrite_lookup6 _ _ _ z w hz with rfl | hold
    · left; intro r hr; simp [dvPtrsDeep] at hr
    · exact .inr (hloc ▸ hold)

theorem locals_io_proof : locals_io_stmt :=
  fun _ _ _ _ _ _ hH hxy hcode hn hio => locals_io hH hxy hcode hn hio

/-- **`%id = alloca t`** (`ArgvSealedStepF6.locals_alloca`'s route): the run binds `id` to
`alloca_run`'s `(a, some [aid])`, a pointer with provenance `some _`; the other locals are kept. -/
theorem locals_alloca (hH : NWHyps p F x) (hxy : VStep6 (lower p) F x y) {id : raw_id}
    {t : dtyp} {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {c : code dtyp}
    (hcode : x.top.code = ((.IId id, INSTR_Alloca t anns), md) :: c) : LocalsNW y := by
  obtain ⟨hb, hcs, hrun⟩ := Equiv.Whole.ArgvSealedStepF6.instr_step_of hxy hcode rfl rfl rfl
  refine localsNW_top hb hcs ?_ hH.inv.1
  obtain ⟨d, hd, b, hbk, hi⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hH.reach) hcode
  obtain ⟨env, G, C, envX, ha, iid, ins, hi1, hX⟩ :=
    Equiv.Whole.F6MemTyping.lower_head_instrX hH.inF6 hd hbk hi
  simp only [Prod.mk.injEq] at hi1
  obtain ⟨hid, hins⟩ := hi1
  simp only [Equiv.FragX.instrX, Bool.or_eq_true, Bool.and_eq_true] at hX
  cases ins <;> simp only [Vellvm.Syntax.ModuleRefs.resolve_instr, Vellvm.Syntax.Traversal.tfmap,
    reduceCtorEq] at hins
  rename_i t0 anns0
  injection hins with h1 h2
  subst h1 h2
  rcases hX with (h | h) | ⟨-, h⟩
  · simp [Equiv.Fragment.instrOk] at h
  · simp at h
  cases iid with
  | IVoid _ => simp [Equiv.FragX.instrF3] at h
  | IId _ =>
  simp only [Equiv.FragX.instrF3, Bool.and_eq_true, List.all_eq_true] at h
  have hne := Equiv.Corr.numElems_none (anns := List.map _ anns0) (by
    simp only [List.all_eq_true, List.mem_map]
    rintro _ ⟨a, ha', rfl⟩
    exact Equiv.Corr.LowerF3.allocaAnn_ft env a (h.2 a ha'))
  have hv := Equiv.Whole.F6MemTyping.memTyOk_not_void env 6 t0 h.1
  obtain ⟨σ', v, hR, hs⟩ := Equiv.Whole.RelF4.alloca_run_inv F id _ _ md x.top.va x.st y.st hne hv hrun
  rw [Equiv.Ops.AllocaAux.alloca_run _ 1 _ x.st.1 hv] at hR
  cases hR
  intro z w hz
  rw [hs, Equiv.Sim.VInstr.locals_withLocals, Equiv.Sim.RMLaw.lookup_add] at hz
  split at hz
  · cases hz
    left
    intro r hr
    simp only [dvPtrsDeep, List.mem_singleton] at hr
    subst hr
    simp
  · exact .inr hz

theorem locals_alloca_proof : locals_alloca_stmt :=
  fun _ _ _ _ _ _ _ _ _ hH hxy hcode => locals_alloca hH hxy hcode

/-- **A comment** (`ArgvSealedStepF6.locals_comment`'s route): the state is kept. -/
theorem locals_comment (hH : NWHyps p F x) (hxy : VStep6 (lower p) F x y) {iid : instr_id}
    {str : string} {md : List (metadata dtyp)} {c : code dtyp}
    (hcode : x.top.code = ((iid, INSTR_Comment str), md) :: c) : LocalsNW y := by
  obtain ⟨hb, hcs, hrun⟩ := Equiv.Whole.ArgvSealedStepF6.instr_step_of hxy hcode rfl rfl rfl
  have hs := Equiv.Whole.RelF4.comment_run F iid str md x.top.va x.st y.st hrun
  refine localsNW_top hb hcs (fun z v hz => .inr ?_) hH.inv.1
  rw [← hs]; exact hz

theorem locals_comment_proof : locals_comment_stmt :=
  fun _ _ _ _ _ _ _ _ hH hxy hcode => locals_comment hH hxy hcode

/-- A fill byte (`BYTE_I` or poison) carries no pointer. -/
theorem mbPtrs_fill {mb : Vellvm.Semantics.MemoryBytes.memory_byte}
    (h : Equiv.Whole.RelF4.LibInv.FillB mb) : Equiv.Whole.MemPtrsF6Defs.mbPtrs mb = [] := by
  rcases h with ⟨v, rfl⟩ | rfl
  · rfl
  · rfl

/-- **The memory clause across any step** (`F6MemTyping.memStep_bytes`): a kept or copied byte is
a byte of `x`'s memory (`MemNW x`), a fill byte has no pointer (`mbPtrs_fill`), and a stored byte
is `StoreNW F x`'s. -/
theorem memNW_step (hH : NWHyps p F x) (hxy : VStep6 (lower p) F x y) (hS : StoreNW F x) :
    MemNW y := by
  intro z mb o hz q hq
  rcases Equiv.Whole.F6MemTyping.memStep_bytes hH.inF6 hH.reach hxy z mb o hz with
    hk | ⟨sp, z', o', -, hr, -⟩ | hf | ⟨t, ev, v, bs, hs, hb, hm⟩
  · exact hH.inv.2.1 z mb o hk q hq
  · exact hH.inv.2.1 z' mb o' hr q hq
  · rw [mbPtrs_fill hf] at hq; cases hq
  · exact hS t ev v bs hs hb mb hm q hq

theorem memNW_step_proof : memNW_step_stmt := fun _ _ _ _ hH hxy hS => memNW_step hH hxy hS

/-- **A non-`store` head**: `StoreSrc` asks for a `store` head, so `StoreNW` holds vacuously. -/
theorem storeNW_nonstore {F : FTab} {x : VPos}
    (h : ∀ (iid : instr_id) (te pa : dtyp × exp dtyp) (anns : List (annotation dtyp))
      (md : List (metadata dtyp)) (c : code dtyp),
      x.top.code ≠ ((iid, INSTR_Store te pa anns), md) :: c) : StoreNW F x := by
  rintro t ev v bs ⟨iid, pa, anns, md, c, hc, -⟩
  exact absurd hc (h iid (t, ev) pa anns md c)

theorem storeNW_nonstore_proof : storeNW_nonstore_stmt := fun _ _ h => storeNW_nonstore h

end Arms


/-! ## Rule 6 -/

section Examples
open Equiv.Whole.ArgvSealedF6.Examples (posAt stL lookup_empty)
open Equiv.Corr.FragmentF3Examples (argvL)
open Equiv.Sim.VInstr

/-- A pointer local `%argv` bound to `(5, pr)`, in an otherwise empty state. -/
def ptrSt (pr : Option (List N)) : FusedS :=
  stL (Maps.add argvL (DVALUE_Base (DVALUE_Pointer (Z.ofInt 5, pr))) Maps.empty)

theorem ptrSt_lookup (pr : Option (List N)) :
    Maps.lookup argvL (locals (ptrSt pr)) = some (DVALUE_Base (DVALUE_Pointer (Z.ofInt 5, pr))) := by
  simp [ptrSt, stL, locals, Equiv.Sim.RMLaw.lookup_add]

theorem globNW_ptrSt (fr : VFrm) (pr : Option (List N)) : GlobNW (posAt fr (ptrSt pr)) := by
  intro g v hv
  change Maps.lookup g (Maps.empty : rmap dvalue) = some v at hv
  rw [lookup_empty] at hv; cases hv

theorem atomD5_local (gl : List global_id) :
    Equiv.Corr.atomD5 gl (EXP_Ident (ID_Local argvL) : exp dtyp) = true := by
  simp [Equiv.Corr.atomD5, Equiv.Corr.atomD]

/-- The local operand `%argv` evaluates to its binding. -/
theorem eval_ptrSt (ctx : CallE ~> CFGtop) (pr : Option (List N)) :
    TauTo (VRun ctx (denote_exp' (some DTYPE_Pointer) (EXP_Ident (ID_Local argvL))) (ptrSt pr))
      (ITree.Ret (ptrSt pr, DVALUE_Base (DVALUE_Pointer (Z.ofInt 5, pr)))) := by
  rw [denote_exp'_local, VRun_read ctx argvL _ _ _ (ptrSt_lookup pr), VRun_ret]
  exact .tau (.tau (.tau (.refl _)))

/-- **Instance** (`nw_atom5`): `%argv` bound to the null-provenance pointer `(5, some [])`, so
`LocalsNW` and `GlobNW` hold, and the conclusion is the pointer's `some []`. -/
theorem nw_atom5_inst (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (fr : VFrm) :
    LocalsNW (posAt fr (ptrSt (some []))) ∧
      ∀ r ∈ dvPtrsDeep (DVALUE_Base (DVALUE_Pointer (Z.ofInt 5, some []))), r.2 ≠ none := by
  have hL : LocalsNW (posAt fr (ptrSt (some []))) := by
    intro fs hfs y v hv
    simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, posAt, List.map_nil, List.mem_singleton] at hfs
    subst hfs
    simp only [ptrSt, stL, locals, Equiv.Sim.RMLaw.lookup_add, lookup_empty] at hv
    split at hv
    · cases hv; intro r hr; simp [dvPtrsDeep] at hr; subst hr; simp
    · cases hv
  exact ⟨hL, nw_atom5 ctx q _ hL (globNW_ptrSt fr _) DTYPE_Pointer _ (atomD5_local _) _ _
    (eval_ptrSt ctx (some []))⟩

/-- **Mutation** (`LocalsNW` dropped): `%argv` bound to the wildcard pointer `(5, none)`; `GlobNW`
and `atomD5` still hold, the operand evaluates, and its value has a wildcard pointer. -/
theorem nw_atom5_mut (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (fr : VFrm) :
    GlobNW (posAt fr (ptrSt none)) ∧
      Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) (EXP_Ident (ID_Local argvL) : exp dtyp) = true ∧
      TauTo (VRun ctx (denote_exp' (some DTYPE_Pointer) (EXP_Ident (ID_Local argvL))) (ptrSt none))
        (ITree.Ret (ptrSt none, DVALUE_Base (DVALUE_Pointer (Z.ofInt 5, none)))) ∧
      ∃ r ∈ dvPtrsDeep (DVALUE_Base (DVALUE_Pointer (Z.ofInt 5, none))), r.2 = none :=
  ⟨globNW_ptrSt fr _, atomD5_local _, eval_ptrSt ctx none, ⟨(Z.ofInt 5, none), by simp [dvPtrsDeep], rfl⟩⟩

/-- The mutation's position breaks `LocalsNW`, so `nw_atom5`'s conclusion fails exactly there. -/
theorem not_localsNW_ptrSt_none (fr : VFrm) : ¬ LocalsNW (posAt fr (ptrSt none)) := fun h =>
  h (fr.bmap, ptrSt none) (by simp [Equiv.Whole.UBFreeF4VecPadOnly.frames, posAt]) argvL _
    (ptrSt_lookup none) (Z.ofInt 5, none) (by simp [dvPtrsDeep]) rfl

/-- The frame `fr` with the single head `store ptr %argv, ptr %argv` (rule 6 for `StoreNW`). -/
def storeFr (fr : VFrm) : VFrm :=
  { fr with code := [((.IVoid 0, INSTR_Store (DTYPE_Pointer, EXP_Ident (ID_Local argvL))
      (DTYPE_Pointer, EXP_Ident (ID_Local argvL)) []), [])] }

/-- At `storeFr`, the head's stored value is `%argv`'s binding. -/
theorem storeSrc_ptrSt (F : FTab) (fr : VFrm) (pr : Option (List N)) :
    Equiv.Whole.F6MemTyping.StoreSrc F (posAt (storeFr fr) (ptrSt pr)) DTYPE_Pointer
      (EXP_Ident (ID_Local argvL)) (DVALUE_Base (DVALUE_Pointer (Z.ofInt 5, pr))) :=
  ⟨_, _, _, _, [], rfl, fun r _ k => VRun_atom r _ _ k _ _ (ptrSt_lookup pr)⟩

/-- Every byte of a pointer's serialisation is a `BYTE_Pointer` of that pointer. -/
theorem ser_ptr_mem (q : Vellvm.Semantics.Interfaces.Pointer.ptr)
    {bs : List Vellvm.Semantics.MemoryBytes.memory_byte}
    (hb : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes DTYPE_Pointer
      (DVALUE_Base (DVALUE_Pointer q)) none = .raise_ret bs) :
    ∀ mb ∈ bs, ∀ r ∈ Equiv.Whole.MemPtrsF6Defs.mbPtrs mb, r = q := by
  rw [Equiv.Ops.base_to_bytes] at hb
  cases hb
  intro mb hm r hr
  simp only [List.mem_map, List.mem_range] at hm
  obtain ⟨i, -, rfl⟩ := hm
  simpa [Equiv.Ops.baseGen, Equiv.Whole.MemPtrsF6Defs.mbPtrs] using hr

/-- A pointer's serialisation is not empty, so its first byte carries the pointer. -/
theorem ser_ptr_some (q : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    ∃ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes DTYPE_Pointer
      (DVALUE_Base (DVALUE_Pointer q)) none = .raise_ret bs ∧
      ∃ mb ∈ bs, q ∈ Equiv.Whole.MemPtrsF6Defs.mbPtrs mb := by
  refine ⟨_, Equiv.Ops.base_to_bytes _ _, Equiv.Ops.baseGen (DVALUE_Pointer q) 0, ?_, ?_⟩
  · exact List.mem_map.2 ⟨0, List.mem_range.2 (by decide +kernel), rfl⟩
  · simp [Equiv.Ops.baseGen, Equiv.Whole.MemPtrsF6Defs.mbPtrs]

/-- **Instance** (`memNW_step`'s new hypothesis `StoreNW`): at a `store ptr %argv, ptr %argv`
head with `%argv` bound to the null-provenance pointer `(5, some [])`, the stored value is that
pointer, and every byte of its serialisation carries it: `StoreNW` holds at a real `store` head. -/
theorem storeNW_inst (F : FTab) (fr : VFrm) :
    StoreNW F (posAt (storeFr fr) (ptrSt (some []))) := by
  intro t ev v bs hs hb mb hm q hq
  obtain ⟨_, _, _, _, _, hc, hev⟩ := hs
  simp only [posAt, storeFr, List.cons.injEq, Prod.mk.injEq] at hc
  obtain ⟨⟨⟨-, hi⟩, -⟩, -⟩ := hc
  cases hi
  have hv := Equiv.Whole.RunHypF3Reach.EvalTo.det hev
    (fun r _ k => VRun_atom r _ _ k _ _ (ptrSt_lookup (some [])))
  subst hv
  rw [ser_ptr_mem _ hb mb hm q hq]
  simp

/-- **Mutation** (`StoreNW` dropped): the same head with `%argv` bound to the wildcard `(5, none)`
stores a value whose serialisation has a provenance-`none` pointer byte (`ser_ptr_some`), so
`StoreNW` fails: the premise is not vacuous, and it excludes exactly a stored wildcard byte, the
`StepBytes` origin that `MemNW x` does not cover. -/
theorem storeNW_mut (F : FTab) (fr : VFrm) :
    ¬ StoreNW F (posAt (storeFr fr) (ptrSt none)) := by
  intro h
  obtain ⟨bs, hb, mb, hm, hq⟩ := ser_ptr_some (Z.ofInt 5, none)
  exact h _ _ _ bs (storeSrc_ptrSt F fr none) hb mb hm _ hq rfl

end Examples

end Equiv.Whole.F6FullNoInbF6a
