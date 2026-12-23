import Equiv.Corr.FragmentF4
import Equiv.Corr.ExamplesHeap
import LLVM2Lean.IR.Sem.Step

/-!
# the heap built-ins are not replaced and no thread runs

`heapEnv_of_corr` is `WalkLibF4.heapEnv_walk4`'s conclusion:
`m.replaces? .malloc = none ∧ m.replaces? .free = none ∧ m.mayRunThreads = false`.

* `replaces?`: `malloc` and `free` have no default calls and no paired allocations
  (`Libc.Fn.defaultCalls`/`pairedAllocs` are `[]` at them), so `Module.replaces?` is `none` for any
  module (`replaces_malloc`/`replaces_free`).
* `mayRunThreads` (`Module.mayRunThreads`, `IR/Sem/Step.lean:483`) is `false` from `CorrWith` and
  `InF4D`, not from `InF4L` alone (`declL4` reads only `varargs`/`cc`):
  * the target is x86 (`CorrWith.target`);
  * every declaration of `m` is `DeclRel`-related to a kept declaration of `q`
    (`CorrWith.decls`), whose name is one of `FragX.libDecls` (`declOkD`). `keptDecls` drops the
    memory intrinsics, so the name is `malloc`, `free`, `puts` or `putchar` (`keptLib_pinned`), a
    pinned name; `heapDeclOk` (`DeclRel`'s last conjunct) then makes the declaration that built-in
    (`Decl.builtin? = some f`), which is not `pthread_create` and not an environment frame
    (`Decl.isEnvFrame` needs `builtin? = none`).

Rule 6: `lib_double_free.ll` (`ExamplesHeap.dfreeV`/`dfreeM`, `corr_dfree`, `inF4D_dfreeE`) gives
the conclusion (`heapEnv_dfree`); the mutation `threadM` (`dfreeM` with an extra declaration
`void @pthread_create()`) has `mayRunThreads = true` (`threadM_mayRunThreads`), so the
conclusion is not vacuous: it needs every declaration to be a pinned built-in.
-/

namespace Equiv.Sim.HeapEnvF4

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Corr (CorrWith FnWit InF4D DeclRel keptDecls Forall2 declOkD)

set_option autoImplicit false

theorem replaces_malloc (m : LLVM2Lean.IR.Module) : m.replaces? .malloc = none := rfl
theorem replaces_free (m : LLVM2Lean.IR.Module) : m.replaces? .free = none := rfl

theorem forall2_mem_right {α β} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Forall2 R as bs) {b : β} (hb : b ∈ bs) : ∃ a ∈ as, R a b := by
  induction h with
  | nil => cases hb
  | cons hr _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hr⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- `keptDecls`' filter, on a name. -/
def keptName (n : function_id) : Bool :=
  !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n ||
    (match n with | .Name s => (Equiv.Corr.heapFn? s).isSome | _ => false)

/-- **A kept F4 library name is pinned**: of `FragX.libDecls`' names, `keptDecls` keeps only
`malloc`, `free`, `puts` and `putchar` (the memory intrinsics are Vellvm intrinsics but not heap
functions), and these are `pinnedFn?`. -/
theorem keptLib_pinned {s : String}
    (hl : (Equiv.FragX.libDecls.map (·.1)).contains (Name (string.ofString s)) = true)
    (hk : keptName (Name (string.ofString s)) = true) :
    ∃ f, Equiv.Corr.pinnedFn? s = some f := by
  simp only [Equiv.FragX.libDecls, Equiv.FragX.nm, List.map_cons, List.map_nil,
    List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    raw_id.Name.injEq] at hl
  rcases hl with h | h | h | h | h | h | h | h | h | h <;>
    (obtain rfl := Equiv.Corr.ofString_inj h) <;>
    first
    | exact ⟨_, rfl⟩
    | (exfalso; revert hk; decide +kernel)

/-- **A declaration of `m` is a pinned built-in**, from `CorrWith` and `InF4D`. -/
theorem decl_builtin {ws : List FnWit} {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) {dc : LLVM2Lean.IR.Decl} (hm : dc ∈ m.decls.toList) :
    ∃ f, dc.builtin? = some f := by
  obtain ⟨vd, hvd, hr⟩ := forall2_mem_right hC.decls hm
  have hk : keptName vd.dc_name = true := (List.mem_filter.1 hvd).2
  have hq : vd ∈ q.m_declarations := (List.mem_filter.1 hvd).1
  have hok : declOkD vd = true := by
    unfold Equiv.Corr.f4frD? at hD
    simp only [Bool.and_eq_true] at hD
    exact List.all_eq_true.1 hD.1.1.1.1.2 vd hq
  have hl : (Equiv.FragX.libDecls.map (·.1)).contains vd.dc_name = true := by
    simp only [declOkD, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1
  rw [hr.1] at hk hl
  obtain ⟨f, hf⟩ := keptLib_pinned hl hk
  have hh := hr.2.2.2.2.2.2
  simp only [Equiv.Corr.heapDeclOk, hf, decide_eq_true_eq] at hh
  exact ⟨f, hh⟩

/-- **No thread runs** in a module of F4's correspondence. -/
theorem mayRunThreads_of_corr {ws : List FnWit} {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) : m.mayRunThreads = false := by
  unfold LLVM2Lean.IR.Module.mayRunThreads
  rw [hC.target]
  have h1 : (LLVM2Lean.IR.Target.x86 == .nvptx) = false := by decide
  rw [h1, Bool.false_or, List.any_eq_false]
  intro dc hm
  obtain ⟨f, hf⟩ := decl_builtin hC hD hm
  have hname : LLVM2Lean.IR.Libc.Fn.ofName? dc.name = some f := by
    unfold LLVM2Lean.IR.Decl.builtin? at hf
    exact (Option.filter_eq_some_iff.1 hf).1
  have hpt : LLVM2Lean.IR.Libc.Fn.ofName? "pthread_create" = none := by decide +kernel
  have hne : (dc.name == "pthread_create") = false := by
    cases h : (dc.name == "pthread_create")
    · rfl
    · rw [beq_iff_eq] at h; rw [h, hpt] at hname; cases hname
  have hef : dc.isEnvFrame = false := by simp [LLVM2Lean.IR.Decl.isEnvFrame, hf]
  rw [hne, hef]; decide

/-- **`WalkLibF4.heapEnv_walk4`'s conclusion**, from `CorrWith` and `InF4D`. -/
theorem heapEnv_of_corr {ws : List FnWit} {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) :
    m.replaces? .malloc = none ∧ m.replaces? .free = none ∧ m.mayRunThreads = false :=
  ⟨replaces_malloc m, replaces_free m, mayRunThreads_of_corr hC hD⟩

/-! ## Rule 6 -/

theorem inF4D_dfreeE : InF4D Equiv.Corr.ExamplesHeap.dfreeV := by
  unfold InF4D; decide +kernel

/-- **Instance**: `lib_double_free.ll`. -/
theorem heapEnv_dfree :
    Equiv.Corr.ExamplesHeap.dfreeM.replaces? .malloc = none ∧
    Equiv.Corr.ExamplesHeap.dfreeM.replaces? .free = none ∧
    Equiv.Corr.ExamplesHeap.dfreeM.mayRunThreads = false := by
  obtain ⟨ws, hC⟩ := Equiv.Corr.ExamplesHeap.corr_dfree
  exact heapEnv_of_corr hC inF4D_dfreeE

/-- **Mutation**: `dfreeM` with an extra declaration `void @pthread_create()` (not a pinned
built-in, so not related by `DeclRel` to an F4 declaration) may run a thread. -/
def threadM : LLVM2Lean.IR.Module :=
  { Equiv.Corr.ExamplesHeap.dfreeM with
    decls := Equiv.Corr.ExamplesHeap.dfreeM.decls.push
      { name := "pthread_create", ty := ⟨[], .void, false⟩ } }

theorem threadM_mayRunThreads : threadM.mayRunThreads = true := by decide +kernel

end Equiv.Sim.HeapEnvF4
