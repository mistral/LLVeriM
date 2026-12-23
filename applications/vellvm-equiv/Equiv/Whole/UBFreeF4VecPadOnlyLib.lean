import Equiv.Whole.UBFreeF4VecPadOnlyStmts
import Equiv.Whole.RunHypF3NoMem
import Equiv.Whole.WalkLibF4

/-!
# (a), (2c): `VecPadOnly` across a library step

Proof of `vecPadOnly_lib_stmt` (`UBFreeF4VecPadOnlyStmts`), for `LibCallStep`'s two arms.

* `intr` (`malloc`, `free`, `llvm.mem*`): `WalkLibF4.libIntr_run_inv` gives `s' = callWrite id v (σ', s.2)`.
  - `malloc`: `v` is a pointer at `next_provenance` (`malloc_intr_aid`), which is not in `V`
    (the `AidFresh` premise at `next_provenance`). `logAfterLib` changes the log only there, so the log
    is kept on `V`.
  - `free`/`memset`: `v` is `NONE` (`LibInv.intr_from`), with no aid; the log is kept.
  - `memcpy`/`memmove`: the call is `IVoid` (`memIntrCallOk_walk4`); the locals and log are kept.
* `io` (`puts`/`putchar`): the call binds at most its result, an `i8` with no aid. That fact about the
  output run is the named hypothesis `libIoTop_stmt` (the top-locals companion of
  `PrefixLockLibBodyTail.libBody_tail`). `vecPadOnly_lib_of` takes it.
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
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VCaller VInstrT RunsTo LogE)
open Equiv.Whole.UBFreeF4AllocEndVecE (VecPadOnly VecPadDef vecPadD)

set_option autoImplicit false

namespace LibStep

/-- A step that changes only the top frame's locals and the log off `V`, each new binding either an
old one or a value with no aid of `V`, keeps `VecPadOnly` (`vecPadOnly_frame`). -/
theorem vecPadOnly_topL {q : mcfg dtyp} {V : N → Prop} {x x' : VPos}
    (hb : x'.top.bmap = x.top.bmap) (hc : x'.callers = x.callers)
    (hlog : ∀ a, V a → x'.log a = x.log a)
    (hgl : globals x'.st = globals x.st)
    (hloc : ∀ y v, Maps.lookup y (locals x'.st) = some v →
      (∀ a, V a → a ∉ RelF3.dvAids v) ∨ Maps.lookup y (locals x.st) = some v)
    (h : VecPadOnly q V x) : VecPadOnly q V x' := by
  refine vecPadOnly_frame hlog hgl ?_ h
  intro fs' hfs' y v hy a ha hav
  simp only [frames, hc, hb, List.mem_cons] at hfs'
  rcases hfs' with rfl | hfs'
  · rcases hloc y v hy with hn | hold
    · exact absurd hav (hn a ha)
    · exact ⟨(x.top.bmap, x.st), by simp [frames], rfl, hold⟩
  · exact ⟨fs', by simp only [frames, List.mem_cons]; exact .inr hfs', rfl, hy⟩

/-- The locals after `callWrite id v`: the new binding is `v`, the others are old. -/
theorem callWrite_lookup (id : instr_id) (v : dvalue) (st : FusedS) (y : raw_id) (w : dvalue)
    (h : Maps.lookup y (locals (Equiv.Sim.Call.callWrite id v st)) = some w) :
    w = v ∨ Maps.lookup y (locals st) = some w := by
  cases id with
  | IVoid _ => exact .inr h
  | IId z =>
    simp only [Equiv.Sim.Call.callWrite, locals_withLocals, Equiv.Sim.RMLaw.lookup_add] at h
    split at h
    · cases h; exact .inl rfl
    · exact .inr h

end LibStep

/-- **The `io` arm's fact about the output run** (named hypothesis): a `puts`/`putchar` step binds, in
the top frame, at most values with no allocation id (its `i8` result); every other local is old.
The top-locals companion of `PrefixLockLibBodyTail.libBody_tail`, which
gives the locals stack's tail. `LibTable q F x.st.2.2` pins the real callee to `puts`/`putchar`;
it holds at every `Reach4` position. -/
def libIoTop_stmt : Prop :=
  ∀ (q : mcfg dtyp) (F : FTab) (x x' : VPos),
    VPOCtx q x → Equiv.Whole.GlueF4.LibCallStep F x x' → Equiv.Whole.GlueF4.LibHeadOK q x →
    Equiv.Whole.GlueF4.LibTable q F x.st.2.2 →
    (∀ i c, x.top.code = i :: c → Equiv.Whole.GlueF4.libIntr? i = none) →
    ∀ y v, Maps.lookup y (locals x'.st) = some v →
      RelF3.dvAids v = [] ∨ Maps.lookup y (locals x.st) = some v

open LibStep in
/-- **(2c)**: `VecPadOnly` across a library step, given `libIoTop_stmt` for `puts`/`putchar`
(statement: `vecPadOnly_lib_stmt`, with `AidFresh` at `next_provenance`). -/
theorem vecPadOnly_lib_of (hio : libIoTop_stmt) : vecPadOnly_lib_stmt := by
  intro q F V x x' hctx hstep hH hLT hgl hfr hnp h
  have hgl' : globals x'.st = globals x.st := hgl
  cases hstep with
  | intr fr i c cs s s' log log' n hc hli hrun hlog =>
    -- the instruction is in a block of the frame's definition
    obtain ⟨b, pre, hfind, hbc⟩ := hctx.suffix.1
    obtain ⟨d, hd, hbm⟩ := hctx.defs (fr.bmap, s) (by simp [frames])
    simp only at hbm hfind
    rw [hbm] at hfind
    have hb := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hfind
    have hi : i ∈ b.blk_code := by rw [hbc, hc]; simp
    have hD : Equiv.Corr.f4frD? false q = true := hctx.f4
    obtain ⟨id, dt, args, anns, md, dvs, σ', v, rfl, -, -, hσ, rfl⟩ :=
      Equiv.Whole.RelF4.libIntr_run_inv (q := q) F _ fr.va s _ n hli hD ⟨d, b, hd, hb, hi⟩ hrun
    by_cases hmal : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc
    · -- `malloc`: the result's aid is `next_provenance`, not in `V`
      obtain ⟨addr, rfl⟩ := Equiv.Whole.RelF4.malloc_intr_aid _ _ _ _ _ _ _ hmal hσ
      obtain ⟨hfV, -, -⟩ := hnp
      refine vecPadOnly_topL (x := ⟨fr, cs, s, log⟩) rfl rfl ?_
        (Equiv.Whole.RelF4.callWrite_globals _ _ _) ?_ h
      · intro a ha
        exact Classical.byContradiction fun hne => (hfr a hne).1 ha
      · intro y w hy
        rcases callWrite_lookup _ _ _ y w hy with rfl | hold
        · refine .inl fun a ha hav => ?_
          simp only [RelF3.dvAids, Equiv.Bridge.VPtr.aid?, Option.toList, List.mem_singleton] at hav
          subst hav
          exact hfV ha
        · exact .inr hold
    · have hnm : n ≠ string.ofString "malloc" := fun e => hmal (e ▸ Equiv.Sim.MallocSim4.lookup_malloc)
      have hlog' := Equiv.Whole.RelF4.logAfterLib_not_malloc_eq F _ s _ log log' n hli hnm hlog
      subst hlog'
      by_cases htr : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memcpy ∨
          Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memmove
      · -- `memcpy`/`memmove`: the call is `IVoid`, the locals are kept
        have hnm2 : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free" := by
          have hm : (string% "malloc") = string.ofString "malloc" := by decide +kernel
          have hf : (string% "free") = string.ofString "free" := by decide +kernel
          constructor <;> rintro rfl
          · rw [← hm, Equiv.Ops.heap_names_intrinsic.1] at htr; rcases htr with h | h <;> cases h
          · rw [← hf, Equiv.Ops.heap_names_intrinsic.2.1] at htr; rcases htr with h | h <;> cases h
        have hmc := Equiv.Whole.RelF4.memIntrCallOk_walk4 q d hD hd hb hi n hli hnm2
        cases id with
        | IId k => simp [Equiv.Corr.memIntrCallOk] at hmc
        | IVoid k =>
          exact vecPadOnly_topL (x := ⟨fr, cs, s, _⟩) rfl rfl (fun _ _ => rfl) rfl
            (fun _ _ hz => .inr hz) h
      · -- `free`/`memset`: the result is `NONE`
        have hcp : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n ≠ some .Intr_memcpy :=
          fun e => htr (.inl e)
        have hmv : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n ≠ some .Intr_memmove :=
          fun e => htr (.inr e)
        obtain ⟨-, rfl⟩ := Equiv.Whole.RelF4.LibInv.intr_from _ _ _ _ _ _ _ hcp hmv hmal hσ
        refine vecPadOnly_topL (x := ⟨fr, cs, s, _⟩) rfl rfl (fun _ _ => rfl)
          (Equiv.Whole.RelF4.callWrite_globals _ _ _) ?_ h
        intro y w hy
        rcases callWrite_lookup _ _ _ y w hy with rfl | hold
        · exact .inl fun a _ hav => by simp [RelF3.dvAids, Vellvm.Semantics.Implementations.Memory.NONE] at hav
        · exact .inr hold
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc hrun hn hld hpc =>
    have hnh : ∀ i' c', fr.code = i' :: c' → Equiv.Whole.GlueF4.libIntr? i' = none := by
      intro i' c' hc'; rw [hc] at hc'; cases hc'; exact hn
    have hT := hio q F ⟨fr, cs, s, log⟩ _ hctx
      (.io fr i c cs s s1 s' log dt cc fv args kV ld bs hc hrun hn hld hpc) hH hLT hnh
    refine vecPadOnly_topL (x := ⟨fr, cs, s, log⟩) rfl rfl (fun _ _ => rfl) hgl' ?_ h
    intro y w hy
    rcases hT y w hy with hn0 | hold
    · exact .inl fun a _ hav => by rw [hn0] at hav; cases hav
    · exact .inr hold

end Equiv.Whole.UBFreeF4VecPadOnly
