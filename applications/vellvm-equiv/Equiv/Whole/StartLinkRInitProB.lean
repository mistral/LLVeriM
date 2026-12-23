import Equiv.Whole.StartLinkRInitTicks

/-!
# R-init under (4), shape B: the linked prologue's inputs

`prologueB_inputs` gives the last three premises of `StartLinkStartOps.prologueB`
(`StartLinkPrologue.prologueB_stmt`) at the linked set-up's end state `s1`, from
`StartLinkRInitAF.rel_init_stmt`'s premises only:

* **the env answers**: `withStart (startOf m lm file) o` answers `1 :: startVecAnswers [file]`
  from `s1.ticks.env = 0` on (`ticks_linked`), since its skip `lm.declaredBytes` is `0` on F4
  (`declaredBytes_F4`, the proof of `StartLinkStepEnvKit.declaredBytes_link` without `Hyp`) and its
  start answers are shape B's (`StartLinkPrologue.shape_of_link`);
* **the two allocations succeed** (`StartLinkPrologue.prologue_noOom`): the live bytes of `s1` are
  at most `gsum lm.globals ≤ gsum m.globals + 4` (`InitModuleNoOom.initModule_QT` on `lm`, through
  `StartLinkRel.ExtraReach.setup_initModule`; `StartLinkInit.linkGlobals_F4`), `InitModuleNoOomF4.premises`
  leaves 44 bytes, and in shape B `ArgcFileOk` makes the file `"todo"` (4 bytes), so
  `4 + 5 + 16 ≤ 44`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLink (startOf withStart)

namespace Equiv.Whole.StartLinkRInitBook
set_option autoImplicit false

/-- **The linked module's globals on F4** (`StartLinkInit.linkedInit_noOom`'s facts): they are
`m`'s, then at most the `errno` object; each is plain, its initialiser evaluates, its alignment
is at most `B`; and their sizes total at most `gsum m.globals + 4 ≤ B - 40`. -/
theorem linkGlobals_bound {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) :
    lm.kernels = [] ∧ (∀ g ∈ lm.globals.toList, g.kind = .plain) ∧
    (∀ g ∈ lm.globals.toList, ∀ c, g.init = some c →
      ∃ v, (haveI : Who := Who.main; (Const.eval c : M Val)) = pure v ∧ g.ty.storable = true ∧
        g.ty.admits v = true) ∧
    (∀ g ∈ lm.globals.toList, g.blockAlign ≤ Equiv.Ops.PlaceOk.B) ∧
    (∀ g ∈ lm.globals.toList, g.init.isSome = true) ∧
    Equiv.Ops.InitModuleNoOom.gsum lm.globals.toList + 40 ≤ Equiv.Ops.PlaceOk.B := by
  obtain ⟨main, start, rfl⟩ := StartLinkInit.link_eq hl
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hp
  obtain ⟨hpl, hI, hal, hB⟩ := Equiv.Ops.InitModuleNoOomF4.premises hM
    (Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 hp) (Equiv.Corr.globalsSmallD_of_inF4D hD)
  have hdb : Equiv.Corr.DeclsBuiltin m := Equiv.Corr.declsBuiltin_of_corr5 hc.1
    (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp.inF5.inF6)
  have hsome : ∀ g ∈ m.globals.toList, g.init.isSome = true := by
    intro gl hgl
    obtain ⟨g, -, hr⟩ := Equiv.Corr.forall2_mem_right hM.globals gl hgl
    obtain ⟨-, -, -, -, -, ⟨e, c, -, hci, -⟩, -⟩ := hr
    simp [hci]
  have hg : (Start.linkWith m main start false).globals =
      m.globals ++ (if Start.needsErrno m then #[Start.errnoGlobal] else #[]) :=
    StartLinkInit.linkGlobals_F4 hdb hsome
  have hmem : ∀ g ∈ (Start.linkWith m main start false).globals.toList,
      g ∈ m.globals.toList ∨ g = Start.errnoGlobal := by
    intro g h
    rw [hg] at h
    split at h <;> simp_all
  have hsum : Equiv.Ops.InitModuleNoOom.gsum (Start.linkWith m main start false).globals.toList ≤
      Equiv.Ops.InitModuleNoOom.gsum m.globals.toList + 4 := by
    rw [hg]
    split <;> simp [Equiv.Ops.InitModuleNoOom.gsum, StartLinkInit.errno_allocSize]
  refine ⟨hM.noKernel, ?_, ?_, ?_, ?_, by omega⟩
  · intro g h
    rcases hmem g h with h | rfl
    · exact hpl g h
    · rfl
  · intro g h
    rcases hmem g h with h | rfl
    · exact hI g h
    · exact StartLinkInit.errno_init
  · intro g h
    rcases hmem g h with h | rfl
    · exact hal g h
    · rw [StartLinkInit.errno_blockAlign]; unfold Equiv.Ops.PlaceOk.B; omega
  · intro g h
    rcases hmem g h with h | rfl
    · exact hsome g h
    · rfl

/-- **No declared bytes on F4** (`StartLinkStepEnvKit.declaredBytes_link` without `Hyp`): every
global of the linked module has an initialiser. -/
theorem declaredBytes_F4 {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) : lm.declaredBytes = 0 := by
  obtain ⟨-, -, -, -, hI, -⟩ := linkGlobals_bound hp hc hl
  unfold Module.declaredBytes
  have : (lm.globals.toList.filter (·.init.isNone)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro g hg
    have := hI g hg
    simp_all [Option.isSome_iff_ne_none]
  rw [this]; rfl

/-- **The live bytes after the linked set-up**: at most the linked globals' sizes. -/
theorem liveBytes_linked {p : Equiv.Fragment.Prog} {m lm : Module} {o : Orc} {l : List Event}
    {c : CallTarget} {s1 : St} (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hl : Start.link m = .ok lm)
    (hrun : (Equiv.Whole.mainSetupG lm (Start.startFn lm) (pure [])).run o St.init =
      .ret l (.ok c, s1)) :
    Equiv.Ops.PlaceOk.liveBytes s1.mem + 40 ≤ Equiv.Ops.PlaceOk.B := by
  letI : Who := Who.main
  obtain ⟨hk, hpl, hI, hal, -, hB⟩ := linkGlobals_bound hp hc hl
  obtain ⟨l1, h1⟩ := StartLinkRel.ExtraReach.setup_initModule hrun
  obtain ⟨u, s', h, hle⟩ := Equiv.Ops.InitModuleNoOom.initModule_QT hk hpl hI hal 0 (by omega) o
    St.init (Nat.le_of_eq Equiv.Ops.InitModuleNoOom.liveBytes_init)
  rw [h1] at h
  cases h
  omega

/-- **Shape B's file is `"todo"`** (`ArgcFileOk`, `startLink_stmt`'s premise (h)). -/
theorem file_todo {m : Module} {file : String} {f : FnId} {main : Func}
    (hA : GlueF3.ArgcFileOk m file) (hmo : Start.mainOf? m = some (f, main))
    (hty : main.ty = StartLinkWf.tyB) : file = "todo" := by
  have hf := StartLinkPrologue.mainOf?_get hmo
  have hmi : Equiv.Whole.mainIdx m = some f := by
    unfold Start.mainOf? at hmo
    unfold Equiv.Whole.mainIdx
    cases hx : m.funcs.findIdx? (·.name == "main") with
    | none => simp [hx] at hmo
    | some g =>
      simp only [hx] at hmo
      cases hg : m.funcs[g]? with
      | none => simp [hg] at hmo
      | some x => simp [hg] at hmo; rw [hmo.1]
  exact hA f main hmi hf hty

/-- **Shape B's linked prologue inputs** (`StartLinkStartOps.prologueB`'s last three premises) at
the linked set-up's end state `s1`, under `rel_init_stmt`'s premises. -/
theorem prologueB_inputs {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {o : Orc}
    {l1 : List Event} {c1 : CallTarget} {s1 : St} {f : FnId} {main : Func}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm)
    (hF : StartLink.StartFileOk file) (hA : GlueF3.ArgcFileOk m file)
    (hL : (mainSetupG lm (Start.startFn lm) (pure [])).run (withStart (startOf m lm file) o)
      St.init = .ret l1 (.ok c1, s1))
    (hmo : Start.mainOf? m = some (f, main)) (hS : StartLinkPrologue.StartShapeB lm m.decls.size f main) :
    (∀ i < (1 :: Libc.startVecAnswers [file]).length,
      (withStart (startOf m lm file) o).env (s1.ticks.env + i) =
        (1 :: Libc.startVecAnswers [file])[i]!) ∧
    ∃ str m1 arr m2,
      (StartLinkPrologue.enteredSt lm (StartLinkWf.startB m.decls.size f main).attrs s1).mem.allocGlobal
        (file.utf8ByteSize + 1) 8 false ((withStart (startOf m lm file) o).int s1.ticks.int) =
          .ok (str, m1) ∧
      m1.allocGlobal 16 8 false ((withStart (startOf m lm file) o).int (s1.ticks.int + 1)) =
        .ok (arr, m2) := by
  have _hF := hF
  have hty : main.ty = StartLinkWf.tyB := hS.1
  obtain ⟨hE, -⟩ := ticks_linked hp hc hl hL
  refine ⟨fun i hi => ?_, ?_⟩
  · -- the start answers, from the start of the env oracle (skip `0`)
    have hS' := StartLinkWf.shape_of_F6fr hp.inF5.inF6.inF6fr hc.1
    obtain ⟨f₂, main₂, hmo₂, -, hB⟩ := StartLinkPrologue.shape_of_link m lm false hS' hl
    rw [hmo] at hmo₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hmo₂)
    have hans : StartLink.startAnswers file lm = 1 :: Libc.startVecAnswers [file] :=
      (hB hty).2 file
    have hdb := declaredBytes_F4 hp hc hl
    rw [hE, Nat.zero_add]
    simp only [withStart, startOf, hdb, Nat.not_lt_zero, ite_false, Nat.sub_zero, hans, hi, ite_true]
    simp [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  · -- the two allocations: `prologue_noOom` under the B-slack
    have hlive := liveBytes_linked hp hc hl hL
    have hfile := file_todo hA hmo hty
    have hlen : file.utf8ByteSize = 4 := by subst hfile; decide
    have hlE : Equiv.Ops.PlaceOk.liveBytes
        (StartLinkPrologue.enteredSt lm (StartLinkWf.startB m.decls.size f main).attrs s1).mem =
        Equiv.Ops.PlaceOk.liveBytes s1.mem := rfl
    exact StartLinkPrologue.prologue_noOom _ file.utf8ByteSize _ _ (by rw [hlE, hlen]; omega)

end Equiv.Whole.StartLinkRInitBook
