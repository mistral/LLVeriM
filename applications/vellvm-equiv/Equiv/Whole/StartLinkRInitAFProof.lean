import Equiv.Whole.StartLinkRInitAF
import Equiv.Whole.StartLinkRInitAddrs
import Equiv.Whole.StartLinkRInitMemAF
import Equiv.Whole.StartLinkRInitMemAFProof
import Equiv.Whole.StartLinkRInitArgvAF
import Equiv.Whole.StartLinkRInitZArgv
import Equiv.Whole.StartLinkRInitProB
import Equiv.Whole.StartLinkRInitCfg

/-!
# R-init under (4): the proof

`rel_init_of` proves `rel_init_stmt` from
`StartLinkRInitMemAF.memRen_initModule_stmt` (proved as
`memRen_initModule`, StartLinkRInitMemAFProof); `rel_init` below is the closed instance.

* The linked set-up returns quietly (`StartLinkInit.linkedInit_noOom`), so `l1 = []` and `c1` is the
  start function's call with no argument (`linked_setup`).
* `main`'s shape (`StartLinkWf.mainOf_of_F6fr`, `StartLinkPrologue.shape_of_link`), with
  `Z := zInit (Cut.ofLink m lm)`:
  - **A** (`main : i32()`): the unlinked set-up is `initModule m` then `pure []`
    (`InitModuleNoOom.initModule_ret`); `Z = []` and `MemInit`'s `MemRen` is the memory part;
    the prologue is `prologueA` (2 silent steps).
  - **B** (`main : i32(i32, ptr)`): `ArgcFileOk` gives `file = "todo"`, so the unlinked set-up returns
    (`InitModuleNoOom.mainSetupL_ret`, `gsum + 44 ≤ B`); `unlinkedSetupB` inverts it, giving
    `memRen_argv`'s `hAU0`/`hAU1` from the unlinked run's own success;
    `prologueB_inputs` gives the linked allocations and the env answers; `Z = argvZ c.argvArr`; the
    prologue is `prologueB` (10 silent steps).
* The memory: `memRen_initModule` (`hI`), `memRen_enter` (the start frame), then in B `memRen_argv`.
* The other `StRen` fields: `ticks_init`, `addrRen_init`, `optL_linked`, `errnoU_unlinked`,
  `errnoL_linked`, `bookA_shapeA/B`, `zArgv_zInit`. `MRel`: `mrelA/B`. `ReachPair`: `ReachL.start`
  and `reachL_of_silent`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLinkRel
open Equiv.Whole.StartLink (withStart startOf)
open Equiv.Whole.StartLinkPrologue
open Equiv.Whole.StartLinkRInitBook

namespace Equiv.Whole.StartLinkRInitAF
set_option autoImplicit false

/-- `mainSetupG _ F (pure [])` after a quiet `initModule`. -/
theorem setupG_pure {mm : Module} {F : FnId} {o : Orc} {s : St}
    (h : (haveI : Who := Who.main; (initModule mm : IR.M Unit)).run o St.init =
      .ret [] (.ok (), s)) :
    (mainSetupG mm F (pure [])).run o St.init = .ret [] (.ok ⟨.fn F, [], [], {}⟩, s) := by
  letI : Who := Who.main
  unfold mainSetupG
  rw [SemM.run_bind, h]
  simp

/-- **The linked set-up**: no event, the start function's call, and `initModule lm`'s run. -/
theorem linked_setup {p : Equiv.Fragment.Prog} {m lm : Module} {o : Orc} {l1 : List Event}
    {c1 : CallTarget} {s1 : St} (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hl : Start.link m = .ok lm)
    (hL : (mainSetupG lm (Start.startFn lm) (pure [])).run o St.init = .ret l1 (.ok c1, s1)) :
    l1 = [] ∧ c1 = ⟨.fn (Start.startFn lm), [], [], {}⟩ ∧
      (haveI : Who := Who.main; (initModule lm : IR.M Unit)).run o St.init = .ret [] (.ok (), s1) := by
  obtain ⟨s, hs⟩ := StartLinkInit.linkedInit_noOom p m lm o hp hc hl
  rw [setupG_pure hs] at hL
  simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hL
  obtain ⟨rfl, rfl, rfl⟩ := hL
  exact ⟨rfl, rfl, hs⟩

/-- **R-init, address-free**, from `memRen_initModule_stmt`. -/
theorem rel_init_of (hI : StartLinkRInitMemAF.memRen_initModule_stmt) : rel_init_stmt := by
  intro p m lm file f args o hp _hs hc _hR hF _hW hA hr hl hst _hlib l1 c1 s1 hL
  letI : Who := Who.main
  obtain ⟨rfl, rfl, hIL⟩ := linked_setup hp hc hl hL
  refine ⟨rfl, ?_⟩
  -- `main`'s shape
  have hF6 : Equiv.Fragment.InF6fr p := hp.inF5.inF6.inF6fr
  have hS := StartLinkWf.shape_of_F6fr hF6 hc.1
  obtain ⟨f', main, hmo, hfm, hty⟩ := StartLinkWf.mainOf_of_F6fr hF6 hc.2
  have hff := startL_mainOf hst hmo
  subst hff
  obtain ⟨f₂, main₂, hmo₂, hShA, hShB⟩ := StartLinkPrologue.shape_of_link m lm false hS hl
  rw [hmo] at hmo₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hmo₂)
  have hMP := mainPlain_of_corr hp hc hmo
  have hB1 := bare_linked hp hc hl hL
  have hact : s1.active = [] := by rw [hB1]
  have hacts : s1.acts = [] := by rw [hB1]
  -- `initModule m`'s premises
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  obtain ⟨hpl, hIg, hal, hBd⟩ := Equiv.Ops.InitModuleNoOomF4.premises hM
    (Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 hp)
    (Equiv.Corr.globalsSmallD_of_inF4D (Equiv.Corr.lower_F4 p hp))
  obtain ⟨fn, hfn, -, ha⟩ := Equiv.Whole.UBFreeOracleIndepB.startL_inv hst
  rw [hfm] at hfn
  cases hfn
  rcases hty with htA | htB
  · -- shape A
    have hargs := StartLinkRInitZArgv.args_of_tyA ha htA
    subst hargs
    obtain ⟨s0, hs0⟩ := Equiv.Ops.InitModuleNoOom.initModule_ret hM.noKernel hpl hIg hal
      (by omega) o
    have hU := setupG_pure (F := f) hs0
    refine ⟨_, _, hU, ?_⟩
    have hPre := hI p m lm o _ hp hc hl [] [] s0 s1 hs0 hIL
    have hMem := StartLinkRInitMemAF.memRen_enter _ _ _ (Start.startFn lm) hPre
    obtain ⟨main', hmo', hEU, hEL, hIt, hTA, -⟩ := ticks_init hp hc hl hst hU hL
    rw [hmo] at hmo'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hmo')
    obtain ⟨hTU, hkE⟩ := hTA htA
    have hZ := StartLinkRInitZArgv.zInit_of_tyA lm hmo htA
    have hAR := addrRen_init hp hc hl hst hU hL
    have hBU := bare_unlinked hc hst hU
    have hBk := bookA_shapeA (lm := lm) (f := f) (main := main) hBU hB1
    have hmem : MemRen (Cut.ofLink m lm).ren (({} : SemCfg).cost.push (Start.startFn lm))
        (Cut.ofLink m lm).extra (StartLinkRInitZArgv.zInit (Cut.ofLink m lm)) s0.mem
        (prologueStA lm f main s1).mem := by rw [hZ]; exact hMem.1
    have htI : (prologueStA lm f main s1).ticks.int = s0.ticks.int + (Off.ofLink m lm file).kI := by
      show s1.ticks.int = _; omega
    have htE : (prologueStA lm f main s1).ticks.env = s0.ticks.env + (Off.ofLink m lm file).kE := by
      show s1.ticks.env = _; omega
    have hoptL : (prologueStA lm f main s1).addrs.allOptnone = false :=
      (optL_linked hl hL : s1.addrs.allOptnone = false)
    have herrL : ∀ q, (prologueStA lm f main s1).addrs.errno = some q → (Cut.ofLink m lm).extra q.blk :=
      (errnoL_linked hp hc hr hl hL : ∀ q, s1.addrs.errno = some q → (Cut.ofLink m lm).extra q.blk)
    have hsil := prologueA lm (withStart (startOf m lm file) o) f main s1 (hShA htA).1 hMP hact hacts
    refine ⟨2, _, ({} : SemCfg).cost.push (Start.startFn lm),
      StartLinkRInitZArgv.zInit (Cut.ofLink m lm), startSuspA lm f main, hsil,
      isStartSuspA (hShA htA).1 hMP, ⟨ReachL.start hU, reachL_of_silent (ReachL.start hL) hsil⟩,
      ⟨{ mem := hmem, zArgv := StartLinkRInitZArgv.zArgv_zInit _, tickI := htI, tickE := htE,
          globals := hAR.globals, funcs := hAR.funcs, decls := hAR.decls, blocks := hAR.blocks,
          named := hAR.named, named_extra := hAR.named_extra, optL := hoptL,
          errnoU := errnoU_unlinked hr hst hU, errnoL := herrL,
          active := hBk.active, acts := hBk.acts _, mark_ge := hBk.mark_ge _, eh := hBk.eh _,
          atexit := hBk.atexit _, nextAct := hBk.nextAct, tagged := hBk.tagged,
          envHeld := hBk.envHeld _, envKept := hBk.envKept _, deferWhy := hBk.deferWhy,
          spawned := hBk.spawned, os := hBk.os }, mrelA _ lm f main⟩⟩
  · -- shape B
    have hargs := StartLinkRInitZArgv.args_of_tyB ha htB
    subst hargs
    have hfile := file_todo hA hmo htB
    have hlen : file.toUTF8.toList.length = 4 := by
      subst hfile; rw [Equiv.Whole.StartLinkStartOps.utf8_length]; rfl
    obtain ⟨pl, sU, hU⟩ := Equiv.Ops.InitModuleNoOom.mainSetupL_ret f file hM.noKernel hpl hIg hal
      (by omega) o
    have hU' : (mainSetupG m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file])).run o
        St.init = .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sU) := hU
    refine ⟨_, _, hU', ?_⟩
    obtain ⟨main', hmo', hEU, hEL, hIt, -, hTB⟩ := ticks_init hp hc hl hst hU' hL
    rw [hmo] at hmo'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hmo')
    obtain ⟨hTU, hkE⟩ := hTB htB
    have hAR := addrRen_init hp hc hl hst hU' hL
    have hBU := bare_unlinked hc hst hU'
    have hEr := errnoU_unlinked hr hst hU'
    obtain ⟨s0, strU, m1U, arrU, m2U, hinit, hAU0, hAU1, hcU, hsU⟩ :=
      StartLinkRInitZArgv.unlinkedSetupB hst hfm htB hU'
    have hpa : pl = arrU := by simpa using hcU
    subst pl
    obtain ⟨hEnv, str, m1, arr, m2, ha1, ha2⟩ := prologueB_inputs hp hc hl hF hA hL hmo (hShB htB).1
    have hsil := Equiv.Whole.StartLinkStartOps.prologueB lm (withStart (startOf m lm file) o) m.decls.size f main s1 file str m1
      arr m2 (hShB htB).1 hMP hF hact hacts hEnv ha1 ha2
    have hPre := hI p m lm o _ hp hc hl [] [] s0 s1 hinit hIL
    have hMI := StartLinkRInitMemAF.memRen_enter _ _ _ (Start.startFn lm) hPre
    obtain ⟨rfl, rfl, -, hMR⟩ := StartLinkRInitArgvAF.memRen_argv _ _ _ _ file str m1 arr m2 _ _
      strU m1U arrU m2U _ _ hMI ha1 ha2 hAU0 hAU1
    have hZ := StartLinkRInitZArgv.zInit_of_tyB lm hmo htB
    have hBk := bookA_shapeB (lm := lm) (n := m.decls.size) (f := f) (main := main) (file := file)
      (str := renPtr (Cut.ofLink m lm).ren strU) (arr := renPtr (Cut.ofLink m lm).ren arrU)
      (m2 := m2) hBU hB1
    have hmem : MemRen (Cut.ofLink m lm).ren (({} : SemCfg).cost.push (Start.startFn lm))
        (Cut.ofLink m lm).extra (StartLinkRInitZArgv.zInit (Cut.ofLink m lm)) sU.mem
        (prologueStB lm m.decls.size f main s1 file (renPtr (Cut.ofLink m lm).ren strU)
          (renPtr (Cut.ofLink m lm).ren arrU) m2).mem := by rw [hZ, hsU]; exact hMR
    have htI : (prologueStB lm m.decls.size f main s1 file (renPtr (Cut.ofLink m lm).ren strU)
        (renPtr (Cut.ofLink m lm).ren arrU) m2).ticks.int = sU.ticks.int + (Off.ofLink m lm file).kI := by
      show s1.ticks.int + 2 = _; omega
    have htE : (prologueStB lm m.decls.size f main s1 file (renPtr (Cut.ofLink m lm).ren strU)
        (renPtr (Cut.ofLink m lm).ren arrU) m2).ticks.env = sU.ticks.env + (Off.ofLink m lm file).kE := by
      show s1.ticks.env + (2 + file.utf8ByteSize) = _; omega
    have hoptL : (prologueStB lm m.decls.size f main s1 file (renPtr (Cut.ofLink m lm).ren strU)
        (renPtr (Cut.ofLink m lm).ren arrU) m2).addrs.allOptnone = false :=
      (optL_linked hl hL : s1.addrs.allOptnone = false)
    have herrL : ∀ q, (prologueStB lm m.decls.size f main s1 file (renPtr (Cut.ofLink m lm).ren strU)
        (renPtr (Cut.ofLink m lm).ren arrU) m2).addrs.errno = some q → (Cut.ofLink m lm).extra q.blk :=
      (errnoL_linked hp hc hr hl hL : ∀ q, s1.addrs.errno = some q → (Cut.ofLink m lm).extra q.blk)
    refine ⟨10, _, ({} : SemCfg).cost.push (Start.startFn lm),
      StartLinkRInitZArgv.zInit (Cut.ofLink m lm),
      startSuspB lm f main (renPtr (Cut.ofLink m lm).ren arrU), hsil,
      isStartSuspB (hShB htB).1 hMP _, ⟨ReachL.start hU', reachL_of_silent (ReachL.start hL) hsil⟩,
      ⟨{ mem := hmem, zArgv := StartLinkRInitZArgv.zArgv_zInit _, tickI := htI, tickE := htE,
          globals := hAR.globals, funcs := hAR.funcs, decls := hAR.decls, blocks := hAR.blocks,
          named := hAR.named, named_extra := hAR.named_extra, optL := hoptL,
          errnoU := hEr, errnoL := herrL,
          active := hBk.active, acts := hBk.acts _, mark_ge := hBk.mark_ge _, eh := hBk.eh _,
          atexit := hBk.atexit _, nextAct := hBk.nextAct, tagged := hBk.tagged,
          envHeld := hBk.envHeld _, envKept := hBk.envKept _, deferWhy := hBk.deferWhy,
          spawned := hBk.spawned, os := hBk.os }, mrelB _ lm f main arrU⟩⟩

/-- **R-init under (4), closed**: `rel_init_of` using
`memRen_initModule` (StartLinkRInitMemAFProof). -/
theorem rel_init : rel_init_stmt := rel_init_of StartLinkRInitMemAF.memRen_initModule

end Equiv.Whole.StartLinkRInitAF
