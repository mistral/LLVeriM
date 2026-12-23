import Equiv.Whole.StartLinkStepEnvArms
import Equiv.Whole.UBFreeOracleIndepAEnvFacts
import Equiv.Whole.WalkOkF6
import Equiv.Whole.RelF6EntryProof
import Equiv.Whole.UBFreeOracleIndepBInits
import Equiv.Whole.LibIOEnvAt

/-!
# `stepSim_stmt .env`: the shared reached-state kit

Side facts the `.env` arms (`StartLinkStepEnvArms`, and the `free`/`puts` arms of
`StartLinkStepEnvFreePuts`) read at a reached pair, under `StartLinkStepEnv.Hyp`. All proved
(std-3, no `sorry`) except the three named `…_stmt` `Prop`s, which nothing assumes here; an arm
that needs one takes it as a named premise.

* OS state: `osU_reach` (along `ReachL`), `osU_hyp` (at the instance), `osL_of_rel` (`StRen.os`).
* Threads: `mayRunThreadsU`, `mayRunThreadsL` (the start link adds no thread entry, `startDecl_ok`).
* Environment answers: `declaredBytes_link` (`lm.declaredBytes = 0` on F4), `outOkU`, `outOkL`
  (`LibIOEnvAt.OutOkAt` on both sides, from `LibOk` and `OrcRel`/`StRen.tickE`).
* Declarations: `paramAttrsU` (no parameter attributes, under `ArgcFileOk`), `replaces_putchar`,
  `replaces_puts`.
* Activations: `kinds_of_plain`, `kindsFree_renAct`, `kindsL_of_rel` (linked kinds-free from the
  unlinked ones and the start activation's), `attrs_renEnvFrame`.
* Named statements: `ActsReachU_stmt` (`PlainActs` at reached unlinked states), `AttrsReachU_stmt`
  (`PlainAttrs` of a reached environment frame), `StartActPlain_stmt` (the start activation is
  plain and not `nofree`; `StartActKinds_stmt`, kinds-free, is its corollary `startActKinds_of_plain`).
-/

open LLVM2Lean LLVM2Lean.IR FVM
namespace Equiv.Whole.StartLinkStepEnvKit
open Equiv.Whole.StartLinkRel Equiv.Whole.StartLinkStepEnv
set_option autoImplicit false

theorem keepsOs_mainArgsL [Who] {file : String} {fn : Func} {a : M (List Val)}
    (h : mainArgsL file fn = .ok a) : Fixes StG.os a := by
  unfold mainArgsL at h
  split at h
  · cases h
    refine Fixes.bind ?_ fun _ => Fixes.pure' _
    unfold Equiv.Sim.L.argvSetupL; keepsOs
  · revert h
    cases (fn.ty.params.mapM _ : Except String (List Val)) with
    | error e => intro h; cases h
    | ok vs => intro h; cases h; exact Fixes.pure' _

theorem noOsCalls_of_hyp {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o) : m.noOsCalls = true := by
  obtain ⟨ws, hC⟩ := h.corr.1
  exact WalkOkF6.noOsCalls_of_corrWith hC
    (Equiv.Corr.declsBuiltin_of_corr h.corr.1 (Equiv.Corr.lower_F4 p h.inF4))

/-- **The unlinked OS state stays unstarted** along `ReachL`. -/
theorem osU_reach {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {file : String}
    (hm : m.noOsCalls = true) (hst : startL m file = some (f, args))
    {x : MCfg} (hx : ReachL m f args o x) : x.2.os.started = false := by
  induction hx with
  | start h =>
    letI : Who := Who.main
    obtain ⟨fn, -, -, ha⟩ := UBFreeOracleIndepB.startL_inv hst
    have hF : Fixes StG.os (mainSetupG m f args) := by
      unfold mainSetupG
      exact Fixes.bind (keepsOs_initModule m) fun _ =>
        Fixes.bind (keepsOs_mainArgsL ha) fun _ => Fixes.pure' _
    exact RelF4.os_of_run hF h rfl
  | @step x x' l hx hm' ih =>
    letI : Who := Who.main
    have h := UBFreeOracleIndepAReach.machineT_inl hm'
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih ⊢
    match c, h with
    | .call cc st, h =>
      obtain ⟨_, h1, -⟩ := UBFreeOracleIndepAReach.run_map_ok h
      exact RelF4.os_of_run (keepsOs_init {} m cc) h1 ih
    | .exec (.fn fr) st, h =>
      obtain ⟨_, h1, -⟩ := UBFreeOracleIndepAReach.run_map_ok h
      exact RelF4.os_of_run (keepsOs_fnStep {} m fr hm) h1 ih
    | .exec (.env e) st, h =>
      obtain ⟨_, h1, -⟩ := UBFreeOracleIndepAReach.run_map_ok h
      exact RelF4.os_of_run (keepsOs_envStep {} m e hm) h1 ih
    | .ret r [], h =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), h =>
      obtain ⟨_, h1, -⟩ := UBFreeOracleIndepAReach.run_map_ok h
      exact RelF4.os_of_run (keepsOs_fnResume m fr r) h1 ih
    | .ret r (.env e :: st), h =>
      obtain ⟨_, h1, -⟩ := UBFreeOracleIndepAReach.run_map_ok h
      exact RelF4.os_of_run (keepsOs_envResume e r) h1 ih

theorem startDecl_ok (op : Libc.StartFn) :
    ((Start.startDecl op).name == "pthread_create" || (Start.startDecl op).isEnvFrame) = false := by
  cases op <;> decide

theorem mayRunThreadsU {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o) : m.mayRunThreads = false := by
  obtain ⟨ws, hC⟩ := h.corr.1
  exact RelF4.mayRunThreads_F4 hC (Equiv.Corr.lower_F4 p h.inF4)

theorem mayRunThreadsL {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o) : lm.mayRunThreads = false := by
  have hU := mayRunThreadsU h
  obtain ⟨main, start, rfl⟩ := StartLinkInit.link_eq h.link
  unfold Module.mayRunThreads at hU ⊢
  simp only [Start.linkWith, Array.toList_append, List.any_append, Bool.or_eq_false_iff] at hU ⊢
  refine ⟨hU.1, hU.2, ?_⟩
  rw [List.any_eq_false]
  intro d hd
  simp only [List.mem_map] at hd
  obtain ⟨op, -, rfl⟩ := hd
  have := startDecl_ok op
  simpa using this

/-- The linked module's globals all have an initialiser on F4. -/
theorem declaredBytes_link {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o) : lm.declaredBytes = 0 := by
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr h.corr.1 (Equiv.Corr.lower_F4 p h.inF4)
  have hIB := UBFreeOracleIndepB.initsBlind_of_inF4 h.inF4 h.corr
  have hI : ∀ g ∈ m.globals.toList, g.init.isSome = true := fun g hg =>
    Option.isSome_iff_ne_none.2 (hIB.2 g hg)
  obtain ⟨main, start, rfl⟩ := StartLinkInit.link_eq h.link
  unfold Module.declaredBytes
  simp only [Start.linkWith, StartLinkInit.linkGlobals_F4 hdb hI]
  have : (((m.globals ++ (if Start.needsErrno m then #[Start.errnoGlobal] else #[])).toList).filter
      (·.init.isNone)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro g hg
    simp only [Array.toList_append, List.mem_append] at hg
    rcases hg with hg | hg
    · have := hI g hg; simp_all [Option.isSome_iff_ne_none]
    · split at hg <;> simp_all [Start.errnoGlobal]
  rw [this]; rfl

theorem oU_env (m lm : Module) (file : String) (o : Orc) : (oU m lm file o).env = o.env := rfl

/-- **The unlinked output answers**: `LibOk` gives the zero answer everywhere. -/
theorem outOkU {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o) (a : FnAttrs) (s : St) :
    LibIOEnvAt.OutOkAt a (oU m lm file o) s :=
  LibIOEnvAt.OutOkAt.of_zero (by rw [oU_env]; exact h.lib.2)

/-- **The linked output answers**: from `OrcRel`'s environment clause (`e0 = lm.declaredBytes = 0`
on F4) and `StRen.tickE`, the linked answers from `sL`'s counter on are the unlinked ones, `0`. -/
theorem outOkL {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o)
    {oL' : Orc} {δ : Nat} {Z : List (BlockId × Nat)}
    {sf : FnId} {c : Cut} {sU sL : St}
    (hO : OrcRel (Off.ofLink m lm file) (oU m lm file o) oL')
    (hS : StRen c (Off.ofLink m lm file) δ Z sf sU sL) (a : FnAttrs) :
    LibIOEnvAt.OutOkAt a oL' sL := by
  have hz : ∀ t, oL'.env (t + (Off.ofLink m lm file).kE) = 0 := fun t => by
    rw [hO.1 t (by simp [Off.ofLink, declaredBytes_link h]), oU_env]; exact h.lib.2 t
  have ht : HasTicks.tick sL .env = HasTicks.tick sU .env + (Off.ofLink m lm file).kE := hS.tickE
  refine ⟨?_, ?_, ?_⟩
  · rw [ht, hz, Equiv.Whole.outAct_zero]; decide
  · rw [ht, hz, Equiv.Whole.outAct_zero]; decide
  · rw [ht, Nat.add_right_comm, hz]

/-- The linked OS state is the unlinked one (`StRen.os`). -/
theorem osL_of_rel {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)}
    {sf : FnId} {sU sL : St} (hS : StRen c k δ Z sf sU sL) (hU : sU.os.started = false) :
    sL.os.started = false := by rw [hS.os]; exact hU

/-- **The unlinked OS state is unstarted** at a reached configuration of `stepSim_stmt`'s instance. -/
theorem osU_hyp {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o) {x : MCfg}
    (hx : ReachL m f args (oU m lm file o) x) : x.2.os.started = false :=
  osU_reach (noOsCalls_of_hyp h) h.start hx

/-- **Declarations have no parameter attributes** (F4, `declAttrsNilL_of_setting`); the linked module
has the same declaration at the same index (`decls_link`). -/
theorem paramAttrsU {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o) (hA : GlueF3.ArgcFileOk m file)
    {d : DeclId} {dc : Decl} (hd : m.decls[d]? = some dc) : ∀ a ∈ dc.paramAttrs, a = {} := by
  have hS : UBFreeF4.Setting p m file :=
    ⟨h.inF4, h.sp, h.corr, StartLinkFreeOff0.fileOk_of_startFileOk h.fileOk, hA⟩
  exact (UBFreeOracleIndepB.declAttrsNilL_of_setting hS dc
    (Array.mem_toList_iff.2 (Array.mem_of_getElem? hd))).1

/-! ## Activations and attributes at reached configurations (named statements) -/

/-- **The unlinked activations are plain at every reached configuration** (`PlainActs`: no
parameter shadows, no external limits, kinds-free). No `ReachL`-level lemma exists yet; `RelF4`'s
`ActsF4` carries it along the walk only. A `Prop`; the `.env` arms take it as a named premise. -/
def ActsReachU_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o →
  ∀ x, ReachL m f args (oU m lm file o) x → Equiv.Ops.HeapSite.PlainActs x.2.acts

/-- **A reached environment frame has plain attributes** (`LibIOPlainF4.PlainAttrs`: default
`memory(...)`, no `noreturn`/`willreturn`/`returns_twice`/fp environment). A `Prop`; named premise. -/
def AttrsReachU_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o →
  ∀ e st s, ReachL m f args (oU m lm file o) (.exec (.env e) st, s) → LibIOPlainF4.PlainAttrs e.attrs

/-- **The linked start function's activation is kinds-free** at every reached linked configuration
where `StRen` holds (the last activation, `StRen.acts`'s `sa`). A `Prop`; named premise. -/
def StartActKinds_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o →
  ∀ xL, ReachL lm (Start.startFn lm) (pure []) (oL m lm file o) xL →
    ∀ a ∈ xL.2.acts.getLast?, a.kindsFree = true

/-- **The linked start function's activation is plain and does not forbid free** at every reached
linked configuration (the last activation, `StRen.acts`'s `sa`): no parameter shadows, no external
limits, kinds-free (`PlainActs [sa]`), and `nofree = false`. A `Prop`; named premise of the `.env`
arms (free, puts, putchar). -/
def StartActPlain_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o →
  ∀ xL, ReachL lm (Start.startFn lm) (pure []) (oL m lm file o) xL →
    ∀ a ∈ xL.2.acts.getLast?, Equiv.Ops.HeapSite.PlainActs [a] ∧ a.nofree = false

theorem startActKinds_of_plain (h : StartActPlain_stmt) :
    ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
      (o : Orc), Hyp p m lm file f args o →
    ∀ xL, ReachL lm (Start.startFn lm) (pure []) (oL m lm file o) xL →
      ∀ a ∈ xL.2.acts.getLast?, a.kindsFree = true :=
  fun p m lm file f args o hH xL hR a ha =>
    ((h p m lm file f args o hH xL hR a ha).1 a (List.mem_singleton_self a)).2.2

theorem kindsFree_renAct (ren : BlockId → BlockId) (a : Act) :
    (renAct ren a).kindsFree = a.kindsFree := rfl

theorem attrs_renEnvFrame (ren : BlockId → BlockId) (e : EnvFrame) :
    (renEnvFrame ren e).attrs = e.attrs := rfl

theorem kinds_of_plain {acts : List Act} (h : Equiv.Ops.HeapSite.PlainActs acts) :
    acts.all (·.kindsFree) = true :=
  List.all_eq_true.2 fun a ha => (h a ha).2.2

/-- **The linked activations are kinds-free** from the unlinked ones (`StRen.acts`, `renAct` keeps
the kinds) and the start activation's. -/
theorem kindsL_of_rel {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)}
    {sf : FnId} {sU sL : St} (hS : StRen c k δ Z sf sU sL) (hU : sU.acts.all (·.kindsFree) = true)
    (hsa : ∀ a ∈ sL.acts.getLast?, a.kindsFree = true) : sL.acts.all (·.kindsFree) = true := by
  obtain ⟨sa, hsa'⟩ := hS.acts
  rw [hsa'] at hsa ⊢
  rw [List.all_append, List.all_map, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [List.all_eq_true] at hU ⊢
    intro a ha; simpa [Function.comp_def, kindsFree_renAct] using hU a ha
  · simpa using hsa sa (by simp)

/-- No library function replaces `puts`/`putchar` (re-exported from `RelF4`). -/
theorem replaces_putchar (m : Module) : m.replaces? .putchar = none := rfl
theorem replaces_puts (m : Module) : m.replaces? .puts = none := rfl

end Equiv.Whole.StartLinkStepEnvKit

