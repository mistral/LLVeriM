import Equiv.Whole.StartLinkRel
import Equiv.Whole.StartLinkMemOom

/-!
# The extras' bytes stay bounded along the linked run

The linked not-`oom` lemmas `MemRen.*_ne_oom_L` (`StartLinkMemOom`) take
`hE : exBytes mL ex ≤ 2^20` for a list `ex` holding every extra, at the **current** linked memory.
`MemRen` says the extras are alive, not heap blocks and in no frame, but not that their sizes stay
put. R (`StartLinkRel`) is not changed for it: the bound is an invariant of the **linked run
alone**, beside R, threaded along the linked `ReachL`.

* `extrasList c`: the extras of `Cut.extra c` as a list (the linked initialisation's blocks with no
  preimage; `mem_extrasList`). `Cut.ren` does not decrease (`Cut.le_ren`), so a preimage of `b'` is
  at most `b'` and the test is a finite one (`Cut.extraB`).
* `ExtraBound m lm xL`: the extras' live bytes at `xL`'s memory are at most `4`. In F4 the link's
  only global is `errno` (an `i32`, `StartLinkInit.linkGlobals_F4`), when the module needs it; the
  start function's and the start declarations' code and label blocks have size `0` (`allocCode`,
  `allocFunc`).
* `exBytes_congr`, `exBytes_congr_meta`: the bound moves along any memory change that keeps the
  extras' `liveAt` (their metadata).
* `hex_extrasList`, `extraBound_hE`: the two premises `hex`/`hE` of `MemRen.*_ne_oom_L` at
  `ex := extrasList c`.

## The statements

* `extraBound_init_stmt`: the linked set-up ends with `ExtraBound` (with R-init; via
  `linkGlobals_F4` and `allocCode`).
* `extraBound_step_stmt cls`: a reachable linked step of class `clsOf lm xL = cls` keeps
  `ExtraBound`. By class: `.mem` (store, memset, memcpy, memmove write bytes only; alloca appends a
  block past `initL`), `.env` (malloc appends; free is UB on a non-heap block, and the extras are
  not heap blocks), `.ctl`, `.call`, `.ret` (pushFrame, popFrame/endAll: the extras are in no frame;
  charge).
* The `.mem`/`.env` step arms take `ExtraBound m lm xL` as a named premise next to
  `place_step_stmt`; it is never a headline premise.

**Status: definitions, the bridge lemmas, and the two statements**. The
statements are `Prop`s; nothing assumes them. No `sorry`.
-/

namespace Equiv.Whole.StartLinkRel
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLink (withStart startOf)
set_option autoImplicit false

/-! ## The extras as a list -/

/-- `Cut.ren` does not decrease. -/
theorem Cut.le_ren (c : Cut) (b : Nat) : b ≤ c.ren b := by
  unfold Cut.ren
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- **The finite test for no preimage**: a preimage of `b'` is at most `b'` (`Cut.le_ren`). -/
def Cut.extraB (c : Cut) (b' : BlockId) : Bool :=
  (List.range (b' + 1)).all fun b => c.ren b != b'

theorem Cut.extraB_iff (c : Cut) (b' : BlockId) : c.extraB b' = true ↔ ∀ b, c.ren b ≠ b' := by
  unfold Cut.extraB
  simp only [List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq]
  constructor
  · intro h b hb
    have hle : b ≤ b' := hb ▸ c.le_ren b
    exact h b (Nat.lt_succ_of_le hle) hb
  · intro h b _
    exact h b

/-- **The extras** (`Cut.extra`) as a list: the linked initialisation's blocks with no preimage. -/
def extrasList (c : Cut) : List BlockId := (List.range c.initL).filter c.extraB

theorem mem_extrasList {c : Cut} {b' : BlockId} : b' ∈ extrasList c ↔ c.extra b' := by
  unfold extrasList Cut.extra
  rw [List.mem_filter, List.mem_range, Cut.extraB_iff]

/-- `MemRen.*_ne_oom_L`'s `hex` at `ex := extrasList c`. -/
theorem hex_extrasList (c : Cut) : ∀ b', c.extra b' → b' ∈ extrasList c :=
  fun _ h => mem_extrasList.mpr h

/-! ## The bound -/

/-- **The extras' bound** at a linked configuration: their live bytes are at most `4` (module
docstring). An invariant of the linked run alone, beside R. -/
def ExtraBound (m lm : Module) (xL : MCfg) : Prop :=
  exBytes xL.2.mem (extrasList (Cut.ofLink m lm)) ≤ 4

/-- `MemRen.*_ne_oom_L`'s `hE` at `ex := extrasList c`. -/
theorem extraBound_hE {m lm : Module} {xL : MCfg} (h : ExtraBound m lm xL) :
    exBytes xL.2.mem (extrasList (Cut.ofLink m lm)) ≤ 2 ^ 20 :=
  Nat.le_trans h (by decide)

/-- `exBytes` depends only on the listed blocks' `liveAt`. -/
theorem exBytes_congr {m m' : Mem} {ex : List BlockId} (h : ∀ b ∈ ex, liveAt m' b = liveAt m b) :
    exBytes m' ex = exBytes m ex := by
  unfold exBytes
  congr 1
  exact List.map_congr_left h

/-- `exBytes` depends only on the listed blocks' metadata. -/
theorem exBytes_congr_meta {m m' : Mem} {ex : List BlockId}
    (h : ∀ b ∈ ex, m'.meta? b = m.meta? b) : exBytes m' ex = exBytes m ex :=
  exBytes_congr fun b hb => by unfold liveAt; rw [h b hb]

/-- **The bound moves along a memory change that keeps the extras' metadata.** -/
theorem ExtraBound.of_meta {m lm : Module} {xL yL : MCfg} (h : ExtraBound m lm xL)
    (hm : ∀ b', (Cut.ofLink m lm).extra b' → yL.2.mem.meta? b' = xL.2.mem.meta? b') :
    ExtraBound m lm yL := by
  unfold ExtraBound
  rw [exBytes_congr_meta fun b hb => hm b (mem_extrasList.mp hb)]
  exact h

/-! ## The statements -/

/-- **The linked set-up ends with `ExtraBound`** (with R-init). The premises are
`stepSim_stmt`'s. A `Prop`; nothing assumes it. -/
def extraBound_init_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc),
    Equiv.Fragment.InF4 p → Equiv.Corr.scalarParamsD p = true → Equiv.Corr.CorrP p m →
    GlueF4.RunHypF4 p → StartLink.StartFileOk file → UBFreeOracleIndep.NoWrapGep p →
    Start.refusal? m = none →
    Start.link m = .ok lm → startL m file = some (f, args) → LibOk m file o →
    ∀ (l : List Event) (cl : CallTarget) (s : St),
      (mainSetupG lm (Start.startFn lm) (pure [])).run (withStart (startOf m lm file) o) St.init =
        .ret l (.ok cl, s) →
      ExtraBound m lm (.call cl rootStack, s)

/-- **A reachable linked step of class `cls` keeps `ExtraBound`** (owners by class in the module
docstring). The premises are `stepSim_stmt`'s; the class is the linked configuration's
(`clsOf lm`), so the start function's own steps are covered too. A `Prop`; nothing assumes it. -/
def extraBound_step_stmt (cls : Cls) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc),
    Equiv.Fragment.InF4 p → Equiv.Corr.scalarParamsD p = true → Equiv.Corr.CorrP p m →
    GlueF4.RunHypF4 p → StartLink.StartFileOk file → UBFreeOracleIndep.NoWrapGep p →
    Start.refusal? m = none →
    Start.link m = .ok lm → startL m file = some (f, args) → LibOk m file o →
    ∀ (xL yL : MCfg) (l : List Event),
      ReachL lm (Start.startFn lm) (pure []) (withStart (startOf m lm file) o) xL →
      clsOf lm xL = cls →
      machineT {} lm (withStart (startOf m lm file) o) xL = .ret l (.inl yL) →
      ExtraBound m lm xL → ExtraBound m lm yL

/-- **The assembly's form**: the five classes give `ExtraBound` at every reachable linked
configuration. -/
theorem extraBound_reach (hI : extraBound_init_stmt)
    (hS : ∀ cls, extraBound_step_stmt cls)
    {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId} {args : M (List Val)}
    {o : Orc}
    (h1 : Equiv.Fragment.InF4 p) (h2 : Equiv.Corr.scalarParamsD p = true)
    (h3 : Equiv.Corr.CorrP p m) (h4 : GlueF4.RunHypF4 p) (h5 : StartLink.StartFileOk file)
    (h6 : UBFreeOracleIndep.NoWrapGep p) (h7 : Start.refusal? m = none)
    (h8 : Start.link m = .ok lm) (h9 : startL m file = some (f, args)) (h10 : LibOk m file o)
    {xL : MCfg} (hx : ReachL lm (Start.startFn lm) (pure []) (withStart (startOf m lm file) o) xL) :
    ExtraBound m lm xL := by
  induction hx with
  | start hrun => exact hI p m lm file f args o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ _ _ hrun
  | step hr hst ih =>
    exact hS _ p m lm file f args o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ _ _ hr rfl hst ih

end Equiv.Whole.StartLinkRel
