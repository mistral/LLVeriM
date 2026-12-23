import Equiv.Whole.StartLinkStepEnvPutchar
import Equiv.Whole.StartLinkExtra
import Equiv.Whole.StartLinkMallocRoomU

/-!
# `stepSim_stmt .env`: the `malloc` arm (option (4), address-free `MemRen`)

The pieces of `envCase_malloc : EnvCase (QFn .malloc)` (`StartLinkStepEnv`; the arm itself is in
`StartLinkStepEnvMallocArm`, proved). The unlinked oracle is `o`
itself; the two placements are independent.

* **The memory step** is proved: `mallocMemStep`, from `MemRen.malloc_ren` (`StartLinkRen`) and
  `stRen_bumpI2_setMem`. Its premises are the two `place` results and `hnext`. (`MallocMemStep`
  Prop was false under the `X`-shaped R.)
* **`MallocRoomU`** (`StartLinkMallocRoomU`, At form: any `LibOk` unlinked oracle): at every reachable
  unlinked `malloc(n)` frame,
  `liveBytes + n ≤ PlaceOk.B`. Then neither side is `oom` (`PlaceOk.malloc_ne_oom`,
  `MemRen.malloc_ne_oom_L` with `ExtraBound`). Discharged via the lock pair.
* **`SizeGeU`**: every reachable unlinked memory has at least `Cut.initU` blocks (the run only
  adds blocks after initialisation). With `Cut.ren`'s last arm it gives `hnext`. Proved:
  `StartLinkSizeGeU.sizeGeU`.

| argument of the reached `malloc` frame | both sides | why |
|---|---|---|
| `[.int 64 .poison]` | the prelude's UB, state unchanged (`malloc_env_poison`) | — |
| `[.int 64 (.val n)]`, `n ≥ 2^63` | none: `MallocRoomU` gives `n ≤ PlaceOk.B = 2^22` | — |
| `[.int 64 (.val n)]`, `n < 2^63` | `Mem.malloc` at the second draw (`malloc_env_eq`), memory step `mallocMemStep` | `LibOk` on both sides: the first draw is not `1` |
| any other | none: `EnvFrame.ArgsOk` and `malloc`'s prototype `ptr (i64)` | — |
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
namespace Equiv.Whole.StartLinkStepEnvMalloc
open Equiv.Whole.StartLinkRel Equiv.Whole.StartLinkStepEnv Equiv.Whole.StartLinkStepEnvArms
open Equiv.Whole.StartLinkStepEnvKit Equiv.Whole.StartLinkStepEnvPutchar
set_option autoImplicit false

/-! ## The named statements -/

/-- **`StRen` after the `malloc` step**: two internal draws on each side and new memories related
by `MemRen` (the other fields do not read the memory or the internal counter's offset changes). -/
theorem stRen_bumpI2_setMem {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)} {sf : FnId}
    {sU sL : St} {mU' mL' : Mem} (hS : StRen c k δ Z sf sU sL)
    (hm : MemRen c.ren δ c.extra Z mU' mL') :
    StRen c k δ Z sf ((HasTicks.bump (HasTicks.bump sU .int) .int).setMem mU')
      ((HasTicks.bump (HasTicks.bump sL .int) .int).setMem mL') :=
  { hS with
    mem := hm
    tickI := by
      have := hS.tickI
      simp [HasTicks.bump, Ticks.bump, St.ticks_setMem] at this ⊢
      omega
    tickE := by simpa [HasTicks.bump, Ticks.bump, St.ticks_setMem] using hS.tickE }

/-- **The memory step of `malloc`** under the address-free `MemRen` (option (4)): two successful
placements of the same `malloc(n)` (any unlinked and linked answers) give `Mem.malloc` on both
sides, the linked pointer the unlinked one renamed, and `StRen` again after the two internal draws,
with the same `Z`. From `MemRen.malloc_ren` (`StartLinkRen`). (On the `X`-shaped R the same
statement was the false `MallocMemStep`.) -/
theorem mallocMemStep {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)} {sf : FnId}
    {sU sL : St} {n cU cL xU xL : Nat} (hS : StRen c k δ Z sf sU sL)
    (hU : sU.mem.place .alive n 16 cU = some xU) (hL : sL.mem.place .alive n 16 cL = some xL)
    (hnext : c.ren (sU.mem.blocks.size + 1) = sL.mem.blocks.size + 1) :
    ∃ pU mU' mL', sU.mem.malloc .malloc n 16 true cU = .ok (pU, mU') ∧
      sL.mem.malloc .malloc n 16 true cL = .ok (renPtr c.ren pU, mL') ∧
      StRen c k δ Z sf
        ((HasTicks.bump (HasTicks.bump sU .int) .int).setMem mU')
        ((HasTicks.bump (HasTicks.bump sL .int) .int).setMem mL') := by
  obtain ⟨pU, mU', mL', h1, h2, hm⟩ :=
    MemRen.malloc_ren hS.mem .malloc n 16 true cU cL (xU := xU) (xL := xL) hU hL hnext
  exact ⟨pU, mU', mL', h1, h2, stRen_bumpI2_setMem hS hm⟩

-- `MallocRoomU` (At form) lives in `StartLinkMallocRoomU`.

/-- **The unlinked run never goes below the initialisation's blocks**: every reachable unlinked
memory has at least `Cut.initU` blocks (the set-up makes exactly these, `StartLinkRInitMem`'s
`sizeU`, and no step removes a block, `ArgvStrEq.size_step`). Internal. -/
def SizeGeU (m lm : Module) (file : String) (f : FnId) (args : M (List Val)) (o : Orc) : Prop :=
  ∀ xU : MCfg, ReachL m f args (oU m lm file o) xU →
    (Cut.ofLink m lm).initU ≤ xU.2.mem.blocks.size

/-! ## The `malloc` step, with its final state -/

section L
local instance : Who := Who.main
open Equiv.Ops Equiv.Ops.HeapSite

/-- `HeapCallSite.malloc_env_ok` with the final state named: two internal draws and the new memory. -/
theorem malloc_env_eq (m : Module) (e : EnvFrame) (dc : Decl) (nb : BitVec 64) (o : Orc) (s : St)
    (q : Ptr) (m' : Mem)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .malloc)
    (hst : e.started = false) (hex : e.exit = none)
    (ha : EnvPlain e.attrs) (hargs : e.args = [.int 64 (.val nb)])
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false)
    (hok : o.int (HasTicks.tick s .int) ≠ 1) (hmax : nb.toNat < Mem.maxAlloc)
    (hb0 : 0 < s.mem.blocks.size)
    (hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (HasTicks.tick (HasTicks.bump s .int) .int)) = .ok (q, m')) :
    (envStep {} m e : M StepRes).run o s =
      .ret [] (.ok (.inr (.inl (.ret (.ptr (.val q))))),
        (HasTicks.bump (HasTicks.bump s .int) .int).setMem m') := by
  have hx := mallocExec_run {} rfl e dc nb o (pushed e.attrs s) hok hmax hb0
  rw [show (pushed e.attrs s).mem = s.mem from rfl] at hx
  have ht1 : HasTicks.tick (HasTicks.bump (pushed e.attrs s) .int) .int =
      HasTicks.tick (HasTicks.bump s .int) .int := rfl
  rw [ht1, hr] at hx
  have hrep : m.replaces? .malloc = none := rfl
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
    malloc_prelude e dc nb o s ha hargs hpa hK, withLimits, exitLimits, Libc.Res.endsRun, Libc.exec,
    run_memRead_size]
  rw [show s.setActs _ = pushed e.attrs s from rfl, hx]
  have hnr : e.attrs.noreturn = false := ha.noreturn
  simp [mallocOut, builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa,
    pending_none _ _ dc m _ ha.mem hK ht, pushed]
  rfl

end L

/-! ## The argument of a reached `malloc` frame -/

/-- **A reached `malloc` frame has one `i64` argument** (as `putchar_args`). -/
theorem malloc_args {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o) (hA : GlueF3.ArgcFileOk m file)
    {e : EnvFrame} {st : List CallFrame} {s : St} {dc : Decl}
    (hx : ReachL m f args (oU m lm file o) (.exec (.env e) st, s)) (hne : st ≠ [])
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .malloc) :
    ∃ v : PVal 64, e.args = [.int 64 v] := by
  have hC := inSetting_of_hyp h hA
  obtain ⟨c₀, hM⟩ := UBFreeOracleIndepAFnStepRetPlaced.machOk_of_reach hC
    (UBFreeOracleIndepAFnStepRetEnv.frameSteps_setting _ _ _ _ hC) hx
  obtain ⟨fr, st', rfl⟩ : ∃ fr st', st = fr :: st' := by
    cases st with
    | nil => exact absurd rfl hne
    | cons fr st' => exact ⟨fr, st', rfl⟩
  obtain ⟨g, c, -, ⟨-, -, dc', hd', h1, h2, -⟩, -⟩ := hM
  rw [hd] at hd'; cases hd'
  have hty := Equiv.Corr.ty_of_builtin hb
  rw [hty] at h1 h2
  simp only [Libc.Fn.ty] at h1 h2
  have hl : e.args.length = 1 := by simpa using h2
  rw [List.take_of_length_le (by simp [hl])] at h1
  obtain ⟨a, ha, hat⟩ := LLVM2Lean.IR.Sound.args_one h1
  obtain ⟨v, rfl⟩ := LLVM2Lean.IR.Sound.Typing.int_iff.mp hat
  exact ⟨v, ha⟩

end Equiv.Whole.StartLinkStepEnvMalloc
