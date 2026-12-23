import Equiv.Whole.UBFreeOracleIndepBMem
import Equiv.Corr.FragmentF4

/-!
# Oracle independence (B): statements of the split

The fixed statement text for the shares, as `Prop`s so that each share proves exactly this text
in its own file, and the assembly consumes it
by name. Shared vocabulary (`UBFreeOracleIndepBMem`): `MemJ A` (the memory invariant outside the
argv blocks `A`), `PAvoid`/`VAvoid`/`CTAvoid`/`CFAvoid`/`RetAvoid` (no pointer into `A`) and
`SelfA A P x` (`x` run at two oracles from renamed `MemJ A` states: same events and result, `P` of
the result, renamed `MemJ A` end states, or `oom` on a side). A piece that evaluates operands
(`InstStmt`, `JumpStmt`, `BeginCallStmt`) is stated with `SelfAA`, which adds `AddrsA A ·.addrs` to
the invariant, so that a constant `@g` or `null` avoids `A`.
The others keep `SelfA`, and `UBFreeOracleIndepBAddrs` lifts them, as they keep the address table.
The memory leaves are stated with the
`SelfR` kit's `ReadBlind`/`WriteBlind` (`UBFreeOracleIndepBWalk`) at `J := MemJ A`.

`PAvoid` also excludes `.noprov _ (some _) _` (every `.noprov`); `CFAvoid` carries `FrameF4`
for a function frame and the exit
value for an environment frame; `InstStmt` takes `gepOkL i` (module form `NoWrapGepL`);
`BeginCallStmt` takes `DeclAttrsNilL`; the frame level runs under `InvB A`
(`MemJ`, `AddrsA`, no exit handler), with `Equiv.Corr.DeclsBuiltin m` for `envStep`.

`@main`'s `argv` points into `A`,
so a frame's registers satisfy `EnvAvoidL` (all levels avoid `A` but `ArgvL`), and a piece that
reads registers takes the `argvUnusedL` fact that it does not read that level (`instUsesLoc_argv`,
`termUsesLoc_argv`); `init` takes `CTAvoidM` (argv exempt by `ArgvC`); `CFAvoid` takes the module.
`NoDynAllocL` bounds the calls (`NotMallocD` at each `call` of an external), not the declarations,
and an acting environment frame carries `NotMallocD` of its declaration.

A volatile `llvm.memcpy` compares
block addresses (`copyOverlapUB` in `volatileBulk true`) before any bounds check, so
`BeginCallStmt` takes `VolFalseC c` (`isvolatile` is the literal `false`), the call-site form of
the module premise `VolFalseL m`.

llvm2lean v0.2.0's
`free` reads the pointer's address (`deallocArg`: address 0 is null), so `NotMallocD` also excludes
`free` (a `free` call is excluded by `freeOkD`/D-0042 with no `malloc`). The environment frame's
`free` arm is vacuous like its `malloc` arm, and no new premise reaches the final theorem.

The cap
branch of `Intrinsic.exec` (`cfg.bulkLimit = some _`) may take `cfg.bulkLimit = none` as a premise.
The final theorem runs at `SemCfg := {}` (`runL`'s `runSetup {}`, `sem {} m`), where it holds
by `rfl`.
In this form, `cfg.bulkLimit = none →` is the first
premise after `∀ cfg` of `BeginCallStmt`, `FnStepStmt`, `FrameRSIStmt` and `RunMStmt`, and the
assembly discharges it with `rfl` at `{}`. `BeginCallStmt` is proved in this form as
`beginCall_closed`, with no hypothesis.

`PPtr.resolveR` resolves every `.noprov a ..` by exposure, which reads block
addresses, so `PAvoid` excludes every `.noprov` (no F4 step makes one), not only
`.noprov _ (some _)`.
`LoadLeafStmt`: under `MemJ A` and `PAvoid A`, v0.3.1's address-barred load
`loadViaUB bar` equals `loadViaU` (`loadViaUB_eq_of_memJ`).

Every statement is over an F4 module (`InF4L m`, so no `freeze`: `fr = false`) without dynamic
allocation (`NoDynAllocL m`), whose functions therefore have `Equiv.Corr.hasAllocaL fn = false`.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false

/-- No `alloca` in any definition, and no call of a definition names a declaration `malloc` (the
LLVM2Lean-side `NoDynAlloc`: an unused
`declare @malloc` survives the lowering, so the declarations themselves are not bounded). -/
def NoDynAllocL (m : Module) : Prop :=
  (∀ fn ∈ m.funcs.toList, Equiv.Corr.hasAllocaL fn = false) ∧
    ∀ fn ∈ m.funcs.toList, ∀ b ∈ fn.blocks.toList, ∀ c, Inst.call c ∈ b.insts →
      ∀ d, c.callee = .external d → NotMallocD m d

/-- A `getelementptr` whose result does not depend on the address: `inbounds`, or neither `nusw` nor
`nuw` (`IR.gep` on `nusw`/`nuw` alone reads `blockAddr?`). The LLVM2Lean image of
`UBFreeOracleIndep.gepReadsAddr … = false`. -/
def gepOkL : Inst → Bool
  | .gep fl _ _ _ _ => fl.inbounds || !(fl.nusw || fl.nuw)
  | _ => true

/-- **No address-reading `getelementptr`** in any definition (`NoWrapGep`'s LLVM2Lean side; the
assembly derives it from `UBFreeOracleIndep.NoWrapGep p` through the lowering). -/
def NoWrapGepL (m : Module) : Prop :=
  ∀ fn ∈ m.funcs.toList, ∀ b ∈ fn.blocks.toList, ∀ i ∈ b.insts, gepOkL i = true

/-- A call whose memory intrinsic (`memcpy`/`memmove`/`memset`, the ones `callL4` admits) has
`isvolatile`, its last argument, the literal `false`:
`volatileBulk true` reaches `copyOverlapUB`, which compares two blocks' addresses, before any
bounds check). The LLVM2Lean image of `libArgsOkD`'s memory-intrinsic arm (`falseLitD`). -/
def VolFalseC (c : Call) : Prop :=
  ∀ i, c.callee = .intrinsic i → c.args.getLast?.map (·.val) = some (.const (.int 1 0))

/-- **No volatile memory intrinsic** in any definition (`VolFalseC` at every call). The assembly
derives it from `Setting` (`InF4D`'s `libArgsOkD`, through the call relation). -/
def VolFalseL (m : Module) : Prop :=
  ∀ fn ∈ m.funcs.toList, ∀ b ∈ fn.blocks.toList, ∀ c, Inst.call c ∈ b.insts → VolFalseC c

/-- **Declarations without parameter or return attributes**:
`declL4` does not bound them, and `Code.paramAttrs`/`Code.retAttrs` feed the
address-dependent `valueChecks` and `calleeRet`. The assembly derives it from `Setting` (the
built-ins' prototypes, `RelF4` `hpaE`/`hraE`). -/
def DeclAttrsNilL (m : Module) : Prop :=
  ∀ d ∈ m.decls.toList, (∀ a ∈ d.paramAttrs, a = {}) ∧ d.retAttrs = {}

/-! ## `@main`'s `argv` is never read

`funcL4` includes `Equiv.Corr.argvUnusedL`, so no instruction or terminator of an F4 definition reads
an `ArgvL` level. -/

theorem argvUnusedL_of_InF4L {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func}
    (hfn : fn ∈ m.funcs.toList) : Equiv.Corr.argvUnusedL fn = true := by
  have h := hm.1
  simp only [Equiv.Corr.bodyL4?, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  have h2 := h.2 fn (Array.mem_toList_iff.mp hfn)
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true] at h2
  exact h2.2

/-- A block of an F4 definition reads no `ArgvL` level. -/
theorem blockUsesLoc_argv {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func}
    (hfn : fn ∈ m.funcs.toList) {b : Block} (hb : b ∈ fn.blocks.toList) :
    ∀ k, ArgvL fn k → Equiv.Corr.blockUsesLoc k b = false := by
  rintro k ⟨rfl, hn, hl⟩
  have h := argvUnusedL_of_InF4L hm hfn
  simp only [Equiv.Corr.argvUnusedL, hn, hl, bne_self_eq_false, Bool.false_or, Bool.not_eq_true',
    List.any_eq_false] at h
  exact Bool.eq_false_iff.mpr (h b hb)

/-- An instruction of an F4 definition reads no `ArgvL` level. -/
theorem instUsesLoc_argv {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func}
    (hfn : fn ∈ m.funcs.toList) {b : Block} (hb : b ∈ fn.blocks.toList) {i : Inst} (hi : i ∈ b.insts) :
    ∀ k, ArgvL fn k → Equiv.Corr.instUsesLoc k i = false := by
  intro k hk
  have h := blockUsesLoc_argv hm hfn hb k hk
  simp only [Equiv.Corr.blockUsesLoc, Bool.or_eq_false_iff, List.any_eq_false] at h
  exact Bool.eq_false_iff.mpr (h.1 i hi)

/-- The terminator of a block of an F4 definition reads no `ArgvL` level. -/
theorem termUsesLoc_argv {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func}
    (hfn : fn ∈ m.funcs.toList) {b : Block} (hb : b ∈ fn.blocks.toList) :
    ∀ k, ArgvL fn k → Equiv.Corr.termUsesLoc k b.term = false := by
  intro k hk
  have h := blockUsesLoc_argv hm hfn hb k hk
  simp only [Equiv.Corr.blockUsesLoc, Bool.or_eq_false_iff] at h
  exact h.2

/-- An operand of an instruction that reads no `ArgvL` level reads a register that avoids `A`. -/
theorem EnvAvoidL.opd {A : List BlockId} {fn : Func} {ρ : Env} (h : EnvAvoidL A fn ρ) {i : Inst}
    (hu : ∀ k, ArgvL fn k → Equiv.Corr.instUsesLoc k i = false) {o : Opd} {t : Ty}
    (ho : (o, t) ∈ i.opdTys) : ∀ l v, o = .loc l → ρ[l]? = some v → VAvoid A v := by
  rintro l v rfl hv
  refine h.get hv fun hk => ?_
  have := hu l hk
  simp only [Equiv.Corr.instUsesLoc, List.any_eq_false] at this
  exact this _ ho (by simp [Equiv.Corr.opdIsLoc])

/-! ## Share H: memory leaves, file `UBFreeOracleIndepBMemOps.lean` -/

/-- `load` (with its unread mask) through a pointer that avoids `A`: blind, and a value of a
memory type of F4 holds no pointer. -/
def LoadLeafStmt : Prop :=
  ∀ (A : List BlockId) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) (ur : List Nat),
    Equiv.Corr.memTyL t = true → PAvoid A p →
      ReadBlind (MemJ A) (fun (mm : Mem) => (mm.maskUnread p ur).loadViaU sp t p a) ∧
      ∀ (mm : Mem) v, (mm.maskUnread p ur).loadViaU sp t p a = .ok v → VAvoid A v

/-- `store` of a memory type of F4 through a pointer that avoids `A`. -/
def StoreLeafStmt : Prop :=
  ∀ (A : List BlockId) (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat),
    Equiv.Corr.memTyL t = true → PAvoid A p →
      WriteBlind (MemJ A) (fun (mm : Mem) => (mm.storeVia sp t p v a).map fun m1 => ((), m1))

/-- `memcpy`, `memmove` and `memset` between pointers that avoid `A`. -/
def BulkLeafStmt : Prop :=
  ∀ (A : List BlockId) (d s : PPtr) (n : Nat) (x : PVal 8), PAvoid A d → PAvoid A s →
    WriteBlind (MemJ A) (fun (mm : Mem) => (mm.memcpy d s n).map fun m1 => ((), m1)) ∧
    WriteBlind (MemJ A) (fun (mm : Mem) => (mm.memmove d s n).map fun m1 => ((), m1)) ∧
    WriteBlind (MemJ A) (fun (mm : Mem) => (mm.memset d x n).map fun m1 => ((), m1))

/-- Frame push and pop (no frame owns a block under `MemJ`). -/
def FrameLeafStmt : Prop :=
  ∀ (A : List BlockId) (cfg : SemCfg) (f : Nat),
    WriteBlind (MemJ A) (fun (mm : Mem) => (mm.pushFrameB cfg f).map fun m1 => ((), m1)) ∧
    WriteBlind (MemJ A) (fun (mm : Mem) => mm.popFrame.map fun m1 => ((), m1))

section
variable [Who]

/-! ## Share C: frame entry, file `UBFreeOracleIndepBInit.lean` -/

/-- **`init`**: entering a call target of the walk (`CTAvoidM`: its arguments avoid `A` but for
`@main`'s `argv`, and an external callee is not `malloc`). -/
def InitStmt : Prop :=
  ∀ (cfg : SemCfg) (m : Module) (A : List BlockId), Equiv.Corr.InF4L m → NoDynAllocL m →
    ∀ c : CallTarget, CTAvoidM m A c → SelfA A (CFAvoid m A) (IR.init cfg m c : M CallFrame)

/-! ## Share I: the non-call instructions, file `UBFreeOracleIndepBInst.lean` -/

/-- **One non-call, non-`alloca` F4 instruction** (the `some i` branch of `fnStep`), from
registers that avoid `A`, other than an address-reading `getelementptr` (`gepOkL`).
`LoadLeafStmt`/`StoreLeafStmt` may be assumed. The registers avoid `A` but for `@main`'s
`argv` (`EnvAvoidL`), which the instruction does not read (`instUsesLoc`, from
`argvUnusedL`; `EnvAvoidL.opd` gives each operand's register). -/
def InstStmt : Prop :=
  ∀ (cfg : SemCfg) (m : Module) (A : List BlockId), Equiv.Corr.InF4L m → NoDynAllocL m →
    ∀ (fn : Func) (l : Label) (ρ : Env) (i : Inst), fn ∈ m.funcs.toList →
      Equiv.Corr.instL4 false false i = true → (∀ c, i ≠ .call c) → gepOkL i = true →
      EnvAvoidL A fn ρ → (∀ k, ArgvL fn k → Equiv.Corr.instUsesLoc k i = false) →
      SelfAA A (VAvoid A) (do
        let (ur, pz) ← checkInstEffect ρ i
        let v ← i.exec ρ ur cfg.fp (i.i2pSlice fn l) m.target
        checkCasWrite ρ i v
        poisonInits pz
        nosyncLate m i
        pure v : M Val)

/-! ## Control, file `UBFreeOracleIndepBCtl.lean` -/

/-- **A jump** (`takeJump`) of an F4 terminator of the frame's function, from registers that avoid
`A` but for `@main`'s `argv` (which the jump's arguments do not read) and payloads that
avoid `A`. -/
def JumpStmt : Prop :=
  ∀ (m : Module) (A : List BlockId), Equiv.Corr.InF4L m →
    ∀ (fn : Func) (fr : FnFrame) (ρ : Env) (vis pushed : List Val) (j : Jump),
      m.funcs[fr.fn]? = some fn → Equiv.Corr.jumpL4 j = true → EnvAvoidL A fn ρ →
      (∀ k, ArgvL fn k → j.args.any (Equiv.Corr.opdIsLoc k) = false) →
      (∀ v ∈ vis, VAvoid A v) → (∀ v ∈ pushed, VAvoid A v) →
      SelfAA A (CFAvoid m A) (takeJump fn fr ρ vis pushed j : M CallFrame)

/-- **A call's begin** (`beginCall`): an F4 call (`callL4 false`) whose external callee is not
`malloc`, from registers that avoid `A` but for `@main`'s `argv`, which the call does not read, and whose memory intrinsic is not
volatile (`VolFalseC`): a call target that avoids `A` and enters no `malloc`, or an intrinsic's value.
Share H's `BulkLeafStmt` may be assumed. -/
def BeginCallStmt : Prop :=
  ∀ (cfg : SemCfg), cfg.bulkLimit = none →
    ∀ (m : Module) (A : List BlockId), Equiv.Corr.InF4L m → NoDynAllocL m →
    DeclAttrsNilL m →
    ∀ (fn : Func) (ρ : Env) (c : Call), fn ∈ m.funcs.toList → Equiv.Corr.callL4 false c = true →
      (∀ d, c.callee = .external d → NotMallocD m d) → VolFalseC c →
      EnvAvoidL A fn ρ → (∀ k, ArgvL fn k → Equiv.Corr.instUsesLoc k (.call c) = false) →
      SelfAA A (fun r => match r with
          | .inl t => CTAvoid A t ∧ ∀ d, t.code = .decl d → NotMallocD m d
          | .inr v => VAvoid A v)
        (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val))

/-- **Leaving a function** (`leave`) with a result that avoids `A`. Share H's `FrameLeafStmt` may
be assumed. -/
def LeaveStmt : Prop :=
  ∀ (m : Module) (A : List BlockId), Equiv.Corr.InF4L m → NoDynAllocL m →
    ∀ (fn : Func) (ρ : Env) (r : Ret), fn ∈ m.funcs.toList → EnvAvoidL A fn ρ →
      RetAvoid A r →
      SelfA A (fun x : StepRes => match x with
          | .inl f => CFAvoid m A f | .inr (.inl r) => RetAvoid A r
          | .inr (.inr (t, f)) => CTAvoidM m A t ∧ CFAvoid m A f)
        (leave fn ρ r : M StepRes)

/-- **Resuming a suspended F4 frame** (`fnResume`) with a result that avoids `A`. The frame's shape
(`FrameF4`) is part of `CFAvoid m A (.fn fr)`. -/
def ResumeStmt : Prop :=
  ∀ (m : Module) (A : List BlockId), Equiv.Corr.InF4L m → NoDynAllocL m →
    ∀ (fr : FnFrame) (r : Ret), CFAvoid m A (.fn fr) → RetAvoid A r →
      SelfA A (fun x : CallFrame ⊕ Ret => match x with
          | .inl f => CFAvoid m A f | .inr r => RetAvoid A r)
        (fnResume m fr r : M (CallFrame ⊕ Ret))

end

end Equiv.Whole.UBFreeOracleIndepB
