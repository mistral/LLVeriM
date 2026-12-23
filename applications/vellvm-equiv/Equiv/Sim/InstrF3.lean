import Equiv.Sim.InstrF2
import Equiv.Corr.FragmentF3
import Equiv.Ops.MemInv
import Equiv.Ops.LiveBound
import Equiv.Ops.PtrFragCanonPres
import Equiv.Ops.MemAllocaStep
import Equiv.Ops.MemAggLoad
import Equiv.Whole.GlueF3
import Equiv.Ops.LayoutMemTy
import Equiv.Sim.IotaMono
import Equiv.Whole.RelF3
import Equiv.Ops.MemF3

/-!
# The code step of F3: `alloca`, `load`, `store`, `getelementptr`

`alloca_sim3` is proved and keeps `MemF3` with its field `VAddrBound` (`VAddrBound`, `MemF3.vab`,
`MemBoundFails`' third disjunct). `store_sim3` is proved: a poison or null address is UB on both sides
(`store_null_ub`). `instr_sim3` (dispatch to the five instruction lemmas) and `prefix_sim3` (induction on
`CodeRel`, composing the three alternatives) are proved; `code_call_sim3` follows. `CodeSim3`'s ok case
has `CodeKeep` (locals not defined by `pre`, block records and top-frame blocks kept), which
`prefix_sim3` needs to compose `AllocaNew` (`AllocaNew.cons`). For `walk_step3`, the ok case is factored
out as `CodeOk3`; it has `AllocaFresh` (every `alloca` of `pre` holds an allocation `μ` does not map),
and alternative 3 states the state reached before the excused instruction as `CodeOk3` on `pre1`/`isp1`,
from which `CodeOk3.excused_tau` gives the former Vellvm run. Instances and mutations of `CodeKeep` and
`AllocaFresh`: `InstrF3KeepExamples.lean`. `load_sim3'` and `gep_sim3'` are in `InstrF3LoadGep.lean`,
which imports this file, so `instr_sim3`, `CodeOk3.cons`, `prefix_sim3` and `code_call_sim3` are in
`InstrF3Code.lean`. `op_sim3` is proved: pointer-free operands by `op_sim3_ptrFree`
(`InstrF2.instr_sim2`), an operand with a `ptr` part by `op_sim3_ptr` (`select_sim3_ptr`,
`extractValue_sim3_ptr`, `insertValue_sim3_ptr`, through `op_finish3`). `op_sim3`, `instr_sim3`,
`prefix_sim3` and `code_call_sim3` take `hP` (every operand satisfies `opdPtrOkD`).

F3 (`Equiv/Corr/FragmentF3.lean`) is F2 with `ptr` registers, `null`, and the memory instructions
`alloca`, `load`, `store` and `getelementptr` (`instrOkD3`, `opOkD3`). F2's code step
(`InstrF2.prefix_sim2`) relates a call-free code prefix by its locals alone. F3's step also moves
both memories, so it is stated over the memory invariant of RelF3 (`Ops.MemInv μ`, between
Vellvm's memory `σ` and LLVM2Lean's `s.mem`) at a `MemMap` `μ` that may grow (`MemMap.Le`).

**The step relation `CodeSim3`.** From related environments (`EnvRel μ.ι`) and memories
(`MemInv μ σ s.mem`), a call-free F3 code `pre`, related to LLVM2Lean's `isp` by `CodeRel`, does
one of:

1. **ok**, at some `μ' ≥ μ`: new related environments (the scope extended by `codeSlots pre`) and
   memories, the frame shapes kept (`VFrameStep`, `LFrameStep`: an `alloca` adds a block to the
   top frame only), Vellvm's `denote_code pre` reaches its continuation at the new state for every
   `Runner`, and LLVM2Lean's block step on `isp ++ rest` is its step on `rest` at the new state;
2. **UB** on both sides;
3. **excused**: Vellvm reaches an instruction of `pre` that `ExcusedI3` excuses (at that point's
   map, Vellvm state, LLVM2Lean memory and locals), and that point is the state the instructions
   before it reach (the ok case on them). `ExcusedI3` is `MemBoundFails ∨ ExcusedRest`:
   * `MemBoundFails` (concrete, this file): an `alloca` whose Vellvm request breaks
     `RunHypF3.MemBound`: `VLive σ + n·Store_size dt > BV`
     (`LiveBound.BV = 2^21`) or an alignment above `PlaceOk.B`. It covers **D-0036** (an `alloca` of
     `2^63` bytes or more: UB in LLVM2Lean, an allocation in Vellvm), since such a request breaks the
     first bound, and **MemBound** (with it, `Mem.alloca` is not `oom` at any oracle,
     `LiveBound.alloca_ne_oom_of_V`). `RunHypF3.MemBound` makes it unreachable;
   * `ExcusedRest`: the per-D-entry disjuncts (D-0001, D-0007, D-0009, D-0021, D-0026, D-0041,
     D-0044: a store to a freed, dead or null pointer is D-0044), each with an instance and a
     mutation, and no `AccessOk` premise (instances and mutations in
     `InstrF3ExcusedExamples.lean`). D-0045 (an offset outside `[0, 2^64)`) and
     D-0008 (a write to a constant) are disjuncts too, and so is D-0050 (`VAlignFails`: Vellvm's
     explicit `align` check fails where LLVM2Lean's `alignsAt` may hold, because the two declared
     alignments differ).

   With `MemF3` (below) an `alloca` within `MemBound` is not `oom` (`alloca_ne_oom_of_V`, through
   `SizeBound` and `NoCopy`: `liveBytes m ≤ 2·VLive σ`), and one outside it is `MemBoundFails`.
   Zero-size blocks need no count of blocks: `PlaceOk` bounds the blocked candidates by the live *bytes*
   (`count_blocked`: a range of 0 bytes blocks no candidate), so `alloca {}` and `alloca i32, i32 0` add
   nothing to `liveBytes` (`LiveBoundExamples.live0_zero`).

**The lemmas.**
* `alloca_sim3`, `store_sim3`, `load_sim3'`, `gep_sim3'`, `op_sim3`: one instruction (`CodeSim3` on
  `[vi]` and `[i]`). `op_sim3` is `InstrF2.instr_sim2` at F3's operands (`atomD3`: `null`, and
  pointers inside aggregates, related at `μ.ι`). `gep_sim3'` is not an `op_sim3` case:
  LLVM2Lean's `gep` reads the block's size (`blockSize?`, `Sem/Gep.lean:140`), so it depends on
  the state.
* `instr_sim3` (`InstrF3Code.lean`): every call-free F3 instruction, by the five above.
* `prefix_sim3`: a call-free F3 code, by induction (`InstrF2.prefix_sim2`).
* `code_call_sim3`: a block's code up to its first call (`InstrF2.code_call_sim2`).

**Premises beyond F2's.**
* `hA : s.accessFree = true`: LLVM2Lean's effect check (`checkInstEffect`) is skipped
  (`execMemK`, `Spec/Block.lean:205`). `HeapReg.quiet` is always true at `Mem`; the rest
  (`!s.tagged`, every activation `readwrite`) is kept by `LFrameStep`.
* `hVf`: Vellvm's frame stack has a top frame (`.Snoc`), and `s.mem.frames ≠ []`: both hold inside
  a function body (`FramesV`, `FramesF3`).
* No `PadOf` premise: `alloca_agree_ext` never used it.
* `hM : MemF3 μ σ s.mem` instead of `MemInv`: `MemInv`, `SizeBound` and `NoCopy`
  (`Ops/LiveBound.lean`, for the `oom` bound) and `PtrFragCanon` (a separate invariant, not a `MemInv`
  field). Every `ok` step gives it back at `μ'`.
* `@main`'s `argv` array holds pointer bytes, ι-mapped (`memInv_init`). A load of those bytes as `i64`
  is **D-0020**; F3's decider excludes it (`ArgvUnused`, a clause of `InF3`), so `load_sim3` has no
  `argv` disjunct and no premise for it.
* `hA` is carried by `FramesF3`.

**Runner.** The ok and excused alternatives are for every `Runner`; the UB alternative is for every
runner with the memory-UB law (`VInstr.MemUbLaw`: a memory event whose handler raises UB is that
UB), which `load`/`store` through a dead or out-of-bounds pointer use. `MemUbLaw` is a `Prop` over
`Runner`, as `InstrFr.DrawLaw`: `ctx = mcfg_ctx F` does not imply it (`Whole/MemUbLawExamples.lean`),
and every runner the F3 glue instantiates has it (`memUbLaw_VRunner`, `MemUbLaw.exc`, `MemUbLaw.bind`).
The UB alternative also takes the intrinsic-UB law (`VInstr.IntrUbLaw`, the same shape for
`llvm.mem*`/`malloc`/`free`). F3's code has no such call, so F3's proofs ignore it;
the F4 site lemmas use it. The glue discharges it with `GlueF3.intrUbLaw_rK`/`intrUbLaw_main`, so no
premise reaches `equiv_F3`/`equiv_F4`.

Duplication: the opens are `InstrF2`'s.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf instrOkD3 opOkD3)
open Equiv.Corr (mentionsD mentionsDL instrMentionsD)
open Equiv.Ops (MemInv)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St instsB Who SemCfg CallTarget Term
  Byte)
open FVM (Orc blockStep)

set_option autoImplicit false

namespace Equiv.Sim.InstrF3

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Frame shapes -/

/-- **Vellvm's frame stack keeps its shape**: the frames below the top one are unchanged (an
`alloca` adds to the top frame). -/
def VFrameStep (σ σ' : VState) : Prop :=
  ∀ fs f, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs f →
    ∃ f', σ'.state_memory_stack.Memory_stack_frame_stack = .Snoc fs f'

/-- **LLVM2Lean's state keeps its shape**: the frames below the top one, the active functions, the
activations, the exit state, the tag flag and the `errno` object's address are unchanged
(`RelF3.FramesF3` and `accessFree` survive; in LLVM2Lean, `StG.accessFree` also reads
`addrs.errno`, llvm2lean `LLVM2Lean/IR/Sem/State.lean`). -/
def LFrameStep (s s' : St) : Prop :=
  (∃ fr fr' frs, s.mem.frames = fr :: frs ∧ s'.mem.frames = fr' :: frs) ∧
    s'.active = s.active ∧ s'.acts = s.acts ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged ∧
    s'.addrs.errno = s.addrs.errno

theorem LFrameStep.refl {s : St} (hfr : s.mem.frames ≠ []) : LFrameStep s s := by
  cases h : s.mem.frames with
  | nil => exact absurd h hfr
  | cons fr frs => exact ⟨⟨fr, fr, frs, h, h⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem LFrameStep.trans {s s1 s2 : St} (h1 : LFrameStep s s1) (h2 : LFrameStep s1 s2) :
    LFrameStep s s2 := by
  obtain ⟨⟨fr, fr1, frs, e0, e1⟩, a1, b1, c1, d1, f1⟩ := h1
  obtain ⟨⟨gr, gr1, grs, e2, e3⟩, a2, b2, c2, d2, f2⟩ := h2
  rw [e1] at e2
  obtain ⟨-, rfl⟩ := List.cons.inj e2
  exact ⟨⟨fr, gr1, _, e0, e3⟩, a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, f2.trans f1⟩

theorem LFrameStep.accessFree {s s' : St} (h : LFrameStep s s') (hA : s.accessFree = true) :
    s'.accessFree = true := by
  obtain ⟨-, -, hacts, -, htag, herr⟩ := h
  simpa [LLVM2Lean.IR.StG.accessFree, hacts, htag, herr] using hA

theorem LFrameStep.frames_ne {s s' : St} (h : LFrameStep s s') : s'.mem.frames ≠ [] := by
  obtain ⟨⟨_, _, _, -, e⟩, -⟩ := h
  rw [e]; exact List.cons_ne_nil _ _

theorem VFrameStep.trans {σ σ1 σ2 : VState} (h1 : VFrameStep σ σ1) (h2 : VFrameStep σ1 σ2) :
    VFrameStep σ σ2 := fun fs f h => by
  obtain ⟨f1, h1'⟩ := h1 fs f h
  exact h2 fs f1 h1'

/-! ## The excused instructions -/

/-- **Vellvm's addresses of the mapped blocks stay in `(0, 2^63)`** (`VAddrBound`): every mapped
allocation's Vellvm base is positive and its LLVM2Lean block ends below `2^63`, and Vellvm has no
byte at address `0`. It keeps D-0045's `gep` base inside `(0, 2^63)` (`GepExcused`'s first disjunct) and
makes a store or load through Vellvm's `null` UB (no byte at `0`: `Write_byte`'s
`read_byte_raw`). `alloca` keeps it unless `MemBoundFails`' third disjunct (Vellvm's address plus
the request reaches `2^62`) excuses it: the base is `next_key_with_alignment … ≥ 1`
(`Handlers/Memory.lean:71`) and the block is at most twice the request (`SizeBound`). The
arithmetic: with `addr + req < 2^62`, `base + k.size ≤ addr + 2·req < 2^63`
(`VAddrBound.alloca`). -/
/- Alias of `Equiv.Ops.VAddrBound` (`Ops/MemF3.lean`: RelF3 cannot import InstrF3);
`VAddrBound.pushFrame`/`.popFrame` live there. -/
abbrev VAddrBound (μ : MemMap) (σ : VState) (m : LLVM2Lean.IR.Mem) : Prop := Equiv.Ops.VAddrBound μ σ m

/-- **The memory invariant of F3's step** (module docstring): `MemInv`, the
`oom` bound's `SizeBound` and `NoCopy` (`Ops/LiveBound.lean`), `PtrFragCanon`,
`VAddrBound` and `nofrag`.

`nofrag`: **no stack byte is a pointer fragment**. F3 stores only `memTyD` values (no `ptr`), so a
stack block holds no `Byte.frag`; `load_agree_leaves`' `hnf` premise needs it, and nothing else in
`MemF3` gives it. `alloca` keeps it (the new block reads as poison, `byteAt_alloca_self`), `store` keeps
it (`encode` at a `memTyD` type, `writeBytes_noFrag`), function entry and exit keep it
(`MemF3.nofrag_pushFrame`, `MemF3.nofrag_popFrame`: no byte changes), and at the program's entry there
is no stack block. -/
/- Alias of `Equiv.Ops.MemF3` (`Ops/MemF3.lean`), with `MemF3.push`/`.pop` and
`MemF3.nofrag_pushFrame`/`.nofrag_popFrame` there; `alloca`/`charged` stay here. -/
abbrev MemF3 (μ : MemMap) (σ : VState) (m : LLVM2Lean.IR.Mem) : Prop := Equiv.Ops.MemF3 μ σ m

/-- `p` is a pointer leaf of the Vellvm value `v` (the value itself, or a field or element of it,
at any depth). -/
inductive PtrIn (p : Equiv.Bridge.VPtr) : dvalue → Prop where
  | base : PtrIn p (DVALUE_Base (DVALUE_Pointer p))
  | struct {pk : Bool} {fs : List dvalue} {v : dvalue} : v ∈ fs → PtrIn p v → PtrIn p (DVALUE_Struct pk fs)
  | array {vec : Bool} {es : List dvalue} {v : dvalue} : v ∈ es → PtrIn p v → PtrIn p (DVALUE_Array vec es)

/-- **A live stack pointer**: an allocation's pointer (`PtrRel.alloc`) whose LLVM2Lean block is an
alive, visible stack block of a frame of `m`, with no initialiser padding (`μ.pad`). -/
def LiveStackPtr (μ : MemMap) (m : LLVM2Lean.IR.Mem) (p : Equiv.Bridge.VPtr) : Prop :=
  ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
    p = (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧
    k.kind = .stack ∧ k.live = .alive ∧ k.hidden = false ∧ (∃ fr ∈ m.frames, b ∈ fr.blks) ∧
    ∀ o, μ.pad b o = false

/-- **No provenance-free pointer in LLVM2Lean's environment** (`RelF3`'s L4):
F3 has no `inttoptr`, so no value of `ρ` has a `PPtr.noprov` leaf. With `EnvRel`, a
pointer `(a, some [])` (Vellvm's `null`, or a `gep` off it) is then related only by
`PtrRel.nullBlock a`, LLVM2Lean's null block, so an access through it is UB on both sides. -/
def NoNoprov (ρ : Env) : Prop := ∀ w ∈ ρ.toList, Equiv.Whole.RelF3.valNoprov w = false

/-- **The locals' pointers are live stack pointers** (`LocalsLive`): every pointer leaf of a local of
`l` is a `LiveStackPtr`, or Vellvm's `null`, except in the local `ex`, `@main`'s `argv` parameter
(`none` in every other function). `argv` is never an address operand: `FragX.argvUnused` (D-0020)
forbids its mention, which gives the premise `hxa` of `load_sim3`/`store_sim3`/`gep_sim3`. An F3 program
writes no pointer to memory (`memTyD` has no `ptr`), so its pointers come from `alloca`,
`getelementptr`, φ and `select`, and stay in the frames of the call stack. The invariant is `R_F3`'s; it
rules out a `noprov` pointer, a pointer into a dead, hidden (D-0021), global or function (D-0041) block,
and a window with padding (D-0026, `hnopad`).

The second disjunct is `p.2 = some []` at any address (a `getelementptr` off `null` gives `(a, some [])`,
`PtrRel.nullBlock a`), and the environment `ρ` has no provenance-free pointer (`NoNoprov`), so that
pointer is LLVM2Lean's null block. -/
def LocalsLive (μ : MemMap) (m : LLVM2Lean.IR.Mem) (ex : Option local_id) (l : local_env) (ρ : Env) :
    Prop :=
  (∀ x v, Maps.lookup x l = some v → ex ≠ some x → ∀ p, PtrIn p v →
    LiveStackPtr μ m p ∨ p.2 = some []) ∧
  NoNoprov ρ

/-- The address operand `e` is not `argv` (`ex`, `LocalsLive`): from `FragX.argvUnused`. -/
def NotArgv (ex : Option local_id) (e : exp dtyp) : Prop :=
  ∀ y, ex = some y → e ≠ EXP_Ident (ID_Local y)

/-! `mentionsD`, `mentionsDL` and `instrMentionsD` are `Corr.FragmentF3`'s (one definition), so that
`FragmentF3.argvFree_of_argvUnused` concludes `ArgvFree` definitionally. -/

/-- **No instruction of `pre` uses `argv`**. It is the code-level form of
`FragX.argvUnused` (F3's clause, FragmentX.lean:610); the bridge from the latter, through
elaboration to `dtyp`, is the obligation `argvFree_of_argvUnused`, stated
on the glue side. -/
def ArgvFree (ex : Option local_id) (pre : code dtyp) : Prop :=
  ∀ y, ex = some y → pre.all (fun p => !instrMentionsD y p.1.2) = true

theorem ArgvFree.nil (ex : Option local_id) : ArgvFree ex [] := fun _ _ => rfl

theorem ArgvFree.cons {ex : Option local_id} {p : instr_id × instr dtyp} {md}
    {pre : code dtyp} (h : ArgvFree ex ((p, md) :: pre)) :
    (∀ y, ex = some y → instrMentionsD y p.2 = false) ∧ ArgvFree ex pre := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have := h y hy; simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1
  · have := h y hy; simp only [List.all_cons, Bool.and_eq_true] at this; exact this.2

/-- `NotArgv` for the operand of an instruction that does not mention `ex`. -/
theorem NotArgv.of_not_mentions {ex : Option local_id} {e : exp dtyp}
    (h : ∀ y, ex = some y → mentionsD y e = false) : NotArgv ex e := by
  intro y hy he; subst he; have := h y hy; simp [mentionsD] at this

/-- **`LiveStackPtr` is monotone** (delta 5): under an extension `μ ≤ μ'` and a memory step that
keeps every block record and keeps every frame's blocks in some frame. -/
theorem LiveStackPtr.mono {μ μ' : MemMap} {m m' : LLVM2Lean.IR.Mem} {p : Equiv.Bridge.VPtr}
    (h : LiveStackPtr μ m p) (hle : μ.Le μ')
    (hmeta : ∀ b k, m.meta? b = some k → m'.meta? b = some k)
    (hfr : ∀ fr ∈ m.frames, ∀ b ∈ fr.blks, ∃ fr' ∈ m'.frames, b ∈ fr'.blks) :
    LiveStackPtr μ' m' p := by
  obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hs, hl, hh, ⟨fr, hfr0, hbf⟩, hp⟩ := h
  exact ⟨addr, aid, b, base, k, rfl, hle.ι _ _ hb, hmeta _ _ hk, hs, hl, hh, hfr fr hfr0 b hbf,
    fun o => hle.pad ▸ hp o⟩

/-- **`LocalsLive` is monotone** in the same sense (delta 5): `store`, `load`, `gep` and the pure
operations keep it with `μ' = μ`. -/
theorem LocalsLive.mono {μ μ' : MemMap} {m m' : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} (h : LocalsLive μ m ex l ρ) (hle : μ.Le μ')
    (hmeta : ∀ b k, m.meta? b = some k → m'.meta? b = some k)
    (hfr : ∀ fr ∈ m.frames, ∀ b ∈ fr.blks, ∃ fr' ∈ m'.frames, b ∈ fr'.blks) :
    LocalsLive μ' m' ex l ρ := ⟨fun x v hx hex p hp =>
  (h.1 x v hx hex p hp).imp (fun h' => h'.mono hle hmeta hfr) id, h.2⟩

/-- **A new local whose pointer leaves are live stack pointers or `null` keeps `LocalsLive`**
(delta 5). -/
theorem LocalsLive.add {μ : MemMap} {m : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} {x : local_id} {v : dvalue} {w : Val} (h : LocalsLive μ m ex l ρ)
    (hv : ex ≠ some x → ∀ p, PtrIn p v → LiveStackPtr μ m p ∨ p.2 = some [])
    (hw : Equiv.Whole.RelF3.valNoprov w = false) :
    LocalsLive μ m ex (Maps.add x v l) (ρ.push w) := by
  refine ⟨fun y u hy hey p hp => ?_, fun u hu => ?_⟩
  · rw [Equiv.Sim.RMLaw.lookup_add] at hy
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true, Option.some.injEq] at hy; subst hy; exact hv hey p hp
    · simp only [hxy, ite_false] at hy; exact h.1 y u hy hey p hp
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact h.2 u hu
    · exact hw

/-- A step that adds no local, with `ρ` pushed a value with no provenance-free pointer (`store`). -/
theorem LocalsLive.push {μ : MemMap} {m : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} {w : Val} (h : LocalsLive μ m ex l ρ)
    (hw : Equiv.Whole.RelF3.valNoprov w = false) : LocalsLive μ m ex l (ρ.push w) := by
  refine ⟨h.1, fun u hu => ?_⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
  rcases hu with hu | rfl
  · exact h.2 u hu
  · exact hw

/-- Vellvm's element count of an `alloca` with annotations `anns` at locals `l`
(`denote_instr`, `Vellvm/Semantics/Denotation.lean:583`): `1` without `num_elements`, else the
unsigned value of the count operand (`none` for a poison count, which is UB on both sides). -/
def allocaCountV (l : local_env) (anns : List (annotation dtyp)) : Option N :=
  match Vellvm.Utils.ListUtil.find_option ann_num_elements anns with
  | none => some 1
  | some (t, e) =>
    match InstrF2.atomVal2 l (some t) e with
    | some (DVALUE_Base b) =>
      if dvalue_is_poison (DVALUE_Base b) then none else some (Z.to_N (dvalue_base_int_unsigned b))
    | _ => none

/-- **An `alloca` that breaks `RunHypF3.MemBound`**: at Vellvm's
state `σ`, the request `n × Store_size dt` would take Vellvm's live bytes
(`LiveBound.VLive`) above `LiveBound.BV`, or the alignment Vellvm's `Alloca` handler uses
(`RunHypF3.declAlign`: the `align`, else the preferred one, `Implementations/Memory.lean:212`) is
above `PlaceOk.B`, or Vellvm's address for it (`next_key_with_alignment` at that alignment) plus the
request reaches `2^62` (for `VAddrBound`). It covers D-0036
(`2^63` bytes or more) and every request for which `alloca_ne_oom_of_V` gives nothing. It is `RunHypF3.BadBound` at the instruction (same request,
same alignment), so `RunHypF3.MemBound` excludes it. `formal:` line of D-0036: `Differences/D0036.lean`
(`D0036_llvm2lean`, `prog_why`) and `Differences/Vellvm/D0036.lean` (`obs_D0036`). -/
def MemBoundFails (σ : VState) (l : local_env) : (instr_id × instr dtyp) × Equiv.Corr.VMd → Prop
  | ((.IId _, .INSTR_Alloca dt anns), _) =>
    ∃ n, allocaCountV l anns = some n ∧
      (Equiv.Ops.LiveBound.BV < Equiv.Ops.LiveBound.VLive σ +
          n.toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat ∨
        Equiv.Ops.PlaceOk.B < (Equiv.Whole.RunHypF3.declAlign dt anns).toNat ∨
        2 ^ 62 ≤ (next_key_with_alignment σ.state_memory_stack.Memory_stack_memory
            (Equiv.Whole.RunHypF3.declAlign dt anns)).toInt +
          n.toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat)
  | _ => False

/-- Vellvm's value of an F3 atom (`atomD3`): `InstrF2.atomVal2`, and `null`. -/
def atomVal3 (l : local_env) (t : Option dtyp) : exp dtyp → Option dvalue
  | EXP_Null => some (DVALUE_Base (DVALUE_Pointer Vellvm.Semantics.Interfaces.Pointer.null))
  | e => Equiv.Sim.InstrF2.atomVal2 l t e

/-- The alignment of an F3 access of `dt`: `RunHypF3.accAlign` (its `align`, else the ABI
alignment of `dt`, as LLVM2Lean's `alignOr`), the alignment `RunHypF3.BadAlign` reads, so that
`BlockExcused`'s D-0009 disjunct and `BadAlign` speak of one number. F3's `accessAnnOkD` requires an
`align`, so in F3 it is the annotation's value (Vellvm reads the first, `find_option ann_align`,
as `Corr.AlignRel`). -/
def accAlign (dt : dtyp) (anns : List (annotation dtyp)) : Nat :=
  (Equiv.Whole.RunHypF3.accAlign dt anns).toNat

/-- **An access excused at a block**: an access of `n` bytes at alignment `al` and offset `off`
(Vellvm's address minus the allocation's base) into LLVM2Lean's block `k` of the allocation `aid`
hits a recorded difference. One disjunct per D-entry; the negation is `Ops.AccessOk` with the
offset in range (`accessOk_of_not_blockExcused`):
* the offset is outside `[0, 2^64)` (D-0045, `GlueF3.AccessInRange`; F7);
* the block is dead (D-0001, D-0028);
* the block is hidden by a `tail` call (D-0021);
* the block is not aligned for `al` at every layout (D-0009; Vellvm checks its one address);
* a write to a read-only block (D-0008);
* the access ends inside LLVM2Lean's block but past Vellvm's allocation (D-0026);
* the block is a function's (D-0041);
* a zero-byte access (D-0044).

Each disjunct's D-entry and its `formal:` line in `DIFFERENCES.md`: D-0045
(`Differences/Vellvm/D0045.lean`, `obs_D0045`, `obs_D0045_b`; `Differences.D0045.not_E1`),
D-0001 (`Differences/D0001.lean`), D-0028 (`Differences/D0028.lean`), D-0021 (`Differences/Vellvm/D0021.lean`,
`obs_D0021`), D-0009 (`Differences/D0009.lean`), D-0008 (`Differences/D0008.lean`), D-0026
(`Differences/D0026.lean`), D-0041 (`Differences/Vellvm/D0041.lean`, `obs_D0041`), D-0044
(`Differences/Vellvm/D0044.lean`, `obs_D0044` … `obs_D0044_d`). -/
def BlockExcused (μ : MemMap) (aid : N) (k : LLVM2Lean.IR.BlockMeta) (off : Int) (n al : Nat)
    (write : Bool) : Prop :=
  ¬ (0 ≤ off ∧ off < 2 ^ 64) ∨
  k.live = .dead ∨
  (k.live = .alive ∧ k.hidden = true) ∨
  (k.live = .alive ∧ ¬ k.alignsAt (BitVec.ofInt 64 off) al) ∨
  (write = true ∧ k.live = .alive ∧ k.readOnly = true) ∨
  (off.toNat + n ≤ k.size ∧ μ.size aid < off.toNat + n) ∨
  k.kind = .func ∨
  n = 0

instance (μ : MemMap) (aid : N) (k : LLVM2Lean.IR.BlockMeta) (off : Int) (n al : Nat) (w : Bool) :
    Decidable (BlockExcused μ aid k off n al w) := by
  unfold BlockExcused; infer_instance

/-- **An excused access** through Vellvm's pointer `a`: an allocation's pointer (`PtrRel.alloc`)
whose block `BlockExcused` excuses, at the memories `μ`/`m`. -/
def AccessExcused (μ : MemMap) (m : LLVM2Lean.IR.Mem) (a : dvalue) (n al : Nat) (write : Bool) :
    Prop :=
  ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
    a = Equiv.Ops.vptr (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧
    BlockExcused μ aid k (addr.toInt - base.toInt) n al write

open Vellvm.Semantics.Operations.Gep (gep_steps gep_index) in
/-- **An excused `getelementptr`** (D-0007, D-0020, D-0045): a flagged `gep` (`inbounds`, `nusw` or
`nuw`) through an allocation's pointer, at indices `vs` with Vellvm's steps `steps`, where
* the allocation is not inside `(0, 2^63)` (D-0045: the premise `hbase` of
  `Ops.gep_flags_in_object`), or
* LLVM2Lean's object condition fails (`RunHypF3.gepInObject`, the condition `BadInbounds` reads,
  here at LLVM2Lean's block size `k.size`): unless every index is 0, the base offset or a partial
  sum (of the signed terms, and under `nuw` of the unsigned ones) leaves `[0, k.size]`. Under
  `inbounds` LLVM2Lean makes that poison and Vellvm does not (D-0007); under `nusw`/`nuw` alone
  LLVM2Lean's wrap check reads the block's address (D-0020).
Its negation gives the premises `hbase`/`hoff`/`hpart`/`hnuwIdx` of `Ops.gep_flags_in_object`.

**Second disjunct** (a D-0007 variant): a `gep inbounds` whose
indices are not all 0 (the same `allZero` reading as `BadInbounds`) off a pointer with empty
provenance at a nonzero address, e.g. `%r = getelementptr inbounds i8, ptr %q, i64 1` after the
flagless `%q = getelementptr i8, ptr null, i64 5`. Vellvm checks `inbounds` only at address 0
(`gep_flags_violated`) and gives the pointer `(6, some [])`; LLVM2Lean's pointer is in the null
block (`PtrRel.nullBlock`), where only all-zero indices are in bounds, so it gives poison
(`Sem/Gep.lean`, `p.blk = 0`). LangRef: poison (5 is in no allocated object). At address 0 both give
poison (`Ops.gep_inbounds_null_poison`), so the disjunct excludes it.
`formal:` lines (`DIFFERENCES.md`): D-0007 `Differences/D0007.lean` (`D0007_vellvm`,
`D0007_llvm2lean`), D-0020 `Differences/D0020.lean`, D-0045 `Differences/Vellvm/D0045.lean`
(`obs_D0045`, `obs_D0045_b`) and `Differences.D0045.not_E1`. -/
def GepExcused (μ : MemMap) (m : LLVM2Lean.IR.Mem) (fl : gep_flags) (dt : dtyp) (a : dvalue)
    (vs : List dvalue) : Prop :=
  ((fl.gep_inbounds || fl.gep_nusw || fl.gep_nuw) = true ∧
    ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta)
      (steps : List (Z × Z)),
      a = Equiv.Ops.vptr (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧
      gep_steps dt vs = .raise_ret (some steps) ∧
      (¬ (0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63) ∨
        Equiv.Whole.RunHypF3.gepInObject fl.gep_nuw (vs.all fun w => gep_index w == some 0)
          (addr.toInt - base.toInt) k.size steps = false)) ∨
  (fl.gep_inbounds = true ∧ (vs.all fun w => gep_index w == some 0) = false ∧
    ∃ (addr : Z) (steps : List (Z × Z)),
      a = Equiv.Ops.vptr (addr, some []) ∧ addr.toInt ≠ 0 ∧
      gep_steps dt vs = .raise_ret (some steps))

/-- **Vellvm's explicit alignment check fails** (D-0050, both-allowed): the access names an
`align` (Vellvm reads the first, `find_option ann_align`), its
address `a` is a pointer, and Vellvm's `assert_alignment` (`Attributes.assert_aligned_to`) rejects
it, exactly as narrow as Vellvm's check. Vellvm then raises UB while LLVM2Lean's block may still
satisfy `alignsAt`: Vellvm places an allocation at its declared alignment (`alloca {i8}` with no
`align` is 1-aligned), LLVM2Lean at the preferred alignment (8), so `load i8, ptr %p, align 8`
can fail only in Vellvm. The declared alignments themselves differ (`{i8}`: Vellvm's field maximum
1, LLVM2Lean's at least 8), which is D-0050, not D-0009 (`BlockExcused`'s D-0009 disjunct is
LLVM2Lean's check failing). `formal:` line: D-0050's (`Differences/D0050.lean`).

**Not through an empty provenance**: a pointer with provenance
`some []` (Vellvm's `null`, or a `getelementptr` off it) is in LLVM2Lean's block 0, so its access is
UB on both sides whatever Vellvm's alignment check says. That case is `CodeSim3`'s alternative 2
(`store_sim3`, `load_sim3'`), not an excuse, so the last conjunct excludes it. -/
def VAlignFails (a : dvalue) (anns : List (annotation dtyp)) : Prop :=
  ∃ (al : int_syntax) (p : Vellvm.Semantics.Interfaces.Pointer.ptr),
    Vellvm.Utils.ListUtil.find_option ann_align anns = some al ∧
    a = DVALUE_Base (DVALUE_Pointer p) ∧
    Vellvm.Semantics.Interfaces.Pointer.ptr_aligned_to p
      (Z.to_N (Vellvm.Semantics.Attributes.denote_int_syntax al)) = false ∧
    p.2 ≠ some []

/-! ### Discharge of the `ExcusedRest` disjuncts

Every disjunct widens what `equiv_F3` tolerates, so each needs a discharge in the glue:
**(a)** Vellvm fails there and LLVM2Lean does too (E1 allows UB only against UB), so the
core lemma proves alternative 2 and the disjunct can be dropped; or **(b)** a `RunHypF3` conjunct
or an `InF3` decider clause excludes it (named). Status: **proved** or **to prove** (the lemma is
named and the argument is given).

| D-entry | disjunct | kind | discharge | status |
|---|---|---|---|---|
| D-0045 | access offset `∉ [0, 2^64)` | (b) + (a) | `AccessInRange` (`BadRange`) when the address leaves `[0, 2^64 − n]`; an address in range below the base is UB on both sides (Vellvm: the byte is not `aid`'s, `MemRel.bytesV`; LLVM2Lean: offset `2^64 + off` out of the block) | **discharged**: `Equiv.Whole.RelF3Excused.access_bad` (above: `BadRange`; below the base: `BadAllocEnd`, `inAlloc` fails) (via `excusedI3_bad`) |
| D-0045 | `gep` base `∉ (0, 2^63)` | (b) | `MemBound`: Vellvm places at `next_key_with_alignment` (≥ 1, `Handlers/Memory.lean:71`) and its greatest key is at most the live bytes plus one alignment (≤ `B`) per live allocation, far below `2^63` | **discharged**: `Equiv.Whole.RelF3Excused.gep_case` (contradicts `MemF3.vab`, `VAddrBound.base`) (via `excusedI3_bad`) |
| D-0007 | `gep inbounds` fails `gepInObject` | (b) | `InboundsInObject` (`BadInbounds`, the same `gepInObject`); at Vellvm's size `le.size ≤ k.size`, so in object at `le.size` gives in object at `k.size` | **discharged**: `Equiv.Whole.RelF3Excused.gep_case` (`BadInboundsLog`, at Vellvm's `le.size ≤ k.size`: `size_le_block`, `gepInObject_mono`) (via `excusedI3_bad`) |
| D-0007 | `gep inbounds` off an empty-provenance pointer at a nonzero address (`GepExcused`'s second disjunct) | (b) | `BadInbounds` widened to that base (empty provenance, address ≠ 0, indices not all 0) | **discharged**: `Equiv.Whole.RelF3Excused.gep_case` (`BadInboundsNull`) (via `excusedI3_bad`) |
| D-0020 | `gep nusw`/`nuw` without `inbounds` fails `gepInObject` | (b) | `InboundsInObject` with `BadInbounds` widened to every flagged `gep` (`inbounds ∨ nusw ∨ nuw`, the same `gepInObject`) | **discharged**: `Equiv.Whole.RelF3Excused.gep_case` (`BadInboundsLog` at `gepFlagged`) (via `excusedI3_bad`) |
| D-0001 | the block is dead | (b) | no pointer to a dead block reaches a local in F3: no `ptr` in memory (`memTyD`), no `ptr` return (`protoX`, `hasPtr`), pointer arguments point into callers' (alive) frames | **discharged**: vacuous: `Equiv.Whole.RelF3Excused.live_logged` (`RelF3.LocalsLive` L1/L3 + `InstrF3.LocalsLive`: the block is alive) and `access_bad` (via `excusedI3_bad`) |
| D-0021 | the block is hidden | (b) | `callOkD3` allows `tail` only when the caller has no `alloca` (`ha = false`), so the hidden frame owns no block | **discharged**: vacuous: `Equiv.Whole.RelF3Excused.live_logged` (the block is not hidden) and `access_bad` (via `excusedI3_bad`) |
| D-0009 | not `alignsAt` for `accAlign` | (b) | `AlignedRun` (`BadAlign`, the same `accAlign`); the block's `k.align` is the log's `declAlign` (`alignOr t a` against `align`, else the preferred alignment, `LayoutMemTy.LayEq`) | **discharged**: `Equiv.Whole.RelF3Excused.access_bad` (`BadAlign`, `LogMatch`'s alignment clause, `StackAlignPos`) (via `excusedI3_bad`) |
| D-0050 | Vellvm's `align` check fails (`VAlignFails`) | (b) | `AlignedRun` (`BadAlign`, the same `accAlign`): if `k ∣ le.align` and `k ∣ addr − le.base` then `k ∣ addr`, since Vellvm's base is a multiple of `le.align` (`next_key_with_alignment`); a Vellvm-misaligned access is `BadAlign`. The pointer must be logged: `LocalsLive` makes it a live stack pointer, and argv's array is excluded by `NotArgv` (`FragX.argvUnused`) | **discharged**: `Equiv.Whole.GlueF3.valignFails_not_reach` (core `RunHypF3.reach_vAligned`, `ptrAligned_of_log`, log fact `RunHypF3Align.reach_logAligned`) |
| D-0008 | write to a read-only block | (b) | vacuous: `f3frD?` has no globals; every block a local points to is a stack block (`LocalsLive`), and `alloca` blocks are writable | **proved**: `accessExcused_not_ro`/`accessExcused_opd3` (`InstrF3Vacuous.lean`): at `addr_opd3`'s cases the block is `.stack`, so `readOnly = false`; also vacuous: `Equiv.Whole.RelF3Excused.live_logged` (the block is writable: `RelF3.LocalsLive` L1/L3, kept from `AllocaNew`'s `readOnly = false`) and `access_bad` (via `excusedI3_bad`) |
| D-0026 | ends within `k.size`, past `μ.size` | (b) | a new `Bad` check `BadAllocEnd` in `AccessInRange`'s family: an access into a logged allocation that ends past Vellvm's logged size `le.size` | **discharged**: `Equiv.Whole.RelF3Excused.access_bad` (`BadAllocEnd`, `RelF3.LogMatch`'s `le.size = μ.size aid`) (via `excusedI3_bad`) |
| D-0041 | the block is a function's | (b) | vacuous: `atomD3` admits no global identifier, so no function address reaches a local (`LocalsLive`) | **proved**: `accessExcused_not_func`/`accessExcused_opd3` (`InstrF3Vacuous.lean`): the block is `.stack`, not `.func`; also vacuous: `Equiv.Whole.RelF3Excused.live_logged` (the block is a stack block, so not `.func`) and `access_bad` (via `excusedI3_bad`) |
| D-0044 | zero-byte access (`{}`, `[0 x T]`) | (b) | decider: `memTyD`/`memTyX` reject zero-size `load`/`store` types (with the transfer lemma); `load {}, ptr null` is `¬ InF3` | **discharged**: vacuous: `Equiv.Whole.RelF3Excused.memTyD_storeSize_pos` (`memTyD`) and `access_bad` (via `excusedI3_bad`) |
-/

/-- **The other excused instructions** (one disjunct per D-entry, no `AccessOk` premise), at the
map `μ`, Vellvm's state, LLVM2Lean's memory
and Vellvm's locals `l`:
* a `load` or `store` of `Store_size_dtyp` bytes at `accAlign` through the F3 atom's value `a`
  (`atomVal3`) that is zero bytes (D-0044, at any pointer: freed, dead, out of bounds or `null`) or
  that `AccessExcused` excuses, or whose explicit `align` Vellvm's own check rejects
  (`VAlignFails`, D-0050);
* a `getelementptr` that `GepExcused` excuses.
No other instruction (`alloca` is `MemBoundFails`'s). Instances and mutations:
`InstrF3ExcusedExamples.lean`. -/
def ExcusedRest (μ : MemMap) (_σ : VState) (m : LLVM2Lean.IR.Mem) (l : local_env) :
    (instr_id × instr dtyp) × Equiv.Corr.VMd → Prop
  | ((_, INSTR_Load dt (_, e) anns), _) =>
      ∃ a, atomVal3 l (some Equiv.Ops.ptrT) e = some a ∧
        ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat = 0 ∨
          AccessExcused μ m a (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat
            (accAlign dt anns) false ∨
          VAlignFails a anns)
  | ((_, INSTR_Store (dt, _) (_, e) anns), _) =>
      ∃ a, atomVal3 l (some Equiv.Ops.ptrT) e = some a ∧
        ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat = 0 ∨
          AccessExcused μ m a (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat
            (accAlign dt anns) true ∨
          VAlignFails a anns)
  | ((_, INSTR_Op (OP_GetElementPtr fl dt (_, e) idxs)), _) =>
      ∃ a vs, atomVal3 l (some Equiv.Ops.ptrT) e = some a ∧
        idxs.mapM (fun (t, x) => atomVal3 l (some t) x) = some vs ∧ GepExcused μ m fl dt a vs
  | _ => False

/-- **An excused F3 instruction** (over `μ`, Vellvm's state and LLVM2Lean's memory). It is the
instruction-level instance of
`ExcusedV` (`GlueF3`): a concrete predicate whose disjuncts each name
their D-entry (`BlockExcused`, `VAlignFails`, `GepExcused`, `MemBoundFails`), not an opaque one, and
`load_sim3`/`store_sim3` carry no run-time `AccessOk` premise. Instances and mutations, citing each
D-entry's `.ll`: `InstrF3ExcusedExamples`. -/
def ExcusedI3 (μ : MemMap) (σ : VState) (m : LLVM2Lean.IR.Mem) (l : local_env)
    (vi : (instr_id × instr dtyp) × Equiv.Corr.VMd) : Prop :=
  MemBoundFails σ l vi ∨ ExcusedRest μ σ m l vi

/-- **Not excused, in range: `AccessOk`.** The negation of `BlockExcused` gives `Ops.AccessOk` at
LLVM2Lean's pointer (`PtrRel.alloc`), the offset in `[0, 2^64)` and the access nonempty: what
`load_agree_leaves` and `store_agree` consume. -/
theorem accessOk_of_not_blockExcused {μ : MemMap} {m : LLVM2Lean.IR.Mem} {aid : N}
    {b : LLVM2Lean.IR.BlockId} {addr base : Z} {k : LLVM2Lean.IR.BlockMeta} {n al : Nat} {w : Bool}
    (hk : m.meta? b = some k)
    (h : ¬ BlockExcused μ aid k (addr.toInt - base.toInt) n al w) :
    (0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64) ∧ 0 < n ∧
      Equiv.Ops.AccessOk m (Equiv.Ops.blockPtr b addr base) n al (μ.size aid) w := by
  simp only [BlockExcused, not_or] at h
  obtain ⟨hr, hd, hh, ha, hw, hs, hf, hn⟩ := h
  have hr' : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64 := Classical.not_not.mp hr
  have hoff : (BitVec.ofInt 64 (addr.toInt - base.toInt)).toNat = (addr.toInt - base.toInt).toNat := by
    rw [BitVec.toNat_ofInt]; omega
  refine ⟨hr', Nat.pos_of_ne_zero hn, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals intro k' hk'; rw [hk] at hk'; cases hk'
  · exact hd
  · intro hl; cases hh' : k.hidden
    · rfl
    · exact absurd ⟨hl, hh'⟩ hh
  · intro hl; exact Classical.not_not.mp (fun h' => ha ⟨hl, h'⟩)
  · intro hl hw'; cases hr'' : k.readOnly
    · rfl
    · exact absurd ⟨hw', hl, hr''⟩ hw
  · intro hle; simp only [hoff] at hle ⊢
    exact Nat.not_lt.mp (fun h' => hs ⟨hle, h'⟩)
  · exact hf

/-! ## The step relation -/

section Block
variable [Who]

/-- **The allocations a code step added** (for the glue's
alloca log, `RunHypF3.logAfter`/`RelF3.LogMatch`): every allocation mapped by `μ'` but not by `μ`
is the pointer of an `alloca` of `pre`, held by its local in `l'`, at its block's Vellvm base, and
its LLVM2Lean block is an alive, visible, writable stack block of the top frame of `m`, of Vellvm's
store size, whose alignment is a positive multiple of the declared one (`RunHypF3.declAlign`;
positivity is for `AlignInv`/`StackAlignPos`). -/
def AllocaNew (μ μ' : MemMap) (m : LLVM2Lean.IR.Mem) (pre : code dtyp) (l' : local_env) : Prop :=
  ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
    ∃ (x : local_id) (dt : dtyp) (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
      (k : LLVM2Lean.IR.BlockMeta),
      ((IId x, INSTR_Alloca dt anns), md) ∈ pre ∧
      Maps.lookup x l' = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) ∧
      m.meta? b = some k ∧ k.kind = .stack ∧ k.live = .alive ∧ k.hidden = false ∧
      k.readOnly = false ∧ (∃ fr ∈ m.frames.head?, b ∈ fr.blks) ∧
      μ'.size aid = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat ∧
      (Equiv.Whole.RunHypF3.declAlign dt anns).toNat ∣ k.align ∧ 0 < k.align

/-- A step that maps no new allocation has no new `alloca` to report. -/
theorem AllocaNew.refl (μ : MemMap) (m : LLVM2Lean.IR.Mem) (pre : code dtyp) (l' : local_env) :
    AllocaNew μ μ m pre l' := fun _ _ _ h h' => by rw [h] at h'; cases h'

/-- **What a code step keeps** (for `prefix_sim3`'s composition of `AllocaNew`
and for the glue's `logMatch_step3` `hmeta`): the locals that `pre` does not define, LLVM2Lean's
block records (a non-call F3 instruction frees nothing and changes no record: `alloca` adds a
fresh one, `store` writes bytes only), and the blocks of the top frame (an `alloca` adds to it);
and, for code with no `alloca`, the converse: every block of the new top frame was in the old one
(for `FramesF3`'s `TopFrameEmpty` clause: load/store/op/gep do not touch
`m.frames`). -/
def CodeKeep (m m' : LLVM2Lean.IR.Mem) (pre : code dtyp) (l l' : local_env) : Prop :=
  (∀ y, some y ∉ codeSlots pre → Maps.lookup y l' = Maps.lookup y l) ∧
  (∀ b k, m.meta? b = some k → m'.meta? b = some k) ∧
  (∀ fr ∈ m.frames.head?, ∀ b ∈ fr.blks, ∃ fr' ∈ m'.frames.head?, b ∈ fr'.blks) ∧
  ((∀ y t anns md, ((IId y, INSTR_Alloca t anns), md) ∉ pre) →
    ∀ fr' ∈ m'.frames.head?, ∀ b ∈ fr'.blks, ∃ fr ∈ m.frames.head?, b ∈ fr.blks)

theorem CodeKeep.refl (m : LLVM2Lean.IR.Mem) (pre : code dtyp) (l : local_env) :
    CodeKeep m m pre l l :=
  ⟨fun _ _ => rfl, fun _ _ h => h, fun fr h b hb => ⟨fr, h, hb⟩, fun _ fr h b hb => ⟨fr, h, hb⟩⟩

/-- A step that defines no local keeps every local. -/
theorem CodeKeep.same {m m' : LLVM2Lean.IR.Mem} {pre : code dtyp} {l : local_env}
    (hmeta : ∀ b k, m.meta? b = some k → m'.meta? b = some k)
    (hfr : ∀ fr ∈ m.frames.head?, ∀ b ∈ fr.blks, ∃ fr' ∈ m'.frames.head?, b ∈ fr'.blks)
    (hbk : ∀ fr' ∈ m'.frames.head?, ∀ b ∈ fr'.blks, ∃ fr ∈ m.frames.head?, b ∈ fr.blks) :
    CodeKeep m m' pre l l := ⟨fun _ _ => rfl, hmeta, hfr, fun _ => hbk⟩

/-- A step that defines the local `x` only. -/
theorem CodeKeep.add {m m' : LLVM2Lean.IR.Mem} {x : local_id} {v : dvalue} {l : local_env}
    {md : Equiv.Corr.VMd} {ins : instr dtyp}
    (hmeta : ∀ b k, m.meta? b = some k → m'.meta? b = some k)
    (hfr : ∀ fr ∈ m.frames.head?, ∀ b ∈ fr.blks, ∃ fr' ∈ m'.frames.head?, b ∈ fr'.blks)
    (hbk : (∀ t anns, ins ≠ INSTR_Alloca t anns) →
      ∀ fr' ∈ m'.frames.head?, ∀ b ∈ fr'.blks, ∃ fr ∈ m.frames.head?, b ∈ fr.blks) :
    CodeKeep m m' [((IId x, ins), md)] l (Maps.add x v l) := by
  refine ⟨fun y hy => ?_, hmeta, hfr, fun hna => hbk fun t anns he =>
    hna x t anns md (by rw [← he]; exact List.mem_singleton_self _)⟩
  have hxy : x ≠ y := fun h => hy (by subst h; simp [codeSlots, slotOf])
  rw [Equiv.Sim.RMLaw.lookup_add]; simp [hxy]

/-- `CodeKeep` composes along `vi :: rest`. -/
theorem CodeKeep.cons {m m1 m2 : LLVM2Lean.IR.Mem} {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd}
    {rest : code dtyp} {l l1 l2 : local_env}
    (h1 : CodeKeep m m1 [vi] l l1) (h2 : CodeKeep m1 m2 rest l1 l2) :
    CodeKeep m m2 (vi :: rest) l l2 := by
  refine ⟨fun y hy => ?_, fun b k hk => h2.2.1 b k (h1.2.1 b k hk), fun fr h b hb => ?_,
    fun hna fr h b hb => ?_⟩
  · simp only [codeSlots, List.map_cons, List.mem_cons, not_or] at hy
    rw [h2.1 y (by simpa [codeSlots] using hy.2), h1.1 y (by simp [codeSlots, hy.1])]
  · obtain ⟨fr1, h1', hb1⟩ := h1.2.2.1 fr h b hb
    exact h2.2.2.1 fr1 h1' b hb1
  · obtain ⟨fr1, h1', hb1⟩ := h2.2.2.2 (fun y t anns md hm => hna y t anns md (List.mem_cons_of_mem _ hm))
      fr h b hb
    exact h1.2.2.2 (fun y t anns md hm => hna y t anns md (by
      simp only [List.mem_singleton] at hm; rw [hm]; exact List.mem_cons_self ..)) fr1 h1' b hb1

/-- **`AllocaNew` composes** along `vi :: rest`, when `vi`'s local is not redefined by `rest`
(SSA) and `rest` keeps the records (`CodeKeep`). -/
theorem AllocaNew.cons {μ μ1 μ2 : MemMap} {m1 m2 : LLVM2Lean.IR.Mem}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {rest : code dtyp} {l1 l2 : local_env}
    (h1 : AllocaNew μ μ1 m1 [vi] l1) (h2 : AllocaNew μ1 μ2 m2 rest l2) (hle : μ1.Le μ2)
    (hK : CodeKeep m1 m2 rest l1 l2) (hs : ∀ x, vi.1.1 = IId x → some x ∉ codeSlots rest) :
    AllocaNew μ μ2 m2 (vi :: rest) l2 := by
  intro aid b base h0 h0'
  cases h1e : μ1.ι.blockOf aid with
  | none =>
    obtain ⟨x, dt, anns, md, k, hmem, hrest⟩ := h2 aid b base h1e h0'
    exact ⟨x, dt, anns, md, k, List.mem_cons_of_mem _ hmem, hrest⟩
  | some e =>
    have he := hle.ι aid e h1e
    rw [h0'] at he; cases he
    obtain ⟨x, dt, anns, md, k, hmem, hlk, hk, hks, hkl, hkh, hkr, ⟨fr, hfr, hbf⟩, hsz, hal⟩ :=
      h1 aid b base h0 h1e
    simp only [List.mem_singleton] at hmem
    subst hmem
    obtain ⟨fr', hfr', hbf'⟩ := hK.2.2.1 fr hfr b hbf
    refine ⟨x, dt, anns, md, k, List.mem_cons_self .., ?_, hK.2.1 b k hk, hks, hkl, hkh, hkr,
      ⟨fr', hfr', hbf'⟩, by rw [hle.size aid _ h1e]; exact hsz, hal⟩
    rw [hK.1 x (hs x rfl)]; exact hlk

/-- **The allocations of a code step are fresh** (for
`RelF3Walk.relLive_of_prefix`'s alloca log): the pointer an `alloca` of `pre` leaves in its local
names an allocation that `μ`, the map before the step, does not map. The converse of `AllocaNew`
(new in `μ'` gives an `alloca`). For `alloca` it is Vellvm's fresh provenance against `MemInv`'s
provenance bound (`MemInv.alloca_sb'`'s `μ.ι.blockOf aid = none`). -/
def AllocaFresh (μ : MemMap) (pre : code dtyp) (l' : local_env) : Prop :=
  ∀ (y : local_id) (t : dtyp) (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (a : Z)
    (aid : N), ((IId y, INSTR_Alloca t anns), md) ∈ pre →
    Maps.lookup y l' = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) → μ.ι.blockOf aid = none

/-- A code with no `alloca` has nothing to report. -/
theorem AllocaFresh.of_none {μ : MemMap} {pre : code dtyp} {l' : local_env}
    (h : ∀ y t anns md, ((IId y, INSTR_Alloca t anns), md) ∉ pre) : AllocaFresh μ pre l' :=
  fun y t anns md _ _ hm _ => absurd hm (h y t anns md)

/-- One instruction that is not an `alloca`. -/
theorem AllocaFresh.single {μ : MemMap} {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    {l' : local_env} (h : ∀ t anns, ins ≠ INSTR_Alloca t anns) :
    AllocaFresh μ [((id, ins), md)] l' :=
  AllocaFresh.of_none fun y t anns md' hm => by
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    exact h t anns hm.1.2.symm

/-- `AllocaFresh` composes along `vi :: rest`, when `vi`'s local is not redefined by `rest` (SSA)
and `rest` keeps the other locals (`CodeKeep`). -/
theorem AllocaFresh.cons {μ μ1 : MemMap} {m1 m2 : LLVM2Lean.IR.Mem}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {rest : code dtyp} {l1 l2 : local_env}
    (h1 : AllocaFresh μ [vi] l1) (h2 : AllocaFresh μ1 rest l2) (hle : μ.Le μ1)
    (hK : CodeKeep m1 m2 rest l1 l2) (hs : ∀ x, vi.1.1 = IId x → some x ∉ codeSlots rest) :
    AllocaFresh μ (vi :: rest) l2 := by
  intro y t anns md a aid hm hl
  rcases List.mem_cons.1 hm with he | hm'
  · subst he
    rw [hK.1 y (hs y rfl)] at hl
    exact h1 y t anns md a aid (List.mem_singleton_self _) hl
  · have h0 := h2 y t anns md a aid hm' hl
    cases hb : μ.ι.blockOf aid with
    | none => rfl
    | some e => rw [hle.ι aid e hb] at h0; cases h0

/-- **The ok case of the F3 code step** (alternative 1 of `CodeSim3`; statement gap G4 factors it
out, so that alternative 3 can state the state reached before the excused instruction): `pre`
runs to `(μ', l', ρ', σ', s')`. -/
abbrev CodeOk3 (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (μ : MemMap) (sc : Equiv.Corr.Scope) (Γ : Ctx) (ex : Option local_id) (l : local_env) (ρ : Env)
    (σ : VState) (s : St) (pre : code dtyp) (isp : List Inst)
    (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St) : Prop :=
  μ.Le μ' ∧
  EnvRel μ'.ι (sc ++ codeSlots pre) (Γ ++ (isp.map Inst.resultTy).toArray) l' ρ' ∧
  MemF3 μ' σ' s'.mem ∧ LocalsLive μ' s'.mem ex l' ρ' ∧ AllocaNew μ μ' s'.mem pre l' ∧
  AllocaFresh μ pre l' ∧
  CodeKeep s.mem s'.mem pre l l' ∧ VFrameStep σ σ' ∧ LFrameStep s s' ∧
  (∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
    st.1 = σ → locals st = l →
    TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (r.run (kv ()) (withLocals (σ', st.2) l'))) ∧
  ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
    (blockStep (instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
      (blockStep (instsB cfg m call f fn lb t ρ' rest)).run o s'

/-- **The F3 code step** (module docstring): Vellvm's call-free code `pre` and LLVM2Lean's `isp`
from environments `l`/`ρ` related at `μ.ι` in scope `sc`/`Γ`, and memories `σ`/`s`. -/
def CodeSim3 (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (μ : MemMap) (sc : Equiv.Corr.Scope) (Γ : Ctx) (ex : Option local_id) (l : local_env) (ρ : Env) (σ : VState) (s : St)
    (pre : code dtyp) (isp : List Inst) : Prop :=
  -- 1. ok, at some `μ' ≥ μ`
  (∃ (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St),
    CodeOk3 cfg m f fn lb o μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s') ∨
  -- 2. UB on both sides
  (∃ (msg : string) (why : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), MemUbLaw r → IntrUbLaw r → ∀ (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
      st.1 = σ → locals st = l → TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (raiseUB msg)) ∧
    ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s = .ret [] (.error (.ub why), s')) ∨
  -- 3. excused: Vellvm reaches an excused instruction of `pre`, at the state the instructions
  -- before it reach (statement gap G4: the ok case on `pre1`, LLVM2Lean's `isp1`)
  (∃ (pre1 post : code dtyp) (vi : (instr_id × instr dtyp) × Equiv.Corr.VMd) (isp1 isp2 : List Inst)
      (μ1 : MemMap) (l1 : local_env) (ρ1 : Env) (σ1 : VState) (s1 : St),
    pre = pre1 ++ vi :: post ∧ isp = isp1 ++ isp2 ∧ isp1.length = pre1.length ∧
    CodeOk3 cfg m f fn lb o μ sc Γ ex l ρ σ s pre1 isp1 μ1 l1 ρ1 σ1 s1 ∧
    ExcusedI3 μ1 σ1 s1.mem l1 vi ∧
    -- an excuse at the head is read at the input state (`RelF3Lock.walk_step3`'s W9)
    (pre1 = [] → μ1 = μ ∧ l1 = l ∧ ρ1 = ρ ∧ σ1 = σ ∧ s1 = s))

/-- The empty code: the ok case at the input state. -/
theorem CodeOk3.refl {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem)
    (hL : LocalsLive μ s.mem ex l ρ) (hfr : s.mem.frames ≠ []) :
    CodeOk3 cfg m f fn lb o μ sc Γ ex l ρ σ s [] [] μ l ρ σ s := by
  refine ⟨MemMap.Le.refl _, by simpa [codeSlots] using hE, hM, hL,
    AllocaNew.refl _ _ _ _, AllocaFresh.of_none (fun _ _ _ _ h => by cases h), CodeKeep.refl _ _ _,
    fun fs f h => ⟨f, h⟩, LFrameStep.refl hfr, fun r va kv st h1 h2 => ?_, fun _ _ _ => rfl⟩
  rw [denote_code_nil, bind_ret_l]
  have : withLocals (σ, st.2) l = st := by subst h1 h2; exact withLocals_locals st
  rw [this]; exact TauTo.refl _

/-- **Alternative 3's Vellvm run** (the former statement of alternative 3): Vellvm's `denote_code`
of `pre1 ++ vi :: post` reaches `vi :: post` at the state `pre1` reaches. -/
theorem CodeOk3.excused_tau {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {o : Orc} {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {pre1 post : code dtyp}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {isp1 : List Inst} {μ1 : MemMap}
    {l1 : local_env} {ρ1 : Env} {σ1 : VState} {s1 : St}
    (h : CodeOk3 cfg m f fn lb o μ sc Γ ex l ρ σ s pre1 isp1 μ1 l1 ρ1 σ1 s1)
    {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS)
    (h1 : st.1 = σ) (h2 : locals st = l) :
    TauTo (r.run (ITree.bind (denote_code (pre1 ++ vi :: post) va) kv) st)
      (r.run (ITree.bind (denote_code (vi :: post) va) kv) (withLocals (σ1, st.2) l1)) := by
  rw [denote_code_append, bind_bind]
  exact h.2.2.2.2.2.2.2.2.2.1 r va (fun _ => ITree.bind (denote_code (vi :: post) va) kv) st h1 h2

/-! ## One instruction -/

/-! ## `alloca`: helpers -/
theorem excused_here {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {isp : List Inst}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem)
    (hL : LocalsLive μ s.mem ex l ρ) (hfr : s.mem.frames ≠ []) (h : MemBoundFails σ l vi) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s [vi] isp := by
  refine .inr (.inr ⟨[], [], vi, [], isp, μ, l, ρ, σ, s, rfl, rfl, rfl, CodeOk3.refl hE hM hL hfr,
    .inl h, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)

omit [Who] in
theorem denote_instr_alloca1 (x : local_id) (dt : dtyp) (anns : List (annotation dtyp))
    (md : Equiv.Corr.VMd) (va : Option _)
    (h : Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none) :
    denote_instr (((.IId x, .INSTR_Alloca dt anns) : instr_id × instr dtyp), md) va =
      ITree.bind (alloca dt 1 (Vellvm.Semantics.Attributes.explicit_alignment anns)) (fun v => ITree.bind (lwrite x v) (fun _ => ITree.Ret ())) := by
  simp only [denote_instr, h, ITree.bind_eq, ITree.pure_eq, bind_bind]

omit [Who] in
theorem VRun_alloca1 {R O : Type} (r : Runner R O) (x : local_id) (dt : dtyp) (anns : List (annotation dtyp))
    (md : Equiv.Corr.VMd) (va : Option _) (k : Unit → CFGtop R) (st : FusedS) (σ' : VState) (v : dvalue)
    (h : Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (hr : Equiv.Ops.runMemE (handle_memoryM (Alloca dt 1 (Vellvm.Semantics.Attributes.explicit_alignment anns))) st.1 =
      .raise_ret (σ', v)) :
    TauTo (r.run (ITree.bind (denote_instr (((.IId x, .INSTR_Alloca dt anns) : instr_id × instr dtyp), md) va) k) st)
      (r.run (k ()) (withLocals (σ', st.2) (Maps.add x v (locals st)))) := by
  rw [denote_instr_alloca1 x dt anns md va h, bind_bind, alloca_eq]
  refine (Run_vis_mem r _ _ st σ' v ?_).trans ?_
  · rw [Equiv.Ops.memM_interp_eq_runMemE, hr]; rfl
  · rw [bind_bind, lwrite_eq, bind_vis]
    refine (r.write _ _ _ _).trans (.of_eq ?_)
    simp only [bind_ret_l]; rfl

open LLVM2Lean.IR (Mem alignOr Opd Const allocaStep) in
theorem blockStep_alloca1 (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func)
    (lb : Label) (tm : Term) (ρ : Env) (rest : List Inst) (o : Orc) (s : St) (t : LLVM2Lean.IR.Ty) (a : Nat)
    (hb : cfg.budget = none) (hmax : t.allocSize < Mem.maxAlloc) (q : LLVM2Lean.IR.Ptr) (m2 : Mem)
    (hal : (LLVM2Lean.IR.MemInst.charged s.mem (cfg.cost.alloca (LLVM2Lean.IR.allocaStatic lb (.const (.int 32 1))) t.allocSize)).alloca
      t.allocSize (alignOr t a) false (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) = .ok (q, m2)) :
    (blockStep (instsB cfg m call f fn lb tm ρ (.alloca t 32 (.const (.int 32 1)) a false :: rest))).run o s =
      (blockStep (instsB cfg m call f fn lb tm (ρ.push (.ptr (.val q))) rest)).run o
        (((FVM.HasTicks.bump s FVM.ChoiceKind.int).setMem
          (LLVM2Lean.IR.MemInst.charged s.mem (cfg.cost.alloca (LLVM2Lean.IR.allocaStatic lb (.const (.int 32 1))) t.allocSize))).setMem m2) := by
  simp only [instsB, LLVM2Lean.IR.stepI, FVM.blockStep_lift_bind]
  refine LLVM2Lean.IR.run_bind_ret ?_
  have hcount : ((Opd.const (.int 32 1)).eval ρ : M Val).run o s = .ret [] (.ok (.int 32 (.val 1#32)), s) := by
    simp only [Opd.eval_const, Const.eval_int]; rfl
  rw [Equiv.Ops.allocaStep_run cfg ρ _ t 32 _ a 1#32 o s hcount (by simpa using hmax)]
  have hch : s.mem.charge cfg.budget (cfg.cost.alloca (LLVM2Lean.IR.allocaStatic lb (.const (.int 32 1))) (BitVec.toNat (1#32) * t.allocSize)) =
      .ok (LLVM2Lean.IR.MemInst.charged s.mem (cfg.cost.alloca (LLVM2Lean.IR.allocaStatic lb (.const (.int 32 1))) t.allocSize)) := by
    rw [LLVMKit.MemOps.charge_ok (by intro b h; rw [hb] at h; cases h)]; simp
  dsimp only
  rw [hch]
  simp only [BitVec.toNat_ofNat, Nat.one_mod, Nat.one_mul] at hal ⊢
  rw [hal]

omit [Who] in
theorem MemF3.charged {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} (h : MemF3 μ σ m) (n : Nat) :
    MemF3 μ σ (LLVM2Lean.IR.MemInst.charged m n) where
  inv := { h.inv with
    rel := Equiv.Bridge.MemRel.congr_L h.inv.rel rfl rfl rfl
    wf := ⟨h.inv.wf.nonnull, h.inv.wf.contents, h.inv.wf.owned, h.inv.wf.unique, h.inv.wf.placed.of_blocks rfl⟩
    heapNotDead := h.inv.heapNotDead }
  sb := h.sb
  nc := h.nc
  canon := h.canon
  vab := ⟨h.vab.base, h.vab.zero⟩
  nofrag := h.nofrag
  padG := h.padG

omit [Who] in
/-- **`alloca` keeps `VAddrBound`**: the new allocation sits at Vellvm's
`next_key_with_alignment … ≥ 1` (`next_key_fresh`), its block of `allocSize ≤ 2·storeSize`
bytes ends below `2^63` when the address plus the request is below `2^62` (`MemBoundFails`' third
disjunct fails), the other mapped blocks keep their records, and no byte is added at `0`. -/
theorem VAddrBound.alloca {μ : MemMap} {σ σ' : VState} {m m' : LLVM2Lean.IR.Mem} {dt : dtyp}
    {anns : List (annotation dtyp)} {t : LLVM2Lean.IR.Ty} {al c : Nat} {q : LLVM2Lean.IR.Ptr}
    {aid : N} {addr : Z}
    (h : VAddrBound μ σ m)
    (hmapped : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    (hss : Equiv.Ops.StoreSizeAgree dt t)
    (hr : Equiv.Ops.runMemE (handle_memoryM (Alloca dt 1 (Vellvm.Semantics.Attributes.explicit_alignment anns))) σ =
      .raise_ret (σ', .DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))))
    (hL : m.alloca t.allocSize al false c = .ok (q, m'))
    (haid : μ.ι.blockOf aid = none)
    (hb : (next_key_with_alignment σ.state_memory_stack.Memory_stack_memory
        (Equiv.Whole.RunHypF3.declAlign dt anns)).toInt +
          (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat < 2 ^ 62) :
    VAddrBound (μ.extend aid q.blk addr t.storeSize) σ' m' := by
  rw [Equiv.Ops.AllocaAux.alloca_run dt 1 _ σ hv] at hr
  injection hr with hr; injection hr with hσ hv'
  injection hv' with hv'; injection hv' with hv'
  injection hv' with ha0 _
  subst hσ
  have ha : next_key_with_alignment σ.state_memory_stack.Memory_stack_memory
      (Equiv.Whole.RunHypF3.declAlign dt anns) = addr := by
    rw [← ha0]; congr 1
    unfold Equiv.Whole.RunHypF3.declAlign
    split <;> simp_all <;> rfl
  have hpos := (Equiv.Ops.next_key_fresh σ.state_memory_stack.Memory_stack_memory
    (Equiv.Whole.RunHypF3.declAlign dt anns)).1
  rw [ha] at hpos hb
  rw [ha0]
  have h2 := Equiv.Ops.LiveBound.allocSize_le_two_mul_storeSize t
  unfold Equiv.Ops.StoreSizeAgree at hss
  refine ⟨fun x b base k hx hk => ?_, ?_⟩
  · by_cases hxa : x = aid
    · subst hxa
      simp only [Equiv.Bridge.MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨-, -, k0, hk0, hks, -⟩ := LLVMKit.MemOps.alloca_new hL
      rw [hk0] at hk; cases hk
      omega
    · have hx' : μ.ι.blockOf x = some (b, base) := by
        simpa [Equiv.Bridge.MemMap.extend, hxa] using hx
      obtain ⟨k0, hk0⟩ := hmapped _ _ _ hx'
      have hne : b ≠ q.blk := fun he => by
        rw [he, (LLVM2Lean.IR.Mem.alloca_fresh hL).2.1] at hk0; cases hk0
      rw [LLVM2Lean.IR.Mem.meta?_alloca hL hne] at hk
      exact h.base x b base k hx' hk
  · rw [Equiv.Bridge.read_allocStack_out]
    · exact h.zero
    · intro j _ e
      have := congrArg Z.toInt e
      simp only [Z.toInt_ofInt] at this
      omega

omit [Who] in
/-- **`alloca` keeps `MemF3.nofrag`**: the new block's bytes read as poison
(`byteAt_alloca_self`, in a well-formed memory), and every other block keeps its record and its
bytes (`meta?_alloca`, `byteAt_alloca`). -/
theorem MemF3.nofrag_alloca {m m' : LLVM2Lean.IR.Mem} {size al c : Nat} {d : Bool}
    {q : LLVM2Lean.IR.Ptr} (hw : m.Wf)
    (h : ∀ b k, m.meta? b = some k → k.kind = .stack → ∀ o q j as, m.byteAt b o ≠ .frag q j as)
    (hL : m.alloca size al d c = .ok (q, m')) :
    ∀ b k, m'.meta? b = some k → k.kind = .stack → ∀ o p j as, m'.byteAt b o ≠ .frag p j as := by
  intro b k hk hs o p j as
  by_cases hb : b = q.blk
  · subst hb
    rw [LLVMKit.MemOps.byteAt_alloca_self hw hL]
    simp [LLVM2Lean.IR.Byte.poison]
  · rw [LLVM2Lean.IR.Mem.meta?_alloca hL hb] at hk
    rw [LLVMKit.MemOps.byteAt_alloca hL]
    exact h b k hk hs o p j as

omit [Who] in
theorem VFrameStep.alloca {σ σ' : VState} {dt : dtyp} {n : N} {al : Option N} {v : dvalue}
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    (hr : Equiv.Ops.runMemE (handle_memoryM (Alloca dt n al)) σ = .raise_ret (σ', v)) :
    VFrameStep σ σ' := by
  rw [Equiv.Ops.AllocaAux.alloca_run dt n al σ hv] at hr
  cases hr
  intro fs f h
  unfold Equiv.Bridge.VState.allocStack
  simp only
  rw [h]
  rw [show ({ Memory_stack_memory := _, Memory_stack_frame_stack := .Snoc fs f, Memory_stack_heap := _ } :
    Vellvm.Semantics.Implementations.Memory.Memory_stack) = mkMemoryStack _ (.Snoc fs f) _ from rfl,
    Equiv.Bridge.add_all_to_frame_snoc]
  exact ⟨_, rfl⟩

omit [Who] in
/-- **`alloca` keeps `LocalsLive` and adds a live stack pointer** (delta 5): the old blocks keep
their records (`meta?_alloca`), the innermost frame gains the new block (`alloca_eq_ok`), and the
new allocation's pointer is a `LiveStackPtr` at `μ.extend`: an alive, visible stack block of the top
frame with no padding (`MemF3.padG`: `μ.pad` names only existing blocks). -/
theorem LocalsLive.alloca {μ : MemMap} {m m' : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {size al c : Nat} {q : LLVM2Lean.IR.Ptr} {aid : N} {addr : Z} {n : Nat}
    {ρ : Env} (h : LocalsLive μ m ex l ρ) (hle : μ.Le (μ.extend aid q.blk addr n))
    (hpadG : ∀ b o, μ.pad b o = true → ∃ k, m.meta? b = some k ∧ k.kind ≠ .stack)
    (hL : m.alloca size al false c = .ok (q, m')) (x : local_id) :
    LocalsLive (μ.extend aid q.blk addr n) m' ex
      (Maps.add x (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))) l) (ρ.push (.ptr (.val q))) := by
  have hfresh := (LLVM2Lean.IR.Mem.alloca_fresh hL).2.1
  have hmeta : ∀ b k, m.meta? b = some k → m'.meta? b = some k := by
    intro b k hk
    have hne : b ≠ q.blk := fun he => by rw [he, hfresh] at hk; cases hk
    rw [LLVM2Lean.IR.Mem.meta?_alloca hL hne]; exact hk
  obtain ⟨fr, frs, x0, hf, -, -, -, hm'⟩ := LLVM2Lean.IR.Mem.alloca_eq_ok hL
  have hfr : ∀ fr0 ∈ m.frames, ∀ b ∈ fr0.blks, ∃ fr' ∈ m'.frames, b ∈ fr'.blks := by
    intro fr0 h0 b hb
    rw [hf] at h0
    rcases List.mem_cons.mp h0 with rfl | h0
    · exact ⟨{ fr0 with blks := m.blocks.size :: fr0.blks }, by rw [hm']; simp, List.mem_cons_of_mem _ hb⟩
    · exact ⟨fr0, by rw [hm']; simp [h0], hb⟩
  refine (h.mono hle hmeta hfr).add (fun _ p hp => .inl ?_) (by simp [Equiv.Whole.RelF3.valNoprov])
  cases hp
  obtain ⟨-, -, k, hk, -, -, hks, hkl, hkh, -⟩ := LLVMKit.MemOps.alloca_new hL
  refine ⟨addr, aid, q.blk, addr, k, rfl, by simp [Equiv.Bridge.MemMap.extend], hk, hks,
    by simpa using hkl, hkh, ?_, fun o => ?_⟩
  · have := (LLVM2Lean.IR.Mem.alloca_fresh hL).2.2.2
    cases hh : m'.frames with
    | nil => rw [hh] at this; simp at this
    | cons f0 fs0 => rw [hh] at this; exact ⟨f0, by simp, by simpa using this⟩
  · show μ.pad q.blk o = false
    cases hp : μ.pad q.blk o
    · rfl
    · obtain ⟨k0, hk0, -⟩ := hpadG _ _ hp; rw [hfresh] at hk0; cases hk0

omit [Who] in
theorem LFrameStep.alloca {s : St} {n size al c : Nat} {d : Bool} {q : LLVM2Lean.IR.Ptr} {m2 : LLVM2Lean.IR.Mem}
    (hL : (LLVM2Lean.IR.MemInst.charged s.mem n).alloca size al d c = .ok (q, m2)) :
    LFrameStep s (((FVM.HasTicks.bump s FVM.ChoiceKind.int).setMem (LLVM2Lean.IR.MemInst.charged s.mem n)).setMem m2) := by
  obtain ⟨fr, frs, x, hf, -, -, -, rfl⟩ := LLVM2Lean.IR.Mem.alloca_eq_ok hL
  refine ⟨⟨fr, _, frs, hf, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

end Block

/-! ## `op_sim3`'s pieces: pointer-free operands give an F2 operation and a pointer-free result

`op_sim3`'s case A (every operand type `ptrFreeD`): with `opdPtrOkD` on the operands
(`FragX.opdPtrOk`), F3's atoms are F2's (`atomD2_of_opd3`), so the operation is `opOkD2`
(`opOkD2_of_opOkD3`) and `InstrF2.instr_sim2` applies; its result type has no `ptr` part
(`resultTy_noPtr`), so the new local has no pointer leaf (`noPtr_of_valRel`, `LocalsLive.add`). -/

section OpF3
open Equiv.Corr
open Equiv.Bridge (TyRelList)

/-- F3's atom at a pointer-free type, with `opdPtrOkD`, is an F2 atom. -/
theorem atomD2_of_opd3 {t : dtyp} {e : exp dtyp} (ha : atomD3 e = true)
    (hp : opdPtrOkD (t, e) = true) (hf : ptrFreeD t = true) : atomD2 e = true := by
  simp only [opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hp
  rcases hp with (hp | hp) | ⟨-, hn⟩
  · revert hp hf; unfold ptrD; split <;> simp [ptrFreeD]
  · revert hp; unfold isLocalD; split <;> simp [atomD2, atomD]
  · exact atomD2_of_noPtrLeaf e ha hn

/-- `atomD2_of_opd3` for a typed atom. -/
theorem tatomD2_of_opd3 {x : dtyp × exp dtyp} (ha : tatomD3 x = true)
    (hp : opdPtrOkD x = true) (hf : ptrFreeD x.1 = true) : tatomD2 x = true := by
  obtain ⟨t, e⟩ := x
  simp only [tatomD3, tatomD2, Bool.and_eq_true] at ha ⊢
  exact ⟨tyD2_of_ptrFree t ha.1 hf, atomD2_of_opd3 ha.2 hp hf⟩

/-- A pointer type is not pointer-free. -/
theorem ptrFreeD_of_ptrD {t : dtyp} (h : ptrD t = true) : ptrFreeD t = false := by
  revert h; unfold ptrD; split <;> simp [ptrFreeD]

/-- **An F3 operation on pointer-free operands is an F2 operation.** -/
theorem opOkD2_of_opOkD3 {op : exp dtyp} (hF : opOkD3 false op = true)
    (hP : ∀ x ∈ opOpdsD op, opdPtrOkD x = true)
    (hf : ∀ x ∈ opOpdsD op, ptrFreeD x.1 = true) : opOkD2 false op = true := by
  have A : ∀ x ∈ opOpdsD op, atomD3 x.2 = true → atomD2 x.2 = true :=
    fun x h ha => atomD2_of_opd3 (t := x.1) ha (hP _ h) (hf _ h)
  have T : ∀ x ∈ opOpdsD op, tatomD3 x = true → tatomD2 x = true :=
    fun x h ha => tatomD2_of_opd3 ha (hP _ h) (hf _ h)
  unfold opOkD3 at hF; unfold opOkD2
  simp only [Bool.or_eq_true] at hF ⊢
  rcases hF with h | h
  · exact .inl h
  right
  split at h <;> simp only [opOpdsD, List.forall_mem_cons] at A T hf <;>
    simp only [Bool.and_eq_true] at h ⊢ <;> simp_all [ptrFreeD_of_ptrD]

mutual
/-- An LLVM2Lean type with no `ptr` part. -/
def tyNoPtr : LLVM2Lean.IR.Ty → Bool
  | .ptr _ => false
  | .vec _ t | .arr _ t => tyNoPtr t
  | .struct _ ts => tyNoPtrL ts
  | _ => true
def tyNoPtrL : List LLVM2Lean.IR.Ty → Bool
  | [] => true
  | t :: ts => tyNoPtr t && tyNoPtrL ts
end

mutual
/-- A `ptrFreeD` type's counterpart has no `ptr` part. -/
theorem tyNoPtr_of_ptrFree : ∀ {dt : dtyp} {t : LLVM2Lean.IR.Ty}, TyRel dt t → ptrFreeD dt = true →
    tyNoPtr t = true
  | _, _, .int _, _ | _, _, .fp _ _ _, _ => rfl
  | _, _, .byte _, h | _, _, .ptr, h | _, _, .void, h => by simp [ptrFreeD] at h
  | _, _, .struct _ _ _ hl, h => by
    simp only [ptrFreeD] at h; simp only [tyNoPtr]; exact tyNoPtrL_of_ptrFreeL hl h
  | _, _, .arr _ _ _ ht, h | _, _, .vec _ _ _ ht, h => by
    simp only [ptrFreeD] at h; simp only [tyNoPtr]; exact tyNoPtr_of_ptrFree ht h
theorem tyNoPtrL_of_ptrFreeL : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, TyRelList dts ts →
    ptrFreeDL dts = true → tyNoPtrL ts = true
  | _, _, .nil, _ => rfl
  | _, _, .cons ht hl, h => by
    simp only [ptrFreeDL, Bool.and_eq_true] at h
    simp only [tyNoPtrL, tyNoPtr_of_ptrFree ht h.1, tyNoPtrL_of_ptrFreeL hl h.2, Bool.and_self]
end

theorem tyNoPtrL_get {ts : List LLVM2Lean.IR.Ty} (h : tyNoPtrL ts = true) :
    ∀ {i : Nat} {t : LLVM2Lean.IR.Ty}, ts[i]? = some t → tyNoPtr t = true := by
  induction ts with
  | nil => intro i t h'; simp at h'
  | cons t0 ts ih =>
    simp only [tyNoPtrL, Bool.and_eq_true] at h
    intro i t h'
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h'; subst h'; exact h.1
    | succ i => simp only [List.getElem?_cons_succ] at h'; exact ih h.2 h'

/-- An `extractvalue` path into a pointer-free type ends at a pointer-free type. -/
theorem tyNoPtr_path : ∀ (is : List Nat) {t t' : LLVM2Lean.IR.Ty}, tyNoPtr t = true →
    t.path? is = some t' → tyNoPtr t' = true
  | [], t, t', h, hp => by simp only [LLVM2Lean.IR.Ty.path?, Option.some.injEq] at hp; subst hp; exact h
  | i :: is, t, t', h, hp => by
    simp only [LLVM2Lean.IR.Ty.path?] at hp
    cases hf : t.field? i with
    | none => rw [hf] at hp; cases hp
    | some ti =>
      rw [hf, Option.bind_some] at hp
      refine tyNoPtr_path is ?_ hp
      cases t with
      | struct _ fs => simp only [LLVM2Lean.IR.Ty.field?] at hf; simp only [tyNoPtr] at h; exact tyNoPtrL_get h hf
      | arr n t0 =>
        simp only [LLVM2Lean.IR.Ty.field?] at hf
        split at hf
        · cases hf; simpa [tyNoPtr] using h
        · cases hf
      | _ => simp [LLVM2Lean.IR.Ty.field?] at hf

/-- **The result type of an F2 operation on pointer-free operands has no `ptr` part.** -/
theorem resultTy_noPtr {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {op : exp dtyp} {i : LLVM2Lean.IR.Inst}
    (hI : ExpInstRel m sc op i) (hF : opOkD2 false op = true)
    (hf : ∀ x ∈ opOpdsD op, ptrFreeD x.1 = true) : tyNoPtr i.resultTy = true := by
  cases hI with
  | bin => rfl
  | vbin => rfl
  | icmp ht => simp only [LLVM2Lean.IR.Inst.resultTy, LLVM2Lean.IR.Ty.boolLike]; split <;> rfl
  | @cast conv _ dto _ _ _ _ _ _ hc h1 h2 _ =>
    simp only [LLVM2Lean.IR.Inst.resultTy]
    refine tyNoPtr_of_ptrFree h2 ?_
    simp only [opOkD2, opOkD, Bool.or_eq_true] at hF
    have hi : ∀ t, intTyD t = true → ptrFreeD t = true := by
      intro t; unfold intTyD; split <;> simp [ptrFreeD]
    have hv : ∀ t, vecIntD t = true → ptrFreeD t = true := by
      intro t; unfold vecIntD; split <;> simp [ptrFreeD]
    cases conv with
    | CONV_Pure c =>
      cases c <;> simp only [Bool.and_eq_true] at hF <;>
        first | (rcases hF with ⟨⟨_, _⟩, h⟩ | ⟨⟨_, h⟩, _⟩ <;> first | exact hi _ h | exact hv _ h)
              | simp at hF
    | _ => simp at hF
  | select h1 h2 => exact tyNoPtr_of_ptrFree h2 (by simp_all [opOpdsD])
  | freeze h1 => exact tyNoPtr_of_ptrFree h1 (by simp_all [opOpdsD])
  | @extractValue _ _ _ t _ is ht _ _ =>
    simp only [LLVM2Lean.IR.Inst.resultTy]
    have h0 := tyNoPtr_of_ptrFree ht (by simp_all [opOpdsD])
    cases hp : t.path? is with
    | none => rfl
    | some t' => exact tyNoPtr_path is h0 hp
  | insertValue h1 => exact tyNoPtr_of_ptrFree h1 (by simp_all [opOpdsD])
  | @extractElement _ _ _ _ t _ _ ht _ _ =>
    have h0 := tyNoPtr_of_ptrFree ht (by simp_all [opOpdsD])
    simp only [LLVM2Lean.IR.Inst.resultTy, LLVM2Lean.IR.Ty.vecElt]
    split
    · simpa [tyNoPtr] using h0
    · rfl
  | insertElement h1 => exact tyNoPtr_of_ptrFree h1 (by simp_all [opOpdsD])
  | @shuffleVector _ _ _ _ _ t _ _ _ ht _ _ _ =>
    have h0 := tyNoPtr_of_ptrFree ht (by simp_all [opOpdsD])
    simp only [LLVM2Lean.IR.Inst.resultTy, LLVM2Lean.IR.Ty.vecElt, tyNoPtr]
    split
    · simpa [tyNoPtr] using h0
    · rfl
  | gep => simp [opOkD2, opOkD] at hF
  | fbin | fneg | fcmp | fpext | fptrunc | fptoi | itofp | bitcastF =>
    first | rfl | simp [opOkD2, opOkD] at hF

mutual
/-- LLVM2Lean's poison value has no provenance-free pointer. -/
theorem poisonFill_noprov : ∀ t : LLVM2Lean.IR.Ty,
    Equiv.Whole.RelF3.valNoprov (LLVM2Lean.IR.Val.fill ⟨fun _ => .poison, .poison⟩ t) = false
  | .void => rfl
  | .int _ => rfl
  | .byte _ => rfl
  | .fp _ => rfl
  | .ptr _ => rfl
  | .vec n t => by
    simp only [LLVM2Lean.IR.Val.fill, Equiv.Whole.RelF3.valNoprov]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, Equiv.Whole.RelF3.valNoprov.valNoprovL, poisonFill_noprov t, ih]
  | .arr n t => by
    simp only [LLVM2Lean.IR.Val.fill, Equiv.Whole.RelF3.valNoprov]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, Equiv.Whole.RelF3.valNoprov.valNoprovL, poisonFill_noprov t, ih]
  | .struct _ ts => by
    simp only [LLVM2Lean.IR.Val.fill, Equiv.Whole.RelF3.valNoprov]; exact poisonFillList_noprov ts
theorem poisonFillList_noprov : ∀ ts : List LLVM2Lean.IR.Ty,
    Equiv.Whole.RelF3.valNoprov.valNoprovL (LLVM2Lean.IR.Val.fillList ⟨fun _ => .poison, .poison⟩ ts) = false
  | [] => rfl
  | t :: ts => by
    simp only [LLVM2Lean.IR.Val.fillList, Equiv.Whole.RelF3.valNoprov.valNoprovL, poisonFill_noprov t,
      poisonFillList_noprov ts, Bool.false_or]
end

mutual
/-- **A value at a pointer-free type has no pointer leaf** (`op_sim3`'s `LocalsLive.add`). -/
theorem noPtr_of_valRel {ι : PtrMap} : ∀ {dt : dtyp} {v : dvalue} {w : Val} {t : LLVM2Lean.IR.Ty},
    ValRel ι dt v w → TyRel dt t → tyNoPtr t = true →
    (∀ p, ¬ PtrIn p v) ∧ Equiv.Whole.RelF3.valNoprov w = false
  | _, _, _, _, .int .., _, _ | _, _, _, _, .float .., _, _ | _, _, _, _, .double .., _, _
  | _, _, _, _, .none, _, _ => ⟨fun _ h => (by cases h), rfl⟩
  | _, _, _, _, .ptr .., ht, hn => by cases ht; simp [tyNoPtr] at hn
  | _, _, _, _, .poison _ t' _, _, _ => ⟨fun _ h => (by cases h), poisonFill_noprov t'⟩
  | _, _, _, _, .struct _ _ _ _ hf, ht, hn => by
    cases ht with
    | struct _ _ ts hl =>
      simp only [tyNoPtr] at hn
      obtain ⟨h1, h2⟩ := noPtr_of_fields hf hl hn
      exact ⟨fun p hp => by cases hp with | struct hm hp' => exact h1 _ hm p hp',
        by simp only [Equiv.Whole.RelF3.valNoprov]; exact h2⟩
  | _, _, _, _, .arr _ _ _ _ _ ht0 _ he, ht, hn => by
    cases ht with
    | arr _ _ t1 ht1 =>
      simp only [tyNoPtr] at hn
      obtain ⟨h1, h2⟩ := noPtr_of_elts he ht1 hn
      exact ⟨fun p hp => by cases hp with | array hm hp' => exact h1 _ hm p hp',
        by simp only [Equiv.Whole.RelF3.valNoprov]; exact h2⟩
  | _, _, _, _, .vec _ _ _ _ _ ht0 _ he, ht, hn => by
    cases ht with
    | vec _ _ t1 ht1 =>
      simp only [tyNoPtr] at hn
      obtain ⟨h1, h2⟩ := noPtr_of_elts he ht1 hn
      exact ⟨fun p hp => by cases hp with | array hm hp' => exact h1 _ hm p hp',
        by simp only [Equiv.Whole.RelF3.valNoprov]; exact h2⟩
theorem noPtr_of_fields {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue} {ws : List Val}
    {ts : List LLVM2Lean.IR.Ty}, Equiv.Bridge.ValRelFields ι dts vs ws → TyRelList dts ts → tyNoPtrL ts = true →
    (∀ v ∈ vs, ∀ p, ¬ PtrIn p v) ∧ Equiv.Whole.RelF3.valNoprov.valNoprovL ws = false
  | _, _, _, _, .nil, _, _ => ⟨by simp, rfl⟩
  | _, _, _, _, .cons hv hr, .cons ht hl, hn => by
    simp only [tyNoPtrL, Bool.and_eq_true] at hn
    obtain ⟨a1, a2⟩ := noPtr_of_valRel hv ht hn.1
    obtain ⟨b1, b2⟩ := noPtr_of_fields hr hl hn.2
    refine ⟨fun v hv' => ?_, by simp [Equiv.Whole.RelF3.valNoprov.valNoprovL, a2, b2]⟩
    rcases List.mem_cons.mp hv' with rfl | hv'
    · exact a1
    · exact b1 v hv'
theorem noPtr_of_elts {ι : PtrMap} : ∀ {dt : dtyp} {vs : List dvalue} {ws : List Val}
    {t : LLVM2Lean.IR.Ty}, Equiv.Bridge.ValRelElts ι dt vs ws → TyRel dt t → tyNoPtr t = true →
    (∀ v ∈ vs, ∀ p, ¬ PtrIn p v) ∧ Equiv.Whole.RelF3.valNoprov.valNoprovL ws = false
  | _, _, _, _, .nil _, _, _ => ⟨by simp, rfl⟩
  | _, _, _, _, .cons hv hr, ht, hn => by
    obtain ⟨a1, a2⟩ := noPtr_of_valRel hv ht hn
    obtain ⟨b1, b2⟩ := noPtr_of_elts hr ht hn
    refine ⟨fun v hv' => ?_, by simp [Equiv.Whole.RelF3.valNoprov.valNoprovL, a2, b2]⟩
    rcases List.mem_cons.mp hv' with rfl | hv'
    · exact a1
    · exact b1 v hv'
end

end OpF3

/-! `alloca`'s types: an F3 memory type that LLVM2Lean accepts (`sized`) is one of `LayoutMemTy`'s. -/

open Equiv.Bridge (TyRelList) in
mutual
theorem byteTy_of : ∀ {dt t}, TyRel dt t → Equiv.Corr.memTyD dt = true → t.sized = true →
    Equiv.Ops.LayoutMemTy.byteTy dt = true
  | _, _, .int _, hd, _ => by simpa [Equiv.Corr.memTyD, Equiv.Ops.LayoutMemTy.byteTy] using hd
  | _, _, .vec _ _ _ h, hd, hs => by
      cases h <;> simp_all [Equiv.Corr.memTyD, Equiv.Ops.LayoutMemTy.byteTy, LLVM2Lean.IR.Ty.sized]
  | _, _, .arr _ _ _ h, hd, hs => by
      simp only [Equiv.Corr.memTyD, Equiv.Ops.LayoutMemTy.byteTy, LLVM2Lean.IR.Ty.sized] at hd hs ⊢
      exact byteTy_of h (Bool.and_eq_true _ _ ▸ hd).2 hs
  | _, _, .struct p _ _ h, hd, hs => by
      cases p
      · simp only [Equiv.Corr.memTyD, Equiv.Ops.LayoutMemTy.byteTy, LLVM2Lean.IR.Ty.sized] at hd hs ⊢
        exact byteTyL_of h (Bool.and_eq_true _ _ ▸ hd).2 hs
      · simp [Equiv.Corr.memTyD] at hd
  | _, _, .byte _, hd, _ | _, _, .ptr, hd, _ | _, _, .void, hd, _ | _, _, .fp _ _ _, hd, _ => by
      simp [Equiv.Corr.memTyD] at hd
theorem byteTyL_of : ∀ {dts ts}, TyRelList dts ts → Equiv.Corr.memTyDL dts = true →
    LLVM2Lean.IR.Ty.allSized ts = true → Equiv.Ops.LayoutMemTy.byteTyL dts = true
  | _, _, .nil, _, _ => rfl
  | _, _, .cons h hs, hd, hz => by
      simp only [Equiv.Corr.memTyDL, Equiv.Ops.LayoutMemTy.byteTyL, LLVM2Lean.IR.Ty.allSized,
        Bool.and_eq_true] at hd hz ⊢
      exact ⟨byteTy_of h hd.1 hz.1, byteTyL_of hs hd.2 hz.2⟩
end

theorem layEq_of {dt : dtyp} {t : LLVM2Lean.IR.Ty} (ht : TyRel dt t) (hd : Equiv.Corr.memTyD dt = true)
    (hs : t.sized = true) : Equiv.Ops.LayoutMemTy.LayEq dt t ∧ t.storable = true := by
  obtain ⟨t', h1, h2, -, -, h5⟩ := Equiv.Ops.LayoutMemTy.good dt (byteTy_of ht hd hs)
  obtain rfl := ht.unique (Equiv.Bridge.toTy?_eq_some_iff.mp h1)
  exact ⟨h2, h5⟩

theorem prefAlign_le : (t : LLVM2Lean.IR.Ty) → t.prefAlign ≤ max 8 t.abiAlign
  | .arr n e => by
    have h := prefAlign_le e
    have : (LLVM2Lean.IR.Ty.arr n e).abiAlign = e.abiAlign := rfl
    simp only [LLVM2Lean.IR.Ty.prefAlign, this]; exact h
  | .struct p fs => by simp [LLVM2Lean.IR.Ty.prefAlign]
  | .void | .int _ | .byte _ | .fp _ | .ptr _ | .vec _ _ => by simp only [LLVM2Lean.IR.Ty.prefAlign]; exact Nat.le_max_right _ _

/-! ### Alignment

LLVM2Lean's `alloca` default is `t.prefAlign` (Elab/Func.lean:1377), Vellvm's is `declAlign`. Under
`TyRel` on F3's memory types: `prefAlign_le_declAlign` (with `MemBound`'s `declAlign ≤ B` it gives
`alignOr ≤ B`) and `declAlign_dvd_prefAlign` (with `AlignedRun`'s `k ∣ declAlign` it gives
`alignsAt`). All alignments are powers of two (`abiAlign_pow2`). -/

theorem intAlign_pow2 (w : Nat) : (LLVM2Lean.IR.intAlign w).isPowerOfTwo := by
  unfold LLVM2Lean.IR.intAlign
  split; exact ⟨0, rfl⟩
  split; exact ⟨1, rfl⟩
  split; exact ⟨2, rfl⟩
  split; exact ⟨3, rfl⟩
  exact ⟨4, rfl⟩

theorem max_pow2 {a b : Nat} (ha : a.isPowerOfTwo) (hb : b.isPowerOfTwo) : (max a b).isPowerOfTwo := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h]; exact hb
  · rw [Nat.max_eq_left h]; exact ha

mutual
theorem abiAlign_pow2 : (t : LLVM2Lean.IR.Ty) → (LLVM2Lean.IR.Ty.layout t).align.isPowerOfTwo
  | .void => ⟨0, rfl⟩
  | .int w => intAlign_pow2 w
  | .byte w => intAlign_pow2 w
  | .fp f => by cases f <;> first | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
  | .ptr _ => ⟨3, rfl⟩
  | .vec n e => by simp only [LLVM2Lean.IR.Ty.layout]; exact Nat.isPowerOfTwo_nextPowerOfTwo _
  | .arr n e => by simp only [LLVM2Lean.IR.Ty.layout]; exact abiAlign_pow2 e
  | .struct p fs => by simp only [LLVM2Lean.IR.Ty.layout]; exact fieldsAlign_pow2 p fs 0 1 ⟨0, rfl⟩
theorem fieldsAlign_pow2 (p : Bool) : (fs : List LLVM2Lean.IR.Ty) → (off al : Nat) → al.isPowerOfTwo →
    (LLVM2Lean.IR.Ty.layoutFields p fs off al).2.isPowerOfTwo
  | [], _, _, h => h
  | t :: ts, off, al, h => by
    simp only [LLVM2Lean.IR.Ty.layoutFields]
    refine fieldsAlign_pow2 p ts _ _ (max_pow2 h ?_)
    split
    · exact ⟨0, rfl⟩
    · exact abiAlign_pow2 t
end

theorem dvd_of_pow2_le {a b : Nat} (ha : a.isPowerOfTwo) (hb : b.isPowerOfTwo) (h : a ≤ b) : a ∣ b := by
  obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp h)

/-- LLVM2Lean's ABI alignment divides its preferred one, for every `Ty`. -/
theorem abiAlign_dvd_prefAlign : (t : LLVM2Lean.IR.Ty) → t.abiAlign ∣ t.prefAlign
  | .arr n e => by
    have := abiAlign_dvd_prefAlign e
    simpa [LLVM2Lean.IR.Ty.prefAlign] using this
  | .struct p fs => by
    simp only [LLVM2Lean.IR.Ty.prefAlign]
    exact dvd_of_pow2_le (abiAlign_pow2 _) (max_pow2 ⟨3, rfl⟩ (abiAlign_pow2 _)) (Nat.le_max_right _ _)
  | .void | .int _ | .byte _ | .fp _ | .ptr _ | .vec _ _ => by simp only [LLVM2Lean.IR.Ty.prefAlign]; exact Nat.dvd_refl _

open Vellvm.Syntax.DynamicTypes in
/-- R3 (1): LLVM2Lean's default `alloca` alignment is within `max 8` of Vellvm's. -/
theorem prefAlign_le_declAlign {dt : dtyp} {t : LLVM2Lean.IR.Ty} (ht : Equiv.Bridge.TyRel dt t)
    (hd : Equiv.Corr.memTyD dt = true) (hs : t.sized = true) :
    t.prefAlign ≤ max 8 (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
      (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment dt)).toNat := by
  rw [(layEq_of ht hd hs).1.2]; exact prefAlign_le t
open Vellvm.Syntax.DynamicTypes in
/-- R3 (2): Vellvm's default `alloca` alignment divides LLVM2Lean's. -/
theorem declAlign_dvd_prefAlign {dt : dtyp} {t : LLVM2Lean.IR.Ty} (ht : Equiv.Bridge.TyRel dt t)
    (hd : Equiv.Corr.memTyD dt = true) (hs : t.sized = true) :
    (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
      (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment dt)).toNat ∣ t.prefAlign := by
  rw [(layEq_of ht hd hs).1.2]; exact abiAlign_dvd_prefAlign t
open Vellvm.Syntax.DynamicTypes in
/-- Instance (rule 6): `{i8}` has Vellvm alignment 1 and LLVM2Lean preferred
alignment 8, so the lemmas are not equalities. -/
theorem i8struct_align :
    (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment
      (.DTYPE_Struct false [.DTYPE_Base (.DTYPE_I 8)]))).toNat = 1 ∧
    (LLVM2Lean.IR.Ty.struct false [.int (positive.toNat 8)]).prefAlign = 8 := by
  have ht : Equiv.Bridge.TyRel (.DTYPE_Struct false [.DTYPE_Base (.DTYPE_I 8)])
      (.struct false [.int (positive.toNat 8)]) := .struct _ _ _ (.cons (.int 8) .nil)
  have h := (layEq_of ht (by decide) (by decide)).1.2
  rw [h]; exact ⟨by decide, by decide⟩

/-! ## Encodings of memory types carry no pointer fragments -/
section Bits
open LLVM2Lean.IR (Ty Val Byte encode encodeFields)


mutual
/-- `t` has no `ptr` and no byte type, so its encoding has data and poison bytes only. -/
def BitsTy : Ty → Prop
  | .int _ | .fp _ | .void => True
  | .vec _ t | .arr _ t => BitsTy t
  | .struct _ ts => BitsTyL ts
  | _ => False
def BitsTyL : List Ty → Prop
  | [] => True
  | t :: ts => BitsTy t ∧ BitsTyL ts
end

theorem ofRaw_bits : ∀ (k v pm : Nat), ∀ x ∈ LLVM2Lean.IR.Bytes.ofRaw k v pm, ∃ a b, x = .bits a b
  | 0, _, _, x, hx => by simp [LLVM2Lean.IR.Bytes.ofRaw] at hx
  | k + 1, v, pm, x, hx => by
    simp only [LLVM2Lean.IR.Bytes.ofRaw, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_, _, rfl⟩
    · exact ofRaw_bits k _ _ x hx

theorem poisons_bits {n : Nat} : ∀ x ∈ Byte.poisons n, ∃ a b, x = .bits a b := by
  intro x hx; rw [Equiv.Ops.mem_poisons hx]; exact ⟨_, _, rfl⟩

theorem pval_bits {w : Nat} (v : LLVM2Lean.IR.PVal w) : ∀ x ∈ v.encode, ∃ a b, x = .bits a b := by
  cases v <;> simp only [LLVM2Lean.IR.PVal.encode]
  · exact ofRaw_bits _ _ _
  · exact poisons_bits

mutual
theorem encode_bits : ∀ (t : Ty), BitsTy t → ∀ (w : Val), ∀ x ∈ encode t w, ∃ a b, x = .bits a b
  | .void, _, w, x, hx => by cases w <;> simp only [encode] at hx <;> exact poisons_bits x hx
  | .int n, _, w, x, hx => by
    cases w <;> simp only [encode] at hx <;> try exact poisons_bits x hx
    split at hx
    · exact pval_bits _ x hx
    · exact poisons_bits x hx
  | .fp f, _, w, x, hx => by
    cases w <;> simp only [encode] at hx <;> try exact poisons_bits x hx
    split at hx
    · exact pval_bits _ x hx
    · exact poisons_bits x hx
  | .vec n t, h, w, x, hx => by
    simp only [BitsTy] at h
    cases w <;> simp only [encode] at hx <;> try exact poisons_bits x hx
    split at hx
    · split at hx
      · obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hl
        exact encode_bits t h v x hxl
      · split at hx
        · exact ofRaw_bits _ _ _ x hx
        · exact poisons_bits x hx
    · exact poisons_bits x hx
  | .arr n t, h, w, x, hx => by
    simp only [BitsTy] at h
    cases w <;> simp only [encode] at hx <;> try exact poisons_bits x hx
    split at hx
    · obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hl
      rcases List.mem_append.mp hxl with hxl | hxl
      · exact encode_bits t h v x hxl
      · exact poisons_bits x hxl
    · exact poisons_bits x hx
  | .struct p ts, h, w, x, hx => by
    simp only [BitsTy] at h
    cases w <;> simp only [encode] at hx <;> try exact poisons_bits x hx
    split at hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact encodeFields_bits p ts h _ _ x hx
      · exact poisons_bits x hx
    · exact poisons_bits x hx
  | .ptr _, h, _, _, _ => by simp [BitsTy] at h
  | .byte _, h, _, _, _ => by simp [BitsTy] at h
theorem encodeFields_bits (p : Bool) : ∀ (ts : List Ty), BitsTyL ts → ∀ (vs : List Val) (off : Nat),
    ∀ x ∈ encodeFields p ts vs off, ∃ a b, x = .bits a b
  | [], _, _, _, x, hx => by simp [encodeFields] at hx
  | t :: ts, h, vs, off, x, hx => by
    simp only [BitsTyL] at h
    simp only [encodeFields, List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact poisons_bits x hx
    · exact encode_bits t h.1 _ x hx
    · exact poisons_bits x hx
    · exact encodeFields_bits p ts h.2 _ _ x hx
end

open Equiv.Corr (memTyD memTyDL) in
mutual
theorem bitsTy_of_memTyD : ∀ {dt : dtyp} {t : Ty}, TyRel dt t → memTyD dt = true → BitsTy t
  | _, _, .int _, _ => trivial
  | _, _, .arr _ _ _ h, hd => by
    simp only [memTyD] at hd; simp only [BitsTy]; exact bitsTy_of_memTyD h (Bool.and_eq_true _ _ ▸ hd).2
  | _, _, .vec _ dt _ h, hd => by
    cases h with
    | int => trivial
    | _ => simp [memTyD] at hd
  | _, _, .struct false _ _ h, hd => by
    simp only [memTyD] at hd; simp only [BitsTy]; exact bitsTyL_of_memTyDL h (Bool.and_eq_true _ _ ▸ hd).2
  | _, _, .struct true _ _ _, hd => by simp [memTyD] at hd
  | _, _, .byte _, hd | _, _, .ptr, hd | _, _, .void, hd | _, _, .fp _ _ _, hd => by simp [memTyD] at hd
theorem bitsTyL_of_memTyDL : ∀ {dts : List dtyp} {ts : List Ty}, Equiv.Bridge.TyRelList dts ts →
    memTyDL dts = true → BitsTyL ts
  | _, _, .nil, _ => trivial
  | _, _, .cons h hs, hd => by
    simp only [memTyDL, Bool.and_eq_true] at hd
    exact ⟨bitsTy_of_memTyD h hd.1, bitsTyL_of_memTyDL hs hd.2⟩
end

/-- A store at an F3 memory type writes no pointer fragment. -/
theorem encode_noFrag_of_memTyD {dt : dtyp} {t : Ty} (ht : TyRel dt t) (hd : Equiv.Corr.memTyD dt = true)
    (w : Val) : ∀ x ∈ encode t w, ∀ q j as, x ≠ .frag q j as := by
  intro x hx q j as h
  obtain ⟨a, b, rfl⟩ := encode_bits t (bitsTy_of_memTyD ht hd) w x hx
  cases h
end Bits

section Block
variable [Who]

/-- **`alloca`** (`InstRel.alloca`): `allocaStep_agree` and `MemInv.alloca`.
No stack budget (`cfg.budget = none`, `GlueF1`'s `SemCfg := {}`), so no `stackOverflow`. -/
theorem alloca_sim3 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {dt : dtyp} {anns : List (annotation dtyp)}
    {md : Equiv.Corr.VMd} {i : Inst} (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (hb : cfg.budget = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc (.IId x) (.INSTR_Alloca dt anns) md i)
    (hF : ∀ defs ha, instrOkD3 false defs ha (.IId x, .INSTR_Alloca dt anns) = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    (hM : MemF3 μ σ s.mem) {ex : Option local_id} (hL : LocalsLive μ s.mem ex l ρ)
    (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Alloca dt anns), md)] [i] := by
  -- the instruction
  cases hI with
  | alloca ht hann hcount hal => ?_
  have hok : Equiv.Corr.memTyD dt = true ∧ anns.all Equiv.Corr.allocaAnnD = true := by
    simpa [instrOkD3] using hF [] false
  have hne := Equiv.Corr.numElems_none hok.2
  rw [hne] at hcount
  cases hcount
  rename_i t a
  have hsh := (Equiv.Sim.Instr.Inst.wf_ok hw).2
  simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  obtain ⟨hsz, hpow⟩ := hsh
  obtain ⟨hlay, hst⟩ := layEq_of ht hok.1 hsz
  have hvoid : t ≠ .void := by rintro rfl; simp [LLVM2Lean.IR.Ty.sized] at hsz
  have hv := Equiv.Ops.AllocaAux.dtyp_eqb_void ht hvoid
  -- the bound
  by_cases hbad : MemBoundFails σ l ((.IId x, .INSTR_Alloca dt anns), md)
  · exact excused_here hE hM hL hfr hbad
  have hcnt : allocaCountV l anns = some 1 := by simp [allocaCountV, hne]
  simp only [MemBoundFails, hcnt, Option.some.injEq, exists_eq_left', not_or, Nat.not_lt] at hbad
  obtain ⟨hV, hAl, hKey⟩ := hbad
  have hpos : a ≠ 0 := by rintro rfl; simp [LLVM2Lean.IR.isPow2] at hpow
  -- LLVM2Lean's alignment is within `PlaceOk.B`
  have hAl' : LLVM2Lean.IR.alignOr t a ≤ Equiv.Ops.PlaceOk.B := by
    simp only [LLVM2Lean.IR.alignOr, hpos, ite_false]
    unfold Equiv.Corr.AlignRel at hal
    unfold Equiv.Whole.RunHypF3.declAlign Vellvm.Semantics.Attributes.explicit_alignment at hAl
    revert hal hAl
    cases Vellvm.Utils.ListUtil.find_option ann_align anns with
    | some y =>
      intro hal hAl
      simp only [Rocqlib.option_map, Option.getD_some, Equiv.Bridge.Num.Z_to_N_toNat,
        Vellvm.Semantics.Attributes.denote_int_syntax] at hAl
      simp only [Equiv.Corr.litInt] at hal
      omega
    | none =>
      intro hal hAl
      simp only [List.mem_singleton] at hal
      subst hal
      simp only [Rocqlib.option_map, Option.getD_none] at hAl
      rw [hlay.2] at hAl
      have := prefAlign_le t
      have hB : (8 : Nat) ≤ Equiv.Ops.PlaceOk.B := by decide
      omega
  -- the step
  have h1 : N.toNat 1 = 1 := rfl
  rw [h1, Nat.one_mul] at hV
  have hss : Equiv.Ops.StoreSizeAgree dt t := hlay.1
  have hmax : t.allocSize < LLVM2Lean.IR.Mem.maxAlloc := by
    have h2 := Equiv.Ops.LiveBound.allocSize_le_two_mul_storeSize t
    have h3 : Equiv.Ops.LiveBound.BV = 2 ^ 21 := by decide
    unfold Equiv.Ops.StoreSizeAgree at hss
    simp only [LLVM2Lean.IR.Mem.maxAlloc]
    omega
  have hMc := hM.charged (cfg.cost.alloca (LLVM2Lean.IR.allocaStatic lb (.const (.int 32 1))) t.allocSize)
  have hoom := Equiv.Ops.LiveBound.alloca_ne_oom_of_V μ σ _ hMc.inv.rel hMc.inv.wf hMc.sb hMc.nc dt t hss 1
    false (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) (by rw [h1, Nat.one_mul]; exact hV) hAl'
  have hS := Equiv.Ops.LiveBound.MemInv.alloca_sb' μ σ _ hMc.inv hMc.sb dt t ht hvoid hss 1
    (Vellvm.Semantics.Attributes.explicit_alignment anns) (LLVM2Lean.IR.alignOr t a)
    (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) hfr (by rw [h1, Nat.one_mul]; exact hmax)
    (by intro h; apply hoom; revert h; cases LLVM2Lean.IR.Mem.alloca _ _ _ _ _ <;> simp [Except.map])
  rw [h1, Nat.one_mul, Nat.one_mul] at hS
  generalize hr : Equiv.Ops.runMemE (handle_memoryM (Alloca dt 1 (Vellvm.Semantics.Attributes.explicit_alignment anns))) σ = R at hS
  generalize hLc : LLVM2Lean.IR.Mem.alloca _ t.allocSize (LLVM2Lean.IR.alignOr t a) false _ = L at hS
  cases hS with
  | ub _ _ => rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ hv] at hr; cases hr
  | oom _ => rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ hv] at hr; cases hr
  | val a' b hab =>
    obtain ⟨σ', v⟩ := a'
    obtain ⟨q, m2⟩ := b
    obtain ⟨μ', hle, hinv, hsb, hval, aid, addr, haid, hμ', hv'⟩ := hab
    have hE' := Equiv.Sim.Instr.EnvRel.push (Equiv.Sim.IotaMono.EnvRel.mono hle.ptrLe hE) hx
      Equiv.Bridge.TyRel.ptr hval
    refine .inl ⟨μ', Maps.add x v l, ρ.push (.ptr (.val q)), σ', _, hle, ?_,
      ⟨hinv, hsb, Equiv.Ops.LiveBound.NoCopy.alloca hMc.nc hLc,
        Equiv.Ops.PtrFragCanon.alloca hMc.inv.rel hMc.canon hle dt 1 _ hv hr hLc,
        hμ' ▸ VAddrBound.alloca hMc.vab hMc.inv.rel.mapped hv hss (hv' ▸ hr) hLc haid (by
          simpa [h1] using hKey),
        MemF3.nofrag_alloca hMc.inv.wf hMc.nofrag hLc, ?_⟩, ?_, ?_,
      fun y t0 an0 md0 a0 aid0 hm hl => ?_, ?_,
      VFrameStep.alloca hv hr, LFrameStep.alloca hLc, ?_, ?_⟩
    · simpa [codeSlots, slotOf, Inst.resultTy] using hE'
    · -- `padG`: `μ.pad` is unchanged and the old records stay
      intro b0 o0 hp0
      rw [hμ'] at hp0
      obtain ⟨k0, hk0, hs0⟩ := hMc.padG b0 o0 hp0
      have hne : b0 ≠ q.blk := fun he => by
        rw [he, (LLVM2Lean.IR.Mem.alloca_fresh hLc).2.1] at hk0; cases hk0
      exact ⟨k0, show m2.meta? b0 = some k0 by rw [LLVM2Lean.IR.Mem.meta?_alloca hLc hne]; exact hk0, hs0⟩
    · subst hμ' hv'
      exact LocalsLive.alloca (m := LLVM2Lean.IR.MemInst.charged s.mem _) hL hle hMc.padG hLc x
    · -- `AllocaNew`: the one new aid is this `alloca`'s
      intro aid0 b0 base0 h0 h0'
      rw [hμ'] at h0'
      by_cases ha : aid0 = aid
      · subst ha
        simp only [MemMap.extend, Option.some.injEq, Prod.mk.injEq] at h0'
        obtain ⟨rfl, rfl⟩ := h0'
        obtain ⟨-, -, ⟨ad, hk⟩, hfr'⟩ := LLVM2Lean.IR.Mem.alloca_fresh hLc
        refine ⟨x, dt, anns, md, _, List.mem_singleton_self _, ?_, hk, rfl, rfl, rfl, rfl,
          ?_, ?_, ?_, ?_⟩
        · rw [hv', Equiv.Sim.RMLaw.lookup_add]; simp
        · cases hh : m2.frames.head? with
          | none => simp [hh] at hfr'
          | some fr => exact ⟨fr, by simpa using hh, by simpa [hh] using hfr'⟩
        · rw [hμ']; simp only [MemMap.extend, ite_true]; exact hss.symm
        · show _ ∣ LLVM2Lean.IR.alignOr t a
          simp only [LLVM2Lean.IR.alignOr, hpos, ite_false]
          have e : ∀ n : Nat, n = a → n ∣ a := fun n h => h ▸ Nat.dvd_refl _
          unfold Equiv.Corr.AlignRel at hal
          unfold Equiv.Whole.RunHypF3.declAlign Vellvm.Semantics.Attributes.explicit_alignment
          revert hal
          cases Vellvm.Utils.ListUtil.find_option ann_align anns with
          | some y =>
            intro hal
            simp only [Rocqlib.option_map, Option.getD_some, Equiv.Bridge.Num.Z_to_N_toNat,
              Vellvm.Semantics.Attributes.denote_int_syntax]
            simp only [Equiv.Corr.litInt] at hal
            apply e; omega
          | none =>
            intro hal
            simp only [List.mem_singleton] at hal
            subst hal
            simp only [Rocqlib.option_map, Option.getD_none]
            exact declAlign_dvd_prefAlign ht hok.1 hsz
        · show 0 < LLVM2Lean.IR.alignOr t a
          simp only [LLVM2Lean.IR.alignOr, hpos, ite_false]; omega
      · simp only [MemMap.extend, ha, ite_false] at h0'; rw [h0] at h0'; cases h0'
    · -- `AllocaFresh`: `x` holds the fresh `aid`, unmapped by `μ` (`MemInv.alloca_sb'`)
      simp only [List.mem_singleton, Prod.mk.injEq, instr_id.IId.injEq] at hm
      obtain ⟨⟨rfl, -⟩, -⟩ := hm
      rw [hv', Equiv.Sim.RMLaw.lookup_add] at hl
      simp only [ite_true, Option.some.injEq, dvalue.DVALUE_Base.injEq,
        dvalue_base.DVALUE_Pointer.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hl
      obtain ⟨-, rfl⟩ := hl
      exact haid
    · -- `CodeKeep`: only `x` is defined; old records stay; the top frame gains the new block
      refine CodeKeep.add (fun b0 k0 hk0 => ?_) (fun fr0 h0 b0 hb0 => ?_)
        (fun hna => absurd rfl (hna dt anns))
      · have hk0' : (LLVM2Lean.IR.MemInst.charged s.mem (cfg.cost.alloca (LLVM2Lean.IR.allocaStatic lb (.const (.int 32 1))) t.allocSize)).meta? b0 = some k0 := hk0
        have hne : b0 ≠ q.blk := fun he => by
          rw [he, (LLVM2Lean.IR.Mem.alloca_fresh hLc).2.1] at hk0'; cases hk0'
        show m2.meta? b0 = some k0
        rw [LLVM2Lean.IR.Mem.meta?_alloca hLc hne]; exact hk0'
      · obtain ⟨fr, frs, x0, hf, -, -, -, hm'⟩ := LLVM2Lean.IR.Mem.alloca_eq_ok hLc
        have hf' : s.mem.frames = fr :: frs := hf
        rw [hf'] at h0; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h0
        subst h0
        exact ⟨_, by rw [hm']; rfl, List.mem_cons_of_mem _ hb0⟩
    · intro T O r va kv st hs1 hs2
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      have := VRun_alloca1 r x dt anns md va (fun _ => kv ()) st σ' v hne (by rw [hs1]; exact hr)
      rw [hs2] at this; exact this
    · intro call tm rest
      simp only [List.singleton_append]
      exact blockStep_alloca1 cfg m call f fn lb tm ρ rest o s t a hb hmax q m2 hLc

/-! ### F3 atoms in Vellvm (shared by `store_sim3` and `load_sim3`) -/

omit [Who] in
/-- Vellvm's `null` expression denotes the `null` pointer, with no event. -/
theorem denote_exp'_null (t : Option dtyp) :
    denote_exp' t EXP_Null = Ret (DVALUE_Base (DVALUE_Pointer Vellvm.Semantics.Interfaces.Pointer.null)) := by
  simp only [denote_exp', denote_exp, withCall, ITree.pure_eq, translate_ret]

omit [Who] in
/-- **An F3 atom runs to its value** (`atomVal3`): `null` by `denote_exp'_null`, every other atom by
`InstrF2.VRun_atom2`. -/
theorem VRun_atom3 {R O : Type} (r : Runner R O) (t : Option dtyp) (e : exp dtyp) (k : dvalue → CFGtop R)
    (s : FusedS) (v : dvalue) (h : atomVal3 (locals s) t e = some v) :
    TauTo (r.run (ITree.bind (denote_exp' t e) k) s) (r.run (k v) s) := by
  cases e
  case EXP_Null => cases h; rw [denote_exp'_null, bind_ret_l]; exact .refl _
  all_goals exact Equiv.Sim.InstrF2.VRun_atom2 r t _ k s v h

/-- Vellvm's `null` as the dynamic value of a pointer. -/
abbrev vnull : dvalue := Equiv.Ops.vptr Vellvm.Semantics.Interfaces.Pointer.null

/-! ### `store`'s value operand: F3 atoms at memory types are F2 atoms -/

open Equiv.Corr (memTyD memTyDL tyD2 tyD2L atomD2 atomD2L atomD3 atomD3L ConstRel ConstsRel) in
mutual
/-- A memory type of F3 (`memTyD`: no `ptr`) is a type of F2. -/
theorem memTyD_tyD2 : (t : dtyp) → memTyD t = true → tyD2 t = true
  | .DTYPE_Base b, h => by cases b <;> simp_all [memTyD, tyD2]
  | .DTYPE_Array true _ t, h => by
    cases t with
    | DTYPE_Base b => cases b <;> simp_all [memTyD, tyD2]
    | _ => simp [memTyD] at h
  | .DTYPE_Array false _ t, h => by simp only [memTyD, tyD2] at h ⊢; exact memTyD_tyD2 t (Bool.and_eq_true _ _ ▸ h).2
  | .DTYPE_Struct false ts, h => by simp only [memTyD, tyD2] at h ⊢; exact memTyDL_tyD2L ts (Bool.and_eq_true _ _ ▸ h).2
  | .DTYPE_Struct true _, h => by simp [memTyD] at h
theorem memTyDL_tyD2L : (ts : List dtyp) → memTyDL ts = true → tyD2L ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [memTyDL, tyD2L, Bool.and_eq_true] at h ⊢
    exact ⟨memTyD_tyD2 t h.1, memTyDL_tyD2L ts h.2⟩
end

open Equiv.Corr (memTyD memTyDL tyD2 tyD2L atomD2 atomD2L atomD3 atomD3L ConstRel ConstsRel) in
mutual
/-- A constant of F3 (`atomD3`) at a memory type (`memTyD`) is an F2 constant: `null` is only at
`ptr`. -/
theorem atomD2_of_constRel3 {m : Module} : ∀ {dt e c}, ConstRel m dt e c → memTyD dt = true →
    atomD3 e = true → atomD2 e = true
  | _, _, _, .int, _, _ | _, _, _, .bool, _, _ | _, _, _, .undef _, _, _
  | _, _, _, .poison _, _, _ | _, _, _, .zero _ _, _, _ => by simp [atomD2, Equiv.Corr.atomD]
  | _, _, _, .null, hd, _ => by simp [memTyD] at hd
  | _, _, _, .struct hdts hcs, hd, ha => by
      subst hdts
      simp only [memTyD, atomD3, atomD2] at hd ha ⊢; exact atomD2L_of_constsRel3 hcs (Bool.and_eq_true _ _ ▸ hd).2 ha
  | _, _, _, .packedStruct _ _, hd, _ => by simp [memTyD] at hd
  | _, _, _, .array (de := de) _ hall _ _ hcs, hd, ha
  | _, _, _, .cstring (de := de) _ hall _ hcs, hd, ha => by
      simp only [memTyD, atomD3, atomD2] at hd ha ⊢
      refine atomD2L_of_constsRel3 hcs ?_ ha
      exact memTyDL_of_all (Bool.and_eq_true _ _ ▸ hd).2 hall
  | _, _, _, .vector (de := de) _ hall _ hcs, hd, ha => by
      have hde : memTyD de = true := by
        cases de with
        | DTYPE_Base b => cases b <;> simp_all [memTyD]
        | _ => simp [memTyD] at hd
      simp only [atomD3, atomD2] at ha ⊢
      exact atomD2L_of_constsRel3 hcs (memTyDL_of_all hde hall) ha
  | _, _, _, .fp _ _, hd, _ => by simp [memTyD] at hd
  | _, _, _, .func _ _, hd, _ | _, _, _, .global _ _, hd, _ | _, _, _, .decl _ _ _, hd, _ => by
      simp [memTyD] at hd
  | _, _, _, .splat _ _ _ _, _, ha => by simp [atomD3, Equiv.Corr.atomD] at ha
theorem atomD2L_of_constsRel3 {m : Module} : ∀ {fs cs}, ConstsRel m fs cs →
    memTyDL (fs.map Prod.fst) = true → atomD3L fs = true → atomD2L fs = true
  | _, _, .nil, _, _ => rfl
  | _, _, .cons h hs, hd, ha => by
      simp only [List.map, memTyDL, atomD3L, atomD2L, Bool.and_eq_true] at hd ha ⊢
      exact ⟨⟨memTyD_tyD2 _ hd.1, atomD2_of_constRel3 h hd.1 ha.1.2⟩,
        atomD2L_of_constsRel3 hs hd.2 ha.2⟩
/-- Every element type is `de`, a memory type. -/
theorem memTyDL_of_all {de : dtyp} : ∀ {fs : List (dtyp × exp dtyp)}, memTyD de = true →
    (∀ x ∈ fs, x.1 = de) → memTyDL (fs.map Prod.fst) = true
  | [], _, _ => rfl
  | x :: fs, hd, hall => by
      simp only [List.map, memTyDL, Bool.and_eq_true]
      exact ⟨by rw [hall x (by simp)]; exact hd, memTyDL_of_all hd (fun y hy => hall y (by simp [hy]))⟩
end

/-- The value operand of an F3 `store` is an F2 atom. -/
theorem atomD2_of_opdRel3 {m : Module} {sc : Equiv.Corr.Scope} {dt : dtyp} {e : exp dtyp}
    {o : LLVM2Lean.IR.Opd} (h : Equiv.Corr.OpdRel m sc dt e o) (hd : Equiv.Corr.memTyD dt = true)
    (ha : Equiv.Corr.atomD3 e = true) : Equiv.Corr.atomD2 e = true := by
  cases h with
  | loc => rfl
  | const hK => exact atomD2_of_constRel3 hK hd ha

/-- **The address operand of an F3 access** (`store_sim3`, `load_sim3`):
an F3 atom at `ptr` that is not `argv` evaluates, on both sides, to poison, to `null`
(an address with empty provenance, LLVM2Lean's null block: `PtrRel.nullBlock`, as `NoNoprov`
rules out `noprovNil`), or to
a live stack pointer (`LocalsLive`) related by `PtrRel.alloc`. -/
theorem addr_opd3 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {mem : LLVM2Lean.IR.Mem} {e : exp dtyp} {p : LLVM2Lean.IR.Opd}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    (ha : Equiv.Corr.atomD3 e = true)
    {ex : Option local_id} (hL : LocalsLive μ mem ex l ρ) (hxa : NotArgv ex e)
    (hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok ()) :
    ∃ (a : dvalue) (w : LLVM2Lean.IR.PPtr),
      atomVal3 l (some (.DTYPE_Base .DTYPE_Pointer)) e = some a ∧
      (LLVM2Lean.IR.Opd.eval ρ p : M Val) = pure (.ptr w) ∧
      (a = .DVALUE_Base .DVALUE_Poison ∧ w = .poison ∨
       (∃ addr : Z, a = Equiv.Ops.vptr (addr, some []) ∧
         w = .val ⟨0, BitVec.ofInt 64 addr.toInt, []⟩) ∨
       ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z),
         a = Equiv.Ops.vptr (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧
         w = .val (Equiv.Ops.blockPtr b addr base) ∧ LiveStackPtr μ mem (addr, some [aid])) := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
    have htt : t' = .ptr 0 := by
      simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
      have hc' : t' = .ptr 0 ∧ (LLVM2Lean.IR.Ty.ptr 0).sized = true := by
        simpa [LLVM2Lean.IR.req] using hc
      exact hc'.1
    subst htt
    obtain rfl := TyRel.inj ht' .ptr
    have hex : ex ≠ some x := fun h => hxa x h rfl
    have hav : atomVal3 l (some (.DTYPE_Base .DTYPE_Pointer)) (.EXP_Ident (.ID_Local x)) = some dv := by
      simp [atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hl]
    cases hv with
    | ptr q w hq =>
      rcases hL.1 x _ hl hex q .base with hlive | hq0
      · have hlv := hlive
        obtain ⟨addr, aid, b, base, k, rfl, hb, -⟩ := hlive
        cases hq with
        | alloc _ _ b' base' hb' =>
          rw [hb] at hb'; cases hb'
          exact ⟨_, _, hav, LLVM2Lean.IR.Opd.eval_loc hρ,
            .inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩)⟩
      · obtain ⟨addr, pr⟩ := q
        simp only at hq0; subst hq0
        cases hq with
        | nullBlock =>
          exact ⟨_, _, hav, LLVM2Lean.IR.Opd.eval_loc hρ, .inr (.inl ⟨addr, rfl, rfl⟩)⟩
        | noprovNil _ res sole _ =>
          exfalso
          have := hL.2 _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ))
          simp [Equiv.Whole.RelF3.valNoprov] at this
    | poison _ t hty =>
      cases hty
      exact ⟨_, _, hav, LLVM2Lean.IR.Opd.eval_loc hρ, .inl ⟨rfl, rfl⟩⟩
  | const hK =>
    cases hK with
    | undef ht =>
      cases ht
      exact ⟨_, _, by simp [atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, poison_of_dtyp, dtyp_is_empty],
        by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl, .inl ⟨rfl, rfl⟩⟩
    | poison ht =>
      cases ht
      exact ⟨_, _, by simp [atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, poison_of_dtyp, dtyp_is_empty],
        by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl, .inl ⟨rfl, rfl⟩⟩
    | zero ht hz =>
      cases ht
      cases hz with
      | zero =>
        exact ⟨_, _, by
          simp only [atomVal3, Equiv.Sim.InstrF2.atomVal2]
          rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
          simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl,
          by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl, .inr (.inl ⟨0, rfl, rfl⟩)⟩
      | null =>
        exact ⟨_, _, by
          simp only [atomVal3, Equiv.Sim.InstrF2.atomVal2]
          rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
          simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl,
          by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl, .inr (.inl ⟨0, rfl, rfl⟩)⟩
    | null =>
      exact ⟨_, _, rfl, by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl,
        .inr (.inl ⟨0, rfl, rfl⟩)⟩
    | func => simp [Equiv.Corr.atomD3, Equiv.Corr.atomD] at ha
    | global => simp [Equiv.Corr.atomD3, Equiv.Corr.atomD] at ha
    | decl => simp [Equiv.Corr.atomD3, Equiv.Corr.atomD] at ha


omit [Who] in
theorem ptrIn_vptr {p q : Equiv.Bridge.VPtr} (h : PtrIn p (Equiv.Ops.vptr q)) : p = q := by
  cases h; rfl

/-- **Operands, F3**: an F3 atom that passes `opdPtrOkD`, not `argv`, has related values, whose
Vellvm pointer leaves are live stack pointers or `null` and whose LLVM2Lean value has no
provenance-free pointer. -/
theorem opd_sim3 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {mem : LLVM2Lean.IR.Mem} {dt : dtyp} {e : exp dtyp} {o : LLVM2Lean.IR.Opd} {t : LLVM2Lean.IR.Ty}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc dt e o)
    (ha : Equiv.Corr.tatomD3 (dt, e) = true) (hp : Equiv.Corr.opdPtrOkD (dt, e) = true)
    (ht : TyRel dt t) (hc : LLVM2Lean.IR.Opd.check m Γ o t = .ok ())
    {ex : Option local_id} (hL : LocalsLive μ mem ex l ρ) (hxa : NotArgv ex e) :
    ∃ (dv : dvalue) (w : Val), atomVal3 l (some dt) e = some dv ∧
      (LLVM2Lean.IR.Opd.eval ρ o : M Val) = pure w ∧ ValRel μ.ι dt dv w ∧
      (∀ p, PtrIn p dv → LiveStackPtr μ mem p ∨ p.2 = some []) ∧
      Equiv.Whole.RelF3.valNoprov w = false := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
    have htt : t' = t := by
      simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
      have hc' : t' = t ∧ t.sized = true := by simpa [LLVM2Lean.IR.req] using hc
      exact hc'.1
    subst htt
    obtain rfl := TyRel.inj ht' ht
    have hex : ex ≠ some x := fun h => hxa x h rfl
    exact ⟨dv, w, by simp [atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hl],
      LLVM2Lean.IR.Opd.eval_loc hρ, hv, fun p hp => hL.1 x dv hl hex p hp,
      hL.2 _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ))⟩
  | const hK =>
    simp only [Equiv.Corr.opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hp
    rcases hp with (hp | hp) | ⟨hpf, hnl⟩
    · obtain rfl : dt = .DTYPE_Base .DTYPE_Pointer := by
        unfold Equiv.Corr.ptrD at hp; split at hp <;> simp_all
      cases ht
      have ha' : Equiv.Corr.atomD3 e = true := by
        simp only [Equiv.Corr.tatomD3, Bool.and_eq_true] at ha; exact ha.2
      obtain ⟨a, w, hav, hev, halt⟩ := addr_opd3 hE (.const hK) ha' hL hxa hc
      refine ⟨a, .ptr w, hav, hev, ?_⟩
      rcases halt with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩
      · exact ⟨ValRel.poison _ (.ptr 0) rfl, fun _ h => (by cases h), rfl⟩
      · exact ⟨.ptr _ _ (.nullBlock addr), fun p h => .inr (by cases h; rfl), rfl⟩
      · exact ⟨.ptr _ _ (.alloc addr aid b base hb), fun p h => .inl (by cases h; exact hlv), rfl⟩
    · cases hK <;> simp [Equiv.Corr.isLocalD] at hp
    · have hty : Equiv.Corr.tyD2 dt = true := by
        simp only [Equiv.Corr.tatomD3, Bool.and_eq_true] at ha
        exact Equiv.Corr.tyD2_of_ptrFree _ ha.1 hpf
      have ha2 : Equiv.Corr.atomD2 e = true := by
        simp only [Equiv.Corr.tatomD3, Bool.and_eq_true] at ha
        exact Equiv.Corr.atomD2_of_noPtrLeaf _ ha.2 hnl
      obtain ⟨dv, w, h1, h2, h3⟩ :=
        Equiv.Sim.InstrF2.const_sim2 (H := LLVM2Lean.IR.Mem) (ι := μ.ι) (l := l) hK ha2 hty
      obtain ⟨hn1, hn2⟩ := noPtr_of_valRel h3 ht (tyNoPtr_of_ptrFree ht hpf)
      have hav : atomVal3 l (some dt) e = some dv := by
        cases e <;> first | exact h1 | simp [Equiv.Corr.noPtrLeafD] at hnl
      exact ⟨dv, w, hav, by simpa [LLVM2Lean.IR.Opd.eval] using h2, h3,
        fun p hp => (hn1 p hp).elim, hn2⟩

/-! ## `store`: Vellvm's step -/
omit [Who] in
theorem store_eq (t : dtyp) (a v : dvalue) : (store t a v : CFGtop Unit) = Vis (memE (Store t a v)) Ret := rfl

/-- Vellvm's message for a misaligned `store` at the metadata `md`. -/
def storeAlignMsg (md : List (metadata dtyp)) : string :=
  set_loc (Vellvm.Syntax.AstLib.get_file_info md) ++ Vellvm.Syntax.AstLib.location_error_string md ++
    string% ": Store with overestimated alignment."

def storePoisonMsg (md : List (metadata dtyp)) : string :=
  set_loc (Vellvm.Syntax.AstLib.get_file_info md) ++ Vellvm.Syntax.AstLib.location_error_string md ++
    string% ": Store to poisoned address."

/-- `store`'s memory step in Vellvm (`Denotation.lean:624`): UB at a poison address. -/
def storeV (md : List (metadata dtyp)) (dt : dtyp) (a w : dvalue) : CFGtop Unit :=
  match a with
  | DVALUE_Base DVALUE_Poison => raiseUB (storePoisonMsg md)
  | _ => store dt a w

omit [Who] in
theorem storeV_ne (md : List (metadata dtyp)) (dt : dtyp) (a w : dvalue) (h : a ≠ DVALUE_Base DVALUE_Poison) :
    storeV md dt a w = store dt a w := by
  unfold storeV; split
  · exact absurd rfl h
  · rfl

omit [Who] in
theorem denote_instr_store (n : int_ast) (dt : dtyp) (v e : exp dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option _) :
    denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va =
      ITree.bind (denote_exp' (some dt) v) (fun w =>
      ITree.bind (denote_exp' (some (.DTYPE_Base .DTYPE_Pointer)) e) (fun a =>
        ITree.bind (EOU_to_itree (Vellvm.Semantics.Attributes.assert_alignment a anns (storeAlignMsg md))) (fun _ =>
        ITree.bind (storeV md dt a w) (fun _ => Ret ())))) := by
  simp only [denote_instr, ITree.bind_eq, ITree.pure_eq]
  congr 1; funext w; congr 1; funext a; congr 1; funext _
  cases a <;> try rfl
  rename_i b; cases b <;> rfl

omit [Who] in
theorem VRun_store_pre {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (v e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (w a : dvalue)
    (hv : atomVal3 (locals s) (some dt) v = some w)
    (ha : atomVal3 (locals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a) :
    TauTo (r.run (ITree.bind (denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va) k) s)
      (r.run (ITree.bind (EOU_to_itree (Vellvm.Semantics.Attributes.assert_alignment a anns (storeAlignMsg md)))
        (fun _ => ITree.bind (storeV md dt a w) (fun _ => k ()))) s) := by
  rw [denote_instr_store n dt v e anns md va, bind_bind]
  refine (VRun_atom3 r _ v _ s w hv).trans ?_
  rw [bind_bind]
  refine (VRun_atom3 r _ e _ s a ha).trans (.of_eq ?_)
  simp only [bind_bind, bind_ret_l]

omit [Who] in
theorem VRun_store_ok {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (v e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (w a : dvalue) (σ' : state)
    (hv : atomVal3 (locals s) (some dt) v = some w)
    (ha : atomVal3 (locals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a)
    (hnp : a ≠ DVALUE_Base DVALUE_Poison)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (storeAlignMsg md) = raise_ret ())
    (hm : Equiv.Ops.runMemE (handle_memoryM (Store dt a w)) s.1 = .raise_ret (σ', ())) :
    TauTo (r.run (ITree.bind (denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va) k) s)
      (r.run (k ()) (σ', s.2)) := by
  refine (VRun_store_pre r n dt v e anns md va k s w a hv ha).trans ?_
  rw [hal, VRun_EOU_ret]
  rw [storeV_ne md dt a w hnp, store_eq]
  exact Run_vis_mem r _ _ s σ' () (by rw [Equiv.Ops.memM_interp_eq_runMemE, hm]; rfl)

omit [Who] in
theorem VRun_store_ub {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (v e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (w a : dvalue) (msg : string)
    (hv : atomVal3 (locals s) (some dt) v = some w)
    (ha : atomVal3 (locals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a)
    (hnp : a ≠ DVALUE_Base DVALUE_Poison)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (storeAlignMsg md) = raise_ret ())
    (hm : Equiv.Ops.runMemE (handle_memoryM (Store dt a w)) s.1 = .raise_ub msg) (hU : MemUbLaw r) :
    TauTo (r.run (ITree.bind (denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va) k) s)
      (raiseUB msg) := by
  refine (VRun_store_pre r n dt v e anns md va k s w a hv ha).trans ?_
  rw [hal, VRun_EOU_ret]
  rw [storeV_ne md dt a w hnp, store_eq, bind_vis]
  exact hU _ _ s msg (by rw [Equiv.Ops.memM_interp_eq_runMemE, hm]; rfl)

omit [Who] in
theorem VRun_store_poison {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (v e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (w : dvalue)
    (hv : atomVal3 (locals s) (some dt) v = some w)
    (ha : atomVal3 (locals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some (DVALUE_Base DVALUE_Poison)) :
    TauTo (r.run (ITree.bind (denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va) k) s)
      (raiseUB (storePoisonMsg md)) := by
  refine (VRun_store_pre r n dt v e anns md va k s w _ hv ha).trans ?_
  have : Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base DVALUE_Poison) anns (storeAlignMsg md) =
      raise_ret () := by
    simp only [Vellvm.Semantics.Attributes.assert_alignment, Vellvm.Semantics.Attributes.assert_aligned_to]
    rfl
  rw [this, VRun_EOU_ret, show storeV md dt (DVALUE_Base DVALUE_Poison) w = raiseUB (storePoisonMsg md) from rfl]
  have : (ITree.bind (raiseUB (storePoisonMsg md)) (fun _ => k ()) : CFGtop R) = raiseUB (storePoisonMsg md) :=
    bind_void (Y := Unit) _ _
  rw [this, r.ub]; exact .refl _

omit [Who] in
theorem VRun_store_misaligned {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (v e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (w a : dvalue) (msg : string)
    (hv : atomVal3 (locals s) (some dt) v = some w)
    (ha : atomVal3 (locals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (storeAlignMsg md) = raise_ub msg) :
    TauTo (r.run (ITree.bind (denote_instr ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va) k) s)
      (raiseUB msg) := by
  refine (VRun_store_pre r n dt v e anns md va k s w a hv ha).trans ?_
  rw [hal, VRun_EOU_ub]; exact .refl _

/-! ## `store`: LLVM2Lean's step -/

section LStore
open LLVM2Lean.IR

omit [Who] in
theorem resolveR_id (pp : PPtr) (n al : Nat)
    (h : pp = .poison ∨ (∃ q, pp = .val q) ∨ ∃ res sole, pp = .noprov 0 res sole) :
    (pp.resolveR n al : M (PPtr × Nat)) = pure (pp, al) := by
  rcases h with rfl | ⟨q, rfl⟩ | ⟨res, sole, rfl⟩
  · rfl
  · rfl
  · cases res <;> simp [PPtr.resolveR, Mem.noprovAccess]

theorem exec_store_eq (ρ : Env) (t : Ty) (v p : Opd) (a : Nat) (pp : PPtr) (w : Val) (fp : FpCfg)
    (tgt : Target)
    (hv : (v.eval ρ : M Val) = pure w) (hp : (p.eval ρ : M Val) = pure (.ptr pp))
    (hpp : pp = .poison ∨ (∃ q, pp = .val q) ∨ ∃ res sole, pp = .noprov 0 res sole) :
    (Inst.exec ρ (.store t v p a false none {}) [] fp {} tgt : M Val) =
      (fun _ => Val.unit) <$> memWrite fun mm => mm.store t pp w (alignOr t a) := by
  simp only [Inst.exec, hv, hp, pure_bind, Val.asPtr]
  rw [resolveR_id pp _ _ hpp]
  simp [LHeap.access]
theorem run_checkStore_free (ρ : Env) (t : Ty) (v p : Opd) (a : Nat) (o : Orc) (s : St)
    (hA : s.accessFree = true) :
    (checkInstEffect ρ (.store t v p a false none {}) : M _).run o s = .ret [] (.ok ([], none), s) := by
  simp only [checkInstEffect]
  rw [run_bind_ret (run_get o s)]
  simp [hA]

theorem blockStep_store (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func) (lb : Label)
    (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (v p : Opd) (a : Nat) (pp : PPtr) (w : Val) (o : Orc) (s : St)
    (hA : s.accessFree = true) (hv : (v.eval ρ : M Val) = pure w) (hp : (p.eval ρ : M Val) = pure (.ptr pp))
    (hpp : pp = .poison ∨ (∃ q, pp = .val q) ∨ ∃ res sole, pp = .noprov 0 res sole) (m' : Mem)
    (hst : s.mem.store t pp w (alignOr t a) = .ok m') :
    (blockStep (instsB cfg m call f fn lb tm ρ (.store t v p a false none {} :: rest))).run o s =
      (blockStep (instsB cfg m call f fn lb tm (ρ.push .unit) rest)).run o (s.setMem m') := by
  simp only [instsB, stepI, execMemK, FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_checkStore_free ρ t v p a o s hA)]
  dsimp only
  rw [exec_store_eq ρ t v p a pp w cfg.fp m.target hv hp hpp, map_eq_pure_bind, bind_assoc,
    run_bind_ret (by rw [run_memWrite, hst])]
  simp [poisonInits, nosyncLate, Inst.syncAtomic?]

theorem blockStep_store_err (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func) (lb : Label)
    (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (v p : Opd) (a : Nat) (pp : PPtr) (w : Val) (o : Orc) (s : St)
    (hA : s.accessFree = true) (hv : (v.eval ρ : M Val) = pure w) (hp : (p.eval ρ : M Val) = pure (.ptr pp))
    (hpp : pp = .poison ∨ (∃ q, pp = .val q) ∨ ∃ res sole, pp = .noprov 0 res sole) (e : Outcome)
    (hst : s.mem.store t pp w (alignOr t a) = .error e) :
    (blockStep (instsB cfg m call f fn lb tm ρ (.store t v p a false none {} :: rest))).run o s =
      .ret [] (.error e, s) := by
  simp only [instsB, stepI, execMemK, FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_checkStore_free ρ t v p a o s hA)]
  dsimp only
  rw [exec_store_eq ρ t v p a pp w cfg.fp m.target hv hp hpp, map_eq_pure_bind, bind_assoc]
  exact FVM.SemM.run_bind_error (by rw [run_memWrite, hst])

end LStore

omit [Who] in
theorem write_byte_none_ub (s : VState) (a : Z) (pr) (b)
    (h : read_byte_raw_mem s.state_memory_stack.Memory_stack_memory a = none) :
    ∃ e, Equiv.Ops.runMemE (Write_byte (a, pr) b) s = .raise_ub e := by
  simp only [read_byte_raw_mem] at h
  simp [Write_byte, read_byte_raw, read_byte_raw_mem, Equiv.Ops.runMemE, h,
    Vellvm.Semantics.Interfaces.Memory.get, Bind.bind, pure,
    Vellvm.Semantics.Interfaces.Memory.state_get_memory,
    Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z]

omit [Who] in
/-- `Write_byte` through a pointer with empty provenance is UB: an absent byte is UB, and every
present byte has some allocation id (`MemRel.bytesV_aid`), which `some []` may not access. -/
theorem write_byte_noprov_ub (s : VState) (a : Z) (b) {μ : MemMap} {m : LLVM2Lean.IR.Mem}
    (hrel : Equiv.Bridge.MemRel μ s m) :
    ∃ e, Equiv.Ops.runMemE (Write_byte (a, some []) b) s = .raise_ub e := by
  cases h : read_byte_raw_mem s.state_memory_stack.Memory_stack_memory a with
  | none => exact write_byte_none_ub s a (some []) b h
  | some p =>
    obtain ⟨mb, aid'⟩ := p
    obtain ⟨aid, rfl⟩ := hrel.bytesV_aid h
    simp only [read_byte_raw_mem] at h
    simp [Write_byte, read_byte_raw, read_byte_raw_mem, Equiv.Ops.runMemE, h,
      Vellvm.Semantics.Interfaces.Memory.get, Bind.bind, pure,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory, Vellvm.Semantics.Interfaces.Pointer.ptr_provenance,
      Vellvm.Semantics.Interfaces.Provenance.access_allowed,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z]
    exact ⟨_, rfl⟩

omit [Who] in
/-- **A store through a pointer with empty provenance is UB in Vellvm** (delta 6): `access_allowed`
fails for `some []` against every byte's `some aid` (`write_byte_noprov_ub`), and a byte with no
record is UB too. -/
theorem store_noprov_ub (dt : dtyp) (σ : VState) (v : dvalue) (vbs : List Vellvm.Semantics.MemoryBytes.memory_byte)
    (addr : Z) {μ : MemMap} {m : LLVM2Lean.IR.Mem}
    (hser : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none = .raise_ret vbs)
    (hrel : Equiv.Bridge.MemRel μ σ m) (hn : vbs ≠ []) :
    ∃ e, Equiv.Ops.runMemE (handle_memoryM (Store dt (Equiv.Ops.vptr (addr, some [])) v)) σ = .raise_ub e := by
  obtain ⟨x, xs, rfl⟩ : ∃ x xs, vbs = x :: xs := by cases vbs with
    | nil => exact absurd rfl hn
    | cons x xs => exact ⟨x, xs, rfl⟩
  simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift]
  rw [hser]
  show ∃ e, Equiv.Ops.runMemE (write_bytes _ _) σ = _
  simp only [write_bytes, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift]
  rw [Equiv.Ops.AllocaAux.get_consecutive_ptrs_eq, Equiv.Ops.N_length_toNat]
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons]
  obtain ⟨e, he⟩ := write_byte_noprov_ub σ (Z.ofInt (addr.toInt + ((0:Nat):Int))) x hrel
  refine ⟨e, ?_⟩
  rw [Equiv.Ops.AllocaAux.EOU_map_ret, Equiv.Ops.AllocaAux.EOU_bind_ret]
  dsimp only
  rw [Equiv.Ops.zip_acc_eq, List.zip_cons_cons]
  show Equiv.Ops.runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (Write_byte _ _) _) σ = _
  rw [Equiv.Ops.runMemE_bind, he]; rfl

omit [Who] in
theorem store_null_ub (dt : dtyp) (σ : VState) (v : dvalue) (vbs : List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hser : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none = .raise_ret vbs)
    (hz : read_byte_raw_mem σ.state_memory_stack.Memory_stack_memory (Z.ofInt 0) = none)
    (hn : vbs ≠ []) :
    ∃ e, Equiv.Ops.runMemE (handle_memoryM (Store dt
      (DVALUE_Base (DVALUE_Pointer Vellvm.Semantics.Interfaces.Pointer.null)) v)) σ = .raise_ub e := by
  obtain ⟨x, xs, rfl⟩ : ∃ x xs, vbs = x :: xs := by cases vbs with
    | nil => exact absurd rfl hn
    | cons x xs => exact ⟨x, xs, rfl⟩
  simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift]
  rw [hser]
  show ∃ e, Equiv.Ops.runMemE (write_bytes _ _) σ = _
  simp only [write_bytes, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift]
  rw [show Vellvm.Semantics.Interfaces.Pointer.null = ((Z.ofInt 0 : Z), (some [] : Option (List N))) from rfl,
    Equiv.Ops.AllocaAux.get_consecutive_ptrs_eq, Equiv.Ops.N_length_toNat]
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons]
  obtain ⟨e, he⟩ := write_byte_none_ub σ (Z.ofInt ((Z.ofInt 0).toInt + ((0:Nat):Int))) (some []) x
    (by rw [show ((0:Nat):Int) = 0 from rfl, Int.add_zero, Equiv.Bridge.Num.Z_ofInt_toInt]; exact hz)
  refine ⟨e, ?_⟩
  rw [Equiv.Ops.AllocaAux.EOU_map_ret, Equiv.Ops.AllocaAux.EOU_bind_ret]
  dsimp only
  rw [Equiv.Ops.zip_acc_eq, List.zip_cons_cons]
  show Equiv.Ops.runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (Write_byte _ _) _) σ = _
  rw [Equiv.Ops.runMemE_bind, he]; rfl

omit [Who] in
theorem layAgree_ofS {dt : dtyp} {t : LLVM2Lean.IR.Ty} (ht : TyRel dt t) (hd : Equiv.Corr.memTyD dt = true)
    (hs : t.sized = true) : Equiv.Ops.LayoutAgree dt t ∧ Equiv.Ops.ByteVecs t := by
  obtain ⟨t', h1, -, h3, h4, -⟩ := Equiv.Ops.LayoutMemTy.good dt (byteTy_of ht hd hs)
  obtain rfl := ht.unique (Equiv.Bridge.toTy?_eq_some_iff.mp h1)
  exact ⟨⟨h1, h3⟩, h4⟩

omit [Who] in
/-- Vellvm's alignment check passes unless `VAlignFails`, at an address that is not a pointer with
empty provenance (`hp`; that case is UB on both sides, `assert_alignment_cases`). -/
theorem assert_alignment_okS (a : dvalue) (anns : List (annotation dtyp)) (msg : string)
    (h : ¬ VAlignFails a anns)
    (hp : ∀ p : Vellvm.Semantics.Interfaces.Pointer.ptr, a = DVALUE_Base (DVALUE_Pointer p) → p.2 ≠ some []) :
    Vellvm.Semantics.Attributes.assert_alignment a anns msg = raise_ret () := by
  unfold Vellvm.Semantics.Attributes.assert_alignment Vellvm.Semantics.Attributes.assert_aligned_to
  split
  · rename_i p al hal
    split
    · rfl
    · rename_i hn; exact absurd ⟨al, p, hal, rfl, by simpa using hn, hp p rfl⟩ h
  · rfl

omit [Who] in
/-- Vellvm's alignment check either passes or raises UB with its message. -/
theorem assert_alignment_cases (a : dvalue) (anns : List (annotation dtyp)) (msg : string) :
    Vellvm.Semantics.Attributes.assert_alignment a anns msg = raise_ret () ∨
      Vellvm.Semantics.Attributes.assert_alignment a anns msg = raise_ub msg := by
  unfold Vellvm.Semantics.Attributes.assert_alignment Vellvm.Semantics.Attributes.assert_aligned_to
  split
  · split
    · exact .inl rfl
    · exact .inr rfl
  · exact .inl rfl

omit [Who] in
theorem find_align_of_okS {anns : List (annotation dtyp)} (h : Equiv.Corr.accessAnnOkD anns = true) :
    ∃ x, Vellvm.Utils.ListUtil.find_option ann_align anns = some x ∧
      [1, 2, 4, 8].contains (Equiv.FragX.litInt x) = true := by
  cases anns with
  | nil => simp [Equiv.Corr.accessAnnOkD] at h
  | cons a as =>
    simp only [Equiv.Corr.accessAnnOkD, List.isEmpty_cons, Bool.not_false, Bool.true_and,
      List.all_cons, Bool.and_eq_true] at h
    cases a <;> simp [Equiv.Corr.alignOkD] at h
    rename_i x
    exact ⟨x, rfl, by simpa using h.1⟩

omit [Who] in
theorem accAlign_eqS {dt : dtyp} {anns : List (annotation dtyp)} {ds : List Nat} {a : Nat}
    (hok : Equiv.Corr.accessAnnOkD anns = true) (hal : Equiv.Corr.AlignRel anns ds a) :
    accAlign dt anns = a ∧ a ≠ 0 := by
  obtain ⟨x, hx, hc⟩ := find_align_of_okS hok
  unfold Equiv.Corr.AlignRel at hal
  rw [hx] at hal
  simp only [Equiv.Corr.litInt] at hal
  simp only [Equiv.FragX.litInt] at hc
  simp only [accAlign, Equiv.Whole.RunHypF3.accAlign, Vellvm.Semantics.Attributes.explicit_alignment, hx,
    Rocqlib.option_map, Option.getD_some, Equiv.Bridge.Num.Z_to_N_toNat,
    Vellvm.Semantics.Attributes.denote_int_syntax]
  simp at hc
  omega

omit [Who] in
theorem store_val_ne_oomS (mm : LLVM2Lean.IR.Mem) (t : LLVM2Lean.IR.Ty) (q : LLVM2Lean.IR.Ptr)
    (w : Val) (al : Nat) : mm.store t (.val q) w al ≠ .error .oom := by
  intro h
  have hc : mm.check q t.storeSize al .write ≠ .error .oom := by
    intro he
    unfold LLVM2Lean.IR.Mem.check LLVM2Lean.IR.Mem.checkZero LLVM2Lean.IR.Mem.zeroRefusal at he
    repeat' split at he
    all_goals simp [LLVM2Lean.IR.Mem.ub, LLVM2Lean.IR.Mem.hiddenRead, LLVM2Lean.IR.Mem.reusedRead,
      LLVM2Lean.IR.Mem.zeroSizeAccess, Except.map] at he
  revert h hc
  unfold LLVM2Lean.IR.Mem.store
  cases t.storable <;> cases t.admits w <;>
    simp [LLVM2Lean.IR.Mem.deref, Bind.bind, Except.bind, Pure.pure, Except.pure,
      MonadExcept.throw, MonadExceptOf.throw, throwThe] <;>
    (cases hcc : mm.check q t.storeSize al .write <;> simp_all)

omit [Who] in
theorem write_bytes_zeroS {μ : MemMap} {s : VState} {mm : LLVM2Lean.IR.Mem} (hmem : Equiv.Bridge.MemRel μ s mm)
    (a : Z) (aid : N) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) {s' : VState} {u : Unit}
    (hr : Equiv.Ops.runMemE (write_bytes (a, some [aid]) bs) s = .raise_ret (s', u)) (hpos : 0 < a.toInt)
    (hz : read_byte_raw_mem s.state_memory_stack.Memory_stack_memory (Z.ofInt 0) = none) :
    s'.state_memory_stack.Memory_stack_frame_stack = s.state_memory_stack.Memory_stack_frame_stack ∧
      read_byte_raw_mem s'.state_memory_stack.Memory_stack_memory (Z.ofInt 0) = none := by
  by_cases hall : ∀ i < bs.length, Equiv.Ops.OwnedAt (Equiv.Ops.memV s) aid (Z.ofInt (a.toInt + i))
  · rw [Equiv.Ops.runMemE_write_bytes s a aid bs hall] at hr
    cases hr
    refine ⟨rfl, ?_⟩
    show read_byte_raw_mem (Equiv.Ops.setRange _ aid a.toInt bs) _ = none
    rw [Equiv.Ops.find_setRange, dite_eq_right]
    · exact hz
    · rw [Z.toInt_ofInt]; omega
  · obtain ⟨i, hi, hno⟩ : ∃ i < bs.length, ¬ Equiv.Ops.OwnedAt (Equiv.Ops.memV s) aid (Z.ofInt (a.toInt + i)) := by
      simpa using hall
    obtain ⟨e, he⟩ := Equiv.Ops.runMemE_write_bytes_ub s a aid bs
      (fun i _ => hmem.owned_or_not aid _) ⟨i, hi, (hmem.owned_or_not aid _).resolve_left hno⟩
    rw [he] at hr; cases hr

theorem excused_rest_here {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {isp : List Inst}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem)
    (hL : LocalsLive μ s.mem ex l ρ) (hfr : s.mem.frames ≠ []) (h : ExcusedRest μ σ s.mem l vi) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s [vi] isp := by
  refine .inr (.inr ⟨[], [], vi, [], isp, μ, l, ρ, σ, s, rfl, rfl, rfl, CodeOk3.refl hE hM hL hfr,
    .inr h, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)

/-- **`store`** (`InstRel.store`; part 1): the operands by `op_sim3`'s atom case, then
`MemInv.store` (`store_agree`) through a pointer related by `PtrRel.alloc`; a poison or null
address is UB on both sides; an access `AccessOk` excludes is excused. -/
theorem store_sim3 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {n : int_ast} {dt : dtyp} {v e : exp dtyp}
    {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : InstRel m sc (.IVoid n)
      (.INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns) md i)
    (hF : ∀ defs ha,
      instrOkD3 false defs ha (.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s
      [((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md)] [i] := by
  cases hI with
  | store ht hann hvo hp hal => ?_
  rename_i t vo p a
  have hok : Equiv.Corr.memTyD dt = true ∧ Equiv.Corr.atomD3 v = true ∧
      Equiv.Corr.atomD3 e = true ∧ Equiv.Corr.accessAnnOkD anns = true := by
    have := hF [] false; simp [instrOkD3, Equiv.Corr.ptrD] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  obtain ⟨hd, hav, hae, hacc⟩ := hok
  have hwf := Equiv.Sim.Instr.Inst.wf_ok hw
  have hsh := hwf.2
  simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  have hops := hwf.1
  have hcv : LLVM2Lean.IR.Opd.check m Γ vo t = .ok () := hops (vo, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hcp : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok () := hops (p, .ptr 0) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hav2 := atomD2_of_opdRel3 hvo hd hav
  obtain ⟨dv, w, hdv, hwv, hvr⟩ := Equiv.Sim.InstrF2.opd_sim2 (H := LLVM2Lean.IR.Mem) hE hvo hav2 (memTyD_tyD2 _ hd) ht hcv
  have hdv3 : atomVal3 l (some dt) v = some dv := by
    cases v with
    | EXP_Null =>
      exfalso; cases hvo with
      | const hK => cases hK; simp [Equiv.Corr.memTyD] at hd
    | _ => rw [atomVal3]; exact hdv; intro h; cases h
  obtain ⟨av, pp, hav3, hpe, hcase⟩ := addr_opd3 hE hp hae hL hxa hcp
  by_cases hex : ExcusedRest μ σ s.mem l ((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md)
  · exact excused_rest_here hE hM hL hfr hex
  simp only [ExcusedRest, not_exists, not_and, not_or] at hex
  have hex' := hex av (by simpa [Equiv.Ops.ptrT] using hav3)
  obtain ⟨hsz0, hAE, hVA⟩ := hex'
  have hsz : t.sized = true := hsh.1
  obtain ⟨hlay, hstor⟩ := layEq_of ht hd hsz
  obtain ⟨hla, hbv⟩ := layAgree_ofS ht hd hsz
  obtain ⟨hAa, ha0⟩ := accAlign_eqS (dt := dt) hacc hal
  have hao : LLVM2Lean.IR.alignOr t a = a := by simp [LLVM2Lean.IR.alignOr, ha0]
  have hal' := fun hp => assert_alignment_okS av anns (storeAlignMsg md) hVA hp
  have hadm : t.admits w = true := by
    obtain ⟨t', ht', hw'⟩ := hvr.hasTy
    obtain rfl := ht.unique ht'
    exact LLVM2Lean.IR.Sound.admits_of_hasTy t w hw'
  have hspos : 0 < t.storeSize := by rw [← hlay.1]; omega
  rw [hAa, hlay.1] at hAE
  obtain ⟨vbs, c, hser, -, hbr⟩ := Equiv.Ops.ser_ok μ.ι hvr t hla.1 hla.2 hbv hstor []
  have hdvb : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt dv none = .raise_ret vbs := by
    simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes]
    rw [hser]
    show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
    simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
  have hvbs : vbs ≠ [] := by
    intro h; have := hbr.length; rw [h, LLVM2Lean.IR.length_encode] at this; simp at this; omega
  have hloc : ∀ (st : FusedS), locals st = l → atomVal3 (locals st) (some dt) v = some dv ∧
      atomVal3 (locals st) (some (.DTYPE_Base .DTYPE_Pointer)) e = some av := fun st h => by
    rw [h]; exact ⟨hdv3, hav3⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hι, rfl, hlive⟩
  · -- a poison address: UB on both sides
    refine .inr (.inl ⟨storePoisonMsg md, "memory access through a poison pointer", s, ?_, ?_⟩)
    · intro T O r hU _hI va kv st h1 h2
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      exact VRun_store_poison r n dt v e anns md va (fun _ => kv ()) st dv (hloc st h2).1 (hloc st h2).2
    · intro call tm rest
      simp only [List.singleton_append]
      exact blockStep_store_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe (.inl rfl) _
        (by simp [LLVM2Lean.IR.Mem.store, LLVM2Lean.IR.Mem.deref]; rfl)
  · -- empty provenance (Vellvm's `null`, or an integer address): UB on both sides; LLVM2Lean's
    -- pointer is in block 0
    -- (R2) Vellvm's alignment check may fail first: UB too
    rcases assert_alignment_cases (Equiv.Ops.vptr (addr, some [])) anns (storeAlignMsg md) with halok | halub
    rotate_left
    · refine .inr (.inl ⟨storeAlignMsg md, "null pointer dereference", s, ?_, ?_⟩)
      · intro T O r _hU _hI va kv st _h1 h2
        rw [denote_code_cons, bind_bind]
        simp only [denote_code_nil, bind_ret_l]
        exact VRun_store_misaligned r n dt v e anns md va (fun _ => kv ()) st dv _ _ (hloc st h2).1 (hloc st h2).2 halub
      · intro call tm rest
        simp only [List.singleton_append]
        exact blockStep_store_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe (.inr (.inl ⟨_, rfl⟩)) _
          (by simp [LLVM2Lean.IR.Mem.store, LLVM2Lean.IR.Mem.deref, hstor, hadm, LLVM2Lean.IR.Mem.check]; rfl)
    obtain ⟨msg, hm⟩ := store_noprov_ub dt σ dv vbs addr hdvb hM.inv.rel hvbs
    refine .inr (.inl ⟨msg, "null pointer dereference", s, ?_, ?_⟩)
    · intro T O r hU _hI va kv st h1 h2
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      exact VRun_store_ub r n dt v e anns md va (fun _ => kv ()) st dv _ msg (hloc st h2).1 (hloc st h2).2
        (by intro h; cases h) halok (by rw [h1]; exact hm) hU
    · intro call tm rest
      simp only [List.singleton_append]
      exact blockStep_store_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe (.inr (.inl ⟨_, rfl⟩)) _
        (by simp [LLVM2Lean.IR.Mem.store, LLVM2Lean.IR.Mem.deref, hstor, hadm, LLVM2Lean.IR.Mem.check]; rfl)
  · -- an allocation's pointer
    obtain ⟨addr', aid', b', base', k, heq, hι', hk, hkind, -, -, -, -⟩ := hlive
    cases heq
    rw [hι] at hι'; cases hι'
    have hbe : ¬ BlockExcused μ aid k (addr.toInt - base.toInt) t.storeSize a true :=
      fun h => hAE ⟨addr, aid, b, base, k, rfl, hι, hk, h⟩
    obtain ⟨hoff, -, hok⟩ := accessOk_of_not_blockExcused hk hbe
    have hS := MemInv.store μ σ s.mem hM.inv dt t hla hbv hstor hspos dv w hvr hadm addr aid b base hι hoff a hok
    generalize hr : Equiv.Ops.runMemE (handle_memoryM (Store dt (Equiv.Ops.vptr (addr, some [aid])) dv)) σ = R at hS
    generalize hLs : LLVM2Lean.IR.Mem.store s.mem t (.val (Equiv.Ops.blockPtr b addr base)) w a = L at hS
    have hnp : Equiv.Ops.vptr (addr, some [aid]) ≠ DVALUE_Base DVALUE_Poison := by intro h; cases h
    rcases L with eL | m'
    · simp only [Except.map] at hS
      cases hS with
      | ub msg why =>
        refine .inr (.inl ⟨msg, why, s, ?_, ?_⟩)
        · intro T O r hU _hI va kv st h1 h2
          rw [denote_code_cons, bind_bind]
          simp only [denote_code_nil, bind_ret_l]
          exact VRun_store_ub r n dt v e anns md va (fun _ => kv ()) st dv _ msg (hloc st h2).1 (hloc st h2).2
            hnp (hal' (by intro p hp h; cases hp; cases h)) (by rw [h1]; exact hr) hU
        · intro call tm rest
          simp only [List.singleton_append]
          exact blockStep_store_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe
            (.inr (.inl ⟨_, rfl⟩)) _ (by rw [hao]; exact hLs)
      | oom msg => exact absurd hLs (store_val_ne_oomS _ _ _ _ _)
    · simp only [Except.map] at hS
      cases hS with
      | val a' b' hinv =>
      obtain ⟨σ', u⟩ := a'
      obtain ⟨bs, hw⟩ := Equiv.Ops.runMemE_store_write σ dt addr aid dv hr
      have hbase := hM.vab.base aid b base k hι hk
      have hz := write_bytes_zeroS hM.inv.rel addr aid bs hw (by omega) hM.vab.zero
      have hcanon := Equiv.Ops.PtrFragCanon.store μ σ s.mem hM.inv.rel hM.canon dt t hla hbv hstor dv w hvr
        addr aid b base hι hoff (fun _ _ => Equiv.Ops.WriteCanon.of_noFrag (encode_noFrag_of_memTyD ht hd w)) hr hLs
      have hsb := Equiv.Ops.LiveBound.SizeBound.store hM.sb hLs
      have hnc := Equiv.Ops.LiveBound.NoCopy.store hM.nc hLs
      obtain ⟨fr, frs, hfrs⟩ : ∃ fr frs, s.mem.frames = fr :: frs := by
        cases h : s.mem.frames with
        | nil => exact absurd h hfr
        | cons fr frs => exact ⟨fr, frs, rfl⟩
      obtain ⟨q, k', hq, -, -, -, rfl⟩ := LLVM2Lean.IR.Mem.store_eq_ok hLs
      refine .inl ⟨μ, l, ρ.push .unit, σ', s.setMem _, MemMap.Le.refl _, ?_,
        ⟨hinv, hsb, hnc, hcanon, ⟨fun aid0 b0 base0 k0 h1 h2 => hM.vab.base aid0 b0 base0 k0 h1 (by simpa using h2),
          hz.2⟩, fun b0 k0 hk0 hs0 o0 q0 j0 as0 h => hM.nofrag b0 k0 (by simpa using hk0) hs0 o0 q0 j0 as0
            (Equiv.Ops.writeBytes_noFrag s.mem _ _ _ (encode_noFrag_of_memTyD ht hd w) b0 o0 q0 j0 as0 h),
          fun b0 o0 hp0 => by simpa using hM.padG b0 o0 hp0⟩,
        (hL.push (by simp [Equiv.Whole.RelF3.valNoprov])).mono (MemMap.Le.refl _)
          (fun b0 k0 hk0 => by simpa using hk0)
          (fun fr0 h0 b0 hb0 => ⟨fr0, by simpa using h0, hb0⟩),
        AllocaNew.refl _ _ _ _, AllocaFresh.single (fun _ _ h => by cases h),
        CodeKeep.same (fun b0 k0 hk0 => by simpa using hk0)
          (fun fr0 h0 b0 hb0 => ⟨fr0, by simpa using h0, hb0⟩)
          (fun fr0 h0 b0 hb0 => ⟨fr0, by simpa using h0, hb0⟩),
        fun fs f0 h => ⟨f0, by rw [hz.1, h]⟩, ⟨⟨fr, fr, frs, hfrs, by simpa using hfrs⟩, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
      · simpa [codeSlots, slotOf, Inst.resultTy] using EnvRel.push_none (t := .void) (w := .unit) hE
      · intro T O r va kv st h1 h2
        rw [denote_code_cons, bind_bind]
        simp only [denote_code_nil, bind_ret_l]
        have hwl : withLocals (σ', st.2) l = (σ', st.2) := by subst h2; exact withLocals_locals _
        rw [hwl]
        exact VRun_store_ok r n dt v e anns md va (fun _ => kv ()) st dv _ σ' (hloc st h2).1 (hloc st h2).2
          hnp (hal' (by intro p hp h; cases hp; cases h)) (by rw [h1]; exact hr)
      · intro call tm rest
        simp only [List.singleton_append]
        exact blockStep_store cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe
          (.inr (.inl ⟨_, rfl⟩)) _ (by rw [hao]; exact hLs)

/-- **`op_sim3`, case A: every operand type is pointer-free.** The operation is then an F2
operation (`opOkD2_of_opOkD3`), and `InstrF2.instr_sim2` gives the step; the memories are
unchanged, and the new local has no pointer leaf (`resultTy_noPtr`, `noPtr_of_valRel`). -/
theorem op_sim3_ptrFree {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {op : exp dtyp} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : ExpInstRel m sc op i) (hF : opOkD3 false op = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive μ s.mem ex l ρ)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD op, Equiv.Corr.opdPtrOkD y = true)
    (hf : ∀ y ∈ Equiv.Corr.opOpdsD op, Equiv.Corr.ptrFreeD y.1 = true) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op op), md)] [i] := by
  have hF2 := opOkD2_of_opOkD3 hF hP hf
  have hNP := resultTy_noPtr hI hF2 hf
  obtain ⟨sl, hst⟩ := Equiv.Sim.CodeCall.stepI_op' hI cfg f fn lb ρ
  obtain ⟨r, y, dt, hop, hex, hty, hrel, hoom⟩ :=
    Equiv.Sim.InstrF2.instr_sim2 (H := LLVM2Lean.IR.Mem) cfg.fp sl hE hI hF2 hw
  have hstep : ∀ (w : Val), y = .ok w → ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ ([i] ++ rest))).run o s =
        (blockStep (instsB cfg m call f fn lb t (ρ.push w) rest)).run o s := by
    intro w hy call t rest; subst hy
    simp only [List.singleton_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
    rw [Equiv.Sim.Instr.exec_tgt_op hI ρ [] cfg.fp sl m.target,
      show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
  cases hrel with
  | oom => exact absurd rfl hoom
  | ub msg why =>
    refine .inr (.inl ⟨msg, why, s, fun r _ _ va kv st _ h2 => ?_, fun call t rest => ?_⟩)
    · rw [denote_code_cons, bind_bind, denote_instr_op, bind_bind]
      refine (Equiv.Sim.InstrF2.VRun_op2 r op _ st _ (h2 ▸ hop)).trans ?_
      rw [VRun_EOU_ub]; exact .refl _
    · simp only [List.singleton_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
      rw [Equiv.Sim.Instr.exec_tgt_op hI ρ [] cfg.fp sl m.target,
      show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
  | val v w hv =>
    obtain ⟨hv1, hv2⟩ := noPtr_of_valRel hv hty hNP
    have hE2 := EnvRel.push hE hx hty hv
    refine .inl ⟨μ, Maps.add x v l, ρ.push w, σ, s, MemMap.Le.refl _, ?_, hM,
      hL.add (fun _ p hp => (hv1 p hp).elim) hv2, AllocaNew.refl _ _ _ _,
      AllocaFresh.single (fun _ _ h => by cases h), CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩) (fun _ fr h b hb => ⟨fr, h, hb⟩),
      fun fs fr h => ⟨fr, h⟩, LFrameStep.refl hfr, fun r va kv st h1 h2 => ?_, hstep w rfl⟩
    · simpa [codeSlots, slotOf, Inst.resultTy] using hE2
    · have hl1 : Equiv.Sim.InstrF2.instrLocals2 (locals st) ((IId x, INSTR_Op op), md) =
          some (Maps.add x v l) := by
        simp [Equiv.Sim.InstrF2.instrLocals2, h2, hop]
      rw [denote_code_cons, bind_bind]
      refine (Equiv.Sim.InstrF2.VRun_instr2 r _ va _ st _ hl1).trans ?_
      rw [denote_code_nil, bind_ret_l]
      have : withLocals st (Maps.add x v l) = withLocals (σ, st.2) (Maps.add x v l) := by
        subst h1; rfl
      rw [this]; exact .refl _

/-! ### `op_sim3`, case B: an operand type with a `ptr` part

Only `select`, `extractvalue` and `insertvalue` reach here: every other `opOkD3` operation but
`getelementptr` has integer (or `<n x iN>`) operands only (`opPtrFree_of`). -/

section CaseB
open Equiv.Corr

theorem ptrFreeD_of_intTyD {t : dtyp} (h : intTyD t = true) : ptrFreeD t = true := by
  unfold intTyD at h; split at h <;> simp_all [ptrFreeD]

theorem ptrFreeD_of_vecIntD {t : dtyp} (h : vecIntD t = true) : ptrFreeD t = true := by
  unfold vecIntD at h; split at h <;> simp_all [ptrFreeD]

/-- `insertelement`'s element type is the lane type of an `<n x iN>`. -/
theorem ptrFreeD_of_tyRel_vec : ∀ {dt dte : dtyp} {k : Nat} {et : LLVM2Lean.IR.Ty},
    TyRel dt (.vec k et) → TyRel dte et → vecIntD dt = true → ptrFreeD dte = true
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_I _)), _, _, _, .vec _ _ _ (.int _), h2, _ => by
    generalize hE : LLVM2Lean.IR.Ty.int _ = et at h2
    cases h2 <;> first | rfl | cases hE

/-! #### Provenance of `select`/`extractvalue`/`insertvalue` results

A pointer of the result is a pointer of an operand (Vellvm), and LLVM2Lean's result has no
provenance-free pointer when its operands have none. -/

theorem ptrIn_empty {p : Equiv.Bridge.VPtr} {v : dvalue} (hp : PtrIn p v) :
    ∀ dt, v ≠ empty_dvalue_of_dtyp dt := by
  induction hp with
  | base => intro dt h; cases dt <;> rw [empty_dvalue_of_dtyp] at h <;> cases h
  | @struct pk fs v0 hm _ ih =>
    intro dt h
    cases dt <;> rw [empty_dvalue_of_dtyp] at h <;> cases h
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hm
    exact ih t rfl
  | @array vec es v0 hm _ ih =>
    intro dt h
    cases dt <;> rw [empty_dvalue_of_dtyp] at h <;> cases h
    exact ih _ (List.eq_of_mem_replicate hm)

theorem ptrIn_poison_of_dtyp {p : Equiv.Bridge.VPtr} {dt : dtyp} : ¬ PtrIn p (poison_of_dtyp dt) := by
  unfold poison_of_dtyp; split
  · exact fun h => ptrIn_empty h dt rfl
  · intro h; cases h

theorem ptrIn_canon {p : Equiv.Bridge.VPtr} {dt : dtyp} {vs : List dvalue}
    (h : PtrIn p (canonicalize_agg dt vs)) : ∃ v ∈ vs, PtrIn p v := by
  unfold canonicalize_agg at h; split at h
  · cases h
  · split at h
    · cases h with | struct hm hp => exact ⟨_, hm, hp⟩
    · cases h with | array hm hp => exact ⟨_, hm, hp⟩
    · cases h

theorem split_h_mem {A : Type} : ∀ (l pre : List A) (z : Z) (a : List A) (b : A) (c : List A),
    split_h pre z l = some ((a, b), c) → b ∈ l ∧ (∀ x ∈ a, x ∈ pre ∨ x ∈ l) ∧ ∀ x ∈ c, x ∈ l
  | [], _, _, _, _, _, h => by simp [split_h] at h
  | h0 :: tl, pre, z, a, b, c, h => by
    unfold split_h at h; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨List.mem_cons_self .., fun x hx => .inl hx, fun x hx => List.mem_cons_of_mem _ hx⟩
    · obtain ⟨h1, h2, h3⟩ := split_h_mem tl (pre ++ [h0]) (z - 1) a b c h
      refine ⟨List.mem_cons_of_mem _ h1, fun x hx => ?_, fun x hx => List.mem_cons_of_mem _ (h3 x hx)⟩
      rcases h2 x hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact .inl hx
        · simp at hx; subst hx; exact .inr (List.mem_cons_self ..)
      · exact .inr (List.mem_cons_of_mem _ hx)

theorem split_mem {A : Type} {l : List A} {z : Z} {a : List A} {b : A} {c : List A}
    (h : split [] z l = some ((a, b), c)) : b ∈ l ∧ (∀ x ∈ a, x ∈ l) ∧ ∀ x ∈ c, x ∈ l := by
  unfold split at h; split at h
  · cases h
  · obtain ⟨h1, h2, h3⟩ := split_h_mem l [] z a b c h
    exact ⟨h1, fun x hx => (h2 x hx).resolve_left (by simp), h3⟩

theorem extract_ptrIn {p : Equiv.Bridge.VPtr} : ∀ (zs : List Z) (dt : dtyp) (v r : dvalue),
    extract_value dt v zs = .raise_ret r → PtrIn p r → PtrIn p v
  | [], dt, v, r, h, hp => by simp only [extract_value] at h; cases h; exact hp
  | z :: zs, dt, v, r, h, hp => by
    rcases dt with b | ⟨pk, ts⟩ | ⟨_ | _, sz, t⟩
    · simp [extract_value] at h
    · simp only [extract_value] at h
      cases hs : split [] z ts with
      | none => simp [hs, option_ub, Bind.bind] at h
      | some x =>
        obtain ⟨⟨pre_t, sub_t⟩, post_t⟩ := x
        simp only [hs, option_ub, Bind.bind, Pure.pure] at h
        split at h
        · rename_i q elts
          cases he : split [] z elts with
          | none => simp [he] at h
          | some y =>
            obtain ⟨⟨pre, sub⟩, post⟩ := y
            simp only [he] at h
            exact .struct (split_mem he).1 (extract_ptrIn zs _ _ _ h hp)
        · exact absurd (extract_ptrIn zs _ _ _ h hp) ptrIn_poison_of_dtyp
        · cases h
    · simp only [extract_value, option_ub, Bind.bind, Pure.pure] at h
      split at h
      · rename_i elts
        cases he : split [] z elts with
        | none => simp [he] at h
        | some y =>
          obtain ⟨⟨pre, sub⟩, post⟩ := y
          simp only [he] at h
          exact .array (split_mem he).1 (extract_ptrIn zs _ _ _ h hp)
      · exact absurd (extract_ptrIn zs _ _ _ h hp) ptrIn_poison_of_dtyp
      · cases h
    · simp [extract_value] at h

omit [Who] in
theorem valNoprovL_mem : ∀ {ls : List Val} {v : Val},
    Equiv.Whole.RelF3.valNoprov.valNoprovL ls = false → v ∈ ls → Equiv.Whole.RelF3.valNoprov v = false
  | [], _, _, hv => by cases hv
  | a :: as, v, h, hv => by
    simp only [Equiv.Whole.RelF3.valNoprov.valNoprovL, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.1
    · exact valNoprovL_mem h.2 hv

omit [Who] in
theorem extractValue_noprov : ∀ (is : List Nat) (v w : Val),
    Val.extractValue (m := Except LLVM2Lean.IR.Outcome) v is = .ok w →
    Equiv.Whole.RelF3.valNoprov v = false → Equiv.Whole.RelF3.valNoprov w = false
  | [], v, w, h, hv => by
    simp only [LLVM2Lean.IR.Val.extractValue] at h; cases h; exact hv
  | i :: is, v, w, h, hv => by
    cases v with
    | agg es =>
      simp only [LLVM2Lean.IR.Val.extractValue, LLVM2Lean.IR.Val.asAgg, pure_bind] at h
      cases he : es[i]? with
      | none => simp [he, LLVM2Lean.IR.throwIllFormed] at h
      | some e =>
        simp only [he] at h
        exact extractValue_noprov is e w h
          (valNoprovL_mem (by simpa [Equiv.Whole.RelF3.valNoprov] using hv) (List.mem_of_getElem? he))
    | _ => simp [LLVM2Lean.IR.Val.extractValue, LLVM2Lean.IR.Val.asAgg] at h; cases h

omit [Who] in
theorem EOU_bind_inv {X Y : Type} {c : EOU X} {k : X → EOU Y} {r : Y}
    (h : (c >>= k) = raise_ret r) : ∃ x, c = raise_ret x ∧ k x = raise_ret r := by
  cases c <;> first | cases h | exact ⟨_, rfl, h⟩

omit [Who] in
theorem option_ub_inv {X : Type} {msg : string} {o : Option X} {x : X}
    (h : option_ub msg o = raise_ret x) : o = some x := by
  cases o <;> cases h; rfl

omit [Who] in
theorem ptrIn_append3 {p : Equiv.Bridge.VPtr} {a c : List dvalue} {b : dvalue} {w : dvalue}
    (hw : w ∈ a ++ ([b] ++ c)) : w ∈ a ∨ w = b ∨ w ∈ c := by
  simp only [List.mem_append, List.mem_singleton] at hw
  rcases hw with hw | hw | hw
  · exact .inl hw
  · exact .inr (.inl hw)
  · exact .inr (.inr hw)

theorem ptrIn_repeatN {p : Equiv.Bridge.VPtr} {n : N} {dt : dtyp} {w : dvalue}
    (hw : w ∈ Vellvm.Utils.ListUtil.repeatN n (poison_of_dtyp dt)) : ¬ PtrIn p w := by
  rw [Equiv.Ops.repeatN_eq] at hw
  rw [List.eq_of_mem_replicate hw]; exact ptrIn_poison_of_dtyp

theorem ptrIn_map_poison {p : Equiv.Bridge.VPtr} {ts : List dtyp} {w : dvalue}
    (hw : w ∈ ts.map poison_of_dtyp) : ¬ PtrIn p w := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw; exact ptrIn_poison_of_dtyp

theorem insert_ptrIn {p : Equiv.Bridge.VPtr} : ∀ (zs : List Z) (dt : dtyp) (v e r : dvalue),
    insert_value dt v e zs = .raise_ret r → PtrIn p r → PtrIn p v ∨ PtrIn p e
  | [], dt, v, e, r, h, hp => by simp only [insert_value] at h; cases h; exact .inr hp
  | z :: zs, dt, v, e, r, h, hp => by
    rcases dt with b | ⟨pk, ts⟩ | ⟨_ | _, sz, t⟩
    · simp [insert_value] at h
    · simp only [insert_value] at h
      obtain ⟨⟨⟨pre_t, sub_t⟩, post_t⟩, hs, h⟩ := EOU_bind_inv h
      have hs := option_ub_inv hs
      dsimp only at h
      split at h
      · rename_i q elts
        obtain ⟨⟨⟨pre, sub⟩, post⟩, he, h⟩ := EOU_bind_inv h
        have he := split_mem (option_ub_inv he)
        obtain ⟨mf, hm, h⟩ := EOU_bind_inv h
        cases h
        obtain ⟨w, hw, hpw⟩ := ptrIn_canon hp
        rcases ptrIn_append3 (p := p) hw with hw | rfl | hw
        · exact .inl (.struct (he.2.1 _ hw) hpw)
        · rcases insert_ptrIn zs _ _ _ _ hm hpw with h' | h'
          · exact .inl (.struct he.1 h')
          · exact .inr h'
        · exact .inl (.struct (he.2.2 _ hw) hpw)
      · obtain ⟨mf, hm, h⟩ := EOU_bind_inv h
        cases h
        obtain ⟨w, hw, hpw⟩ := ptrIn_canon hp
        rcases ptrIn_append3 (p := p) hw with hw | rfl | hw
        · exact absurd hpw (ptrIn_map_poison hw)
        · rcases insert_ptrIn zs _ _ _ _ hm hpw with h' | h'
          · exact absurd h' ptrIn_poison_of_dtyp
          · exact .inr h'
        · exact absurd hpw (ptrIn_map_poison hw)
      · cases h
    · simp only [insert_value] at h
      split at h
      · rename_i elts
        obtain ⟨⟨⟨pre, sub⟩, post⟩, he, h⟩ := EOU_bind_inv h
        have he := split_mem (option_ub_inv he)
        obtain ⟨mf, hm, h⟩ := EOU_bind_inv h
        cases h
        obtain ⟨w, hw, hpw⟩ := ptrIn_canon hp
        rcases ptrIn_append3 (p := p) hw with hw | rfl | hw
        · exact .inl (.array (he.2.1 _ hw) hpw)
        · rcases insert_ptrIn zs _ _ _ _ hm hpw with h' | h'
          · exact .inl (.array he.1 h')
          · exact .inr h'
        · exact .inl (.array (he.2.2 _ hw) hpw)
      · obtain ⟨⟨pre, post⟩, _, h⟩ := EOU_bind_inv h
        obtain ⟨mf, hm, h⟩ := EOU_bind_inv h
        cases h
        obtain ⟨w, hw, hpw⟩ := ptrIn_canon hp
        rcases ptrIn_append3 (p := p) hw with hw | rfl | hw
        · exact absurd hpw (ptrIn_repeatN hw)
        · rcases insert_ptrIn zs _ _ _ _ hm hpw with h' | h'
          · exact absurd h' ptrIn_poison_of_dtyp
          · exact .inr h'
        · exact absurd hpw (ptrIn_repeatN hw)
      · cases h
    · simp [insert_value] at h

omit [Who] in
theorem valNoprovL_set : ∀ (ls : List Val) (i : Nat) (v : Val),
    Equiv.Whole.RelF3.valNoprov.valNoprovL ls = false → Equiv.Whole.RelF3.valNoprov v = false →
    Equiv.Whole.RelF3.valNoprov.valNoprovL (ls.set i v) = false
  | [], _, _, _, _ => rfl
  | a :: as, 0, v, h, hv => by
    simp only [List.set_cons_zero, Equiv.Whole.RelF3.valNoprov.valNoprovL, Bool.or_eq_false_iff] at h ⊢
    exact ⟨hv, h.2⟩
  | a :: as, i + 1, v, h, hv => by
    simp only [Equiv.Whole.RelF3.valNoprov.valNoprovL, Bool.or_eq_false_iff, List.set_cons_succ] at h ⊢
    exact ⟨h.1, valNoprovL_set as i v h.2 hv⟩

omit [Who] in
theorem insertValue_noprov : ∀ (is : List Nat) (v x w : Val),
    Val.insertValue (m := Except LLVM2Lean.IR.Outcome) v x is = .ok w →
    Equiv.Whole.RelF3.valNoprov v = false → Equiv.Whole.RelF3.valNoprov x = false →
    Equiv.Whole.RelF3.valNoprov w = false
  | [], v, x, w, h, _, hx => by
    simp only [LLVM2Lean.IR.Val.insertValue] at h; cases h; exact hx
  | i :: is, v, x, w, h, hv, hx => by
    cases v with
    | agg es =>
      simp only [LLVM2Lean.IR.Val.insertValue, LLVM2Lean.IR.Val.asAgg, pure_bind] at h
      have hes : Equiv.Whole.RelF3.valNoprov.valNoprovL es = false := by
        simpa [Equiv.Whole.RelF3.valNoprov] using hv
      cases he : es[i]? with
      | none => simp [he, LLVM2Lean.IR.throwIllFormed] at h
      | some c =>
        simp only [he] at h
        cases hc : Val.insertValue (m := Except LLVM2Lean.IR.Outcome) c x is with
        | error err => rw [hc] at h; cases h
        | ok c' =>
          rw [hc] at h; cases h
          simp only [Equiv.Whole.RelF3.valNoprov]
          exact valNoprovL_set es i c' hes
            (insertValue_noprov is c x c' hc (valNoprovL_mem hes (List.mem_of_getElem? he)) hx)
    | _ => simp [LLVM2Lean.IR.Val.insertValue, LLVM2Lean.IR.Val.asAgg, LLVM2Lean.IR.throwIllFormed] at h <;> cases h

/-- **The back half of a pure F3 operation** (`op_sim3_ptrFree`'s, generalised): Vellvm's operation
runs to `res` (`hV`), LLVM2Lean's `exec` to `y` (`hex`), related strictly at `dt`; the new local's
pointers are live or `null` and LLVM2Lean's value has no provenance-free pointer (`hprov`). -/
theorem op_finish3 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {op : exp dtyp} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : ExpInstRel m sc op i)
    (hx : x ∉ sc.filterMap id)
    {ex : Option local_id} (hL : LocalsLive μ s.mem ex l ρ)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (res : EOU dvalue) (y : Except LLVM2Lean.IR.Outcome Val) (dt : dtyp)
    (hV : ∀ {T O : Type} (r : Runner T O) (k : dvalue → CFGtop T) (st : FusedS), locals st = l →
      TauTo (r.run (ITree.bind (denote_exp' none op) k) st) (r.run (ITree.bind (EOU_to_itree res) k) st))
    (hex : ∀ sl : LLVM2Lean.IR.I2PSlice, (Inst.exec ρ i [] cfg.fp sl : M Val) = LLVM2Lean.IR.liftExcept y)
    (hty : TyRel dt i.resultTy) (hrel : Equiv.Ops.ResultRel.Strict μ.ι dt res y) (hoom : y ≠ .error .oom)
    (hprov : ∀ v w, res = .raise_ret v → y = .ok w →
      (∀ p, PtrIn p v → LiveStackPtr μ s.mem p ∨ p.2 = some []) ∧
      Equiv.Whole.RelF3.valNoprov w = false) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op op), md)] [i] := by
  obtain ⟨sl, hst⟩ := Equiv.Sim.CodeCall.stepI_op' hI cfg f fn lb ρ
  have hstep : ∀ (w : Val), y = .ok w → ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ ([i] ++ rest))).run o s =
        (blockStep (instsB cfg m call f fn lb t (ρ.push w) rest)).run o s := by
    intro w hy call t rest; subst hy
    simp only [List.singleton_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
    rw [Equiv.Sim.Instr.exec_tgt_op hI ρ [] cfg.fp sl m.target,
      show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex sl]; simp
  cases hrel with
  | oom => exact absurd rfl hoom
  | ub msg why =>
    refine .inr (.inl ⟨msg, why, s, fun r _ _ va kv st _ h2 => ?_, fun call t rest => ?_⟩)
    · rw [denote_code_cons, bind_bind, denote_instr_op, bind_bind]
      refine (hV r _ st h2).trans ?_
      rw [VRun_EOU_ub]; exact .refl _
    · simp only [List.singleton_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
      rw [Equiv.Sim.Instr.exec_tgt_op hI ρ [] cfg.fp sl m.target,
      show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex sl]; simp
  | val v w hv =>
    obtain ⟨hv1, hv2⟩ := hprov v w rfl rfl
    have hE2 := EnvRel.push hE hx hty hv
    refine .inl ⟨μ, Maps.add x v l, ρ.push w, σ, s, MemMap.Le.refl _, ?_, hM,
      hL.add (fun _ => hv1) hv2, AllocaNew.refl _ _ _ _,
      AllocaFresh.single (fun _ _ h => by cases h), CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩) (fun _ fr h b hb => ⟨fr, h, hb⟩),
      fun fs fr h => ⟨fr, h⟩, LFrameStep.refl hfr, fun r va kv st h1 h2 => ?_, hstep w rfl⟩
    · simpa [codeSlots, slotOf, Inst.resultTy] using hE2
    · rw [denote_code_cons, bind_bind, denote_instr_op, bind_bind]
      refine (hV r _ st h2).trans ?_
      rw [VRun_EOU_ret, bind_bind, lwrite_eq, bind_vis]
      refine (r.write _ _ _ st).trans (.of_eq ?_)
      simp only [bind_ret_l, h2, denote_code_nil]
      have : withLocals st (Maps.add x v l) = withLocals (σ, st.2) (Maps.add x v l) := by
        subst h1; rfl
      rw [this]

/-- Provenance through an `i1`-condition `select`: the result is an arm or carries no pointer
(Vellvm: `poison_of_dtyp`), and LLVM2Lean's is an arm or `Val.poisonOf t`. -/
theorem select_i1_prov {ι : PtrMap} {dt : dtyp} {t : LLVM2Lean.IR.Ty} {vc v1 v2 v : dvalue}
    {xc x1 x2 w : Val} (hrc : ValRel ι (.DTYPE_Base (.DTYPE_I 1)) vc xc)
    (hv : Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2 = .raise_ret v)
    (hw : LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t xc x1 x2 = .ok w) :
    (v = v1 ∨ v = v2 ∨ ∀ p, ¬ PtrIn p v) ∧ (w = x1 ∨ w = x2 ∨ w = LLVM2Lean.IR.Val.poisonOf t) := by
  cases hrc with
  | int _ b =>
    rw [show Vellvm.Semantics.Operations.Select.eval_select _ dt v1 v2 =
      (if Z.eqb (Vellvm.Numeric.Integers.unsigned 1 b) 1 = true then pure v1 else pure v2 : EOU dvalue)
      from rfl] at hv
    rw [show LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t _ x1 x2 =
      pure (if Equiv.Bridge.Int.toBV 1 b = 1 then x1 else x2) from rfl] at hw
    constructor
    · split at hv <;> cases hv <;> simp
    · split at hw <;> cases hw <;> simp
  | poison _ t' ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
    cases hv
    refine ⟨.inr (.inr fun p => ptrIn_poison_of_dtyp), ?_⟩
    rw [show LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t _ x1 x2 =
      pure (LLVM2Lean.IR.Val.poisonOf t) from rfl] at hw
    cases hw; simp

/-- **`select` with an arm type that has a `ptr` part.** -/
theorem select_sim3_ptr {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {dc dt : dtyp} {c e1 e2 : exp dtyp}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_Select [] (dc, c) (dt, e1) (dt, e2)) i) (hF : opOkD3 false (.OP_Select [] (dc, c) (dt, e1) (dt, e2)) = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → mentionsD y (.OP_Select [] (dc, c) (dt, e1) (dt, e2)) = false)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_Select [] (dc, c) (dt, e1) (dt, e2)), Equiv.Corr.opdPtrOkD y = true) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op (.OP_Select [] (dc, c) (dt, e1) (dt, e2))), md)] [i] := by
  have hI0 := hI
  cases hI with
  | @select _ _ _ _ _ ct t c' a b htc ht hc h1 h2 =>
  obtain ⟨hops, hshape⟩ := Inst.wf_ok hw
  have hF' : ((Equiv.Corr.i1TyD dc = true ∨ Equiv.Corr.vecI1D dc = true) ∧ Equiv.Corr.atomD3 c = true) ∧
      Equiv.Corr.tatomD3 (dt, e1) = true ∧ Equiv.Corr.tatomD3 (dt, e2) = true := by
    simp only [opOkD3, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_nil,
      Bool.true_and] at hF
    rcases hF with ⟨⟨⟨hi, hac⟩, hx1⟩, hx2⟩ | ⟨⟨⟨hcty, hac⟩, hx1⟩, hx2⟩
    · exact ⟨⟨.inl hi, Equiv.Corr.atomD3_of_atomD2 _ (Equiv.Corr.atomD2_of_atomD hac)⟩,
        Equiv.Corr.LowerF3.tatomD3_of_intAtomD hx1, Equiv.Corr.LowerF3.tatomD3_of_intAtomD hx2⟩
    · exact ⟨⟨hcty, hac⟩, hx1, hx2⟩
  obtain ⟨⟨hcty, hac⟩, hx1, hx2⟩ := hF'
  have hpc := hP (dc, c) (by simp [Equiv.Corr.opOpdsD])
  have hp1 := hP (dt, e1) (by simp [Equiv.Corr.opOpdsD])
  have hp2 := hP (dt, e2) (by simp [Equiv.Corr.opOpdsD])
  have hcc := hops (c', ct) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hc1 := hops (a, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hc2 := hops (b, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hna : ∀ e', (e' = c ∨ e' = e1 ∨ e' = e2) → NotArgv ex e' := fun e' he' =>
    NotArgv.of_not_mentions fun y hy => by
      have := hxa y hy; rcases he' with rfl | rfl | rfl <;> simp_all [mentionsD]
  obtain ⟨v1, x1, hv1, he1, hr1, hl1, hn1⟩ := opd_sim3 hE h1 hx1 hp1 ht hc1 hL (hna _ (.inr (.inl rfl)))
  obtain ⟨v2, x2, hv2, he2, hr2, hl2, hn2⟩ := opd_sim3 hE h2 hx2 hp2 ht hc2 hL (hna _ (.inr (.inr rfl)))
  have fin : ∀ (vc : dvalue) (xc : Val), atomVal3 l (some dc) c = some vc →
      (LLVM2Lean.IR.Opd.eval ρ c' : M Val) = pure xc →
      Equiv.Ops.ResultRel.Strict μ.ι dt (Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2)
        (LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t xc x1 x2) →
      (∀ v w, Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2 = .raise_ret v →
        LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t xc x1 x2 = .ok w →
        (∀ p, PtrIn p v → LiveStackPtr μ s.mem p ∨ p.2 = some []) ∧
        Equiv.Whole.RelF3.valNoprov w = false) →
      CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s
        [((.IId x, .INSTR_Op (.OP_Select [] (dc, c) (dt, e1) (dt, e2))), md)] [.select ct t c' a b] := by
    intro vc xc hvc hec hrel hprov
    refine op_finish3 cfg f fn lb o hE hI0 hx hL hM hfr _ _ dt
      (fun r k st hst => ?_) (fun sl => ?_) (by simpa [LLVM2Lean.IR.Inst.resultTy] using ht) hrel
      (Equiv.Sim.InstrF2.NoOom.select _ _ _ _) hprov
    · rw [Equiv.Sim.VInstr.denote_exp'_select, bind_bind]
      refine (VRun_atom3 r _ c _ st vc (hst ▸ hvc)).trans ?_
      rw [bind_bind]
      refine (VRun_atom3 r _ e1 _ st v1 (hst ▸ hv1)).trans ?_
      rw [bind_bind]
      refine (VRun_atom3 r _ e2 _ st v2 (hst ▸ hv2)).trans ?_
      exact .refl _
    · simp only [LLVM2Lean.IR.Inst.exec, hec, he1, he2, pure_bind]
      exact Equiv.Ops.select_MG_all _ _ _ _
  rcases hcty with hi1 | hv1c
  · obtain rfl : dc = .DTYPE_Base (.DTYPE_I 1) := by
      unfold Equiv.Corr.i1TyD at hi1; split at hi1 <;> first | rfl | cases hi1
    obtain ⟨vc, xc, hvc, hec, hrc, -, -⟩ := opd_sim3 hE hc
      (by simp [Equiv.Corr.tatomD3, Equiv.Corr.tyD3, hac]) hpc htc hcc hL (hna _ (.inl rfl))
    refine fin vc xc hvc hec
      (Equiv.Sim.InstrF2.select_agree_all μ.ι dt t ht vc v1 v2 xc x1 x2 hrc hr1 hr2)
      fun v w hv hw' => ?_
    obtain ⟨hpv, hpw⟩ := select_i1_prov hrc hv hw'
    refine ⟨fun p hp' => ?_, ?_⟩
    · rcases hpv with rfl | rfl | hn
      · exact hl1 p hp'
      · exact hl2 p hp'
      · exact absurd hp' (hn p)
    · rcases hpw with rfl | rfl | rfl
      · exact hn1
      · exact hn2
      · exact poisonFill_noprov t
  · obtain ⟨n, rfl⟩ : ∃ n, dc = Equiv.Ops.vecI n 1 := by
      unfold Equiv.Corr.vecI1D at hv1c; split at hv1c
      · rename_i n t0
        unfold Equiv.Corr.i1TyD at hv1c; split at hv1c <;> first | exact ⟨n, rfl⟩ | cases hv1c
      · cases hv1c
    obtain ⟨vc, xc, hvc, hec, hrc, -, -⟩ := opd_sim3 hE hc
      (by simp [Equiv.Corr.tatomD3, Equiv.Corr.tyD3, hac]) hpc htc hcc hL (hna _ (.inl rfl))
    cases htc with | vec _ _ _ htc' => cases htc' with | int _ =>
    have hsh := hshape
    simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at hsh
    split at hsh
    case isFalse => cases hsh
    rename_i hsz
    obtain ⟨hsz, hbl | hbl⟩ := hsz
    · cases hbl
    cases ht with
    | vec n' dt0 t0 ht0 => ?_
    | _ => simp [LLVM2Lean.IR.Ty.boolLike] at hbl
    simp only [LLVM2Lean.IR.Ty.boolLike, LLVM2Lean.IR.Ty.vec.injEq] at hbl
    obtain rfl := Equiv.Bridge.Num.N_toNat_inj hbl.1.symm
    have hne : dtyp_is_empty (.DTYPE_Array true n' dt0) = false := by
      simp only [LLVM2Lean.IR.Ty.sized, Bool.and_eq_true, decide_eq_true_eq] at hsz
      obtain ⟨hpos, hsc⟩ := hsz
      have h0 : N.eqb n' 0 = false := by
        cases n' with
        | N0 => simp at hpos
        | Npos => rfl
      cases ht0 <;> simp_all [dtyp_is_empty, LLVM2Lean.IR.Ty.isScalar]
    have hpf : Equiv.Corr.ptrFreeD (.DTYPE_Array true n' dt0) = true := by
      have h := hx1
      simp only [Equiv.Corr.tatomD3, Bool.and_eq_true] at h
      cases ht0 <;> simp_all [Equiv.Corr.tyD3, Equiv.Corr.ptrFreeD]
    have hrel := Equiv.Ops.select_agree_vec μ.ι n' dt0 t0 ht0 hne vc v1 v2 xc x1 x2 hrc hr1 hr2
    refine fin vc xc hvc hec hrel fun v w hv hw' => ?_
    rw [hv, hw'] at hrel
    cases hrel with
    | val _ _ hvw =>
      have hnp := noPtr_of_valRel hvw (TyRel.vec n' dt0 t0 ht0)
        (tyNoPtr_of_ptrFree (TyRel.vec n' dt0 t0 ht0) hpf)
      exact ⟨fun p hp' => absurd hp' (hnp.1 p), hnp.2⟩

/-- **`extractvalue` from an aggregate with a `ptr` part.** -/
theorem extractValue_sim3_ptr {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {dt : dtyp} {e : exp dtyp} {idxs : List Vellvm.Syntax.LLVMAst.int_syntax}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_ExtractValue (dt, e) idxs) i) (hF : opOkD3 false (.OP_ExtractValue (dt, e) idxs) = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → mentionsD y (.OP_ExtractValue (dt, e) idxs) = false)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_ExtractValue (dt, e) idxs), Equiv.Corr.opdPtrOkD y = true) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op (.OP_ExtractValue (dt, e) idxs)), md)] [i] := by
  have hI0 := hI
  cases hI with
  | @extractValue _ _ _ t a is ht h1 hi =>
  obtain ⟨hops, hshape⟩ := Inst.wf_ok hw
  have ha : Equiv.Corr.tatomD3 (dt, e) = true := by
    simpa [opOkD3, Equiv.Corr.opOkD] using hF
  have hp := hP (dt, e) (by simp [Equiv.Corr.opOpdsD])
  have hc1 := hops (a, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  obtain ⟨v1, x1, hv1, he1, hr1, hl1, hn1⟩ := opd_sim3 hE h1 ha hp ht hc1 hL
    (NotArgv.of_not_mentions fun y hy => by simpa [mentionsD] using hxa y hy)
  have hsh := hshape
  simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  split at hsh
  case isFalse => cases hsh
  rename_i hsz
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hsz
  obtain ⟨t', htp⟩ := hsz.2
  obtain ⟨dt', hpd, hrt⟩ := Equiv.Sim.InstrF2.pathTy_of_path? is ht htp
  have hrel := Equiv.Ops.extract_agree μ.ι hr1 (Equiv.Corr.idxRel_of_lit hi) hpd
  refine op_finish3 cfg f fn lb o hE hI0 hx hL hM hfr _ _ dt'
    (fun r k st hst => ?_) (fun sl => ?_) (by simpa [LLVM2Lean.IR.Inst.resultTy, htp] using hrt) hrel
    (Equiv.Sim.InstrF2.NoOom.extractValue _ _) (fun v w hv hw' => ⟨fun p hp' => hl1 p
      (extract_ptrIn _ _ _ _ hv hp'), extractValue_noprov _ _ _ hw' hn1⟩)
  · rw [Equiv.Sim.InstrF2.denote_exp'_extractvalue, bind_bind]
    refine (VRun_atom3 r _ e _ st v1 (hst ▸ hv1)).trans ?_
    exact .refl _
  · simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind]
    exact Equiv.Ops.extractValue_MG _ _

/-- **`insertvalue` with an aggregate or element type that has a `ptr` part.** -/
theorem insertValue_sim3_ptr {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {dt det : dtyp} {e v : exp dtyp} {idxs : List Vellvm.Syntax.LLVMAst.int_syntax}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_InsertValue (dt, e) (det, v) idxs) i) (hF : opOkD3 false (.OP_InsertValue (dt, e) (det, v) idxs) = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → mentionsD y (.OP_InsertValue (dt, e) (det, v) idxs) = false)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_InsertValue (dt, e) (det, v) idxs), Equiv.Corr.opdPtrOkD y = true) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op (.OP_InsertValue (dt, e) (det, v) idxs)), md)] [i] := by
  have hI0 := hI
  cases hI with
  | @insertValue _ _ _ _ _ t et a xo is ht hte h1 h2 hi =>
  obtain ⟨hops, hshape⟩ := Inst.wf_ok hw
  have hF' : Equiv.Corr.tatomD3 (dt, e) = true ∧ Equiv.Corr.tatomD3 (det, v) = true := by
    simpa [opOkD3, Equiv.Corr.opOkD] using hF
  have hp1 := hP (dt, e) (by simp [Equiv.Corr.opOpdsD])
  have hp2 := hP (det, v) (by simp [Equiv.Corr.opOpdsD])
  have hc1 := hops (a, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hc2 := hops (xo, et) (by simp [LLVM2Lean.IR.Inst.opdTys])
  obtain ⟨v1, x1, hv1, he1, hr1, hl1, hn1⟩ := opd_sim3 hE h1 hF'.1 hp1 ht hc1 hL
    (NotArgv.of_not_mentions fun y hy => by have := hxa y hy; simp_all [mentionsD])
  obtain ⟨v2, x2, hv2, he2, hr2, hl2, hn2⟩ := opd_sim3 hE h2 hF'.2 hp2 hte hc2 hL
    (NotArgv.of_not_mentions fun y hy => by have := hxa y hy; simp_all [mentionsD])
  have hsh := hshape
  simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  split at hsh
  case isFalse => cases hsh
  rename_i hsz
  simp only [Bool.and_eq_true, beq_iff_eq] at hsz
  obtain ⟨dt', hpd, hrt⟩ := Equiv.Sim.InstrF2.pathTy_of_path? is ht hsz.2
  obtain rfl := TyRel.inj hrt hte
  have hrel := Equiv.Ops.insert_agree μ.ι hr1 hr2 (Equiv.Corr.idxRel_of_lit hi) hpd
  refine op_finish3 cfg f fn lb o hE hI0 hx hL hM hfr _ _ dt
    (fun r k st hst => ?_) (fun sl => ?_) (by simpa [LLVM2Lean.IR.Inst.resultTy] using ht) hrel
    (Equiv.Sim.InstrF2.NoOom.insertValue _ _ _) (fun r w hv hw' => ⟨fun p hp' =>
      (insert_ptrIn _ _ _ _ _ hv hp').elim (hl1 p) (hl2 p), insertValue_noprov _ _ _ _ hw' hn1 hn2⟩)
  · rw [Equiv.Sim.InstrF2.denote_exp'_insertvalue, bind_bind]
    refine (VRun_atom3 r _ e _ st v1 (hst ▸ hv1)).trans ?_
    rw [bind_bind]
    refine (VRun_atom3 r _ v _ st v2 (hst ▸ hv2)).trans ?_
    exact .refl _
  · simp only [LLVM2Lean.IR.Inst.exec, he1, he2, pure_bind]
    exact Equiv.Ops.insertValue_MG _ _ _

/-- **`op_sim3`, case B: some operand type has a `ptr` part**: `select`, `extractvalue` and
`insertvalue` (`select_sim3_ptr`, `extractValue_sim3_ptr`, `insertValue_sim3_ptr`); the other
operations have pointer-free operands, against `hf`, and `getelementptr` is excluded by `hg`. -/
theorem op_sim3_ptr {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {op : exp dtyp} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : ExpInstRel m sc op i) (hF : opOkD3 false op = true)
    (hg : ∀ fl dt pe idxs, op ≠ .OP_GetElementPtr fl dt pe idxs)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → mentionsD y op = false)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD op, Equiv.Corr.opdPtrOkD y = true)
    (hf : ¬ ∀ y ∈ Equiv.Corr.opOpdsD op, Equiv.Corr.ptrFreeD y.1 = true) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op op), md)] [i] := by
  have hI' := hI
  cases hI with
  | select => exact select_sim3_ptr cfg f fn lb o hE hI' hF hx hw hL hxa hM hfr hP
  | extractValue => exact extractValue_sim3_ptr cfg f fn lb o hE hI' hF hx hw hL hxa hM hfr hP
  | insertValue => exact insertValue_sim3_ptr cfg f fn lb o hE hI' hF hx hw hL hxa hM hfr hP
  | gep => exact absurd rfl (hg _ _ _ _)
  | insertElement h1 h2 =>
    exfalso; apply hf
    simp [opOkD3, opOkD, opOpdsD] at hF ⊢
    exact ⟨ptrFreeD_of_vecIntD hF.1.1.1.1, ptrFreeD_of_tyRel_vec h1 h2 hF.1.1.1.1, rfl⟩
  | @cast conv dfrom dto e _ _ _ _ _ hc =>
    exfalso; apply hf
    simp only [opOpdsD, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    rcases conv with ⟨c⟩ | ⟨c⟩ <;> try (cases c)
    all_goals simp [opOkD3, opOkD] at hF
    all_goals (try rcases hF with hF | hF) <;> simp_all [ptrFreeD_of_intTyD, ptrFreeD_of_vecIntD]
  | _ =>
    exfalso; apply hf
    simp [opOkD3, opOkD, opOpdsD] at hF ⊢
    all_goals (try rcases hF with hF | hF) <;> simp_all [ptrFreeD_of_intTyD, ptrFreeD_of_vecIntD, ptrFreeD]

end CaseB

/-- **A pure F3 operation** (every `opOkD3` operation but `getelementptr`; part 2):
`InstrF2.instr_sim2` at F3's operands (`atomD3`: `null`, pointers in aggregates). The memories
are unchanged. -/
theorem op_sim3 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {op : exp dtyp} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : ExpInstRel m sc op i) (hF : opOkD3 false op = true)
    (hg : ∀ fl dt pe idxs, op ≠ .OP_GetElementPtr fl dt pe idxs)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → mentionsD y op = false)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD op, Equiv.Corr.opdPtrOkD y = true) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op op), md)] [i] := by
  by_cases hf : ∀ y ∈ Equiv.Corr.opOpdsD op, Equiv.Corr.ptrFreeD y.1 = true
  · exact op_sim3_ptrFree cfg f fn lb o hE hI hF hx hw hL hM hfr hP hf
  · exact op_sim3_ptr cfg f fn lb o hE hI hF hg hx hw hL hxa hM hfr hP hf

end Block

end Equiv.Sim.InstrF3
