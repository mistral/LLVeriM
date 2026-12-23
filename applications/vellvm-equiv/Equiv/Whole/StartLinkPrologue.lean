import Equiv.Whole.StartLink
import Equiv.Whole.StartLinkInit
import Equiv.Whole.StartLinkWfLink
import Equiv.Ops.PlaceOk
import Equiv.Ops.MemInvLateExamples
import Equiv.Whole.ArgvStrChainClauses
import Equiv.Whole.ArgvStrChainRet
import Equiv.Sim.CallF4
import Equiv.Whole.ArgvStrChainCall
import Equiv.Whole.UBFreeOracleIndepBResume

/-!
# The start prologue and epilogue of the linked module

Linked side only (`Start.link m = .ok lm`, `lm = linkWith m main start`; `Shape`, so
`startOps` is `[]` for `i32()` (shape A) and `[argc, argv]` for `i32(i32, ptr)` (shape B),
StartLinkWfLink.lean `startFunc_A`/`startFunc_B`). From the call of the start function
`Start.startFn lm` at `s1` (the state after `initModule lm`), the machine reaches the call of
`main` above the suspended start frame in a fixed number of silent steps (A: 2, B: 10), and from
main's result above the start frame it reaches the same result on `rootStack` in 2 (`.ret`) or 1
(`.unwind`) silent steps. No step emits an event, so the output and its limit are unchanged
(`silent_iter_stmt`).

Consumers: R (`StartLinkRel`, `StackRel ... (.fn sf :: rootStack)` with `sf` the
suspended start frame here), ObsDiv alignment.

The `_stmt` defs give the statements.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkPrologue
set_option autoImplicit false

open Equiv.Whole.StartLinkWf (tyA tyB startA startB Shape)
open Equiv.Whole.StartLink (StartFileOk)

/-! ## Silent machine steps -/

/-- **`n` silent machine steps** from `x` to `y`: each step is `.ret [] (.inl _)` (no event, no
end). -/
def Silent (m : Module) (o : Orc) : Nat → MCfg → MCfg → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ x', machineT {} m o x = .ret [] (.inl x') ∧ Silent m o n x' y

/-- **Silent steps do not change the run** (so neither its events nor its output limit): the
machine's `iter` from `x` is its `iter` from `y` (`FVM.iter_unfold`, Core/Iter.lean:59). -/
def silent_iter_stmt : Prop :=
  ∀ (m : Module) (o : Orc) (n : Nat) (x y : MCfg), Silent m o n x y →
    FVM.iter (machineT {} m o) x = FVM.iter (machineT {} m o) y

/-! ## The linked module's shape -/

/-- `main`'s call is plain (F4's `CallF4` at the start function's call of `main`): no parameter
or return attributes, the default calling convention. -/
def MainPlain (main : Func) : Prop :=
  main.paramAttrs.all (· == {}) = true ∧ main.retAttrs = {} ∧ main.cc = none

/-- **Shape A** (`main : i32()`): `main` at `f`, the start function `startA f main` last. -/
def StartShapeA (lm : Module) (f : FnId) (main : Func) : Prop :=
  main.ty = tyA ∧ lm.funcs[f]? = some main ∧ lm.funcs[Start.startFn lm]? = some (startA f main)

/-- **Shape B** (`main : i32(i32, ptr)`): as A with `startB n f main`, and the two start
built-ins `argc`, `argv` declared at `n`, `n + 1`. -/
def StartShapeB (lm : Module) (n : Nat) (f : FnId) (main : Func) : Prop :=
  main.ty = tyB ∧ lm.funcs[f]? = some main ∧
    lm.funcs[Start.startFn lm]? = some (startB n f main) ∧
    lm.decls[n]? = some (Start.startDecl .argc) ∧ lm.decls[n + 1]? = some (Start.startDecl .argv)

/-- **The shape of a successful link** of an F4-shaped module (`Shape`) whose `main` is `i32()`
or `i32(i32, ptr)`: shape A or B (with `n = m.decls.size`), and the start answers it reads
(`Start.answers`, Start.lean:422): none for A, `1` then `argv`'s vector for B. -/
def shape_of_link_stmt : Prop :=
  ∀ (m lm : Module) (sc : Bool), Shape m → Start.link m sc = .ok lm →
    ∃ f main, Start.mainOf? m = some (f, main) ∧
      (main.ty = tyA → StartShapeA lm f main ∧ ∀ args env, Start.answers lm args env = []) ∧
      (main.ty = tyB → StartShapeB lm m.decls.size f main ∧
        ∀ file, Start.answers lm [file] [] = 1 :: Libc.startVecAnswers [file])

/-! ## The suspended start frame -/

/-- The start function's call of `main` (`Start.mainCall`'s `Call`). -/
def mainC (f : FnId) (main : Func) (args : List Opd) : Call :=
  { callee := .defined f, fty := main.ty, cc := main.cc,
    args := (main.ty.params.zip args).map (fun (t, o) => { ty := t, val := o }) }

theorem mainCall_eq (f : FnId) (main : Func) (args : List Opd) :
    Start.mainCall f main args = .call (mainC f main args) := rfl

/-- **The suspended start frame, shape A**: the start function at its call of `main`
(instruction 0, empty scope). -/
def startSuspA (lm : Module) (f : FnId) (main : Func) : FnFrame :=
  ArgvStrEq.callSusp {} { fn := Start.startFn lm, blk := 0, pc := 0, env := #[] }
    (mainC f main []) [] false

/-- The value `argc = 1` the start function passes (`execStart .argc`, one argument). -/
def argcV : Val := .int 32 (.val (BitVec.ofNat 32 1))

/-- **The suspended start frame, shape B**: at its call of `main` (instruction 2), its scope
`argc`, `argv`. -/
def startSuspB (lm : Module) (f : FnId) (main : Func) (arr : Ptr) : FnFrame :=
  ArgvStrEq.callSusp {} { fn := Start.startFn lm, blk := 0, pc := 2,
                          env := #[argcV, .ptr (.val arr)] }
    (mainC f main [.loc 0, .loc 1]) [argcV, .ptr (.val arr)] false

/-! ## The prologue -/

/-- The state the start function runs in: `s1` with its frame entered (`enterSt`, as
`machineT_init_fn`). -/
def enteredSt (lm : Module) (a : FnAttrs) (s1 : St) : St :=
  haveI : Who := Who.main
  enterSt {} (Start.startFn lm) (a.meet {}) s1

/-- **The prologue's end state, shape A**: only the start frame entered. -/
def prologueStA (lm : Module) (f : FnId) (main : Func) (s1 : St) : St :=
  enteredSt lm (startA f main).attrs s1

/-- **The `argv` block's contents** (`startVec 1 false`'s `initGlobal`s, Start.lean:126-129): the
file's bytes and NUL in `str`, then in `arr` the pointer to `str` and the null pointer, as
`encode .ptr` writes it (a null-pointer fragment, not the zero bytes of `argvSetupL`). -/
def argvMem (m2 : Mem) (file : String) (str arr : Ptr) : Mem :=
  (m2.writeBytes str.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes file)).writeBytes arr.blk 0
    (encode .ptr (.ptr (.val str)) ++ encode .ptr (.ptr (.val Ptr.null)))

/-- **The prologue's end state, shape B**: the start frame entered, the two oracle counters
advanced (env by `1 + 1 + len`, int by `2`), and the memory `m2` after the two allocations, with
the `argv` contents written (`argvMem`). -/
def prologueStB (lm : Module) (n : Nat) (f : FnId) (main : Func) (s1 : St) (file : String)
    (str arr : Ptr) (m2 : Mem) : St :=
  let s := enteredSt lm (startB n f main).attrs s1
  { s with ticks := { int := s1.ticks.int + 2, env := s1.ticks.env + (2 + file.utf8ByteSize) },
           mem := argvMem m2 file str arr }

/-- **The prologue, shape A**: 2 silent steps from the call of the start function on `rootStack`
to the call of `main` (no argument) above the suspended start frame. No oracle read. -/
def prologueA_stmt : Prop :=
  ∀ (lm : Module) (o : Orc) (f : FnId) (main : Func) (s1 : St),
    StartShapeA lm f main → MainPlain main → s1.active = [] → s1.acts = [] →
    Silent lm o 2 (.call ⟨.fn (Start.startFn lm), [], [], {}⟩ rootStack, s1)
      (.call ⟨.fn f, [], [], {}⟩ (.fn (startSuspA lm f main) :: rootStack),
        prologueStA lm f main s1)

/-- **The prologue, shape B**: 10 = 1 + 4 + 4 + 1 silent steps (enter; `argc`: call, env-frame
`init`, env step, resume; `argv`: call, env-frame `init`, env step, resume; call of `main`) from the call of the start function on `rootStack` to
the call of `main` with `argc = 1` and `argv = arr` above the suspended start frame. The env
oracle answers `1 :: startVecAnswers [file]` from `s1.ticks.env` on (`hEnv`); the two internal
draws are `o.int s1.ticks.int` (the strings' block `str`) and `o.int (s1.ticks.int + 1)` (the
pointers' block `arr`). -/
def prologueB_stmt : Prop :=
  ∀ (lm : Module) (o : Orc) (n : Nat) (f : FnId) (main : Func) (s1 : St) (file : String)
    (str : Ptr) (m1 : Mem) (arr : Ptr) (m2 : Mem),
    StartShapeB lm n f main → MainPlain main → StartFileOk file →
    s1.active = [] → s1.acts = [] →
    (∀ i < (1 :: Libc.startVecAnswers [file]).length,
      o.env (s1.ticks.env + i) = (1 :: Libc.startVecAnswers [file])[i]!) →
    (enteredSt lm (startB n f main).attrs s1).mem.allocGlobal (file.utf8ByteSize + 1) 8 false
      (o.int s1.ticks.int) = .ok (str, m1) →
    m1.allocGlobal 16 8 false (o.int (s1.ticks.int + 1)) = .ok (arr, m2) →
    Silent lm o 10 (.call ⟨.fn (Start.startFn lm), [], [], {}⟩ rootStack, s1)
      (.call ⟨.fn f, [argcV, .ptr (.val arr)], [.int 32, .ptr], {}⟩
          (.fn (startSuspB lm f main arr) :: rootStack),
        prologueStB lm n f main s1 file str arr m2)

/-- **The facts R matches** (`PrologueEnd`), shape B: the two new blocks are the next two ids,
offset 0, no tags; both `.global`, alive, align 8, of sizes `len + 1` and `16`; the live bytes grow
by `len + 1 + 16`; nothing else changes in the block records. -/
def PrologueEnd (s1 : St) (file : String) (str arr : Ptr) (s2 : St) : Prop :=
  str = ⟨s1.mem.blocks.size, 0, []⟩ ∧ arr = ⟨s1.mem.blocks.size + 1, 0, []⟩ ∧
  s2.mem.blocks.size = s1.mem.blocks.size + 2 ∧
  (∀ b < s1.mem.blocks.size, s2.mem.meta? b = s1.mem.meta? b) ∧
  (∃ k, s2.mem.meta? str.blk = some k ∧ k.size = file.utf8ByteSize + 1 ∧ k.align = 8 ∧
    k.kind = .global ∧ k.live = .alive) ∧
  (∃ k, s2.mem.meta? arr.blk = some k ∧ k.size = 16 ∧ k.align = 8 ∧
    k.kind = .global ∧ k.live = .alive) ∧
  Equiv.Ops.PlaceOk.liveBytes s2.mem =
    Equiv.Ops.PlaceOk.liveBytes s1.mem + (file.utf8ByteSize + 1) + 16

/-- **`PrologueEnd` holds of `prologueStB`** at the two allocations of `prologueB_stmt`. -/
def prologueEnd_stmt : Prop :=
  ∀ (lm : Module) (n : Nat) (f : FnId) (main : Func) (s1 : St) (file : String)
    (str : Ptr) (m1 : Mem) (arr : Ptr) (m2 : Mem) (c0 c1 : Nat),
    (enteredSt lm (startB n f main).attrs s1).mem.allocGlobal (file.utf8ByteSize + 1) 8 false c0
      = .ok (str, m1) →
    m1.allocGlobal 16 8 false c1 = .ok (arr, m2) →
    PrologueEnd s1 file str arr (prologueStB lm n f main s1 file str arr m2)

/-- **The two allocations are not `oom`** under the B-slack (`PlaceOk.alloc_ne_oom`), at any
draws: so they succeed. -/
def prologue_noOom_stmt : Prop :=
  ∀ (mem : Mem) (len c0 c1 : Nat),
    Equiv.Ops.PlaceOk.liveBytes mem + (len + 1) + 16 ≤ Equiv.Ops.PlaceOk.B →
    ∃ str m1 arr m2, mem.allocGlobal (len + 1) 8 false c0 = .ok (str, m1) ∧
      m1.allocGlobal 16 8 false c1 = .ok (arr, m2)

/-! ## The epilogue -/

/-- The suspended start frames of the two shapes. -/
def IsStartSusp (lm : Module) (sf : FnFrame) : Prop :=
  (∃ f main, StartShapeA lm f main ∧ MainPlain main ∧ sf = startSuspA lm f main) ∨
  (∃ n f main arr, StartShapeB lm n f main ∧ MainPlain main ∧ sf = startSuspB lm f main arr)

/-- The state after the start frame's pop: memory `mem'` (`Mem.popFrame`), the activation popped. -/
def poppedSt (s : St) (mem' : Mem) : St :=
  ((s.setMem mem').setActive s.active.tail).setActs s.acts.tail

/-- **The epilogue, a returned value**: `main`'s plain result `v` (`PlainVS`) into the start
frame takes 2 silent steps (`fnResume`, then the start function's `ret`: `leave`, `popFrame`) to
the same result on `rootStack`. -/
def epilogueRet_stmt : Prop :=
  ∀ (lm : Module) (o : Orc) (sf : FnFrame) (v : Val) (s : St) (mem' : Mem),
    IsStartSusp lm sf → (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s v) →
    s.mem.popFrame = .ok mem' →
    Silent lm o 2 (.ret (.ret v) (.fn sf :: rootStack), s)
      (.ret (.ret v) rootStack, poppedSt s mem')

/-- **The epilogue, unwinding**: an exception `e` out of `main` passes the start frame (a `call`,
no landing pad, not `nounwind`) in 1 silent step, to the same unwinding on `rootStack`. -/
def epilogueUnwind_stmt : Prop :=
  ∀ (lm : Module) (o : Orc) (sf : FnFrame) (e : Val) (s : St) (mem' : Mem),
    IsStartSusp lm sf → s.mem.popFrame = .ok mem' →
    Silent lm o 1 (.ret (.unwind e) (.fn sf :: rootStack), s)
      (.ret (.unwind e) rootStack, poppedSt s mem')

/-! ## The proofs -/

theorem silent_iter : silent_iter_stmt := by
  intro m o n
  induction n with
  | zero => intro x y h; cases h; rfl
  | succ n ih =>
    intro x y ⟨x', hx, hs⟩
    rw [FVM.iter_unfold, hx, T.ret_bind, kont_inl, T.prepend_nil]
    exact ih x' y hs

theorem allocGlobal_ok_of_bound (m : Mem) (size c : Nat) (ro : Bool)
    (h : Equiv.Ops.PlaceOk.liveBytes m + size ≤ Equiv.Ops.PlaceOk.B) :
    ∃ p m', m.allocGlobal size 8 ro c = .ok (p, m') ∧
      Equiv.Ops.PlaceOk.liveBytes m' = Equiv.Ops.PlaceOk.liveBytes m + size := by
  have hne := Equiv.Ops.PlaceOk.alloc_ne_oom m (size := size) (align := 8)
    (if ro then .const else .global) .alive c false false 0 .all false h (by decide)
  unfold Mem.allocGlobal
  generalize hr : m.alloc size 8 (if ro then .const else .global) .alive c false false 0 .all = r
  match r, hr with
  | .ok (p, m'), hr =>
    refine ⟨p, m', rfl, ?_⟩
    simpa using Equiv.Ops.InitModuleNoOom.liveBytes_alloc hr
  | .error e, hr =>
    exfalso
    unfold Mem.alloc at hr
    split at hr
    · cases hr
    · cases hr; exact hne (by unfold Mem.alloc; rename_i hp; rw [hp])

theorem prologue_noOom : prologue_noOom_stmt := by
  intro mem len c0 c1 hB
  obtain ⟨str, m1, h1, hl1⟩ := allocGlobal_ok_of_bound mem (len + 1) c0 false (by omega)
  obtain ⟨arr, m2, h2, -⟩ := allocGlobal_ok_of_bound m1 16 c1 false (by omega)
  exact ⟨str, m1, arr, m2, h1, h2⟩

theorem liveBytes_writeBytes (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte) :
    Equiv.Ops.PlaceOk.liveBytes (m.writeBytes b o bs) = Equiv.Ops.PlaceOk.liveBytes m := rfl

theorem push2_fst (bs : Array BlockMeta) (k1 k2 : BlockMeta) :
    (bs.push k1 |>.push k2)[bs.size]? = some k1 := by
  simp [Array.getElem?_push]

theorem push2_snd (bs : Array BlockMeta) (k1 k2 : BlockMeta) :
    (bs.push k1 |>.push k2)[(bs.push k1).size]? = some k2 := Array.getElem?_push_size

theorem prologueEnd : prologueEnd_stmt := by
  intro lm n f main s1 file str m1 arr m2 c0 c1 h1 h2
  have hl1 := Equiv.Ops.InitModuleNoOom.liveBytes_alloc h1
  have hl2 := Equiv.Ops.InitModuleNoOom.liveBytes_alloc h2
  have hb : (enteredSt lm (startB n f main).attrs s1).mem.blocks = s1.mem.blocks := rfl
  have hlE : Equiv.Ops.PlaceOk.liveBytes (enteredSt lm (startB n f main).attrs s1).mem =
      Equiv.Ops.PlaceOk.liveBytes s1.mem := rfl
  generalize (enteredSt lm (startB n f main).attrs s1).mem = m0 at h1 hb hlE hl1
  obtain ⟨x1, -, rfl, rfl⟩ := Mem.alloc_eq_ok h1
  obtain ⟨x2, -, rfl, rfl⟩ := Mem.alloc_eq_ok h2
  simp only [ite_true] at hl1 hl2
  refine ⟨by rw [hb], by simp [hb], ?_, ?_, ?_, ?_, ?_⟩
  · simp [prologueStB, argvMem, Mem.writeBytes, hb]
  · intro b hb'
    simp only [prologueStB, argvMem, Mem.meta?_writeBytes]
    simp only [Mem.meta?, Array.getElem?_push, Array.size_push, hb]
    have e1 : ¬ b = s1.mem.blocks.size + 1 := by omega
    have e2 : ¬ b = s1.mem.blocks.size := by omega
    simp only [e1, e2, ite_false]
  · exact ⟨_, push2_fst _ _ _, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, push2_snd _ _ _, rfl, rfl, rfl, rfl⟩
  · simp only [prologueStB, argvMem, liveBytes_writeBytes]
    rw [hl2, hl1, hlE]

open Equiv.Whole.ArgvStrEq (machineT_init_fn machineT_call_def) in
theorem prologueA : prologueA_stmt := by
  intro lm o f main s1 ⟨hty, hf, hst⟩ ⟨hpa, hra, hcc⟩ hact hacts
  have hok : entryOKr {} (startA f main) [] {} = true := rfl
  have hrn : rootsNeeded {} (startA f main) {} [] = false := rfl
  have hA : Equiv.Whole.GlueF6ArgsW.ArgsOKrP6 s1.mem (argPairs (startA f main).paramAttrs []) false :=
    by simp [argPairs, Equiv.Whole.GlueF6ArgsW.ArgsOKrP6, Equiv.Whole.GlueF3.ArgsOKrP]
  have hnr : NorecOK lm (Start.startFn lm) s1 := NorecOK.of_not_mem (by simp [hact])
  have h1 := machineT_init_fn (o := o) (tys := []) (st := rootStack) hst hok hrn hA hnr
  letI : Who := Who.main
  have hC : Equiv.Sim.CallF4.CallF4 (o := o) lm #[] (mainC f main []) f main []
      (enteredSt lm (startA f main).attrs s1) := by
    refine ⟨rfl, hf, rfl, by simp [mainC, hty, tyA], by simp [mainC, hty, tyA], rfl, rfl, rfl,
      hcc, hpa, hra, by simp [mainC, hty, tyA], ?_, by simp⟩
    intro j a w _ hw; simp at hw
  have h2 := machineT_call_def (o := o) (st := rootStack)
    (fr := runFr (Start.startFn lm) 0 0 ([] : List Val).toArray) hst rfl rfl hC (by simp) (by simp)
  refine ⟨_, h1, _, h2, ?_⟩
  simp only [Silent, startSuspA, prologueStA, mainC]
  simp

/-! ### The epilogue -/

section Epilogue
open Equiv.Whole.ArgvStrEq (callSusp)
open Equiv.Whole.ArgvStrEq.ChainRet (resumeFr)

/-- `ValMd.applyLeaf {}`'s result: a pointer without an address is poisoned. -/
def leafP (mem : Mem) : Val → Val
  | .ptr p => if (p.addr? mem).isSome then .ptr p else .ptr .poison
  | v => v

/-- `ValMd.applyPoison {}`'s result (`leafP` on the value, or on each lane of a vector). -/
def polP (mem : Mem) : Val → Val
  | .vec vs => .vec (vs.map (leafP mem))
  | v => leafP mem v

theorem leafP_ptr (mem : Mem) (p : PPtr) : ∃ q, leafP mem (.ptr p) = .ptr q := by
  by_cases h : (p.addr? mem).isSome
  · exact ⟨p, by simp [leafP, h]⟩
  · exact ⟨.poison, by simp [leafP, h]⟩

theorem leafP_idem (mem : Mem) (v : Val) : leafP mem (leafP mem v) = leafP mem v := by
  cases v with
  | ptr p =>
    by_cases h : (p.addr? mem).isSome
    · simp [leafP, h]
    · rw [show leafP mem (.ptr p) = .ptr .poison by simp [leafP, h]]; rfl
  | _ => rfl

theorem polP_idem (mem : Mem) (v : Val) : polP mem (polP mem v) = polP mem v := by
  cases v with
  | vec vs => simp [polP, List.map_map, Function.comp_def, leafP_idem]
  | ptr p =>
    obtain ⟨q, hq⟩ := leafP_ptr mem p
    show polP mem (leafP mem (.ptr p)) = leafP mem (.ptr p)
    rw [hq]; show leafP mem (.ptr q) = .ptr q
    rw [← hq, leafP_idem]
  | _ => rfl

section Run
variable [Who] {o : Orc}

theorem run_applyLeaf_empty (s : St) (v : Val) :
    (({} : ValMd).applyLeaf v : M Val).run o s = .ret [] (.ok (leafP s.mem v), s) := by
  cases v with
  | int n x => cases x <;> rfl
  | ptr p =>
    rw [ValMd.applyLeaf_ptr_mem, SemM.run_bind, run_getMem, T.ret_bind]
    cases h : p.addr? s.mem <;> simp [leafP, h] <;> rfl
  | _ => rfl

theorem run_mapM_applyLeaf_empty (s : St) : ∀ (vs : List Val),
    ((vs.mapM ({} : ValMd).applyLeaf : M (List Val))).run o s =
      .ret [] (.ok (vs.map (leafP s.mem)), s)
  | [] => rfl
  | w :: ws => by
    rw [List.mapM_cons, run_bind_ret (run_applyLeaf_empty s w),
      run_bind_ret (run_mapM_applyLeaf_empty s ws)]
    rfl

theorem run_applyPoison_empty (s : St) (v : Val) :
    (({} : ValMd).applyPoison v : M Val).run o s = .ret [] (.ok (polP s.mem v), s) := by
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    rw [run_bind_ret (run_mapM_applyLeaf_empty s vs)]; rfl
  | _ => simp only [ValMd.applyPoison]; exact run_applyLeaf_empty s _

/-- **A plain value (`PlainVS`) passes one `applyPoison {}` unchanged**: `PlainVS` is three of
them (`checkAttrsAll` at `[{}, {}]`, `{}`), and `applyPoison {}` is idempotent (`polP_idem`). -/
theorem run_applyPoison_of_plainVS {s : St} {v : Val} (hw : Equiv.Sim.CallF3.PlainVS (o := o) s v) :
    (({} : ValMd).applyPoison v : M Val).run o s = .ret [] (.ok v, s) := by
  have h := hw "" false
  rw [UBFreeOracleIndepB.R.checkAttrsAll_empty, run_bind_ret (run_applyPoison_empty s _),
    run_bind_ret (run_applyPoison_empty s _), run_applyPoison_empty] at h
  simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h
  rw [polP_idem, polP_idem] at h
  rw [run_applyPoison_empty, h.2.1]

theorem checkAttrs_empty (what : String) (v : Val) :
    (checkAttrs what {} v : M Val) = ValMd.applyPoison {} v := by
  simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
  simp

omit [Who] in
theorem copyCharge_plain {c : Call} (harg : ∀ a ∈ c.args, a.attrs = {}) : c.copyCharge {} = 0 := by
  simp only [Call.copyCharge, byvalBytes]
  refine Equiv.Sim.L.byvalBytes_plain _ _ 0 ?_
  simpa [List.all_map, List.all_eq_true] using harg

end Run

/-- **Step 1 of the epilogue**: a plain result into a suspended plain non-`tail` call resumes
the caller after the call with the result bound, at the same state. -/
theorem machineT_resume_plain {lm : Module} {o : Orc} {fr : FnFrame} {caller : Func} {c : Call}
    {ws : List Val} {st : List CallFrame} {s : St} {v : Val}
    (hf : lm.funcs[fr.fn]? = some caller) (hsa : c.attrs = {}) (hsr : c.retAttrs = {})
    (hmd : c.md = {}) (harg : ∀ a ∈ c.args, a.attrs = {})
    (hw : haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s v) :
    machineT {} lm o (.ret (.ret v) (.fn (haveI : Who := Who.main; callSusp {} fr c ws false) :: st), s) =
      .ret [] (.inl (.exec (.fn (resumeFr (haveI : Who := Who.main; callSusp {} fr c ws false) v)) st, s)) := by
  letI : Who := Who.main
  have hres : (callResult c {} ws v {} : M Val).run o s = .ret [] (.ok v, s) := by
    rw [UBFreeOracleIndepB.R.callResult_plain v hsa hsr hmd harg]; exact hw _ false
  have hR : (fnResume lm (callSusp {} fr c ws false) (.ret v) : M (CallFrame ⊕ Ret)).run o s =
      .ret [] (.ok (.inl (.fn (resumeFr (callSusp {} fr c ws false) v))), s) := by
    simp only [fnResume, callSusp, copyCharge_plain harg, releaseCopies_zero, func?_of hf, pure_bind,
      Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_ret hres]; rfl
  unfold machineT SemM.cstep
  simp only [mstep_ret_cons, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.retK st) p.fst, p.snd)) <$>
    (fnResume lm (callSusp {} fr c ws false) (.ret v) : M (CallFrame ⊕ Ret)).run o s = _
  rw [hR]; rfl

/-- **Step 2 of the epilogue**: a function with no parameter, no attribute, not variadic, at its
`ret` of local `k` holding the plain `v`, leaves with `v` and its frame popped. -/
theorem machineT_ret_loc {lm : Module} {o : Orc} {fr : FnFrame} {fn : Func} {b : Block} {k : Nat}
    {st : List CallFrame} {s : St} {v : Val} {m' : Mem}
    (hf : lm.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hpc : b.insts[fr.pc]? = none) (ht : b.term = .ret (some (.loc k))) (hk : fr.env[k]? = some v)
    (hva : fn.ty.varargs = false) (hnr : fn.attrs.noreturn = false) (hpa : fn.paramAttrs = [])
    (hra : fn.retAttrs = {})
    (hv : haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s v)
    (hp : s.mem.popFrame = .ok m') :
    machineT {} lm o (.exec (.fn fr) st, s) = .ret [] (.inl (.ret (.ret v) st, poppedSt s m')) := by
  letI : Who := Who.main
  have hL := Equiv.Sim.L.run_leaveU_ret (o := o) (ρ := fr.env) (v := v) hva hnr
    (by rw [hpa]; rfl) (by rw [Func.outerWhy?_isSome, hpa, hra]; rfl) (by rw [hpa]; rfl) hp
  have hstep : (fnStep {} lm fr : M StepRes).run o s =
      .ret [] (.ok (.inr (.inl (.ret v))), poppedSt s m') := by
    simp only [fnStep, func?_of hf, block?_of hb, pure_bind, hpc, ht, Opd.eval, hk, hra,
      checkAttrs_empty]
    rw [run_bind_ret (run_applyPoison_of_plainVS hv), leave_eq, run_bind_ret hL]
    rfl
  unfold machineT SemM.cstep
  simp only [mstep_exec, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$>
    (fnStep {} lm fr : M StepRes).run o s = _
  rw [hstep]; rfl

/-- **The unwinding epilogue's step**: an exception into a suspended plain non-`tail` `call` of
a function with no parameter, not variadic, not `nounwind`, passes the frame and pops it. -/
theorem machineT_unwind_plain {lm : Module} {o : Orc} {fr : FnFrame} {caller : Func} {c : Call}
    {ws : List Val} {st : List CallFrame} {s : St} {e : Val} {m' : Mem}
    (hf : lm.funcs[fr.fn]? = some caller) (hsa : c.attrs = {}) (harg : ∀ a ∈ c.args, a.attrs = {})
    (hva : caller.ty.varargs = false) (hnu : caller.attrs.nounwind = false)
    (hpa : caller.paramAttrs = []) (hp : s.mem.popFrame = .ok m') :
    machineT {} lm o (.ret (.unwind e) (.fn (haveI : Who := Who.main; callSusp {} fr c ws false) :: st), s) =
      .ret [] (.inl (.ret (.unwind e) st, poppedSt s m')) := by
  letI : Who := Who.main
  have hR : (fnResume lm (callSusp {} fr c ws false) (.unwind e) : M (CallFrame ⊕ Ret)).run o s =
      .ret [] (.ok (.inr (.unwind e)), poppedSt s m') := by
    simp only [fnResume, callSusp, copyCharge_plain harg, releaseCopies_zero, func?_of hf, pure_bind,
      Bool.false_eq_true, ↓reduceIte, hsa, show ({} : FnAttrs).nounwind = false from rfl,
      UBFreeOracleIndepB.R.unwindArgs_plain _ _ harg, UBFreeOracleIndepB.R.unwindCopies_plain _ _ harg,
      padFor, vaExit_of_novar hva, hnu, hpa, exitParams, popFrame_mem, bind_assoc]
    rw [run_bind_ret (by rw [run_memWrite, hp]), run_bind_ret (run_modify _ o _)]
    rfl
  unfold machineT SemM.cstep
  simp only [mstep_ret_cons, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.retK st) p.fst, p.snd)) <$>
    (fnResume lm (callSusp {} fr c ws false) (.unwind e) : M (CallFrame ⊕ Ret)).run o s = _
  rw [hR]; rfl

theorem mainC_attrs (f : FnId) (main : Func) (args : List Opd) :
    ∀ a ∈ (mainC f main args).args, a.attrs = {} := by
  intro a ha; simp only [mainC, List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; rfl

theorem epilogueRet : epilogueRet_stmt := by
  intro lm o sf v s mem' hS hw hp
  rcases hS with ⟨f, main, ⟨-, -, hst⟩, -, rfl⟩ | ⟨n, f, main, arr, ⟨-, -, hst, -, -⟩, -, rfl⟩
  · refine ⟨_, machineT_resume_plain hst rfl rfl rfl (mainC_attrs f main []) hw, ?_⟩
    refine ⟨_, machineT_ret_loc (k := 0) hst rfl rfl rfl (by simp [resumeFr, callSusp]) rfl rfl rfl rfl hw hp, rfl⟩
  · refine ⟨_, machineT_resume_plain hst rfl rfl rfl (mainC_attrs f main _) hw, ?_⟩
    refine ⟨_, machineT_ret_loc (k := 2) hst rfl rfl rfl (by simp [resumeFr, callSusp]) rfl rfl rfl rfl hw hp, rfl⟩

theorem epilogueUnwind : epilogueUnwind_stmt := by
  intro lm o sf e s mem' hS hp
  rcases hS with ⟨f, main, ⟨-, -, hst⟩, -, rfl⟩ | ⟨n, f, main, arr, ⟨-, -, hst, -, -⟩, -, rfl⟩
  · exact ⟨_, machineT_unwind_plain hst rfl (mainC_attrs f main []) rfl rfl rfl hp, rfl⟩
  · exact ⟨_, machineT_unwind_plain hst rfl (mainC_attrs f main _) rfl rfl rfl hp, rfl⟩

end Epilogue

section Shape

theorem link_parts {m lm : Module} {sc : Bool} (h : Start.link m sc = .ok lm) :
    ∃ f main start, Start.mainOf? m = some (f, main) ∧
      Start.startFunc m.decls.size f main (Start.startOps m main) (Start.envGlobals m sc) = some start ∧
      lm = Start.linkWith m main start sc := by
  unfold Start.link at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i f main hm
  split at h
  · cases h
  rename_i start hs
  split at h
  · cases h; exact ⟨f, main, start, hm, hs, rfl⟩
  · cases h

theorem mainOf?_get {m : Module} {f : FnId} {main : Func} (h : Start.mainOf? m = some (f, main)) :
    m.funcs[f]? = some main := by
  unfold Start.mainOf? at h
  cases hf : m.funcs.findIdx? (·.name == "main") with
  | none => simp [hf] at h
  | some g =>
    simp only [hf] at h
    cases hg : m.funcs[g]? with
    | none => simp [hg] at h
    | some x => simp [hg] at h; obtain ⟨rfl, rfl⟩ := h; exact hg

theorem decls_noStart {m : Module} (hS : Shape m) :
    m.decls.toList.filterMap (fun d => Libc.StartFn.ofName? d.name) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro d hd
  obtain ⟨g, hg, hl⟩ := hS.lib d hd
  cases h : Libc.StartFn.ofName? d.name with
  | none => rfl
  | some op =>
    exfalso
    have hn : op.name = d.name := by
      unfold Libc.StartFn.ofName? at h
      simpa using List.find?_some h
    unfold Decl.builtin? at hg
    rw [← hn] at hg
    cases op <;> simp only [Libc.StartFn.name] at hg
    · rw [show Libc.Fn.ofName? "__llvm2lean.argc" = some (.start .argc) by decide +kernel] at hg
      simp only [Option.filter_some] at hg
      split at hg <;> cases hg
      rcases hl with h | h | h | h <;> cases h
    · rw [show Libc.Fn.ofName? "__llvm2lean.argv" = some (.start .argv) by decide +kernel] at hg
      simp only [Option.filter_some] at hg
      split at hg <;> cases hg
      rcases hl with h | h | h | h <;> cases h
    · rw [show Libc.Fn.ofName? "__llvm2lean.envp" = some (.start .envp) by decide +kernel] at hg
      simp only [Option.filter_some] at hg
      split at hg <;> cases hg
      rcases hl with h | h | h | h <;> cases h

theorem shape_of_link : shape_of_link_stmt := by
  intro m lm sc hS hL
  obtain ⟨f, main, start, hm, hs, rfl⟩ := link_parts hL
  have hf := mainOf?_get hm
  have hlt : f < m.funcs.size := (Array.getElem?_eq_some_iff.1 hf).1
  have hsz : Start.startFn (Start.linkWith m main start sc) = m.funcs.size := by
    simp [Start.startFn, Start.linkWith]
  have hst : (Start.linkWith m main start sc).funcs[Start.startFn (Start.linkWith m main start sc)]? =
      some start := by
    rw [hsz]; simp [Start.linkWith]
  have hff : (Start.linkWith m main start sc).funcs[f]? = some main := by
    simp only [Start.linkWith, Array.getElem?_push, Nat.ne_of_lt hlt, ↓reduceIte, hf]
  rw [hS.envGlobals] at hs
  refine ⟨f, main, hm, fun hty => ?_, fun hty => ?_⟩
  · have hops : Start.startOps m main = [] := by rw [hS.startOps]; simp [hty, tyA]
    rw [hops, Equiv.Whole.StartLinkWf.startFunc_A hty] at hs
    cases hs
    refine ⟨⟨hty, hff, hst⟩, fun args env => ?_⟩
    simp [Start.answers, Start.linkWith, hops, decls_noStart hS]
  · have hops : Start.startOps m main = [.argc, .argv] := by rw [hS.startOps]; simp [hty, tyB]
    rw [hops, Equiv.Whole.StartLinkWf.startFunc_B hty] at hs
    cases hs
    refine ⟨⟨hty, hff, hst, ?_, ?_⟩, fun file => ?_⟩
    · simp [Start.linkWith, hops]
    · simp [Start.linkWith, hops]
    · simp only [Start.answers, Start.linkWith, hops, Array.toList_append, List.filterMap_append,
        decls_noStart hS, List.nil_append]
      simp [Start.startDecl, Libc.StartFn.ofName?, Libc.StartFn.name]

end Shape

end Equiv.Whole.StartLinkPrologue
