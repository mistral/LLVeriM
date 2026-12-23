import Equiv.Whole.UBFreeVCNoHandlers
import Equiv.Corr.FragmentF3Examples
import Equiv.Ops.MemF3InitF4ConstExamples

/-!
# The decomposition for `main`s with `argc`/`argv`

`vc_of_call` and `vc_of_call_nodecls` assume `startL … = some (f, pure vs)`,
which covers `i32 main()` and the `main`s with null arguments, not `i32 main(i32, ptr)`, whose
`mainArgsL` runs `argvSetupL` inside `M`. This file gives the third decomposition, with the
argument set-up inside the first triple (`vc_of_call_args`), a split form (`vc_of_call_args_split`:
an `initModule` triple and an argument triple, the handler conjunct after the set-up free by
`keeps_startL_args`), and the form for F4 modules with library declarations
(`vc_of_call_args_libdecls`, with `UBFreeVCNoHandlers.call_noHandlersLib`).

No statement of `UBFreeVC` changes; these are theorems.

* instance: `startL_mainArgs`: `mainargs.ll` (`define i32 @main(i32 %argc, ptr %argv)`) has a
  `startL` set-up, so `vc_of_call_args` applies;
* mutation: `not_pure_mainArgs`: that set-up is no `pure vs` (it allocates `argv`'s two blocks,
  `argsBlocks_mainArgs`, kernel evaluation), so the earlier decompositions do not apply to it.
* the same pair on the F4 argc/argv program `argc_const_f4.ll` (`startL_argcConst`,
  `not_pure_argcConst`), through the generic `startL_of_argsBlocks`/`not_pure_of_argsBlocks`.
-/

namespace Equiv.Whole.UBFreeVC

open Std.WP LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole

set_option autoImplicit false


/-- **`VC` from an initialisation-and-arguments triple and a call triple**, for every `startL` set-up
`args` (`vc_of_call` is the case `args = pure vs`). The argument set-up (`mainArgsL`, `argvSetupL`
for `i32 (i32, ptr)`) runs inside the
first triple, whose postcondition `R vs` names the arguments it built. One direction, as
`vc_of_call_stmt`. -/
theorem vc_of_call_args (m : Module) (file : String) (f : FnId) (args : M (List Val))
    (R : List Val → SemM.Assn St Event) (hs : startL m file = some (f, args))
    (hi : haveI : Who := Who.main
      Triple ((initModule m : M Unit) >>= fun _ => args) (StartPre m file)
        (fun vs o s h => R vs o s h ∧ s.atexit.handlers = []) noUB)
    (hc : ∀ vs, haveI : Who := Who.main
      Triple (Module.call {} m ⟨.fn f, vs, [], {}⟩ : M Ret) (R vs)
        (fun r _ s _ => (∃ v, r = .ret v) ∧ s.atexit.handlers = []) noUB) :
    VC m file := by
  intro f' args' hs'
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
  letI : Who := Who.main
  have e : runSetup {} m (mainSetupG m f args) =
      (((initModule m : M Unit) >>= fun _ => args) >>= fun vs =>
        runM (sem {} m) (.call ⟨.fn f, vs, [], {}⟩ rootStack)) := by
    unfold runSetup mainSetupG
    simp only [bind_assoc, pure_bind]
  rw [e]
  refine Triple.bind _ _ _ hi fun vs => ?_
  rw [runM_call_rootStack]
  refine Triple.bind _ _ _ ⟨fun o s hh hp => (hc vs).le_wp o s hh hp.1⟩ fun r => ?_
  refine ⟨fun o s hh ⟨⟨v, hv⟩, hn⟩ => ?_⟩
  subst hv
  rw [SemM.wp_eq, runM_rootStack_ret {} m v o hn]
  trivial

/-! ## The argument set-up keeps the exit state -/

/-- `argvSetupL` (two global blocks and their bytes) registers no exit handler. -/
theorem keeps_argvSetupL [Who] (file : String) :
    Fixes StG.atexit (Equiv.Sim.L.argvSetupL file : M Val) := by
  unfold Equiv.Sim.L.argvSetupL; keeps

/-- Every set-up `mainArgsL` builds keeps the exit state. -/
theorem keeps_mainArgsL [Who] {file : String} {fn : Func} {a : M (List Val)}
    (h : mainArgsL file fn = .ok a) : Fixes StG.atexit a := by
  unfold mainArgsL at h
  split at h
  · cases h
    exact Fixes.bind (keeps_argvSetupL file) fun _ => Fixes.pure' _
  · revert h
    cases (fn.ty.params.mapM _ : Except String (List Val)) with
    | error e => intro h; cases h
    | ok vs => intro h; cases h; exact Fixes.pure' _

/-- `startL`'s argument set-up keeps the exit state. -/
theorem keeps_startL_args {m : Module} {file : String} {f : FnId} {args : M (List Val)}
    (hs : startL m file = some (f, args)) :
    haveI : Who := Who.main
    Fixes StG.atexit args := by
  letI : Who := Who.main
  unfold startL at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨f₀, -, fn, -, h⟩ := hs
  revert h
  split
  · rename_i a ha
    intro h
    cases h
    exact keeps_mainArgsL ha
  · intro h; cases h


/-- **`vc_of_call_args` with the initialisation and the argument set-up split**: an `initModule`
triple ending in `R₀` with no exit handler, and a triple of the argument set-up from `R₀` to `R`
(`argvSetupL` for `i32 (i32, ptr)`). The handler conjunct after the set-up is free:
`keeps_startL_args`. -/
theorem vc_of_call_args_split (m : Module) (file : String) (f : FnId) (args : M (List Val))
    (R₀ : SemM.Assn St Event) (R : List Val → SemM.Assn St Event)
    (hs : startL m file = some (f, args))
    (hi : haveI : Who := Who.main
      Triple (initModule m : M Unit) (StartPre m file)
        (fun _ o s h => R₀ o s h ∧ s.atexit.handlers = []) noUB)
    (ha : haveI : Who := Who.main; Triple args R₀ R noUB)
    (hc : ∀ vs, haveI : Who := Who.main
      Triple (Module.call {} m ⟨.fn f, vs, [], {}⟩ : M Ret) (R vs)
        (fun r _ s _ => (∃ v, r = .ret v) ∧ s.atexit.handlers = []) noUB) :
    VC m file := by
  letI : Who := Who.main
  refine vc_of_call_args m file f args R hs (Triple.bind _ _ _ hi fun _ => ?_) hc
  exact triple_and_anyE ⟨fun o s hh hp => ha.le_wp o s hh hp.1⟩
    ⟨fun o s hh hp => ((preserves_of_fixes (keeps_startL_args hs)
      (fun a => a.handlers = [])).triple).le_wp o s hh hp.2⟩

/-- **The argc/argv decomposition for F4 modules with library declarations**
(`UBFreeVCNoHandlers.vc_of_call_libdecls` with any `startL` set-up): the call triple is `main`'s plain
return triple; both handler conjuncts come from `keeps_startL_args` and `call_noHandlersLib`. -/
theorem vc_of_call_args_libdecls (m : Module) (file : String) (f : FnId) (args : M (List Val))
    (R₀ : SemM.Assn St Event) (R : List Val → SemM.Assn St Event) (hm : Equiv.Corr.DeclsBuiltin m)
    (hs : startL m file = some (f, args))
    (hi : haveI : Who := Who.main
      Triple (initModule m : M Unit) (StartPre m file)
        (fun _ o s h => R₀ o s h ∧ s.atexit.handlers = []) noUB)
    (ha : haveI : Who := Who.main; Triple args R₀ R noUB)
    (hc : ∀ vs, haveI : Who := Who.main
      Triple (Module.call {} m ⟨.fn f, vs, [], {}⟩ : M Ret) (R vs)
        (fun r _ _ _ => ∃ v, r = .ret v) noUB) :
    VC m file := by
  letI : Who := Who.main
  refine vc_of_call_args_split m file f args (fun o s h => R₀ o s h ∧ s.atexit.handlers = [])
    (fun vs o s h => R vs o s h ∧ s.atexit.handlers = []) hs
    ⟨fun o s hh hp => SemM.wp_mono_at (EU := fun e _ _ => NotUB e) (D := DivPost.partial)
      (fun _ _ _ hq => ⟨hq, hq.2⟩) (fun _ _ _ h => h) (hi.le_wp o s hh hp)⟩
    (triple_and_anyE ⟨fun o s hh hp => ha.le_wp o s hh hp.1⟩ ⟨fun o s hh hp => ?_⟩) fun vs => ?_
  · exact ((preserves_of_fixes (keeps_startL_args hs)
      (fun a => a.handlers = [])).triple).le_wp o s hh hp.2
  · exact triple_and_anyE ⟨fun o s hh hp => (hc vs).le_wp o s hh hp.1⟩
      ⟨fun o s hh hn => (@UBFreeVCNoHandlers.call_noHandlersLib Who.main ({} : SemCfg) m hm
        _).le_wp o s hh hn.2⟩

/-! ## Rule 6 -/

/-- `mainargs.ll` (`corpus/stage0/fidelity/mainargs.ll`): `define i32 @main(i32 %argc, ptr %argv)`. -/
def mainArgsM : Module := Equiv.Corr.FragmentF3Examples.mainArgsL

/-- The number of memory blocks after `startL`'s argument set-up at `Orc.zero` (executable). -/
def argsBlocks (m : Module) (file : String) : Option Nat :=
  match startL m file with
  | none => none
  | some (_, a) => haveI : Who := Who.main
     match (a.run FVM.Orc.zero St.init) with
     | .ret _ (.ok _, s) => some s.mem.blocks.size
     | _ => none
/-- `mainargs.ll`'s set-up allocates `argv`'s two blocks (kernel evaluation). -/
theorem argsBlocks_mainArgs : argsBlocks mainArgsM "mainargs.ll" = some 3 := by decide +kernel
/-- **Rule 6, mutation of the earlier decompositions**: `mainargs.ll` (`i32 main(i32, ptr)`)
starts with a set-up that is no `pure vs`, so `vc_of_call` and `vc_of_call_nodecls` do not apply
to it; `vc_of_call_args` does (`startL_mainArgs`). -/
theorem not_pure_mainArgs : ∀ f (a : M (List Val)), startL mainArgsM "mainargs.ll" = some (f, a) → ∀ vs, a ≠ pure vs := by
  intro f a hs vs ha
  have h := argsBlocks_mainArgs
  unfold argsBlocks at h
  rw [hs, ha] at h
  simp only at h
  have : (pure vs : M (List Val)).run Orc.zero St.init = .ret [] (.ok vs, St.init) := rfl
  rw [this] at h
  have h0 : St.init.mem.blocks.size = 1 := by decide +kernel
  simp only [h0] at h
  cases h

/-- **Rule 6, instance**: `mainargs.ll` has a `startL` set-up (the argc/argv one), the premise of
`vc_of_call_args`. -/
theorem startL_mainArgs : ∃ f a, startL mainArgsM "mainargs.ll" = some (f, a) := by
  cases h : startL mainArgsM "mainargs.ll" with
  | none =>
    have := argsBlocks_mainArgs
    unfold argsBlocks at this
    rw [h] at this
    cases this
  | some p => exact ⟨p.1, p.2, rfl⟩

/-- A set-up whose run at `Orc.zero` allocates a block is no `pure vs`. -/
theorem not_pure_of_argsBlocks {m : Module} {file : String} {n : Nat}
    (hb : argsBlocks m file = some n) (hn : n ≠ 1) :
    ∀ f (a : M (List Val)), startL m file = some (f, a) → ∀ vs, a ≠ pure vs := by
  intro f a hs vs ha
  unfold argsBlocks at hb
  rw [hs, ha] at hb
  simp only at hb
  have : (pure vs : M (List Val)).run Orc.zero St.init = .ret [] (.ok vs, St.init) := rfl
  rw [this] at hb
  have h0 : St.init.mem.blocks.size = 1 := by decide +kernel
  simp only [h0, Option.some.injEq] at hb
  exact hn hb.symm

/-- A module whose set-up runs has a `startL` set-up. -/
theorem startL_of_argsBlocks {m : Module} {file : String} {n : Nat}
    (hb : argsBlocks m file = some n) : ∃ f a, startL m file = some (f, a) := by
  cases h : startL m file with
  | none => unfold argsBlocks at hb; rw [h] at hb; cases hb
  | some p => exact ⟨p.1, p.2, rfl⟩

/-! ### The F4 argc/argv program: `argc_const_f4.ll`

`fixtures/vtests/argc_const_f4.ll` (`@c = constant i32 7`, `define i32 @main(i32
%argc, ptr %argv)`: loads `@c`, adds `%argc`), the F4 program of `MemF3InitF4ConstExamples`
(`mC`, with `ModF4 qC mC` there, `modF4_C`). -/

/-- `argc_const_f4.ll`'s LLVM2Lean module. -/
def argcConstM : Module := Equiv.Ops.MemF3InitF4ConstExamples.mC

/-- Its set-up allocates `argv`'s two blocks (kernel evaluation). -/
theorem argsBlocks_argcConst : argsBlocks argcConstM "argc_const_f4.ll" = some 3 := by
  decide +kernel

/-- **Rule 6, F4 instance**: `argc_const_f4.ll` has a `startL` set-up, the premise of
`vc_of_call_args`. -/
theorem startL_argcConst : ∃ f a, startL argcConstM "argc_const_f4.ll" = some (f, a) :=
  startL_of_argsBlocks argsBlocks_argcConst

/-- **Rule 6, F4 mutation of the earlier decompositions**: `argc_const_f4.ll`'s set-up is no
`pure vs`, so only `vc_of_call_args` applies. -/
theorem not_pure_argcConst :
    ∀ f (a : M (List Val)), startL argcConstM "argc_const_f4.ll" = some (f, a) →
      ∀ vs, a ≠ pure vs :=
  not_pure_of_argsBlocks argsBlocks_argcConst (by decide)

end Equiv.Whole.UBFreeVC
