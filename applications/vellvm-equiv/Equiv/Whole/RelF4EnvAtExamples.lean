import Equiv.Whole.RelF4EnvAt

/-!
# `OutOkAt` / `EnvOkL4` are met beyond `LibOk`, and reject bad answers (rule 6)

`RelF4EnvAt.EnvOkL4` (the premise of `call_step4_*_env`) and `LibIOEnvAt.OutOkAt` (the premise of
`LibIOEnvAt`'s `puts`/`putchar` lemmas) at concrete oracles:

* `orcEnv2` (every environment answer `2`): `OutOkAt` at every state and attributes
  (`outOkAt_env2`: answer `2` decodes to `exit`, not allowed for an output call, so `outAct` falls
  back to `ret`; `2` is even), hence `EnvOkL4` at every segment (`envOkL4_env2`), while `LibOk`'s
  `∀ n, o.env n = 0` fails (`not_zero_env2`). There `puts` returns `2`, not `1`
  (`putsRet_env2`), the value the `_env` copies push in the dead slot.
* Mutations: every answer `3` decodes to `abort` at plain attributes (`not_outOkAt_env3`); a
  first answer `0` and an odd second answer break `even` (`not_outOkAt_odd`).
* **A call that does not read the environment**:
  `putchar(poison)` at `orcEnv3` (every environment answer `3`). LLVM2Lean's call is UB at the
  prelude and leaves the state, so the environment counter, unchanged
  (`putchar_poison_env3`, `putchar_poison_tick`). `LibChoiceOk`'s `putchar` arm holds there
  vacuously (`libChoiceOk_putchar_poison`), while `OutOkAt` fails at that very state
  (`not_outOkAt_env3`). So an unguarded per-call `OutOkAt` premise is not implied by `LibOk'`;
  the guarded premise must hold at this call.
-/

namespace Equiv.Whole.RelF4EnvAtExamples

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.LibIOEnvAt Equiv.Whole.RelF4EnvAt

/-- Internal answers `0`, environment answers `2`. -/
def orcEnv2 : Orc := ⟨fun _ => 0, fun _ => 2⟩

theorem outAct_two (a : FnAttrs) : Libc.outAct a 2 = .ret := by
  unfold Libc.outAct EnvAct.decode; simp [EnvAct.ofAnswer]

theorem outOkAt_env2 (a : FnAttrs) (s : St) : OutOkAt a orcEnv2 s :=
  ⟨by simp only [orcEnv2, outAct_two]; decide, by simp only [orcEnv2, outAct_two]; decide,
    by simp [orcEnv2]⟩

/-- **Instance**: `EnvOkL4` holds at `orcEnv2` for every module and segment. -/
theorem envOkL4_env2 (m : Module) (cl : Equiv.Whole.GlueF1.SegL) : EnvOkL4 m orcEnv2 cl :=
  fun s _ _ _ _ => outOkAt_env2 _ s

/-- … beyond `LibOk`'s environment conjunct. -/
theorem not_zero_env2 : ¬ ∀ n, orcEnv2.env n = 0 := fun h => absurd (h 0) (by decide)

/-- `puts`'s LLVM2Lean result at `orcEnv2`: `2`. -/
theorem putsRet_env2 (n : Nat) : putsRet orcEnv2 n = .int 32 (.val (BitVec.ofNat 32 2)) := by
  simp [putsRet, orcEnv2]

/-- **Mutation**: answer `3` decodes to `abort` at plain attributes; `OutOkAt` fails. -/
theorem not_outOkAt_env3 (s : St) : ¬ OutOkAt {} ⟨fun _ => 0, fun _ => 3⟩ s := fun h =>
  h.noAbort (by unfold Libc.outAct EnvAct.decode; simp [EnvAct.ofAnswer])

/-- **Mutation**: an odd second answer (`writeOrFail` writes a strict prefix); `OutOkAt` fails. -/
theorem not_outOkAt_odd (a : FnAttrs) (s : St) :
    ¬ OutOkAt a ⟨fun _ => 0, fun n => if n = HasTicks.tick s .env then 0 else 1⟩ s := fun h => by
  have := h.even
  simp at this

/-! ## `putchar(poison)`: no environment read -/

/-- Internal answers `0`, environment answers `3` (`abort` at plain attributes). -/
def orcEnv3 : Orc := ⟨fun _ => 0, fun _ => 3⟩

section Poison
local instance : Who := Who.main

/-- `putchar(poison)` at `orcEnv3`: UB at the prelude, state unchanged (`LibIOF4.L.putchar_call_poison`). -/
theorem putchar_poison_env3 (m : Module) (d : DeclId) (dc : Decl) (tys : List Ty) (site : FnAttrs)
    (s : St) (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .putchar)
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) :
    (Module.call {} m ⟨.decl d, [Val.poisonOf (.int 32)], tys, site⟩ : M Ret).run orcEnv3 s =
      .ret [] (.error (.ub "poison argument to a library function"), s) :=
  Equiv.Whole.LibIOF4.L.putchar_call_poison m d dc tys site orcEnv3 s hd hb hpa

/-- … so the call reads no environment answer: the counter after it is the one before it. -/
theorem putchar_poison_tick (m : Module) (d : DeclId) (dc : Decl) (tys : List Ty) (site : FnAttrs)
    (s : St) (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .putchar)
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) :
    ∃ r s', (Module.call {} m ⟨.decl d, [Val.poisonOf (.int 32)], tys, site⟩ : M Ret).run orcEnv3 s =
      .ret [] (r, s') ∧ HasTicks.tick s' .env = HasTicks.tick s .env :=
  ⟨_, _, putchar_poison_env3 m d dc tys site s hd hb hpa, rfl⟩

end Poison

/-- `LibChoiceOk`'s `putchar` arm holds at a step that does not advance the environment counter,
whatever the answers: in particular at `putchar(poison)` at `orcEnv3`. -/
theorem libChoiceOk_putchar_poison (o : Orc) (e : EnvFrame) (dc : Decl) (s s' : St)
    (hb : dc.builtin? = some .putchar) (ht : HasTicks.tick s' .env = HasTicks.tick s .env) :
    LibChoiceOk o e dc s s' := by
  unfold LibChoiceOk; rw [hb, ht]
  exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (by omega)⟩

/-- … while `OutOkAt` fails at that state: an unguarded `OutOkAt` premise at this call would be false
under a `LibOk'` oracle. -/
theorem not_outOkAt_poison_env3 (s : St) : ¬ OutOkAt {} orcEnv3 s := not_outOkAt_env3 s

end Equiv.Whole.RelF4EnvAtExamples
