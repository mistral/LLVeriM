import Equiv.Differences.D0041
import Equiv.Sim.InstrF4Mem
import Equiv.Whole.RelF3
import Equiv.Ops.MemInvInitF4Free
import Equiv.Ops.MemInvInitF4Quiet

/-! # D-0041: LLVM2Lean's side at every oracle (DIFFERENCES.md, D-0041)

D0041.lean proves the UB of `D-0041.ll` and `D-0041-b.ll` at `Orc.zero` only. This file proves it
for every oracle, symbolically: `initModule` (no global) leaves only code blocks (`Mem.allocFunc`),
each zero bytes long whatever address the oracle gives it (`Size0`), so

- `D0041_llvm2lean_all`: the 1-byte `load i8, ptr @f` fails `Mem.check` (bounds, or an earlier
  clause), so `runAt` ends in UB at every oracle;
- `D0041_llvm2lean_b_all`: the 8-byte `store i64 0, ptr @f` fails `Mem.check` (read-only, or an
  earlier clause, or the bounds), likewise.

The UB reason is left existential. At `Orc.zero`, D0041.lean evaluates it: "out-of-bounds access"
for the load and "store to read-only memory" for the store.
-/

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L
open Equiv.Sim.InstrF4Mem (blockStep_load4_err blockStep_store4_err EvalsTo exec_load_eq')

namespace Equiv.Differences.D0041AllOracle
open Equiv.Differences.D0041 (prog progB)

/-- Every block of the memory is zero bytes long. -/
def Size0 (m : Mem) : Prop := ∀ b k, m.meta? b = some k → k.size = 0

theorem size0_empty : Size0 Mem.empty := by
  intro b k h
  simp only [Mem.meta?, Mem.empty] at h
  rcases b with _ | b
  · simp at h; subst h; rfl
  · simp at h

theorem size0_allocFunc {m mm : Mem} {c : Nat} {u l : Bool} {p : Ptr} (h0 : Size0 m)
    (e : m.allocFunc c u l = .ok (p, mm)) : Size0 mm := by
  unfold Mem.allocFunc at e
  obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok e
  intro b k h
  simp only [Mem.meta?, Array.getElem?_push] at h
  split at h
  · cases h; rfl
  · exact h0 b k h

/-- `initModule` of a module with no global and no kernel (both D-0041 programs): it returns at
every oracle, and leaves only code blocks, all zero bytes long. -/
theorem init_ret_of (m : Module) (hg : m.globals = #[]) (hk : m.kernels = []) (o : Orc) :
    ∃ s₁, (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), s₁) ∧
      Size0 s₁.mem ∧ s₁.addrs.funcs.size = m.funcs.size := by
  letI : Who := Who.main
  let I : St → Prop := fun s => Size0 s.mem
  have hb : ∀ s k, I s → I (HasTicks.bump s k) := fun s k h => h
  have hc : ∀ s c u l p mm, I s → s.mem.allocFunc c u l = .ok (p, mm) → I (s.setMem mm) :=
    fun s c u l p mm h e => size0_allocFunc (m := s.mem) h e
  have hQ : QT I (IR.initModule m) (fun _ s => I s ∧ s.addrs.funcs.size = m.funcs.size) := by
    unfold IR.initModule
    rw [ite_eq_right (by simp [Module.launchOnly, hk, hg])]
    dsimp only
    rw [hg]
    simp only [List.zip_nil_left, List.forIn_nil, pure_bind]
    rw [← Array.forIn_toList, Array.toList_empty, List.forIn_nil, pure_bind]
    refine (QT.allocCode hb (fun s c _ p mm => hc s c _ false p mm) _).bind fun funcs =>
      QT.pure_pre fun hfs => ?_
    refine (QT.allocCode hb (fun s c _ p mm => hc s c _ false p mm) _).bind fun decls =>
      QT.pure_pre fun _ => ?_
    refine QT.bind (R := fun _ => I) ?_ fun bl => ?_
    · refine QT.forIn_list (fun _ => I) fun x _ b => ?_
      refine (QT.forIn_list (fun _ => I) fun l _ b' => ?_).bind fun r => QT.pure _ fun s h => h
      refine QT.chooseInt.bind fun c => ?_
      refine (QT.liftMem (Q := fun _ => I) fun s hs => ?_).bind fun p => QT.pure _ fun s h => h
      obtain ⟨s₀, h₀, rfl⟩ := hs
      obtain ⟨p, mm, h⟩ := Mem.allocFunc_ok (HasTicks.bump s₀ .int).mem c Bool.false Bool.true
      rw [h]
      exact hc _ _ _ _ _ _ (hb _ _ h₀) h
    refine QT.bind (QT.modify (P := I) (Q := fun _ s => I s ∧ s.addrs.funcs.size = m.funcs.size) ?_)
      fun _ => QT.pure () fun _ h => h
    intro s hs; exact ⟨hs, hfs⟩
  obtain ⟨_, s₁, h, hI⟩ := hQ o St.init size0_empty
  exact ⟨s₁, h, hI⟩

/-- `initModule` of `D-0041.ll` (no global): it returns at every oracle, and leaves only code
blocks, all zero bytes long. -/
theorem init_ret (o : Orc) :
    ∃ s₁, (letI : Who := Who.main; (IR.initModule prog : M Unit)).run o St.init = .ret [] (.ok (), s₁) ∧
      Size0 s₁.mem ∧ s₁.addrs.funcs.size = 2 :=
  init_ret_of prog rfl rfl o

/-- A module with no global: every global initialiser evaluates. -/
theorem heval_of {m : Module} (hg : m.globals = #[]) : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
    ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v := by
  simp [hg]

/-- `D-0041.ll` has no global, so every global initialiser evaluates. -/
theorem heval : ∀ g ∈ prog.globals.toList, ∀ c, g.init = some c →
    ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v :=
  heval_of rfl

/-- On a memory whose blocks are all zero bytes long, a 1-byte read is UB at every pointer:
the null block, a missing block, a freed block, or the bounds clause (Mem.lean:964-976). -/
theorem loadU_i8_ub {m : Mem} (h0 : Size0 m) (q : Ptr) (a : Nat) :
    ∃ w, m.loadU (.int 8) (.val q) a = .error (.ub w) := by
  have hc : ∃ w, m.check q 1 a .read = .error (.ub w) := by
    unfold Mem.check
    by_cases hq : q.blk = 0
    · exact ⟨"null pointer dereference", by simp [hq, Mem.ub]⟩

    · simp only [hq, ↓reduceIte]
      cases hk : m.meta? q.blk with
      | none => exact ⟨_, rfl⟩
      | some k =>
        have hs := h0 _ _ hk
        dsimp only
        by_cases hf : k.live = .freed
        · exact ⟨"use after free", by simp [hf, Mem.ub]⟩
        · exact ⟨"out-of-bounds access", by simp [hf, hs, Mem.ub]⟩
  obtain ⟨w, hw⟩ := hc
  have h1 : (Ty.int 8).storable = true := by decide
  have hw' : m.check q (Ty.int 8).storeSize a .read = .error (.ub w) := hw
  exact ⟨w, by simp only [Mem.loadU, Mem.deref, bind, Except.bind, h1, hw']; rfl⟩


/-- `@f`'s address: the constant `.func 0` evaluates to the address table's entry. -/
theorem eval_func0 (ρ : Env) (o : Orc) (s : St) (p : Ptr) (h : s.addrs.funcs[0]? = some p) :
    (letI : Who := Who.main; EvalsTo ρ (Opd.const (.func 0)) o s (.ptr (.val p))) := by
  letI : Who := Who.main
  intro β k
  simp only [Opd.eval_const, Const.eval, getAddrs, bind_assoc, pure_bind]
  rw [run_bind_ret (run_get o s)]
  simp only [h, addrOf, pure_bind]

/-- **The call of `@main`**, from the state `initModule` leaves, is UB at every oracle: the
`load i8, ptr @f` reads 1 byte of a zero-byte block. -/
theorem call_ub (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule prog : M Unit)).run o St.init = .ret [] (.ok (), s₁))
    (h0 : Size0 s₁.mem) (hf2 : s₁.addrs.funcs.size = 2) :
    ∃ l w s₂, (haveI : Who := Who.main; (Module.call {} prog ⟨.fn 1, [], [], {}⟩).run o s₁) =
      .ret l (.error (.ub w), s₂) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet heval hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree heval hrun
  rw [run_call_fn (fn := prog.funcs[1]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 1 prog.funcs[1] s₁ (by decide +kernel) hA
  have h0s : Size0 (enterSt {} 1 (prog.funcs[1].attrs.meet {}) s₁).mem := h0
  have hfs : (enterSt {} 1 (prog.funcs[1].attrs.meet {}) s₁).addrs.funcs.size = 2 := hf2
  generalize enterSt {} 1 (prog.funcs[1].attrs.meet {}) s₁ = s at hAs h0s hfs
  obtain ⟨p, hp⟩ : ∃ p, s.addrs.funcs[0]? = some p :=
    ⟨s.addrs.funcs[0], Array.getElem?_eq_getElem (by omega)⟩
  obtain ⟨w, hw⟩ := loadU_i8_ub h0s p (alignOr (.int 8) 1)
  have hb : (blockStep (fnBody {} prog (Module.call {} prog) 1 prog.funcs[1] (0, #[]))).run o s =
      (blockStep (instsB {} prog (Module.call {} prog) 1 prog.funcs[1] 0
        (.ret (some (.const (.int 32 0#32)))) #[]
        [.load (.int 8) (.const (.func 0)) 1 false {} none {}])).run o s := by
    rw [fnBody_insts (b := prog.funcs[1].blocks[0]) rfl]; rfl
  rw [blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ _ o s hAs (eval_func0 _ o s p hp) _ hw] at hb
  refine ⟨[], w, s, runBM_error (b := prog.funcs[1].blocks[0]) rfl ?_⟩
  rw [← hb, fnBody_insts (b := prog.funcs[1].blocks[0]) rfl]; rfl

/-- **LLVM2Lean, every oracle**: at the entry point `IR.runAt`, `D-0041.ll` is UB whatever the
oracle answers. `@f`'s code block is zero bytes long for every placement (`Mem.allocFunc`), so the
1-byte `load` fails `Mem.check` (LLVM2Lean/IR/Memory/Mem.lean:964-976). -/
theorem D0041_llvm2lean_all :
    ∀ o, ∃ evs w s, runAt {} prog 1 [] o = .ret evs (.error (.ub w), s) := by
  intro o
  obtain ⟨s₁, hi, h0, hf2⟩ := init_ret o
  obtain ⟨l, w, s₂, hc⟩ := call_ub o s₁ hi h0 hf2
  exact ⟨_, w, _, Equiv.Whole.Glue.runAt_of_call_err hi hc⟩

/-! ### D-0041-b: the store variant (`store i64 0, ptr @f`) -/

/-- On a memory whose blocks are all zero bytes long, an 8-byte write is UB at every pointer:
the null block, a missing block, a freed block, one of the write clauses (read-only first, as for
a code block), or the bounds clause (Mem.lean:964-976). -/
theorem store_i64_ub {m : Mem} (h0 : Size0 m) (q : Ptr) (v : Val) (a : Nat)
    (hv : (Ty.int 64).admits v = true) :
    ∃ w, m.store (.int 64) (.val q) v a = .error (.ub w) := by
  have hc : ∃ w, m.check q 8 a .write = .error (.ub w) := by
    unfold Mem.check
    by_cases hq : q.blk = 0
    · exact ⟨"null pointer dereference", by simp [hq, Mem.ub]⟩
    · simp only [hq, ↓reduceIte]
      cases hk : m.meta? q.blk with
      | none => exact ⟨_, rfl⟩
      | some k =>
        have hs := h0 _ _ hk
        dsimp only
        have h8 : ¬ ((8 : Nat) = 0) := by decide
        have hb : k.size < q.off.toNat + 8 := by omega
        simp only [h8, hb, ↓reduceIte, Mem.ub]
        repeat (first | exact ⟨_, rfl⟩ | split)
  obtain ⟨w, hw⟩ := hc
  have h1 : (Ty.int 64).storable = true := by decide
  have hw' : m.check q (Ty.int 64).storeSize a .write = .error (.ub w) := hw
  exact ⟨w, by simp only [Mem.store, Mem.deref, bind, Except.bind, h1, hv, hw']; rfl⟩

/-- **The call of `@main` in D-0041-b.ll**, from the state `initModule` leaves, is UB at every
oracle: the `store i64 0, ptr @f` writes 8 bytes into a zero-byte, read-only block. -/
theorem call_ub_b (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule progB : M Unit)).run o St.init = .ret [] (.ok (), s₁))
    (h0 : Size0 s₁.mem) (hf2 : s₁.addrs.funcs.size = 2) :
    ∃ l w s₂, (haveI : Who := Who.main; (Module.call {} progB ⟨.fn 1, [], [], {}⟩).run o s₁) =
      .ret l (.error (.ub w), s₂) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval_of rfl) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (heval_of rfl) hrun
  rw [run_call_fn (fn := progB.funcs[1]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 1 progB.funcs[1] s₁ (by decide +kernel) hA
  have h0s : Size0 (enterSt {} 1 (progB.funcs[1].attrs.meet {}) s₁).mem := h0
  have hfs : (enterSt {} 1 (progB.funcs[1].attrs.meet {}) s₁).addrs.funcs.size = 2 := hf2
  generalize enterSt {} 1 (progB.funcs[1].attrs.meet {}) s₁ = s at hAs h0s hfs
  obtain ⟨p, hp⟩ : ∃ p, s.addrs.funcs[0]? = some p :=
    ⟨s.addrs.funcs[0], Array.getElem?_eq_getElem (by omega)⟩
  obtain ⟨w, hw⟩ := store_i64_ub h0s p (.int 64 (.val 0#64)) (alignOr (.int 64) 8) (by decide)
  refine ⟨[], w, s, runBM_error (b := progB.funcs[1].blocks[0]) rfl ?_⟩
  exact blockStep_store4_err _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o s hAs rfl (eval_func0 _ o s p hp)
    (.inr (.inl ⟨p, rfl⟩)) _ hw

/-- **LLVM2Lean, every oracle**, D-0041-b.ll: at the entry point `IR.runAt`, the store through
`@f` is UB whatever the oracle answers. `@f`'s code block is read-only and zero bytes long for
every placement (`Mem.allocFunc`), so the 8-byte `store` fails `Mem.check`. -/
theorem D0041_llvm2lean_b_all :
    ∀ o, ∃ evs w s, runAt {} progB 1 [] o = .ret evs (.error (.ub w), s) := by
  intro o
  obtain ⟨s₁, hi, h0, hf2⟩ := init_ret_of progB rfl rfl o
  obtain ⟨l, w, s₂, hc⟩ := call_ub_b o s₁ hi h0 hf2
  exact ⟨_, w, _, Equiv.Whole.Glue.runAt_of_call_err hi hc⟩

end Equiv.Differences.D0041AllOracle


