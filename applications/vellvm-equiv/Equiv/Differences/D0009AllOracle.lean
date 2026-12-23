import Equiv.Differences.D0009
import Equiv.Whole.UBFreeF4AlignLUBFree
import Equiv.Whole.GlueF3
import Equiv.Ops.InitModuleNoOom


/-! # D-0009, LLVM2Lean side, at every oracle (DIFFERENCES.md, D-0009)

`D0009_llvm2lean_all`: for every oracle `o`, `IR.runAt {} prog 0 argsI32 o` (the program of
`Equiv/Differences/D0009.lean`, `differences/D-0009.ll`) is UB "misaligned access". So E3
(both-allowed) is not reached: no oracle gives Vellvm's `ret 5`.

The proof is symbolic, not `decide`: `initModule` returns with no live byte (`init_ret`), the entry
passes the parameter checks (`argsOK`), the `alloca` returns for every placement answer
(`alloca_ok`, via `PlaceOk.alloca_ne_oom`), and its block has `size = 4`, `align = 4`. The
`store … align 4` passes `Mem.check`; the `load … align 8` fails it with "misaligned access",
because `Mem.check` tests the block's declared alignment (`4 % 8 ≠ 0`) and the pointer's tags are
empty, whatever address the oracle chose (LLVM2Lean/IR/Memory/Mem.lean:779). `call_ub` carries this
through `Module.call`; `Glue.runAt_of_call_err` lifts it to `runAt`.

Rule 6: `call_ub`'s hypotheses are met by an `example` at `Orc.ofList [0,0,32] []` (Vellvm's
address, `D0009.D0009_addr`), and the mutation `progA4` (the same program with the load at
`align 4`) returns 5 at that oracle (`D0009_mutant_align4`).
-/

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Differences.MemKit Equiv.Differences.D0009

namespace Equiv.Differences.D0009AllOracle
set_option maxRecDepth 100000

/-- `initModule` of `D-0009.ll` (no global) returns, with no live byte. -/
theorem init_ret (o : Orc) :
    ∃ s₁, (letI : Who := Who.main; (IR.initModule prog : M Unit)).run o St.init = .ret [] (.ok (), s₁) ∧
      Equiv.Ops.PlaceOk.liveBytes s₁.mem ≤ 0 := by
  letI : Who := Who.main
  have hg : prog.globals = #[] := rfl
  obtain ⟨u, s1, h, hl⟩ := Equiv.Ops.InitModuleNoOom.initModule_QT (m := prog) rfl
    (by simp [hg]) (by simp [hg]) (by simp [hg]) 0 (by simp [hg, Equiv.Ops.InitModuleNoOom.gsum])
    o St.init (Nat.le_of_eq Equiv.Ops.InitModuleNoOom.liveBytes_init)
  exact ⟨s1, h, by simpa [hg, Equiv.Ops.InitModuleNoOom.gsum] using hl⟩

/-- `D-0009.ll` has no global, so every global initialiser evaluates. -/
theorem heval : ∀ g ∈ prog.globals.toList, ∀ c, g.init = some c →
    ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v := by
  have hg : prog.globals = #[] := rfl
  simp [hg]

/-- After `initModule`, the null block is still block 0. -/
theorem init_null (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule prog : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    s₁.mem.meta? 0 = St.init.mem.meta? 0 := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ := Equiv.Ops.MemInvInitF4.initModule_run_inv heval hrun
  obtain ⟨-, -, hold, -⟩ := hG.blocks
  letI : Who := Who.main
  rw [hI.meta?, hF.meta?_old.2 0 (by have := hF.meta?_old.1; have := hG.blocks.2.1; have h1 : St.init.mem.blocks.size = 1 := rfl; omega),
    hold 0 (by decide)]

/-- The entry's parameter checks pass on `argsI32`: `i32 1` and the null pointer (address 0, no
    `dereferenceable`). -/
theorem argsOK (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule prog : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    Equiv.Whole.GlueF3.ArgsOKrP s₁.mem (argPairs prog.funcs[0].paramAttrs argsI32) := by
  have hp : argPairs prog.funcs[0].paramAttrs argsI32 =
      [(.int 32 (.val 1), {}), (.ptr (.val Ptr.null), {})] := by decide +kernel
  have h0 := init_null o s₁ hrun
  rw [hp]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Or.inl (Or.inl (by decide))
  · refine Or.inl (Or.inr ⟨by decide, Ptr.null, rfl, ⟨?_, ?_⟩⟩)
    · refine ⟨0, ?_, ?_, ?_⟩
      rotate_left
      · intro h; exact absurd h (by decide)
      · intro k hk
        have : ({} : ParamAttrs).forEntry.align = none := by decide
        simp [this] at hk
      have h0' : s₁.mem.meta? Ptr.null.blk = St.init.mem.meta? 0 := h0
      simp only [Mem.addrOf, h0']; rfl
    · exact Or.inl (by decide)

open Equiv.Sim.InstrF4Mem (blockStep_load4_err EvalsTo)

/-- `Mem.alloca` in a frame, below `2^63` bytes and within the placement bound, returns. -/
theorem alloca_ok (m : Mem) (size align c : Nat) (hf : m.frames ≠ []) (hs : size < Mem.maxAlloc)
    (hT : Equiv.Ops.PlaceOk.liveBytes m + size ≤ Equiv.Ops.PlaceOk.B) (hA : align ≤ Equiv.Ops.PlaceOk.B) :
    ∃ r, m.alloca size align false c = .ok r := by
  cases h : m.alloca size align false c with
  | ok r => exact ⟨r, rfl⟩
  | error e =>
    exfalso
    have hne := Equiv.Ops.PlaceOk.alloca_ne_oom m false c hT hA
    have h' := h
    unfold Mem.alloca at h'
    split at h'
    · contradiction
    · rw [ite_eq_right (by omega)] at h'
      cases ha : m.alloc size align .stack (if false = true then .dead else .alive) c with
      | ok r => rw [ha] at h'; cases h'
      | error e' =>
        obtain ⟨rfl, -⟩ := Mem.alloc_oom ha
        rw [ha] at h'; cases h'
        exact hne h

/-- The call of `@main` is UB "misaligned access" from the state `initModule` leaves, at every oracle. -/
theorem call_ub (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule prog : M Unit)).run o St.init = .ret [] (.ok (), s₁))
    (hlb : Equiv.Ops.PlaceOk.liveBytes s₁.mem ≤ 0) :
    ∃ l s₂, (haveI : Who := Who.main; (Module.call {} prog ⟨.fn 0, argsI32, [], {}⟩).run o s₁) =
      .ret l (.error (.ub "misaligned access"), s₂) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet heval hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree heval hrun
  have hf : prog.funcs[0]? = some prog.funcs[0] := rfl
  have hnr : NorecOK prog 0 s₁ := NorecOK.of_not_mem (by rw [hQ.1]; simp)
  rw [Module.call_fn {} prog hf, run_bind_ret (Equiv.Whole.GlueF3.enterFn_run_rP hf (by decide +kernel)
    (by decide +kernel) (argsOK o s₁ hrun) hnr)]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 prog.funcs[0] s₁ (by decide +kernel) hA
  have hlbs : Equiv.Ops.PlaceOk.liveBytes (enterSt {} 0 (prog.funcs[0].attrs.meet {}) s₁).mem ≤ 0 := hlb
  have hfrs : (enterSt {} 0 (prog.funcs[0].attrs.meet {}) s₁).mem.frames ≠ [] := by
    simp [enterSt, pushMem, Mem.pushFrame]
  generalize hs : enterSt {} 0 (prog.funcs[0].attrs.meet {}) s₁ = s at hAs hlbs hfrs
  have hρ : argsI32.toArray = #[.int 32 (.val 1), .ptr (.val Ptr.null)] := rfl
  rw [hρ]
  have hfin : ∀ l e s', (blockStep (fnBody {} prog (Module.call {} prog) 0 prog.funcs[0]
      (0, #[.int 32 (.val 1), .ptr (.val Ptr.null)]))).run o s = .ret l (.error e, s') →
      (runBM (fnBody {} prog (Module.call {} prog) 0 prog.funcs[0])
        (0, #[.int 32 (.val 1), .ptr (.val Ptr.null)])).run o s = .ret l (.error e, s') := by
    intro l e s' h
    refine runBM_error (b := prog.funcs[0].blocks[0]) rfl ?_
    rw [← h, fnBody_insts (b := prog.funcs[0].blocks[0]) rfl]; rfl
  have hb : (blockStep (fnBody {} prog (Module.call {} prog) 0 prog.funcs[0]
      (0, #[.int 32 (.val 1), .ptr (.val Ptr.null)]))).run o s =
      (blockStep (instsB {} prog (Module.call {} prog) 0 prog.funcs[0] 0 (.ret (some (.loc 4)))
        #[.int 32 (.val 1), .ptr (.val Ptr.null)]
        [.alloca (.int 32) 32 (.const (.int 32 1)) 4 false,
         .store (.int 32) (.const (.int 32 5#32)) (.loc 2) 4 false none {},
         .load (.int 32) (.loc 2) 8 false {} none {}])).run o s := by
    rw [fnBody_insts (b := prog.funcs[0].blocks[0]) rfl]; rfl
  -- the `alloca`: a fresh 4-byte block of alignment 4, at whatever address the oracle picks
  obtain ⟨⟨q, m2⟩, hal⟩ := alloca_ok (MemInst.charged s.mem (({} : SemCfg).cost.alloca
      (allocaStatic 0 (.const (.int 32 1))) (Ty.int 32).allocSize)) (Ty.int 32).allocSize
      (alignOr (.int 32) 4) (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) hfrs (by decide)
      (by have : (Ty.int 32).allocSize = 4 := by decide
          rw [this]; exact Nat.le_trans (Nat.add_le_add_right hlbs 4) (by decide))
      (by decide)
  rw [Equiv.Sim.InstrF3.blockStep_alloca1 {} prog (Module.call {} prog) 0 prog.funcs[0] 0 _ _ _ o s _ 4
    rfl (by decide) q m2 hal] at hb
  obtain ⟨fr, frs, x, -, -, -, hq, hm2⟩ := Mem.alloca_eq_ok hal
  have hmcb : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
    (Ty.int 32).allocSize)).blocks = s.mem.blocks := rfl
  rw [hmcb] at hq hm2
  generalize hs2 : ((FVM.HasTicks.bump s FVM.ChoiceKind.int).setMem
    (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize))).setMem m2 = s2 at hb
  have hm2' : s2.mem = m2 := by rw [← hs2]; rfl
  have hA2 : s2.accessFree = true := by rw [← hs2]; simpa [FVM.HasTicks.bump] using hAs
  have hbs : 0 < s.mem.blocks.size := by
    have h0 := init_null o s₁ hrun
    have hsz : s.mem.blocks = s₁.mem.blocks := by rw [← hs]; rfl
    have : (s₁.mem.meta? 0).isSome := by rw [h0]; rfl
    simp only [Mem.meta?] at this
    rw [hsz]
    rcases hh : s₁.mem.blocks[0]? with _ | _
    · rw [hh] at this; cases this
    · exact (Array.getElem?_eq_some_iff.1 hh).1
  -- the block: 4 bytes, alignment 4 (`alignOr (.int 32) 4`), alive, on the stack
  obtain ⟨k, hk, hks, hka, hkl, hkh, hkk⟩ : ∃ k, s2.mem.meta? q.blk = some k ∧ k.size = 4 ∧ k.align = 4 ∧
      k.live = .alive ∧ k.hidden = false ∧ k.kind = .stack := by
    rw [hm2', hm2, hq]; simp [Mem.meta?]; decide
  have hq0 : q.blk ≠ 0 := by rw [hq]; exact Nat.pos_iff_ne_zero.mp hbs
  have hqo : q.off = 0 := by rw [hq]
  have hqt : q.tags = [] := by rw [hq]
  -- the `store i32 5, align 4`: its write check passes
  have hcw : s2.mem.check q (Ty.int 32).storeSize (alignOr (.int 32) 4) .write = .ok k := by
    rw [Mem.check_eq_ok_iff]
    refine ⟨hq0, hk, by rw [hkl]; decide, hkh, fun _ => ⟨hkl, by simp [BlockMeta.readOnly, hkk]⟩, ?_, ?_, ?_,
      fun h => by cases h⟩
    · rw [hqo, hks]; decide
    · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
    · rw [hqo]; exact .inl (by decide)
  have hst : s2.mem.store (.int 32) (.val q) (.int 32 (.val 5#32)) (alignOr (.int 32) 4) =
      .ok (s2.mem.writeBytes q.blk q.off.toNat (encode (.int 32) (.int 32 (.val 5#32)))) := by
    have h1 : (Ty.int 32).storable = true := by decide
    have h2 : (Ty.int 32).admits (Val.int 32 (PVal.val 5#32)) = true := by decide
    have hcw' : s2.mem.check q 4 (alignOr (.int 32) 4) .write = .ok k := hcw
    simp [Mem.store, Mem.deref, bind, Except.bind, pure, Except.pure, h1, h2, hcw']
  rw [Equiv.Sim.InstrF3.blockStep_store {} prog (Module.call {} prog) 0 prog.funcs[0] 0 _ _ _ (.int 32) _ _ 4
    (.val q) (.int 32 (.val 5#32)) o s2 hA2 (by simp) (by simp) (.inr (.inl ⟨q, rfl⟩)) _ hst] at hb
  generalize hs3 : s2.setMem (s2.mem.writeBytes q.blk q.off.toNat (encode (.int 32) (.int 32 (.val 5#32)))) = s3 at hb
  have hA3 : s3.accessFree = true := by rw [← hs3]; simpa using hA2
  have hk3 : s3.mem.meta? q.blk = some k := by rw [← hs3]; exact hk
  -- the `load i32, align 8`: the block's alignment 4 is not a multiple of 8, whatever its address
  have hld : s3.mem.loadU (.int 32) (.val q) (alignOr (.int 32) 8) = .error (.ub "misaligned access") := by
    have hc : s3.mem.check q (Ty.int 32).storeSize (alignOr (.int 32) 8) .read =
        .error (.ub "misaligned access") := by
      have hmask : q.maskAligns 8 = false := by simp [Ptr.maskAligns, hqt]
      unfold Mem.check
      simp only [hq0, ↓reduceIte, hk3]
      simp [hkl, hks, hqo, hka, hmask, alignOr, Mem.ub]
    have h1 : (Ty.int 32).storable = true := by decide
    have hc' : s3.mem.check q 4 (alignOr (.int 32) 8) .read = .error (.ub "misaligned access") := hc
    simp [Mem.loadU, Mem.deref, bind, Except.bind, h1, hc']
  have hp : EvalsTo (((#[.int 32 (.val 1), .ptr (.val Ptr.null)] : Env).push (.ptr (.val q))).push .unit)
      (.loc 2) o s3 (.ptr (.val q)) := EvalsTo.of_pure (by simp)
  rw [blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ _ o s3 hA3 hp _ hld] at hb
  exact ⟨_, _, hfin _ _ _ hb⟩


/-- **LLVM2Lean, every oracle**: at the entry point `IR.runAt`, `D-0009.ll` is UB "misaligned access"
    whatever the oracle answers. The `alloca`'s block has alignment 4 for every placement, and the
    `align 8` load is checked against it (LLVM2Lean/IR/Memory/Mem.lean:779), not against the address. -/
theorem D0009_llvm2lean_all :
    ∀ o, ∃ evs s, runAt {} prog 0 argsI32 o = .ret evs (.error (.ub "misaligned access"), s) := by
  intro o
  obtain ⟨s₁, hi, hlb⟩ := init_ret o
  obtain ⟨l, s₂, hc⟩ := call_ub o s₁ hi hlb
  exact ⟨_, _, Equiv.Whole.Glue.runAt_of_call_err hi hc⟩

/-- Rule 6: the hypotheses of `call_ub` are met, at `Orc.ofList [0,0,32] []` (Vellvm's address). -/
example : ∃ l s₂ s₁, (haveI : Who := Who.main; (Module.call {} prog ⟨.fn 0, argsI32, [], {}⟩).run
    (Orc.ofList [0,0,32] []) s₁) = .ret l (.error (.ub "misaligned access"), s₂) := by
  obtain ⟨s₁, hi, hlb⟩ := init_ret (Orc.ofList [0,0,32] [])
  obtain ⟨l, s₂, hc⟩ := call_ub _ s₁ hi hlb
  exact ⟨l, s₂, s₁, hc⟩

-- Rule 6, mutation: the same program with the load at `align 4` is not UB; it returns 5.
ll_def progA4 "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i32, align 4
  store i32 5, ptr %p, align 4
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
"

/-- The mutated run, evaluated in the kernel. -/
theorem progA4_run : retOf (Exec.run {} progA4 (Exec.callSetup progA4 0 argsI32) (Orc.ofList [0,0,32] [])
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 5)) := by decide +kernel

/-- Rule 6, mutation: with `align 4` the load passes, at Vellvm's address, and the run returns 5. -/
theorem D0009_mutant_align4 :
    ∃ evs s, runAt {} progA4 0 argsI32 (Orc.ofList [0,0,32] []) = .ret evs (.ok (.ret (.int 32 (.val 5))), s) :=
  runAt_ret progA4_run

end Equiv.Differences.D0009AllOracle
