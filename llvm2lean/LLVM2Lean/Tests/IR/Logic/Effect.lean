import LLVM2Lean.Tests.IR.Logic.Support
import LLVM2Lean.Tests.IR.Own.Programs.Effect
import Std.Tactic.Do

/-!
# Tests: the effect check under default `-O1` attributes (`IR/Spec/Mem.lean`)

The states, programs and executable checks of `checkEffect` are in
`LLVM2Lean/Tests/IR/Own/Programs/Effect.lean`: states with a rooted activation built as entering a function
builds it (`pushAct`, then `bindRoots`), with the attributes Clang infers at default `-O1` for the
B2 functions (`bench/b2/ll/*.O1.ll`):

* `sum`: `ptr nofree noundef readonly captures(none)` under `memory(argmem: read)`;
* `add_all`: `ptr nofree noundef captures(none)` under `memory(argmem: readwrite)`;
* `copy`: `writeonly` `dst` and `readonly` `src` under `memory(argmem: readwrite)`;
* `list_len`: `memory(read, inaccessiblemem: none)`, its loads through pointers based on no
  parameter;
* a `readnone` parameter.

Then, on symbolic states with the activation entering builds: the verdicts of a store through a
`readonly` parameter (UB, by the top activation or by a caller's), of a load through a `writeonly`
one (the bytes not yet written masked), through the verdict specs and on the run itself; and the
one-fact forms `ArgPass` and `ArgNote` under a memory change.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Logic
set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Logic.Effect
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## `finalizeInit` (the `initializes` checks' states are in the definitions file) -/

/-- `finalizeInit` by its spec: a quiet return (`FinalizeQuiet`), the continuation at the finalized
memory. -/
example (i : Nat) (x : Option Val) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) (o : Orc) (s : St) (h : List Event) (hz : FinalizeQuiet i s)
    (hq : Q () o (s.setMem (finalizeMem i s)) h) :
    wp (finalizeInit i x) Q E o s h :=
  (Spec.finalizeInit i x Q E).le_wp o s h ⟨hz, hq⟩

/-- The return of a shadow whose block was freed is quiet, whatever its marks
(`ParamShadow.QuietIn.of_freed`): it neither judges (`checkFinalize_run_quietIn`) nor writes. -/
example (pr : ParamShadow) (x : Option Val) (o : Orc) (s : St) (k : BlockMeta)
    (hk : s.mem.meta? pr.blk = some k) (hf : k.live = .freed) :
    (checkFinalize pr x : M Unit).run o s = .ret [] (.ok (), s) ∧ pr.finalize s.mem = s.mem :=
  ⟨checkFinalize_run_quietIn x o (.of_freed hk hf), (ParamShadow.QuietIn.of_freed hk hf).finalize⟩

/-! ## The specs on the activation entering builds -/

/-- **A store through `sum`'s `%a` is UB** (`Act.breaks_readonly`), by the verdict spec. -/
example (q : Ptr) (mark id b : Nat) (rest : List Act) (hq : q.tags = [.arg id 0 .none])
    (k : BlockMeta) (s : St)
    (hk : s.mem.meta? q.blk = some k) (E : SemM.EPost Outcome St Event) (h : List Event)
    (hE : ∀ why, E.1 (.ub why) s h) (Q : List Nat → SemM.Assn St Event) :
    (sumAct mark id b).effectPost rest q 4 true Q E Orc.zero s h := by
  have hb : (sumAct mark id b).breaks q.tags q.blk k true = true :=
    Act.breaks_readonly (pr := { idx := 0, blk := b, readonly := true, nofree := true, addr := .none })
      (by simp [sumAct]) (by simp [hq, sumAct, Root.isArg]) rfl _ _
  simp only [Act.effectPost, hk, hb, ↓reduceIte]
  exact hE

/-! ## The full verdict, and the facts a cut map carries -/

/-- **A store through `sum`'s `%a` by the verdict spec** (`Spec.checkInstEffect_store_top`): the
top activation alone judges it (`St.TopJudges.arg`: its root, the outer activations restricting
nothing), and its verdict is UB (`readonly`), so the postcondition is the UB one. -/
example (s : St) (rest : List Act) (mark id b : Nat) (hs : s.acts = sumAct mark id b :: rest)
    (ht : s.tagged = true) (hu : (s.setActs rest).untaggedFree = true)
    (hid : rest.all (·.id != id) = true) (ρ : Env) (lvl : Nat) (q : Ptr)
    (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = [.arg id 0 .none]) (k : BlockMeta)
    (hk : s.mem.meta? q.blk = some k) (v : Opd) (E : SemM.EPost Outcome St Event) (h : List Event)
    (hE : ∀ why, E.1 (.ub why) s h) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (o : Orc) (hen : s.errnoAt q.blk = false) :
    wp (checkInstEffect ρ (.store (.int 32) v (.loc lvl) 4 false)) Q E o s h := by
  have hb : (sumAct mark id b).breaks q.tags q.blk k true = true :=
    Act.breaks_readonly (pr := { idx := 0, blk := b, readonly := true, nofree := true, addr := .none })
      (by simp [sumAct]) (by simp [hq, sumAct, Root.isArg]) rfl _ _
  refine (Spec.checkInstEffect_store_top ρ (.int 32) v lvl 4 hρ _ rest Q E).le_wp o s h
    ⟨St.TopJudges.arg hs ht hq rfl hu hid, ?_⟩
  simp only [Act.effectPost, hk, hb, ↓reduceIte]
  exact hE

/-- The same verdict on the run itself (`checkEffect_top_ub`): UB, the state unchanged. -/
example (s : St) (rest : List Act) (mark id b : Nat) (hs : s.acts = sumAct mark id b :: rest)
    (hA : s.accessFree = false) (q : Ptr) (hq : q.tags = [.arg id 0 .none]) (k : BlockMeta)
    (hk : s.mem.meta? q.blk = some k) (o : Orc) (hen : s.errnoAt q.blk = false) :
    ∃ why, (checkEffect (.val q) 4 true).run o s = .ret [] (.error (.ub why), s) :=
  checkEffect_top_ub hs hA (by simp [hq, Root.ofAct, sumAct]) rfl hk 4 true o
    (Act.breaks_readonly (pr := { idx := 0, blk := b, readonly := true, nofree := true, addr := .none })
      (by simp [sumAct]) (by simp [hq, sumAct, Root.isArg]) rfl _ _)

/-- **`ArgPass` and `ArgNote`**, the one-fact forms a cut map carries (`copy`'s `src` and `dst`),
read the activations (and `ArgNote` the root flag) only: a memory change keeps them. -/
example (s : St) (q d : Ptr) (hq : ArgPass 1 false q s) (hd : ArgNote 0 d s) (m : Mem) :
    ArgPass 1 false q (s.setMem m) ∧ ArgNote 0 d (s.setMem m) :=
  ⟨hq.of_acts rfl, hd.of_acts rfl rfl⟩

/-! ## The full verdicts and the nested judgement -/

/-- **A load through `copy`'s `dst` by the verdict spec** (`Spec.checkInstEffect_load_top`):
judged by the top activation alone, it is not UB (a read through a `writeonly` parameter reads
poison before the write, `LangRef c46feed:1833-1841`), and it masks the bytes the activation has
not written (`unreadBytes`). -/
example (s : St) (rest : List Act) (mark id d q' : Nat)
    (hs : s.acts = copyAct mark id d q' :: rest) (ht : s.tagged = true) (hid0 : id ≠ 0)
    (hu : (s.setActs rest).untaggedFree = true) (hid : rest.all (·.id != id) = true) (ρ : Env)
    (lvl : Nat) (p : Ptr) (hρ : ρ[lvl]? = some (.ptr (.val p))) (hp : p.tags = [.arg id 0 .none])
    (k : BlockMeta) (hk : s.mem.meta? p.blk = some k) (md : ValMd)
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event)
    (o : Orc) (h : List Event)
    (hQ : Q (unreadBytes Mem.since p k p.off.toNat 4 [copyAct mark id d q'], none) o s h)
    (hen : s.errnoAt p.blk = false) :
    wp (checkInstEffect ρ (.load (.int 32) (.loc lvl) 4 false md)) Q E o s h := by
  have hb : (copyAct mark id d q').breaks p.tags p.blk k false = false := by
    rw [Act.breaks_based (by simp [Act.basedOn, hp, copyAct, hid0, Root.ofAct])]
    simp [copyAct, FnAttrs.act, o1Attrs, argRW, MemEffects.uniform?, Access.allows,
      ParamShadow.blocks, hp, Root.isArg]
  have hsh : (copyAct mark id d q').params.any
      (ParamShadow.blocks (copyAct mark id d q').id p.tags false) = false := by
    simp only [Act.breaks, Bool.or_eq_false_iff] at hb; exact hb.2
  refine (Spec.checkInstEffect_load_top ρ (.int 32) lvl 4 md hρ _ rest Q E).le_wp o s h
    ⟨St.TopJudges.arg hs ht hp rfl hu hid, ?_⟩
  simp only [Act.readPost, hk, hsh, hb, Bool.false_eq_true, ↓reduceIte]
  exact hQ

/-- **A callee's store through its caller's `readonly` parameter is UB, by the caller's
activation** (`checkEffect_ub_of_breaks`): whatever the callee on top (`g`), the outer activation's
shadow forbids the store (`Act.breaks_readonly`; a live activation judges its
callees' accesses; docs: attributes and operand bundles, "Limits on the callee"). -/
example (s : St) (g : Act) (rest : List Act) (mark id b : Nat)
    (hs : s.acts = g :: sumAct mark id b :: rest) (hA : s.accessFree = false) (q : Ptr)
    (hq : q.tags = [.arg id 0 .none]) (k : BlockMeta) (hk : s.mem.meta? q.blk = some k) (o : Orc)
    (hen : s.errnoAt q.blk = false) :
    ∃ why, (checkEffect (.val q) 4 true).run o s = .ret [] (.error (.ub why), s) :=
  checkEffect_ub_of_breaks hA (by simp [hq, hs, Root.live, sumAct]) hk hen 4 true o
    (c := sumAct mark id b) (by simp [hs])
    (Act.breaks_readonly (pr := { idx := 0, blk := b, readonly := true, nofree := true, addr := .none })
      (by simp [sumAct]) (by simp [hq, sumAct, Root.isArg]) rfl _ _)

end LLVM2Lean.Tests.IR.Logic.Effect
