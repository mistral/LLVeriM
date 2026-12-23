import LLVM2Lean.Tests.IR.Own.Programs.Effect
import LLVM2Lean.IR.Own
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.AttrContract
import LLVM2Lean.IR.Own.Concrete

/-!
# Loads and stores through a rooted parameter under its own activation, in body mode

`effMod`'s `set(ptr noundef captures(none) %p, i64 %i, i32 %v)` under `memory(argmem: readwrite)`
(`LLVM2Lean/Tests/IR/Own/Programs/Effect.lean`): entered with roots (Clang's default `-O1`), its parameter
carries its activation's root, and the store's effect check is the activation's verdict, through
the policy (`body_checkInstEffect_pol`, the verdict `WriterInvG.polW`), no longer the fast path. The
block is walked by `llvm_bwalk` in body mode, function `g` of any module, inside the call from `s₀`:
the array owned by its values with its write guards (`ownReadsG`, `body_storeInt32R`), the frame pop
giving the caller its stack and blocks back (`body_popFrame_keptG`, `KeptG`). The facts at the entry
come from the declaration's attributes (`WriterInvG.ofAttrs`), and the contract applies at the
state a concrete call enters (`set_body_applies`).

`effMod`'s `get(ptr noundef readonly captures(none) %p)` under `memory(argmem: read)` reads
`p[1]` the same way: the load's check by the activation's verdict on a read through `%p`
(`ArgPassR`, from `get`'s attributes at the entry), the bytes owned (`ownArr`, `body_loadInt32J`);
`get_body_applies` at a concrete call's entry. The third function, `put`'s noted store through a
`writeonly` parameter, is walked over owned memory in `LLVM2Lean/Tests/IR/Logic/O1Effects.lean` (`put_body`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp
open LLVM2Lean.Tests.IR.Logic.Effect (effMod)

set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Own.Body.Effect

/-- The measure: one block, no jump. -/
def μ (_ : Label × Env) : Nat := 0

section
variable [Who]

/-- The cut map: the entry only. -/
abbrev cutE (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 32)) (i : BitVec 64)
    (v : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.ptr (.val p), .int 64 (.val i), .int 32 (.val v)]) ∧
    Body stL R [ownReadsG m₀ 32 p Perm.full .write 4 xs] (WriterInvG g s₀ p) s

/-- **`set`'s block in body mode**, at the frame `R`, under its activation's verdicts on `%p`
(`WriterInvG`): it returns, the array holding `v` at `i`, the caller its stack and blocks
(`KeptG s₀`); no UB. -/
abbrev BE (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 32))
    (i : BitVec 64) (v : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : Prop :=
  ⦃fun _ s _ => Body stL R [ownReadsG m₀ 32 p Perm.full .write 4 xs] (WriterInvG g s₀ p) s⦄
    fnBody {} mdl call g effMod.f1 (0, #[.ptr (.val p), .int 64 (.val i), .int 32 (.val v)])
  ⦃fun r _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun res =>
      (r = .ret .unit ∧ KeptG s₀ s) ∧ ownReadsG m₀ 32 p Perm.full .write 4 (xs.set i.toNat v) res)
      (stL.get s);
    (fun j' => ⌜μ j' < μ (0, #[.ptr (.val p), .int 64 (.val i), .int 32 (.val v)])⌝ ⊓
      cutE g s₀ m₀ p xs i v R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

/-- The activations entering `set` from `s₀` builds. -/
abbrev setActs (s₀ : St) : List Act := (effMod.f1.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `set`'s body receives for the caller's `a`: its roots pruned, under the new root
`arg s₀.nextAct 0 none` (`captures(none)`). -/
abbrev setArg (a : Ptr) (s₀ : St) : Ptr :=
  { a.pruneRoots (setActs s₀) with
    tags := .arg s₀.nextAct 0 .none :: (a.pruneRoots (setActs s₀)).tags }

end

section
variable {w : Who}

/-- `set`'s block, walked by `llvm_bwalk`. -/
theorem blkE (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 32))
    (i : BitVec 64) (hi : i.toNat < xs.length) (v : BitVec 32)
    (hB₀ : (globOf s₀.mem).blocks = (globOf m₀).blocks) (hR₀ : Room m₀ p (xs.length * 4))
    (call : CallTarget → M Ret) (R : LProp) : BE mdl g s₀ m₀ p xs i v call R := by
  have hl : xs.set (i.toNat * 4 / 4) (i32D (.int 32 (.val v))) = xs.set i.toNat v := by
    rw [Nat.mul_div_cancel _ (by decide)]; rfl
  have hchk := fun ρ ins Q EU => LTriple.bodySpec0 (L := stL)
    (body_checkInstEffect_pol (w := w) ρ ins (WriterInvG g s₀ p) DivPost.total) R
    [ownReadsG m₀ 32 p Perm.full .write 4 xs] Q EU
  llvm_bwalk [hchk, LTriple.bodySpecAtLit (body_storeInt32R (WriterInvG g s₀ p)
      (fun _ h => h.inG.blocks.trans hB₀) (WriterInvG.keep g s₀ p) xs (i.toNat * 4)
      (.int 32 (.val v)) (by omega) (by omega) rfl DivPost.total) R
      [ownReadsG m₀ 32 p Perm.full .write 4 xs]
      [ownReadsG m₀ 32 p Perm.full .write 4 (xs.set (i.toNat * 4 / 4) (i32D (.int 32 (.val v))))]
      [] [] rfl rfl,
    LTriple.bodySpec0 (body_popFrame_keptG s₀ (WriterInvG g s₀ p) (fun _ h => h.inG)
      DivPost.total) R
      [ownReadsG m₀ 32 p Perm.full .write 4 (xs.set (i.toNat * 4 / 4) (i32D (.int 32 (.val v))))]]
  all_goals rename_i hb
  case vc1 =>
    rw [Logic.allocSize_arr4_i8]
    exact ((GuardsKept.of_blocks (hb.facts.inG.blocks.trans hB₀)).room hR₀).mono (by omega)
  case vc2 => exact ⟨_, rfl, hb.facts.polW _ _⟩
  case vc3 => rw [hl] at hb; exact hb.toPost1 rfl

/-- **`set`'s body inside the call from `s₀`, under its own `memory(argmem: readwrite)`
activation**, function `g` of any module: over the array owned in full by its values `xs` with its
write guards off `m₀` (whose blocks are the caller's), `p[i] = v` with the store judged by the
activation (`WriterInvG`): it returns, the array holds `xs.set i v`, the caller gets its stack and
blocks back; no UB, no divergence. -/
theorem set_body (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 32))
    (i : BitVec 64) (hi : i.toNat < xs.length) (v : BitVec 32)
    (hB₀ : (globOf s₀.mem).blocks = (globOf m₀).blocks) (hR₀ : Room m₀ p (xs.length * 4))
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g effMod.f1)
        (0, #[.ptr (.val p), .int 64 (.val i), .int 32 (.val v)]))
      (fun _ s _ r => WriterInvG g s₀ p s ∧ ownReadsG m₀ 32 p Perm.full .write 4 xs r)
      (fun r _ s _ res => (r = .ret .unit ∧ KeptG s₀ s) ∧
        ownReadsG m₀ 32 p Perm.full .write 4 (xs.set i.toNat v) res)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cutE g s₀ m₀ p xs i v) μ _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ⟨fun o s hh ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (blkE mdl g s₀ m₀ p xs i hi v hB₀ hR₀ call R).le_wp o s hh hb

/-! ## At a concrete state -/

/-- A writable global block of the `int`s `5, 9`, aligned to 4. -/
def wMem : Mem := globalsMem [.ints 32 [5, 9] 4]

/-- The caller's state: the block, nothing active. -/
def sW : St := { mem := wMem }

/-- The arguments: the block's start, `i = 1`, `v = 7`. -/
abbrev args : List Val := [.ptr (.val (gptr 0)), .int 64 (.val 1), .int 32 (.val 7)]

/-- Inside `set` (function 1 of `effMod`) entered from `sW`, with roots. -/
def sWIn : St := (enterR {} 1 effMod.f1 {} args sW).2

theorem sWIn_mem : sWIn.mem = pushMem {} 1 wMem := by
  unfold sWIn; rw [enterR_mem]; rfl

/-- **At the entry, the activation's verdicts on `%p`** from `set`'s attributes
(`WriterInvG.ofAttrs`: a read and a write through `%p` granted under `memory(argmem: readwrite)`). -/
theorem sWIn_inv : WriterInvG 1 sW (setArg (gptr 0) sW) sWIn := by
  have hroot : rootsNeeded {} effMod.f1 {} args = true := by
    root_simp [show (gptr 0).blk ≠ 0 by decide]
  have he := EnteredR.enter (f := 1) sW hroot
  have hm : sWIn.mem.blocks = sW.mem.blocks := by rw [sWIn_mem]; rfl
  exact .ofAttrs he hm
    ⟨.of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false,
      .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl true⟩
    (acts := setActs sW) (fun c hc => List.mem_cons_of_mem _ hc) rfl rfl (by decide) (by decide)

/-- **`set_body`'s precondition holds at `sWIn`**, the array owned by its values `[5, 9]` with its
write guards read off the same memory: it sets `p[1] = 7` under the activation's verdict. -/
theorem set_body_applies (call : CallTarget → M Ret) :
    FVM.Memory.Applies (set_body (w := Who.main) effMod 1 sW sWIn.mem (setArg (gptr 0) sW)
      [5#32, 9#32] 1#64 (by decide) 7#32 (by rw [sWIn_mem]; rfl)
      (by rw [sWIn_mem]; decide +kernel) call) sWIn :=
  fun _ _ => ⟨by show sWIn.mem.Wf; rw [sWIn_mem]
                 exact Mem.Wf.pushFrameB (globalsMem_wf _ _) (pushFrameB_of_room trivial),
    own_pure_and sWIn_inv (by
      show own _ sWIn.mem
      exact own_ownReadsG_of_intArrW (by rw [sWIn_mem]; decide +kernel) (by decide)
        (by rw [sWIn_mem]; decide +kernel))⟩

end

/-! ## `get`: a load through a `readonly` parameter under `memory(argmem: read)` -/

section
variable [Who]

/-- **The state facts of `get`'s block**, inside the call of function `g` from `s₀`: the caller's
state kept (`InCallKept`), the activation's verdict on a read through `%p` (`ArgPassR`), the guards
off the snapshot `m₀`, the array's bytes `bs` read as `[x, y]`, room for the field's offset. -/
def GetE (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (bs : List Byte) (x y : BitVec 32) (s : St) :
    Prop :=
  InCallKept g s₀ s ∧ ArgPassR 0 false p s ∧ GuardsKept m₀ s.mem ∧
    ReadsInts 32 (globOf s.mem) p bs [x, y] ∧ Room s.mem p 4

/-- The cut map: the entry only. -/
abbrev cutR (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (π : Perm) (bs : List Byte)
    (x y : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.ptr (.val p)]) ∧ Body stL R [ownArr p π bs] (GetE g s₀ m₀ p bs x y) s

/-- **`get`'s block in body mode**, at the frame `R`: it returns `y`, the caller its state
(`St.KeptR s₀`), the bytes given back; no UB. -/
abbrev BR (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (π : Perm) (bs : List Byte)
    (x y : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : Prop :=
  ⦃fun _ s _ => Body stL R [ownArr p π bs] (GetE g s₀ m₀ p bs x y) s⦄
    fnBody {} mdl call g effMod.f0 (0, #[.ptr (.val p)])
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret (.int 32 (.val y)) ∧ St.KeptR s₀ s) ∧ ownArr p π bs r) (stL.get s);
    (fun j' => ⌜μ j' < μ (0, #[.ptr (.val p)])⌝ ⊓ cutR g s₀ m₀ p π bs x y R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

/-- The activations entering `get` from `s₀` builds. -/
abbrev getActs (s₀ : St) : List Act := (effMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `get`'s body receives for the caller's `a`. -/
abbrev getArg (a : Ptr) (s₀ : St) : Ptr :=
  { a.pruneRoots (getActs s₀) with
    tags := .arg s₀.nextAct 0 .none :: (a.pruneRoots (getActs s₀)).tags }

end

section
variable {w : Who}

/-- `get`'s block, walked by `llvm_bwalk`: the load's check by the policy at the activation's
verdict (`polPass_of_passesPtr`, `ArgPassR.passesPtr`). -/
theorem blkR (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (π : Perm) (bs : List Byte)
    (x y : BitVec 32) (hA : IntsOK m₀ 32 p 4 2 .read) (call : CallTarget → M Ret) (R : LProp) :
    BR mdl g s₀ m₀ p π bs x y call R := by
  have hchk := fun ρ ins Q EU => LTriple.bodySpec0 (L := stL)
    (body_checkInstEffect_pol (w := w) ρ ins (GetE g s₀ m₀ p bs x y) DivPost.total) R
    [ownArr p π bs] Q EU
  llvm_bwalk [hchk, LTriple.bodySpecAtLit (body_loadInt32J (π := π) (acc := .read) (L := 2)
      (GetE g s₀ m₀ p bs x y) (fun _ h => h.2.2.1) (fun _ h => h.2.2.2.1) hA 4 (by simp)
      (by decide) rfl DivPost.total) R [ownArr p π bs] [ownArr p π bs] [] [] rfl rfl,
    LTriple.bodySpec0 (body_popFrame_kept s₀ (GetE g s₀ m₀ p bs x y) (fun _ h => h.1)
      DivPost.total) R [ownArr p π bs]]
  all_goals rename_i hb
  case vc1 => exact hb.facts.2.2.2.2.mono (by decide)
  case vc2 => exact ⟨_, rfl, polPass_of_passesPtr hb.facts 4 (hb.facts.2.1.passesPtr rfl rfl)⟩
  case vc3 => exact hb.toPost1 rfl

/-- **`get`'s body inside the call from `s₀`, under its own `memory(argmem: read)` activation**,
function `g` of any module: over the array's bytes `bs` owned at `π`, read as `[x, y]`, the read
through `%p` judged by the activation, it returns `y`, gives the bytes back and the caller its
state; no UB, no divergence. -/
theorem get_body (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (π : Perm)
    (bs : List Byte) (x y : BitVec 32) (hA : IntsOK m₀ 32 p 4 2 .read)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g effMod.f0) (0, #[.ptr (.val p)]))
      (fun _ s _ r => GetE g s₀ m₀ p bs x y s ∧ ownArr p π bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val y)) ∧ St.KeptR s₀ s) ∧ ownArr p π bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cutR g s₀ m₀ p π bs x y) μ _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (blkR mdl g s₀ m₀ p π bs x y hA call R).le_wp o s hi hb

/-- The bytes of `5, 9`. -/
def arrBytes : List Byte := intBytes 32 [5#32, 9#32]

/-- One global block of 8 bytes, aligned to 4, holding `arrBytes`. -/
def rMem : Mem := globalsMem [{ size := 8, align := 4, bytes := arrBytes }]

/-- The caller's state: the block, nothing active. -/
def sR : St := { mem := rMem }

/-- Inside `get` (function 0 of `effMod`) entered from `sR` on the block's start, with roots. -/
def sRIn : St := (enterR {} 0 effMod.f0 {} [.ptr (.val (gptr 0))] sR).2

theorem sRIn_mem : sRIn.mem = pushMem {} 0 rMem := by
  unfold sRIn; rw [enterR_mem]; rfl

/-- **At the entry**: the caller's state kept, and the activation's verdict on a read through `%p`
from `get`'s attributes (`argGrants`, decided). -/
theorem sRIn_st : GetE 0 sR sRIn.mem (getArg (gptr 0) sR) arrBytes 5#32 9#32 sRIn := by
  have hroot : rootsNeeded {} effMod.f0 {} [.ptr (.val (gptr 0))] = true := by
    root_simp [show (gptr 0).blk ≠ 0 by decide]
  have he := EnteredR.enter (f := 0) sR hroot
  refine ⟨⟨he.inCall, he.frame, by rw [sRIn_mem]; rfl, by rw [sRIn_mem]; rfl⟩,
    ArgPassR.ofEntered he (.of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false)
      (acts := getActs sR) (fun c hc => List.mem_cons_of_mem _ hc) rfl rfl
      (rootAct_passesArg_of_argGrants (by decide) 0), .of_blocks rfl,
    readsInts_intBytes (by decide) _ _ _ (by decide), by rw [sRIn_mem]; decide +kernel⟩

theorem sRIn_intsOK : IntsOK sRIn.mem 32 (getArg (gptr 0) sR) 4 2 .read := by
  rw [sRIn_mem]; decide +kernel

/-- **`get_body`'s precondition holds at `sRIn`**, the array's bytes owned in full: it returns `9`. -/
theorem get_body_applies (call : CallTarget → M Ret) :
    FVM.Memory.Applies (get_body (w := Who.main) effMod 0 sR sRIn.mem (getArg (gptr 0) sR)
      Perm.full arrBytes 5#32 9#32 sRIn_intsOK call) sRIn :=
  fun _ _ => ⟨by show sRIn.mem.Wf; rw [sRIn_mem]
                 exact Mem.Wf.pushFrameB (globalsMem_wf _ _) (pushFrameB_of_room trivial),
    own_pure_and sRIn_st (by
      show own _ sRIn.mem; rw [sRIn_mem]; exact own_ownArr_of_holds (by decide +kernel))⟩

#print axioms set_body
#print axioms set_body_applies
#print axioms get_body
#print axioms get_body_applies

end

end LLVM2Lean.Tests.IR.Own.Body.Effect
