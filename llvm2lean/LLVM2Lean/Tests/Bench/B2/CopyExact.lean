import LLVM2Lean.Tests.Bench.B2.Copy
import LLVM2Lean.IR.Own.Noalias
import LLVM2Lean.IR.Progress.Noalias

/-!
# B2 `copy` under the exact `noalias` check

`copy`'s two parameters are `noalias` (`Copy.lean`). At the relaxed configuration (`SemCfg.relaxed`,
`Copy.lean`'s proofs) that is an assumption on its callers; at the default one, `SemCfg.exact`
(docs: attributes and operand bundles, "noalias"), entering `copy` gives each parameter a ledger,
and every access during the call updates it: an access that leaves a byte of `dst`'s or `src`'s
block modified and accessed both through the parameter and not would be UB
(`LangRef c46feed:1511-1520`). The body below proves that none is: each access goes through its own
parameter into its own block, so each ledger stays within `NoAliasBits.based` (`ArgNA`), and an
access to the other parameter's block leaves a ledger as it is. The precondition is the relaxed
proof's, the buffers in different blocks.

**The native contract** (`copy_local`): `Copy.copy_local`'s, at `SemCfg.exact`, with the buffers'
blocks apart. A local triple through `stL`, with no whole-state proof underneath, the body in the
body view as `Copy.lean`'s (`LTriple.runBM_body` over the cut map `cutX`, each block stated from its
entry in it and walked by `llvm_bwalk`). The entry roots both pointers, each parameter's ledger empty
(`WriterInvNA.enter`, the rooted entry at `noaliasExact`); each access's effect check is the access
policy's request (`body_checkInstEffect_pol`), which the activation's own shadows admit: a load
through `src` passes with `src`'s ledger updated, a store through `dst` with `dst`'s updated and
the write noted (`WriterInvNA.polR`, `.polW`), the other ledger as it was. The owned memory is
`Copy.copy_local`'s: the destination's `|xs|` slots whatever they hold (`ownSlotsG`), the source's
stored bytes read as `xs` (`ownStoredG`, `ReadsInts`), given back as they were. An empty array has
its own contract, owning nothing (`copy_local_nil`).

**The original statements** (`copy_rel`, call-site form `copy_rel_call`, unattributed caller
`copy_rel_spec`, the claim without alias metadata `copy_safeX`): from the two contracts with
`Mem.Wf` at the call, by
`Copy.copy_rel`'s reading (`triple_of_ltripleL_writer2`): the call writes only `dst`'s range and
keeps every block's record and the caller's stack (`St.WritesOnlyR`), `dst` holding `xs`.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
set_option experimental.vcgen true

namespace BenchProofs.B2.CopyExact

open BenchProofs.B2.Copy MProp MemModel

section
variable [Who]

/-- **What every block keeps inside an exact-mode call of `copy`** (function `g`) from `s₀`, with
`d` and `q` the pointers the body received: the caller's blocks kept, the reads through `q` and the
writes through `d` admitted by their own ledgers (`WriterInvNA`). -/
abbrev InvX (g : FnId) (s₀ : St) (d q : Ptr) : St → Prop := WriterInvNA g s₀ 0 d 1 q

/-- **The whole-state cut map inside an exact-mode call, at the frame `R`** (the body view):
`Copy.cutW`'s environments, guards and atoms, with `InvX`. -/
def cutX (g : FnId) (s₀ : St) (m₀ : Mem) (d q : Ptr) (π : Perm) (sbs : List Byte)
    (xs : List (BitVec 32)) (n : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event
  | (0, ρ), _, s, _ => ρ = #[.ptr (.val d), .ptr (.val q), .int 32 (.val n)] ∧
      GuardsC m₀ d q xs.length ∧
      Body stL R [ownSlots d xs.length [], ownArr q π sbs] (InvX g s₀ d q) s
  | (1, ρ), _, s, _ => (∃ c, ρ = #[.ptr (.val d), .ptr (.val q), .int 32 (.val n), c]) ∧
      0 < xs.length ∧ GuardsC m₀ d q xs.length ∧
      Body stL R [ownSlots d xs.length [], ownArr q π sbs] (InvX g s₀ d q) s
  | (2, ρ), _, s, _ => ∃ c i zs, ρ = #[.ptr (.val d), .ptr (.val q), .int 32 (.val n), c,
      .int 64 (.val (n.setWidth 64)), .int 64 (.val i)] ∧ i.toNat < xs.length ∧
      zs = xs.take i.toNat ∧ GuardsC m₀ d q xs.length ∧
      Body stL R [ownSlots d xs.length zs, ownArr q π sbs] (InvX g s₀ d q) s
  | (3, ρ), _, s, _ => (∃ c, ρ = #[.ptr (.val d), .ptr (.val q), .int 32 (.val n), c]) ∧
      GuardsC m₀ d q xs.length ∧
      Body stL R [ownSlots d xs.length xs, ownArr q π sbs] (InvX g s₀ d q) s
  | _, _, _, _ => False

/-- **`copy`'s block `l` inside an exact-mode call from `s₀`, in the body view**: from its entry in
`cutX` (the environment `ρ` free; `llvm_bwalk` or `llvm_bentry` opens it), to a jump into `cutX`
with the measure down, or to the return with `dst` holding `xs`, the source given back and the
caller its state (`KeptG s₀`); an error is impossible. -/
abbrev BBX (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (d q : Ptr) (π : Perm) (sbs : List Byte)
    (xs : List (BitVec 32)) (n : BitVec 32) (R : LProp) (l : Label) (ρ : Env) : Prop :=
  ⦃cutX g s₀ m₀ d q π sbs xs n R (l, ρ)⦄
    fnBody SemCfg.exact mdl (Module.call SemCfg.exact mdl) g copyMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret .unit ∧ KeptG s₀ s) ∧ (ownSlots d xs.length xs ∗ ownArr q π sbs) r) (stL.get s);
    (fun j' => ⌜μ xs.length j' < μ xs.length (l, ρ)⌝ ⊓ cutX g s₀ m₀ d q π sbs xs n R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

/-- **`copy`'s block `l` on empty arrays under the exact check, in the body view**: nothing owned
(`[emp]`), the state inside the call kept (`InCallKept`), from its entry in the cut map of `envN`
to a jump into it or to the return with the caller's state (`St.KeptR s₀`). -/
abbrev BBNX (mdl : Module) (g : FnId) (s₀ : St) (d q : Ptr) (call : CallTarget → M Ret)
    (R : LProp) (l : Label) (ρ : Env) : Prop :=
  ⦃cutBody stL (envN d q) (InCallKept g s₀) [emp] R (l, ρ)⦄
    fnBody SemCfg.exact mdl call g copyMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret .unit ∧ St.KeptR s₀ s) ∧ emp r) (stL.get s);
    (fun j' => ⌜μ 0 j' < μ 0 (l, ρ)⌝ ⊓ cutBody stL (envN d q) (InCallKept g s₀) [emp] R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}
variable (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (d q : Ptr) (π : Perm) (sbs : List Byte)
  (xs : List (BitVec 32)) (n : BitVec 32) (R : LProp)

/-- The entry block (`%entry`): the test `0 < n`, to the loop's preheader or the exit. -/
theorem blk0 (hL : xs.length = n.toNat) (hn : n.msb = false) (ρ : Env) :
    BBX mdl g s₀ m₀ d q π sbs xs n R 0 ρ := by
  llvm_bentry
  rename_i hG
  have hnt : n.toInt = n.toNat := BitVec.toInt_eq_toNat_of_lt (toNat_lt_of_msb n hn)
  llvm_bwalk
  all_goals rename_i hb hc
  all_goals simp only [BitVec.slt, hnt, decide_eq_true_eq] at hc
  case vc1 => simp [μ]
  case vc3 => simp [μ]
  case vc2 =>
    simp only [cutX, Logic.icmp_sgt, Bool.false_and, PVal.poisonIf_false]
    exact ⟨⟨.int 1 (.val (BitVec.ofBool ((0#32).slt n))), by simp [Env.jump]⟩,
      by simp at hc; omega, hG, hb⟩
  case vc4 =>
    have hz : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hc; omega)
    subst hz
    simp only [cutX, Logic.icmp_sgt, Bool.false_and, PVal.poisonIf_false]
    exact ⟨⟨.int 1 (.val (BitVec.ofBool ((0#32).slt n))), by simp [Env.jump]⟩, hG, hb⟩

/-- The preheader (`%for.body.preheader`): into the loop at index `0`, nothing written. -/
theorem blk1 (hn : n.msb = false) (ρ : Env) : BBX mdl g s₀ m₀ d q π sbs xs n R 1 ρ := by
  llvm_bentry
  rename_i h0 hG
  llvm_bwalk
  all_goals rename_i hb
  case vc1 => simp [μ, Env.jump]
  case vc2 =>
    simp only [cutX, Logic.cast_zext, hn, Bool.and_false, PVal.poisonIf_false]
    exact ⟨c, 0#64, [], by simp [Env.jump], by simpa using h0, by simp, hG, hb⟩

/-- **The loop's block** (`%for.body`) under the exact check, as `Copy.blk2`: each access's effect
check through the policy (`body_checkInstEffect_pol`, the access admitted by its own parameter's
ledger, `WriterInvNA.polR`, `.polW`), the load of `src[i]` and the store of `dst[i]` each by its
local specification in the body view. -/
theorem blk2 (hEd : s₀.errnoAt d.blk = false) (hEq : s₀.errnoAt q.blk = false)
    (hK₀ : GuardsKept m₀ s₀.mem) (hR₀ : ReadsInts 32 (globOf s₀.mem) q sbs xs)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (ρ : Env) :
    BBX mdl g s₀ m₀ d q π sbs xs n R 2 ρ := by
  llvm_bentry
  rename_i hi hG
  have hL31 : xs.length < 2 ^ 31 := by have := toNat_lt_of_msb n hn; omega
  have hs1 := saddOverflow_one64 i (by omega)
  have hu1 := uaddOverflow_one64 i (by omega)
  have hi1 := toNat_add_one64 i (by omega)
  have hn64 : (n.setWidth 64).toNat = n.toNat := by simp; omega
  have h44 : i.toNat * 4 / 4 = i.toNat := by omega
  have hchk := fun ρ ins Q EU => LTriple.bodySpec0 (L := stL)
    (body_checkInstEffect_pol (w := w) ρ ins (InvX g s₀ d q) DivPost.total) R
    [ownSlots d xs.length (xs.take i.toNat), ownArr q π sbs] Q EU
  have hld := fun Q EU => LTriple.bodySpecAt (L := stL)
    (body_loadInt32J (π := π) (acc := .read) (L := xs.length) (InvX g s₀ d q)
      (fun _ h => h.kept hK₀) (fun _ h => hR₀.congr h.inG.blocks) hG.2 (i.toNat * 4)
      (by omega) (by omega) rfl DivPost.total) R [ownSlots d xs.length (xs.take i.toNat)] [] Q EU
  have hst := fun Q EU => LTriple.bodySpecAt (L := stL)
    (body_storeInt32S (InvX g s₀ d q) (fun _ h => h.kept hK₀) (WriterInvNA.keep g s₀ 0 d 1 q)
      hG.1 (xs.take i.toNat) (i.toNat * 4) (.int 32 (.val (xs.getD (i.toNat * 4 / 4) 0)))
      (by simp; omega) (by omega) (by omega) (by simp [i32D]) DivPost.total) R []
      [ownArr q π sbs] Q EU
  have htk : xs.take i.toNat ++ [i32D (.int 32 (.val (xs.getD (i.toNat * 4 / 4) 0)))] =
      xs.take (i.toNat + 1) := by
    rw [h44]; simp only [i32D, BitVec.setWidth_eq]; exact take_succ_getD xs _ hi
  -- the atom lists as literals, so that a step's `Body` precondition is the hypothesis itself
  simp only [List.cons_append, List.nil_append] at hld hst
  try simp only [BitVec.ofNat_eq_ofNat] at hs1 hu1
  llvm_bwalk [hchk, hld, hst] using hs1, hu1
  case vc1 => rename_i hb; rw [Logic.allocSize_arr4_i8]; exact hb.facts.room32 hK₀ hG.2 hi
  case vc2 => rename_i hb; exact Exists.intro _ ⟨rfl, hb.facts.polR _ _
    ((StG.errnoAt_congr hb.facts.inG.inCall.errno _
      (kind_of_globBlocks hb.facts.inG.blocks _)).trans hEq)⟩
  case vc3 => rename_i hb; rw [Logic.allocSize_arr4_i8]; exact hb.facts.room32 hK₀ hG.1 hi
  case vc4 => rename_i hb; exact Exists.intro _ ⟨rfl, hb.facts.polW _ _
    ((StG.errnoAt_congr hb.facts.inG.inCall.errno _
      (kind_of_globBlocks hb.facts.inG.blocks _)).trans hEd)⟩
  all_goals rename_i hb' hc
  all_goals simp only [beq_iff_eq, ← BitVec.toNat_inj, hi1, hn64] at hc
  case vc5 => simp [μ]; omega
  case vc7 => simp [μ, Env.jump, hi1]; omega
  case vc6 =>
    have hxl : i.toNat + 1 = xs.length := by omega
    rw [htk, hxl, List.take_length] at hb'
    simp only [cutX]
    exact ⟨⟨c, by simp [Env.jump]⟩, hG, hb'⟩
  case vc8 =>
    simp only [cutX]
    refine ⟨c, i + 1#64, _, by simp [Env.jump], by rw [hi1]; omega, ?_, hG, hb'⟩
    rw [htk, hi1]

/-- The exit (`%for.cond.cleanup`): the frame pop in the body view (`body_popFrame_keptG`), the
facts becoming `KeptG s₀`, then the return. -/
theorem blk3 (ρ : Env) : BBX mdl g s₀ m₀ d q π sbs xs n R 3 ρ := by
  have hpop := fun Q EU => LTriple.bodySpec0 (L := stL)
    (body_popFrame_keptG (w := w) s₀ (InvX g s₀ d q) (fun _ h => h.inG) DivPost.total) R
    [ownSlots d xs.length xs, ownArr q π sbs] Q EU
  llvm_bwalk [hpop]
  rename_i hb
  exact hb.to fun _ ⟨hk, hr⟩ => ⟨⟨rfl, hk⟩, by rwa [sepList_two] at hr⟩

end

section
variable {w : Who}

/-- **`copy`'s body under the exact `noalias` check, inside the call from `s₀`**, under its own
activation, over the destination's `|xs|` slots, nothing written, and the source's stored bytes
read as `xs`, total: it returns, `dst` holds `xs`, the source is given back, and the caller gets
its stack and blocks back (`KeptG s₀`); no access UB. Proved in the body view
(`LTriple.runBM_body`): at each frame, the whole-state cut map `cutX`, each block its own lemma
from its entry in the cut map (`blk0`-`blk3`). -/
theorem copy_body (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (hK₀ : GuardsKept m₀ s₀.mem)
    (d q : Ptr) (π : Perm) (sbs : List Byte) (xs : List (BitVec 32))
    (hR₀ : ReadsInts 32 (globOf s₀.mem) q sbs xs) (n : BitVec 32) (hL : xs.length = n.toNat)
    (hn : n.msb = false)
    (hEd : s₀.errnoAt d.blk = false) (hEq : s₀.errnoAt q.blk = false) :
    LTriple stL (runBM (fnBody SemCfg.exact mdl (Module.call SemCfg.exact mdl) g copyMod.f0)
        (0, #[.ptr (.val d), .ptr (.val q), .int 32 (.val n)]))
      (fun _ s _ r => InvX g s₀ d q s ∧ GuardsC m₀ d q xs.length ∧
        (ownSlots d xs.length [] ∗ ownArr q π sbs) r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧ (ownSlots d xs.length xs ∗ ownArr q π sbs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (L := stL) (fun R => cutX g s₀ m₀ d q π sbs xs n R) (μ xs.length) _
    (fun _ _ _ _ h => ⟨rfl, own_elim h.2 fun _ hr => sep_elim_right hr fun _ h => h.2.1,
      Body.of h fun _ ⟨hI, _, hr⟩ => ⟨hI, by rw [sepList_two]; exact hr⟩⟩)
    fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact blk0 mdl g s₀ m₀ d q π sbs xs n R hL hn ρ
  | 1 => exact blk1 mdl g s₀ m₀ d q π sbs xs n R hn ρ
  | 2 => exact blk2 mdl g s₀ m₀ d q π sbs xs n R hEd hEq hK₀ hR₀ hL hn ρ
  | 3 => exact blk3 mdl g s₀ m₀ d q π sbs xs n R ρ
  | _ + 4 => exact ⟨fun _ _ _ h => h.elim⟩

/-- The arguments `copy`'s body receives under the exact check: as at the relaxed configuration
(`Copy.copy_rootVals`), each pointer under its parameter's root. -/
theorem copy_rootVals (d q : Ptr) (hd : d.blk ≠ 0) (hq : q.blk ≠ 0) (n : BitVec 32) (s₀ : St) :
    rootVals SemCfg.exact copyMod.f0 {} [.ptr (.val d), .ptr (.val q), .int 32 (.val n)] s₀ =
      [.ptr (.val (copyArg d s₀ 0)), .ptr (.val (copyArg q s₀ 1)), .int 32 (.val n)] := by
  root_simp [hd, hq, copyActs]

/-- **The entry under the exact check**, run from the caller state `s₀`: both pointers rooted,
inside the call, each parameter's ledger empty and admitting the accesses through it, the buffers'
blocks apart (`WriterInvNA.enter`). -/
theorem enter_inv (g : FnId) (d q : Ptr) (n : BitVec 32) (s₀ : St)
    (hcd : s₀.CallerPasses d true) (hcq : s₀.CallerPasses q false) (hd0 : d.blk ≠ 0)
    (hq0 : q.blk ≠ 0) (hb : d.blk ≠ q.blk)
    (hroot : rootsNeeded SemCfg.exact copyMod.f0 {}
      [.ptr (.val d), .ptr (.val q), .int 32 (.val n)] = true) :
    InvX g s₀ (copyArg d s₀ 0) (copyArg q s₀ 1)
      (enterR SemCfg.exact g copyMod.f0 {} [.ptr (.val d), .ptr (.val q), .int 32 (.val n)]
        s₀).2 := by
  have he := EnteredR.enter (f := g) s₀ hroot
  have hm : (enterR SemCfg.exact g copyMod.f0 {} [.ptr (.val d), .ptr (.val q), .int 32 (.val n)]
      s₀).2.mem.blocks = s₀.mem.blocks := by rw [enterR_mem]; rfl
  have hacts : ∀ c ∈ s₀.acts, c ∈ copyActs s₀ := fun c hc => List.mem_cons_of_mem _ hc
  have hqd : q.blk ≠ d.blk := Ne.symm hb
  exact WriterInvNA.enter he hm hcd hcq hacts rfl rfl rfl rfl
    (by root_simp [hd0, hq0, hb, hqd, Ptr.pruneRoots, Act.admitsArgNA, naWithin])
    (by root_simp [hd0, hq0, hb, hqd, Ptr.pruneRoots, Act.admitsArgNA, naWithin])

/-- **`copy` under the exact `noalias` check, total correctness, over owned memory**: in every
module `mdl` that has `copy` as its function `g`, from a caller state `s₀` where `copy` is not
active and whose activations let a write through `dst` and a read through `src` pass
(`StG.CallerPasses`), with the buffers in different blocks, `n = |xs|`, `dst`'s `|xs|` `int` slots
owned in full whatever they hold (`ownSlotsG`) and the bytes stored from `src` owned at `π`, read
as `xs` (`ownStoredG`, `ReadsInts`, both off a snapshot `m₀` whose guards the caller's state
keeps), the call returns, `dst` holds `xs`, the source is given back as it was, and the caller gets
its stack and blocks' records back (`KeptG`); no run has UB, the exact `noalias` check's included,
or diverges. `Copy.copy_local` at `SemCfg.exact`, with `d.blk ≠ q.blk`. -/
theorem copy_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some copyMod.f0) (d q : Ptr)
    (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hb : d.blk ≠ q.blk) (tys : List Ty) (π : Perm) (sbs : List Byte) (m₀ : Mem) (s₀ : St) :
    LTriple stL
      (Module.call SemCfg.exact mdl
        ⟨.fn g, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses d true ∧ s.CallerPasses q false) ∧
          GuardsKept m₀ s.mem ∧ ReadsInts 32 (globOf s.mem) q sbs xs) ∧
        (ownSlotsG m₀ d xs.length [] ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs) r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        (ownIntsG m₀ 32 d Perm.full .write 4 xs ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (φ := GuardsC m₀ d q xs.length)
    (fun _ _ _ _ hp => ⟨sep_elim_left hp.2 fun _ h => h.1, sep_elim_right hp.2 fun _ h => h.1⟩)
    fun ⟨hAd, hAq⟩ => ?_
  refine ltripleL_pure_of (φ := s₀.errnoAt d.blk = false ∧ s₀.errnoAt q.blk = false)
    (fun _ _ _ _ hp => hp.1.1 ▸ ⟨St.notErrno_of_passesPtr hp.1.2.2.1.1.2.2,
      St.notErrno_of_passesPtr hp.1.2.2.1.2.2.2⟩)
    fun ⟨hEd, hEq⟩ => ?_
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (copyArg d s₀ 0)), .ptr (.val (copyArg q s₀ 1)), .int 32 (.val n)] ∧
        (InvX g s₀ (copyArg d s₀ 0) (copyArg q s₀ 1) s ∧ GuardsKept m₀ s₀.mem ∧
          ReadsInts 32 (globOf s₀.mem) q sbs xs) ∧
        (ownSlotsG m₀ d xs.length [] ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs) r)
    ((ltripleL_enterFn SemCfg.exact mdl g [.ptr (.val d), .ptr (.val q), .int 32 (.val n)] {}
      (Ψ := fun ρ _ s _ =>
        ρ = #[.ptr (.val (copyArg d s₀ 0)), .ptr (.val (copyArg q s₀ 1)), .int 32 (.val n)] ∧
        InvX g s₀ (copyArg d s₀ 0) (copyArg q s₀ 1) s ∧ GuardsKept m₀ s₀.mem ∧
          ReadsInts 32 (globOf s₀.mem) q sbs xs)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownSlotsG m₀ d xs.length [] ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, ⟨hcd, hcq⟩, hK, hR⟩ => ?_⟩
    subst hs
    have hRd := hK.room hAd.1
    have hRq := hK.room hAq.1
    have hd0 : d.blk ≠ 0 := hRd.1
    have hq0 : q.blk ≠ 0 := hRq.1
    have hroot : rootsNeeded SemCfg.exact copyMod.f0 {}
        [.ptr (.val d), .ptr (.val q), .int 32 (.val n)] = true := by root_simp [hd0]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hRd.blk_isSome rfl rfl rfl rfl)) (.cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hRq.blk_isSome rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _))),
        trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [copy_rootVals d q hd0 hq0 n s]
    · exact ⟨enter_inv g d q n s hcd hcq hd0 hq0 hb hroot, hK, hR⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun ⟨hK₀, hR₀⟩ => ?_
    exact (copy_body mdl g s₀ m₀ hK₀ (copyArg d s₀ 0) (copyArg q s₀ 1) π sbs xs hR₀ n hL
      hn hEd hEq).conseq
      (fun _ _ _ _ ⟨⟨hI, _⟩, a, b, hj, ⟨_, ha⟩, ⟨_, hb⟩⟩ => ⟨hI,
        ⟨hAd.retag rfl rfl (Ptr.masksKept_argRoot d _ _ _ _),
          hAq.retag rfl rfl (Ptr.masksKept_argRoot q _ _ _ _)⟩, a, b, hj, ha, hb⟩)
      (fun _ _ _ _ _ ⟨hv, a, b, hj, ha, hb⟩ =>
        ⟨hv, a, b, hj, ⟨hAd, ownSlots_full rfl ha⟩, ⟨hAq, hb⟩⟩)
      (fun _ _ _ _ h => h)

/-! ## Empty arrays -/

/-- The entry on empty arrays under the exact check (`n = 0`): to the exit. -/
theorem blk0_nilX (mdl : Module) (g : FnId) (s₀ : St) (d q : Ptr) (call : CallTarget → M Ret)
    (R : LProp) (ρ : Env) : BBNX mdl g s₀ d q call R 0 ρ := by
  llvm_bwalk
  case vc1 => simp [μ]
  case vc2 =>
    rename_i hb
    simp only [cutBody, envN, Logic.icmp_sgt, Bool.false_and, PVal.poisonIf_false]
    exact ⟨.int 1 (.val (BitVec.ofBool false)), by simp [Env.jump], hb⟩

/-- The exit on empty arrays under the exact check: the frame pop (`body_popFrame_kept`), then the
return. -/
theorem blk3_nilX (mdl : Module) (g : FnId) (s₀ : St) (d q : Ptr) (call : CallTarget → M Ret)
    (R : LProp) (ρ : Env) : BBNX mdl g s₀ d q call R 3 ρ := by
  have hpop := fun Q EU => LTriple.bodySpec0 (L := stL)
    (body_popFrame_kept (w := w) s₀ (InCallKept g s₀) (fun _ h => h) DivPost.total) R [emp] Q EU
  llvm_bwalk [hpop]
  rename_i hb
  exact hb.toPost1 rfl

/-- **`copy`'s body on empty arrays under the exact check**, its pointers whatever they are: it
returns and gives the caller its state (`St.KeptR s₀`); no access, so no ledger step. Proved in
the body view over the cut map of `envN` (`blk0_nilX`, `blk3_nilX`). -/
theorem copy_body_nil (mdl : Module) (g : FnId) (s₀ : St) (d q : Ptr)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody SemCfg.exact mdl call g copyMod.f0)
        (0, #[.ptr (.val d), .ptr (.val q), .int 32 (.val 0#32)]))
      (fun _ s _ r => InCallKept g s₀ s ∧ emp r)
      (fun v _ s _ r => (v = .ret .unit ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (L := stL)
    (fun R => cutBody stL (envN d q) (InCallKept g s₀) [emp] R) (μ 0) _
    (fun _ _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact blk0_nilX mdl g s₀ d q call R ρ
  | 3 => exact blk3_nilX mdl g s₀ d q call R ρ
  | 1 | 2 | _ + 4 => exact ⟨fun _ _ _ h => h.elim⟩

/-- **`copy` on empty arrays under the exact check**, total correctness: in every module `mdl` that
has `copy` as its function `g`, from a caller state `s₀` where `copy` is not active and both
pointers' blocks exist and are not the null block, owning nothing, the call returns and gives the
caller its stack, blocks and bytes (`St.KeptR`); no run has UB or diverges. -/
theorem copy_local_nil (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some copyMod.f0)
    (d q : Ptr) (xs : List (BitVec 32)) (hx : xs = []) (n : BitVec 32) (hL : xs.length = n.toNat)
    (tys : List Ty) (s₀ : St) :
    LTriple stL
      (Module.call SemCfg.exact mdl
        ⟨.fn g, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (d.blk ≠ 0 ∧ q.blk ≠ 0) ∧
        ((s.mem.meta? d.blk).isSome = true ∧ (s.mem.meta? q.blk).isSome = true)) ∧ emp r)
      (fun v _ s _ r => (v = .ret .unit ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  subst hx
  obtain rfl : n = 0#32 := by apply BitVec.eq_of_toNat_eq; simp at hL ⊢; omega
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (copyArg d s₀ 0)), .ptr (.val (copyArg q s₀ 1)), .int 32 (.val 0#32)] ∧
        InCallKept g s₀ s ∧ emp r)
    ((ltripleL_enterFn SemCfg.exact mdl g [.ptr (.val d), .ptr (.val q), .int 32 (.val 0#32)] {}
      (Ψ := fun ρ _ s _ =>
        ρ = #[.ptr (.val (copyArg d s₀ 0)), .ptr (.val (copyArg q s₀ 1)), .int 32 (.val 0#32)] ∧
        InCallKept g s₀ s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ emp).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, ⟨hd0, hq0⟩, ⟨hpd, hpq⟩⟩ => ?_⟩
    subst hs
    have hroot : rootsNeeded SemCfg.exact copyMod.f0 {}
        [.ptr (.val d), .ptr (.val q), .int 32 (.val 0#32)] = true := by root_simp [hd0]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hpd rfl rfl rfl rfl)) (.cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hpq rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _))),
        trivial, ?_, InCallR.enter _ _ _ _ _ s,
        by rw [enterR_mem]; exact (enterSt_topFrameEmpty SemCfg.exact g
          (copyMod.f0.attrs.meet {}) s),
        by rw [enterR_mem]; rfl,
        by rw [enterR_mem]; rfl⟩
    rw [enterR_of_rooted s hroot]
    simp only [copy_rootVals d q hd0 hq0 _ s]
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    exact copy_body_nil mdl g s₀ _ _ _

/-! ## The original statements, from the native contracts -/

/-- **`copy` under the exact `noalias` check, relative to its caller** (`Copy.copy_rel` at
`SemCfg.exact`): the same contract from any caller whose activations let the writes through `dst`
and the reads through `src` pass (`StG.CallerPasses`, as at the default configuration: no outer
exact `noalias` shadow in the way), with a well-formed memory. Entering gives each parameter an
empty ledger, which the body keeps within `NoAliasBits.based`: no access is UB, the precondition is
the default proof's (`d.blk ≠ q.blk`). From `copy_local` (`triple_of_ltripleL_writer2`, as
`Copy.copy_rel`) and `copy_local_nil`. The precondition adds
`NoArgFrag` of the array's stored bytes: an integer load of a fragment of a pointer based on a
parameter is refused while that parameter's `captures` keeps its address private. -/
theorem copy_rel (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some copyMod.f0) (d q : Ptr)
    (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hb : d.blk ≠ q.blk) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses d true ∧ s.CallerPasses q false) ∧
      Arrs d q xs s.mem ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem q (xs.length * 4))⦄
      Module.call SemCfg.exact mdl
        ⟨.fn g, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (wset d xs) s₀ s ∧
      IntArrW s.mem 32 4 4 d xs; ET⦄ := by
  refine ⟨fun o s h ⟨hs, hna, hc, hA, hW, hnf⟩ => ?_⟩
  subst hs
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero h0
    subst hx
    have T : ⦃fun _ s' _ => s' = s ∧ g ∉ s'.active ∧ (d.blk ≠ 0 ∧ q.blk ≠ 0) ∧
          ((s'.mem.meta? d.blk).isSome = true ∧ (s'.mem.meta? q.blk).isSome = true) ∧ s'.mem.Wf⦄
        Module.call SemCfg.exact mdl
          ⟨.fn g, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩
        ⦃fun r _ s' _ => r = .ret .unit ∧ St.KeptR s s'; ET⦄ := by
      llvm_from_native copy_local_nil mdl g hg d q [] rfl n hL tys s
    have hd := hA.2.1
    have hq := hA.1.1
    have hW0 : IntArrW s.mem 32 4 4 d [] :=
      ⟨⟨hd, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    exact (triple_post_mono T fun _ _ _ _ ⟨hr, hk⟩ =>
      ⟨hr, hk.writesOnlyR _, IntArrW.congr hW0 hk.blocks hk.contents⟩).le_wp o s h
      ⟨rfl, hna, ⟨hd.1, hq.1⟩, ⟨hd.blk_isSome, hq.blk_isSome⟩, hW⟩
  · have hown : own ((fun r => ∃ f, blockPt (cellsIn d.blk d.off.toNat (xs.length * 4)) Perm.full f
          d.blk Perm.full .alive r) ∗
        ownStoredG s.mem 32 q Perm.full .read 4 xs.length (storedBytes s.mem q (xs.length * 4)))
        s.mem :=
      own_mono (fun _ ⟨a, b, hj, ha, hb'⟩ => ⟨a, b, hj, ⟨_, ha⟩, ⟨IntArr.intsOK hA.1, hb'⟩⟩)
        (own_sep_blockPt hb (fun l h1 h2 => hb (h1.1.symm.trans h2.1))
          (own_cells_of_intArrU hA.2 hpos)
          (own_storedInts_of_intArr (wd := 32) (by decide) hA.1 hpos hnf).1)
    refine (triple_of_ltripleL_writer2 (d := d) (n := xs.length * 4)
      (S := ownStoredG s.mem 32 q Perm.full .read 4 xs.length (storedBytes s.mem q (xs.length * 4)))
      (R := ownIntsG s.mem 32 d Perm.full .write 4 xs)
      (A := fun _ s' _ => (s' = s ∧ g ∉ s'.active ∧
        (s'.CallerPasses d true ∧ s'.CallerPasses q false) ∧ GuardsKept s.mem s'.mem ∧
        ReadsInts 32 (globOf s'.mem) q (storedBytes s.mem q (xs.length * 4)) xs) ∧
        IntsOK s.mem 32 d 4 xs.length .write)
      (B := fun v _ s' _ => v = .ret .unit ∧ KeptG s s')
      (Φ := fun _ s' _ => s' = s ∧ g ∉ s'.active ∧
        (s'.CallerPasses d true ∧ s'.CallerPasses q false) ∧ Arrs d q xs s'.mem ∧ s'.mem.Wf)
      ((copy_local mdl g hg d q xs n hL hn hb tys Perm.full (storedBytes s.mem q (xs.length * 4))
        s.mem s).pre fun _ _ _ _ ⟨⟨hP, hok⟩, a, b, hj, ⟨f, hf⟩, hb'⟩ =>
          ⟨hP, a, b, hj, ⟨hok, f, fun _ h => absurd h (by simp), hf⟩, hb'⟩)
      (fun _ _ h h' => blockPt_unique h.2 h'.2) (fun _ h => ⟨Perm.full, h.2.2.2.1⟩)
      (fun _ s' _ ⟨hs', _, _, _, hW'⟩ => by
        subst hs'
        exact ⟨hW', ⟨⟨rfl, hna, hc, GuardsKept.refl _, readsInts32_of_intArr hA.1 hpos hnf⟩,
          IntArrU.intsOK hA.2⟩, hown⟩)
      (fun _ s' _ ⟨hs', _⟩ v _ s'' _ ⟨hv, hk⟩ => by
        subst hs'
        refine ⟨hk.blocks, fun hw' ho hwo => ⟨hv, ⟨hwo, hk.toStackKept⟩, ?_⟩⟩
        have hok := own_elim ho fun _ h => h.1
        exact intArrW_of_own (wd := 32) (by decide) hw' (own_mono (fun _ h => h.2) ho)
          (hok.kept hk.guardsKept) (readsInts_intBytes (by decide) _ _ _ (by
            have := hok.lt; omega)))).le_wp o s h ⟨rfl, hna, hc, hA, hW⟩

/-- **`copy` at a call site under the exact check** (`spec_of_contract_writesR_total` over
`copy_rel`), as `Copy.copy_rel_call`. -/
theorem copy_rel_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some copyMod.f0) (d q : Ptr)
    (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hb : d.blk ≠ q.blk) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call SemCfg.exact mdl
        ⟨.fn g, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ (s.CallerPasses d true ∧ s.CallerPasses q false) ∧
          Arrs d q xs s.mem ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem q (xs.length * 4))) ⊓
        fun o s _ => ∀ s' h', St.WritesOnlyR (wset d xs) s s' → IntArrW s'.mem 32 4 4 d xs →
          Q (.ret .unit) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_writesR_total
    (P := fun _ s _ => g ∉ s.active ∧ (s.CallerPasses d true ∧ s.CallerPasses q false) ∧
      Arrs d q xs s.mem ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem q (xs.length * 4)))
    (fun s₀ => copy_rel mdl g hg d q xs n hL hn hb tys s₀) Q EU

/-- **`copy` from an unattributed caller under the exact check** (`copy_rel` with
`StG.CallerPasses.of_untaggedFree`), as `Copy.copy_rel_spec`.
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem copy_rel_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some copyMod.f0) (d q : Ptr)
    (hd : d.tags = []) (hq : q.tags = []) (xs ys : List (BitVec 32)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hy : ys.length = xs.length)
    (hb : d.blk ≠ q.blk) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧ IntArr s.mem 32 4 4 q xs ∧ IntArrW s.mem 32 4 4 d ys ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem q (xs.length * 4))⦄
      Module.call SemCfg.exact mdl
        ⟨.fn g, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (wset d xs) s₀ s ∧
      IntArrW s.mem 32 4 4 d xs; ET⦄ :=
  ⟨fun o s h ⟨hs, hna, ⟨hu, hids, hen⟩, harr, hW⟩ =>
    (copy_rel mdl g hg d q xs n hL hn hb tys s₀).le_wp o s h
      ⟨hs, hna, ⟨.of_untaggedFree hu hids hd true (StG.errnoAt_of_none hen),
        .of_untaggedFree hu hids hq false (StG.errnoAt_of_none hen)⟩,
        ⟨harr, hy ▸ IntArrU.of_intArrW hW.1⟩, hW.2⟩⟩

/-- **`copy` under the exact `noalias` check** (`SafeCallStrip`, docs: attributes and operand
bundles, "noalias"): in the module of `copy` alone, from a state where it is not active, whose
activations restrict no unbased access and whose ids are fresh, with `src` holding `xs` and `dst` as
many writable `int`s in another block, both carrying no root, `n = |xs|` and a well-formed memory:
the call is safe with both `noalias` parameters checked exactly. `copyMod` has `noalias` parameters,
so this is not `Copy`'s relaxed proof moved (`SafeCallStrip.of_relaxed` does not apply); it is
`copy_rel_spec`'s. Stated without the module's alias metadata (`strip`): the text carries `!tbaa`,
and the claim with it (`SafeCall`) waits for the alias judgement's proof rules.
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem copy_safeX (d q : Ptr) (hd : d.tags = []) (hq : q.tags = []) (xs ys : List (BitVec 32))
    (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false) (hy : ys.length = xs.length)
    (hb : d.blk ≠ q.blk) (tys : List Ty) (s₀ : St) (hna : 0 ∉ s₀.active)
    (hu : s₀.untaggedFree = true) (hids : s₀.IdsBelow) (hen : s₀.addrs.errno = none)
    (hsrc : IntArr s₀.mem 32 4 4 q xs)
    (hdst : IntArrW s₀.mem 32 4 4 d ys) (hwf : s₀.mem.Wf)
    (hf : NoArgFrag (storedBytes s₀.mem q (xs.length * 4))) :
    SafeCallStrip copyMod ⟨.fn 0, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩ s₀ := by
  apply safeCallAt_of_wp_total
  intro o
  have := (copy_rel_spec (w := w) copyMod 0 copyMod.get_f0 d q hd hq xs ys n hL hn hy hb tys
    s₀).le_wp
    o s₀ [] ⟨rfl, hna, ⟨hu, hids, hen⟩, hsrc, hdst, hwf, hf⟩
  exact Memory.wp_mono (fun _ _ _ _ _ => trivial) (fun _ _ _ h => h.elim) this

end

end BenchProofs.B2.CopyExact
