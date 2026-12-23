import LLVM2Lean.Tests.IR.Own.Body.OneBlock
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.BodyCalls
import LLVM2Lean.IR.Own.CallOfBody
import LLVM2Lean.IR.Own.Rec
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.IR.Own.Concrete
import LLVM2Lean.Frontend.LLDef

/-!
# A recursion over memory in body mode, over the array's stored bytes

`rsum(a, n)` sums the `n` `i32`s at `a` by recursing on `a + 4`, `n - 1`. Its contract owns the
array as its **stored bytes** with their read guards (`ownStoredG`, read off a
snapshot `m₀` the caller's state keeps, `GuardsKept`), and what the bytes read as is a fact on the
state (`ReadsInts`: data bytes, or the fragments of a stored pointer read as their address bytes),
as B2 `Sum`'s `sum_call_bytes`. So the whole-state statements over `IntArr` (which admits pointer
fragments) are read back: `rsum_rel` (total), `rsum_total` (the kit's `RelContract`, unfolded) and
`rsum_spec` (partial), each with `Mem.Wf` and `NoArgFrag` added.

Every block is walked by `llvm_bwalk` in body mode, its one atom the stored bytes: the load of
element `k` by `body_loadInt32G_stored`, its effect check (`EffectOK`, from an untagged pointer
and activations that restrict none), the `getelementptr`'s room from the guards, the recursive call
through the contract assumed for a smaller count (`body_call_keepE`, `LTriple.bodySpecCallAtLit`),
the `ret` by `body_popFrame_keptU`. `rsum_call` is proved once by `ltripleL_call_rec_keep_total` on
the count. An empty array owns nothing (not even its block's record): `rsum_call_nil`, over no
atom. Every contract and body applies at a concrete state (`Applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.Body.RecursionBytes

ll_def rsMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @rsum(ptr noundef %a, i64 noundef %n) {
entry:
  %c = icmp eq i64 %n, 0
  br i1 %c, label %zero, label %rec
zero:
  ret i32 0
rec:
  %x = load i32, ptr %a, align 4
  %q = getelementptr inbounds nuw i8, ptr %a, i64 4
  %m = sub i64 %n, 1
  %r = call i32 @rsum(ptr noundef %q, i64 noundef %m)
  %s = add i32 %x, %r
  ret i32 %s
}"

/-- The sum of the elements (mod 2³²), as the recursion adds them. -/
def rsumV : List (BitVec 32) → BitVec 32
  | [] => 0
  | x :: xs => x + rsumV xs

section
variable [Who]

/-- What every block keeps inside the call from `s₀`: an empty frame inside the call, `rsum` on
top, no activation restricting an untagged pointer, `a₀` untagged, the snapshot's guards and what
the bytes read as. -/
structure Fr (s₀ : St) (m₀ : Mem) (a₀ : Ptr) (bs : List Byte) (ys : List (BitVec 32)) (s : St) :
    Prop where
  top : TopFrameEmpty s.mem
  inc : InCall s₀ s
  active : s.active = 0 :: s₀.active
  untagged : s.untaggedFree = true
  tags : a₀.tags = []
  kept : GuardsKept m₀ s.mem
  reads : ReadsInts 32 (globOf s.mem) a₀ bs ys
  /-- The caller's state has no `errno` object (the module is not linked), so neither has the
  call's (`InCall.errno`). -/
  errno₀ : s₀.addrs.errno = none

/-- The functional part of the cut map of the activation summing `ys` from `k` (`n` left).
Labels: 0 `%entry`, 1 `%rec`, 2 `%zero`. -/
def envR (a₀ : Ptr) (ys : List (BitVec 32)) (k : Nat) (n : BitVec 64) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.ptr (.val (a₀.add (k * 4))), .int 64 (.val n)] ∧ K
  | (1, ρ), K => ∃ c, ρ = #[.ptr (.val (a₀.add (k * 4))), .int 64 (.val n), c] ∧ k < ys.length ∧ K
  | (2, ρ), K => ∃ c, ρ = #[.ptr (.val (a₀.add (k * 4))), .int 64 (.val n), c] ∧ k = ys.length ∧ K
  | _, _ => False

/-- The caller's facts of the call `rsum(q, n)` summing `ys` from `k`. -/
abbrev PreR (m₀ : Mem) (a₀ : Ptr) (bs : List Byte) (ys : List (BitVec 32)) (q : Ptr) (k : Nat)
    (n : BitVec 64) (s : St) : Prop :=
  q = a₀.add (k * 4) ∧ k + n.toNat = ys.length ∧ activeOK rsMod s ∧ s.untaggedFree = true ∧
    a₀.tags = [] ∧ GuardsKept m₀ s.mem ∧ ReadsInts 32 (globOf s.mem) a₀ bs ys ∧
    s.addrs.errno = none

/-- The logical call `rsum(q, n)`: the pointer passed and the count, the array's base `a₀`, its
values `ys` and stored bytes `bs` (owned at `π`, guarded by the snapshot `m₀`), the index `k` of the
first element the call sums, the call site's types. -/
structure Arg where
  q : Ptr
  n : BitVec 64
  a₀ : Ptr
  ys : List (BitVec 32)
  k : Nat
  π : Perm
  bs : List Byte
  m₀ : Mem
  tys : List Ty

/-- The call of a logical call. -/
abbrev call (g : Arg) : CallTarget := ⟨.fn 0, [.ptr (.val g.q), .int 64 (.val g.n)], g.tys, {}⟩

/-- The owned array of a logical call: its stored bytes with the read guards of its elements. -/
abbrev S (g : Arg) : LProp := ownStoredG g.m₀ 32 g.a₀ g.π .read 4 g.ys.length g.bs

/-- The caller's facts of a logical call. -/
abbrev Pre (g : Arg) (s : St) : Prop := PreR g.m₀ g.a₀ g.bs g.ys g.q g.k g.n s

/-- The block measure: the entry above the two exits. -/
def μ : Label × Env → Nat
  | (0, _) => 1
  | _ => 0

/-- **`rsum`'s block `l` in body mode** at the frame `R`, its one atom the guarded stored bytes:
to the return of the sum from `k` (the bytes back, the caller's state back) or a jump into the cut
map with the measure down. -/
abbrev BB (s₀ : St) (m₀ : Mem) (a₀ : Ptr) (π : Perm) (bs : List Byte) (ys : List (BitVec 32))
    (k : Nat) (n : BitVec 64) (R : LProp) (l : Label) (ρ : Env) : Prop :=
  ⦃fun _ s _ => Body stL R [ownStoredG m₀ 32 a₀ π .read 4 ys.length bs] (Fr s₀ m₀ a₀ bs ys) s⦄
    fnBody {} rsMod (Module.call {} rsMod) 0 rsMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret (.int 32 (.val (rsumV (ys.drop k)))) ∧ St.Kept s₀ s) ∧
        ownStoredG m₀ 32 a₀ π .read 4 ys.length bs r) (stL.get s);
    (fun j' => ⌜μ j' < μ (l, ρ)⌝ ⊓
      cutBody stL (envR a₀ ys k n) (Fr s₀ m₀ a₀ bs ys)
        [ownStoredG m₀ 32 a₀ π .read 4 ys.length bs] R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}
variable (s₀ : St) (m₀ : Mem) (a₀ : Ptr) (π : Perm) (bs : List Byte) (ys : List (BitVec 32))
  (k : Nat) (n : BitVec 64) (R : LProp)

/-- A call that keeps the state keeps `untaggedFree` (the activations are the same). -/
theorem kept_untaggedFree {s s' : St} (h : St.Kept s s') : s'.untaggedFree = s.untaggedFree := by
  simp only [StG.untaggedFree, h.acts]

/-- Room for element `k` of `L` 4-byte elements from `a`. -/
theorem room_elem {m : Mem} {a : Ptr} {L k : Nat} (h : Room m a (L * 4)) (hk : k < L) :
    Room m (a.add (k * 4)) 4 := by
  obtain ⟨h0, kk, hm, h1, h2⟩ := h
  have ho : (a.add (k * 4)).off.toNat = a.off.toNat + k * 4 := Ptr.add_off_toNat a (by omega)
  exact ⟨h0, kk, hm, by rw [ho]; omega, by rw [ho]; omega⟩

/-- A call that keeps the state keeps the facts. -/
theorem Fr.kept' {s₀ s s' : St} {m₀ : Mem} {a₀ : Ptr} {bs : List Byte} {ys : List (BitVec 32)}
    (h : Fr s₀ m₀ a₀ bs ys s) (hk : St.Kept s s') : Fr s₀ m₀ a₀ bs ys s' := by
  obtain ⟨fr, frs, hf, he⟩ := h.top
  exact ⟨⟨fr, frs, hk.frames.trans hf, he⟩, h.inc.kept hk, hk.active.trans h.active,
    (kept_untaggedFree hk).trans h.untagged, h.tags,
    h.kept.trans (.of_blocks (globOf_blocks_congr hk.blocks)),
    h.reads.congr (globOf_blocks_congr hk.blocks), h.errno₀⟩

/-- Inside the call, the active functions are the module's. -/
theorem Fr.activeOK {s₀ s : St} {m₀ : Mem} {a₀ : Ptr} {bs : List Byte} {ys : List (BitVec 32)}
    (hfr : Fr s₀ m₀ a₀ bs ys s) (ha : activeOK rsMod s₀) : activeOK rsMod s :=
  fun g hg => by
    rw [hfr.active] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · decide
    · exact ha g hg

theorem rsumV_drop {ys : List (BitVec 32)} {k : Nat} (hk : k < ys.length) :
    rsumV (ys.drop k) = ys[k] + rsumV (ys.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk, rsumV]

/-- The entry: the test `n = 0`, to the exit (the whole array summed) or the recursive block. -/
theorem blk0 (hk : k + n.toNat = ys.length) :
    BB s₀ m₀ a₀ π bs ys k n R 0 #[.ptr (.val (a₀.add (k * 4))), .int 64 (.val n)] := by
  llvm_bwalk
  case vc1 => simp [μ]
  case vc3 => simp [μ]
  case vc2 =>
    rename_i hb hc
    simp only [cutBody, envR]
    have hn : n = 0#64 := by simpa using hc
    exact ⟨.int 1 (ICmpPred.eq.eval false (.val n) (.val 0#64)), by simp [Env.jump],
      by subst hn; simpa using hk, hb⟩
  case vc4 =>
    rename_i hb hc
    simp only [cutBody, envR]
    have hn : n ≠ 0#64 := by simpa using hc
    have : n.toNat ≠ 0 := fun h => hn (BitVec.eq_of_toNat_eq (by simpa using h))
    exact ⟨.int 1 (ICmpPred.eq.eval false (.val n) (.val 0#64)), by simp [Env.jump], by omega, hb⟩

/-- The exit of an empty rest: `ret 0`. -/
theorem blk2 (c : Val) (hkl : k = ys.length) :
    BB s₀ m₀ a₀ π bs ys k n R 2 #[.ptr (.val (a₀.add (k * 4))), .int 64 (.val n), c] := by
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (Fr s₀ m₀ a₀ bs ys)
    (fun _ h => ⟨h.inc, h.top⟩) DivPost.total) R [ownStoredG m₀ 32 a₀ π .read 4 ys.length bs]]
  rename_i hb
  exact hb.toPost1 (by subst hkl; simp [rsumV])

/-- The recursive block: the load of element `k` (its atom the guarded stored bytes), the
`getelementptr` to element `k + 1`, the call on the rest through the contract assumed for a
smaller count (`hC`), the sum, the `ret`. -/
theorem blk1 (c : Val) (hkl : k < ys.length) (hk : k + n.toNat = ys.length)
    (ha : activeOK rsMod s₀) (hA : IntsOK m₀ 32 a₀ 4 ys.length .read)
    (hC : ∀ q' n' tys', CallSpec (Module.call {} rsMod ⟨.fn 0, [.ptr (.val q'), .int 64 (.val n')],
        tys', {}⟩) (fun s => n'.toNat < n.toNat ∧ PreR m₀ a₀ bs ys q' (k + 1) n' s)
      (fun v => v = .ret (.int 32 (.val (rsumV (ys.drop (k + 1)))))) St.Kept
      (ownStoredG m₀ 32 a₀ π .read 4 ys.length bs)
      (fun _ => ownStoredG m₀ 32 a₀ π .read 4 ys.length bs) DivPost.total) :
    BB s₀ m₀ a₀ π bs ys k n R 1 #[.ptr (.val (a₀.add (k * 4))), .int 64 (.val n), c] := by
  have hn0 : n.toNat ≠ 0 := by omega
  have hlt : (n - 1#64).toNat < n.toNat := by
    rw [BitVec.toNat_sub]; have := n.isLt; simp; omega
  have hk' : k + 1 + (n - 1#64).toNat = ys.length := by
    rw [BitVec.toNat_sub]; have := n.isLt; simp; omega
  have hq : (a₀.add (k * 4)).add 4 = a₀.add ((k + 1) * 4) := by
    rw [Ptr.add_add, Nat.add_mul, Nat.one_mul]
  -- The callee makes no claim about its result that its caller judges (`CalleeLate`).
  have hl0 : ∀ vs, CalleeLate.of rsMod vs false (.fn 0) = {} := fun _ => rfl
  llvm_bwalk [LTriple.bodySpecAtLit (body_loadInt32G_stored (π := π) (acc := .read)
      (L := ys.length) (Fr s₀ m₀ a₀ bs ys) (fun _ h => h.kept) (fun _ h => h.reads) k hkl rfl
      DivPost.total) R
      [ownStoredG m₀ 32 a₀ π .read 4 ys.length bs] [ownStoredG m₀ 32 a₀ π .read 4 ys.length bs]
      [] [] rfl rfl,
    LTriple.bodySpecCallAtLit (body_call_keepE (Φ := Fr s₀ m₀ a₀ bs ys)
      (fun _ h => ⟨hlt, hq, hk', h.activeOK ha, h.untagged, h.tags, h.kept, h.reads,
        h.inc.errno.trans h.errno₀⟩)
      (fun _ _ h hk => h.kept' hk) (fun s₀' => hC ((a₀.add (k * 4)).add 4) (n - 1#64) _ s₀'))
      R [ownStoredG m₀ 32 a₀ π .read 4 ys.length bs] [ownStoredG m₀ 32 a₀ π .read 4 ys.length bs]
      [] [] rfl rfl _ (fun _ _ _ _ => False) (fun _ _ _ _ h => h),
    LTriple.bodySpec0 (body_popFrame_keptU s₀ (Fr s₀ m₀ a₀ bs ys)
      (fun _ h => ⟨h.inc, h.top⟩) DivPost.total) R [ownStoredG m₀ 32 a₀ π .read 4 ys.length bs]]
    using hl0
  case vc1 =>
    rename_i hb
    exact Or.inr ⟨_, rfl, fun _ _ r hr => by
      cases hr
      exact St.passesPtr_of_passes (by
        rw [Ptr.add_tags, hb.facts.tags]
        exact St.passes_nil_of_untaggedFree hb.facts.untagged false)
        (StG.errnoAt_of_none (hb.facts.inc.errno.trans hb.facts.errno₀)), fun _ _ => rfl⟩
  case vc2 =>
    rename_i hb
    exact room_elem (hb.facts.kept.room hA.1) hkl
  case vc3 =>
    rename_i hb
    exact ptrArgsOK_of_meta (hb.facts.kept.room hA.1).blk_isSome
  case vc4 =>
    rename_i hb
    exact hb.toPost1 (by
      rw [rsumV_drop hkl]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
      rfl)

/-- Entering a function with no `memory(...)` attribute keeps `untaggedFree`. -/
theorem untagged_enter {s : St} (h : s.untaggedFree = true) (a : FnAttrs) (ha : a.mem = {}) :
    (enterSt {} 0 a s).untaggedFree = true := by
  simp only [StG.untaggedFree, enterSt, StG.setMem, StG.setActs, StG.setActive,
    List.all_cons] at h ⊢
  rw [h, Bool.and_true]
  simp [FnAttrs.act, ha, MemEffects.uniform?, Act.tracksWrites]

/-- **`rsum`'s body inside the call from `s₀`**, summing `ys` from `k` (`n` left) over the guarded
stored bytes, given the contract of every call on the rest: it returns the sum, gives the bytes back
and the caller its state. In body mode. -/
theorem rsum_body (ha : activeOK rsMod s₀) (hk : k + n.toNat = ys.length)
    (hA : IntsOK m₀ 32 a₀ 4 ys.length .read)
    (hC : ∀ q' n' tys', CallSpec (Module.call {} rsMod ⟨.fn 0, [.ptr (.val q'), .int 64 (.val n')],
        tys', {}⟩) (fun s => n'.toNat < n.toNat ∧ PreR m₀ a₀ bs ys q' (k + 1) n' s)
      (fun v => v = .ret (.int 32 (.val (rsumV (ys.drop (k + 1)))))) St.Kept
      (ownStoredG m₀ 32 a₀ π .read 4 ys.length bs)
      (fun _ => ownStoredG m₀ 32 a₀ π .read 4 ys.length bs) DivPost.total) :
    LTriple stL (runBM (fnBody {} rsMod (Module.call {} rsMod) 0 rsMod.f0)
        (0, #[.ptr (.val (a₀.add (k * 4))), .int 64 (.val n)]))
      (fun _ s _ r => Fr s₀ m₀ a₀ bs ys s ∧ ownStoredG m₀ 32 a₀ π .read 4 ys.length bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (rsumV (ys.drop k)))) ∧ St.Kept s₀ s) ∧
        ownStoredG m₀ 32 a₀ π .read 4 ys.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (fun R => cutBody stL (envR a₀ ys k n) (Fr s₀ m₀ a₀ bs ys)
      [ownStoredG m₀ 32 a₀ π .read 4 ys.length bs] R) μ _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ⟨fun o s hi hI => ?_⟩
  match l, hI with
  | 0, ⟨hρ, hb⟩ => subst hρ; exact (blk0 s₀ m₀ a₀ π bs ys k n R hk).le_wp o s hi hb
  | 1, ⟨c, hρ, hkl, hb⟩ =>
    subst hρ; exact (blk1 s₀ m₀ a₀ π bs ys k n R c hkl hk ha hA hC).le_wp o s hi hb
  | 2, ⟨c, hρ, hkl, hb⟩ => subst hρ; exact (blk2 s₀ m₀ a₀ π bs ys k n R c hkl).le_wp o s hi hb
  | _ + 3, hI => exact hI.elim

end

section
variable {w : Who}

/-- **`rsum` over guarded stored bytes, total correctness**, by the call-level recursion rule on
the count `n`: from a caller state whose active functions are the module's, with no activation
restricting an untagged pointer, `rsum(a₀ + 4k, n)` with `k + n = |ys|`, over the bytes `bs`
stored from `a₀` owned at `π` with the read guards of `|ys|` `int`s (read off a snapshot `m₀` the
caller's state keeps) and read as `ys` (`ReadsInts`: data bytes, or the fragments of a stored
pointer read as their address bytes), returns the sum of `ys` from `k`, gives the bytes back and
the caller its state; no outcome, no divergence. -/
theorem rsum_call : ∀ g : Arg, CallSpec (Module.call {} rsMod (call g)) (Pre g)
    (fun v => v = .ret (.int 32 (.val (rsumV (g.ys.drop g.k))))) St.Kept (S g) (fun _ => S g)
    DivPost.total :=
  ltripleL_call_rec_keep_total {} rsMod call (fun g => g.n.toNat) Pre
    (fun g v => v = .ret (.int 32 (.val (rsumV (g.ys.drop g.k))))) (fun _ => St.Kept)
    S (fun g _ => S g)
    fun g hC s₀ => by
      obtain ⟨q, n, a₀, ys, k, π, bs, m₀, tys⟩ := g
      dsimp only [call, Pre, S] at hC ⊢
      refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
      refine ltripleL_call_of_body (cfg := {}) (f := 0) (fn := rsMod.f0) rfl rfl
        (A := fun s => s = s₀ ∧ PreR m₀ a₀ bs ys q k n s) ?_ ?_
      · rintro _ ⟨_, rfl, _, ha, _, _, hK, _, _⟩
        exact ⟨NorecOK.of_module rfl ha, .cons (ArgOK.forEntry_ptr rfl rfl
          (PtrArgOK.of_meta (hK.room hA.1).blk_isSome rfl rfl rfl rfl))
          (.cons (Or.inl rfl) (.nil _ _)), trivial⟩
      · rintro s₁ ⟨rfl, rfl, hk, ha, hu, ht, hK, hR, hnone⟩
        rw [enterR_of_unrooted s₁ (by
          simp only [rootsNeeded, needsRoot, argPairs]
          first | decide | (simp; intro _; decide))]
        exact (rsum_body s₁ m₀ a₀ π bs ys k n ha hk hA
          fun q' n' tys' => hC ⟨q', n', a₀, ys, k + 1, π, bs, m₀, tys'⟩).pre
          fun _ _ _ _ ⟨hs, he⟩ => ⟨hs ▸ ⟨enterSt_topFrameEmpty .., InCall.enter .., rfl,
            untagged_enter hu _ rfl, ht, hK.trans (.of_blocks (globOf_blocks_congr rfl)),
            hR.congr (globOf_blocks_congr rfl), hnone⟩, he⟩

end

/-! ## An empty array

A call on an empty array owns nothing (no block record either: the pointer need only name a block,
`IntArr` of `[]` says no more), so it has its own contract, over no atom: the entry's test sends it
to `ret 0`. -/

/-- The functional part of the empty call's cut map: the entry and the exit. -/
def envN (a : Ptr) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.ptr (.val a), .int 64 (.val 0#64)] ∧ K
  | (2, ρ), K => ∃ c, ρ = #[.ptr (.val a), .int 64 (.val 0#64), c] ∧ K
  | _, _ => False

section
variable [Who]

/-- **The empty call's block `l` in body mode**, no atom, inside the call from `s₀`. -/
abbrev BBN (s₀ : St) (a : Ptr) (R : LProp) (l : Label) (ρ : Env) : Prop :=
  ⦃fun _ s _ => Body stL R [] (OneBlock.Fr s₀) s⦄
    fnBody {} rsMod (Module.call {} rsMod) 0 rsMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret (.int 32 (.val 0#32)) ∧ St.Kept s₀ s) ∧ sepList [] r) (stL.get s);
    (fun j' => ⌜μ j' < μ (l, ρ)⌝ ⊓ cutBody stL (envN a) (OneBlock.Fr s₀) [] R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}

/-- The empty call's entry: the test `0 = 0` sends it to the exit. -/
theorem nblk0 (s₀ : St) (a : Ptr) (R : LProp) :
    BBN s₀ a R 0 #[.ptr (.val a), .int 64 (.val 0#64)] := by
  llvm_bwalk
  case vc1 => simp [μ]
  case vc2 =>
    rename_i hb
    simp only [cutBody, envN]
    exact ⟨.int 1 (ICmpPred.eq.eval false (.val 0#64) (.val 0#64)), by simp [Env.jump], hb⟩

/-- The empty call's exit: `ret 0`. -/
theorem nblk2 (s₀ : St) (a : Ptr) (R : LProp) (c : Val) :
    BBN s₀ a R 2 #[.ptr (.val a), .int 64 (.val 0#64), c] := by
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (OneBlock.Fr s₀) (fun _ h => h)
    DivPost.total) R []]
  rename_i hb
  exact hb.toPost rfl

/-- The empty call's body, in body mode: `ret 0`, the caller's state back. -/
theorem rsum_body_nil (s₀ : St) (a : Ptr) :
    LTriple stL (runBM (fnBody {} rsMod (Module.call {} rsMod) 0 rsMod.f0)
        (0, #[.ptr (.val a), .int 64 (.val 0#64)]))
      (fun _ s _ r => OneBlock.Fr s₀ s ∧ sepList [] r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val 0#32)) ∧ St.Kept s₀ s) ∧ sepList [] r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (fun R => cutBody stL (envN a) (OneBlock.Fr s₀) [] R) μ _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩) fun R ⟨l, ρ⟩ => ⟨fun o s hi hI => ?_⟩
  match l, hI with
  | 0, ⟨hρ, hb⟩ => subst hρ; exact (nblk0 s₀ a R).le_wp o s hi hb
  | 2, ⟨c, hρ, hb⟩ => subst hρ; exact (nblk2 s₀ a R c).le_wp o s hi hb
  | 1, hI => exact hI.elim
  | _ + 3, hI => exact hI.elim

/-- **`rsum` on an empty array**: from a caller state whose active functions are the module's, with
`a` naming a block, `rsum(a, 0)` returns `0` and gives the caller its state back; it owns
nothing. -/
theorem rsum_call_nil (a : Ptr) (tys : List Ty) :
    CallSpec (Module.call {} rsMod ⟨.fn 0, [.ptr (.val a), .int 64 (.val 0#64)], tys, {}⟩)
      (fun s => activeOK rsMod s ∧ (s.mem.meta? a.blk).isSome = true)
      (fun v => v = .ret (.int 32 (.val 0#32))) St.Kept MProp.emp (fun _ => MProp.emp)
      DivPost.total := fun s₀ =>
  ltripleL_call_of_body (cfg := {}) (f := 0) (fn := rsMod.f0) rfl rfl
    (A := fun s => s = s₀ ∧ activeOK rsMod s ∧ (s.mem.meta? a.blk).isSome = true)
    (fun _ ⟨_, ha, hm⟩ => ⟨NorecOK.of_module rfl ha, .cons (ArgOK.forEntry_ptr rfl rfl
      (PtrArgOK.of_meta hm rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _)), trivial⟩)
    fun s₁ ⟨hs₁, _⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ (by
        simp only [rootsNeeded, needsRoot, argPairs]
        first | decide | (simp; intro _; decide))]
      exact (rsum_body_nil s₁ a).pre fun _ _ _ _ ⟨hs, he⟩ => ⟨hs ▸ OneBlock.fr_enter 0 _ s₁, he⟩

/-! ## The whole-state statements, read back -/

/-- **`rsum` on any array, total correctness, over the whole state**: from a caller state `s₀`
with a well-formed memory, whose active functions are the module's and whose activations restrict
no untagged pointer, with `a` (untagged) pointing to the `n` `int`s `xs` as loads see them
(`IntArr`: data bytes, or the fragments of a stored pointer), none of a pointer based on a
parameter (`NoArgFrag`: an integer load of one is refused under `captures(none)`), the call returns
the sum and gives
the caller its state back; no outcome, no divergence. From `rsum_call` (a non-empty array, its
stored bytes owned in full: `own_storedInts_of_intArr`) and `rsum_call_nil`. -/
theorem rsum_rel (a : Ptr) (n : BitVec 64) (xs : List (BitVec 32)) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ ((xs.length = n.toNat ∧ IntArr s.mem 32 4 4 a xs ∧
      NoArgFrag (storedBytes s.mem a (xs.length * 4)) ∧ a.tags = []) ∧
      activeOK rsMod s ∧ s.untaggedFree = true) ∧ s.mem.Wf ∧ s.addrs.errno = none⦄
      Module.call {} rsMod ⟨.fn 0, [.ptr (.val a), .int 64 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (rsumV xs))) ∧ St.Kept s₀ s; ET⦄ := by
  refine ⟨fun o s hh ⟨hs, ⟨⟨hl, harr, hf, ht⟩, hact, hu⟩, hw, hnone⟩ => ?_⟩
  subst hs
  by_cases h0 : xs = []
  · subst h0
    have hn : n = 0#64 := BitVec.eq_of_toNat_eq (by simp at hl; simp [← hl])
    subst hn
    exact (triple_of_ltripleL_at (Φ := fun _ s' _ => s' = s) (rsum_call_nil a tys)
      fun _ s' _ hs' => by
        subst hs'
        exact ⟨s', ⟨hw, ⟨rfl, hact, harr.1.blk_isSome⟩, own_emp _⟩,
          fun _ _ _ _ h => ⟨by simpa [rsumV] using h.1, h.2⟩⟩).le_wp o s hh rfl
  · have hpos : 0 < xs.length := by
      cases xs with
      | nil => exact absurd rfl h0
      | cons _ _ => simp
    obtain ⟨hown, hR⟩ := own_storedInts_of_intArr (by decide) harr hpos hf
    exact (triple_of_ltripleL_at (Φ := fun _ s' _ => s' = s)
      (rsum_call ⟨a, n, a, xs, 0, Perm.full,
        storedBytes s.mem a (xs.length * (Ty.int 32).storeSize), s.mem, tys⟩)
      fun _ s' _ hs' => by
        subst hs'
        exact ⟨s', ⟨hw, ⟨rfl, by show a = a.add (0 * 4); rw [Nat.zero_mul, Ptr.add_zero],
            by show 0 + n.toNat = xs.length; omega, hact, hu, ht,
            GuardsKept.refl _, hR, hnone⟩, own_pure_and (IntArr.intsOK harr) hown⟩,
          fun _ _ _ _ h => ⟨by simpa using h.1, h.2⟩⟩).le_wp o s hh rfl

/-- **`rsum_total`**, the whole-state statement with `Mem.Wf` in the precondition: its
`RelContract` (`ProofKit.RelContract`, unfolded) over the logical call `(a, n, xs, tys)`, from the
native contracts. -/
theorem rsum_total : ∀ (g : Ptr × BitVec 64 × List (BitVec 32) × List Ty) (s₀ : St),
    Triple (Module.call {} rsMod ⟨.fn 0, [.ptr (.val g.1), .int 64 (.val g.2.1)], g.2.2.2, {}⟩)
      (fun o s h => s = s₀ ∧ (fun _ s _ => ((g.2.2.1.length = g.2.1.toNat ∧
          IntArr s.mem 32 4 4 g.1 g.2.2.1 ∧ NoArgFrag (storedBytes s.mem g.1 (g.2.2.1.length * 4)) ∧
          g.1.tags = []) ∧ activeOK rsMod s ∧
          s.untaggedFree = true) ∧ s.mem.Wf ∧ s.addrs.errno = none : SemM.Assn St Event) o s h)
      (fun r _ s _ => r = .ret (.int 32 (.val (rsumV g.2.2.1))) ∧ St.Kept s₀ s)
      ((fun _ _ _ => False), DivPost.total) :=
  fun ⟨a, n, xs, tys⟩ s₀ => rsum_rel a n xs tys s₀

/-- **`rsum_spec`**, the whole-state statement with `Mem.Wf` in the
precondition: `rsum` on any array, partial correctness (from the total `rsum_rel`). -/
theorem rsum_spec : ∀ (c : CallTarget) (g : St × List (BitVec 32)),
    Triple (Module.call {} rsMod c)
      (fun _ s _ => (s = g.1 ∧ (∃ (a : Ptr) (n : BitVec 64) (tys : List Ty),
          c = ⟨.fn 0, [.ptr (.val a), .int 64 (.val n)], tys, {}⟩ ∧ g.2.length = n.toNat ∧
          IntArr s.mem 32 4 4 a g.2 ∧ NoArgFrag (storedBytes s.mem a (g.2.length * 4)) ∧
          a.tags = []) ∧ activeOK rsMod s ∧ s.untaggedFree = true) ∧
        s.mem.Wf ∧ s.addrs.errno = none)
      (fun r _ s _ => r = .ret (.int 32 (.val (rsumV g.2))) ∧ St.Kept g.1 s) EF := by
  intro c g
  refine ⟨fun o s h ⟨⟨hs, ⟨a, n, tys, hc, hl, harr, hf, ht⟩, hact, hu⟩, hw, hnone⟩ => ?_⟩
  subst hc
  exact (OneBlock.triple_partial_of_total (rsum_rel a n g.2 tys g.1)).le_wp o s h
    ⟨hs, ⟨⟨hl, harr, hf, ht⟩, hact, hu⟩, hw, hnone⟩

end

/-! ## At a concrete state -/

/-- The array. -/
def xs : List (BitVec 32) := [5, 7]

/-- One writable global block, aligned to 4, holding `xs`. -/
def arrMem : Mem := globalsMem [.ints 32 xs 4]

/-- The caller's state: the memory holding the array, no active function, no activation. -/
def s₁ : St := { mem := arrMem }

/-- The array's stored bytes. -/
abbrev bs₁ : List Byte := storedBytes arrMem (gptr 0) (xs.length * (Ty.int 32).storeSize)

instance (m : Mem) (w sz al : Nat) (p : Ptr) (ys : List (BitVec w)) :
    Decidable (IntArr m w sz al p ys) := by
  unfold IntArr Room; infer_instance

section
variable {w : Who}

/-- The array as loads see it. -/
theorem intArr_arr : IntArr arrMem 32 4 4 (gptr 0) xs := by decide +kernel

/-- `rsum_call`'s precondition holds at `s₁`, the whole array summed from its start. -/
example :
    Applies (rsum_call (w := w) ⟨gptr 0, 2#64, gptr 0, xs, 0, Perm.full, bs₁, arrMem, []⟩ s₁) s₁ :=
  fun _ _ =>
    have h := own_storedInts_of_intArr (by decide) intArr_arr (by decide) (by decide +kernel)
    ⟨globalsMem_wf _ _, own_mono (fun _ hr => ⟨⟨rfl, by simp [Ptr.add_zero], rfl,
      fun _ hg => by simp [s₁] at hg, rfl, rfl, GuardsKept.refl _, h.2, rfl⟩, hr⟩)
      (own_pure_and (IntArr.intsOK intArr_arr) h.1)⟩

/-- `rsum_body`'s precondition holds at the state entering `rsum(a, 2)` from `s₁`, with the
contract of every call on the rest taken from `rsum_call`. -/
example :
    Applies (rsum_body (w := w) s₁ arrMem (gptr 0) Perm.full bs₁ xs 0 2#64
        (fun _ hg => by simp [s₁] at hg) rfl (IntArr.intsOK intArr_arr) fun q n tys s₂ =>
          (rsum_call ⟨q, n, gptr 0, xs, 0 + 1, Perm.full, bs₁, arrMem, tys⟩ s₂).pre
            fun _ _ _ _ ⟨⟨hs, _, h⟩, he⟩ => ⟨⟨hs, h⟩, he⟩)
      (enterSt {} 0 {} s₁) :=
  fun _ _ =>
    have h := own_storedInts_of_intArr (by decide) intArr_arr (by decide) (by decide +kernel)
    ⟨Mem.Wf.pushFrameB (globalsMem_wf _ _) (pushFrameB_of_room trivial),
      own_mono (fun _ hr => ⟨⟨enterSt_topFrameEmpty .., InCall.enter .., rfl,
        untagged_enter rfl _ rfl, rfl,
        (GuardsKept.refl _).trans (.of_blocks (globOf_blocks_congr rfl)),
        h.2.congr (globOf_blocks_congr rfl), rfl⟩, hr⟩)
      (own_pure_and (IntArr.intsOK intArr_arr) h.1)⟩

/-- `rsum_body_nil`'s precondition holds at the state entering `rsum(a + 8, 0)` from `s₁`. -/
example :
    Applies (rsum_body_nil (w := w) s₁ ((gptr 0).add 8)) (enterSt {} 0 {} s₁) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB (globalsMem_wf _ _) (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨OneBlock.fr_enter .., h⟩) (own_emp _)⟩

/-- `rsum_call_nil`'s precondition holds at `s₁` for the empty rest of the array. -/
example (tys : List Ty) :
    Applies (rsum_call_nil (w := w) ((gptr 0).add 8) tys s₁) s₁ :=
  fun _ _ => ⟨globalsMem_wf _ _, own_mono (fun _ hr => ⟨⟨rfl, fun _ hg => by simp [s₁] at hg,
    intArr_arr.1.blk_isSome⟩, hr⟩) (own_emp _)⟩

end

end LLVM2Lean.Tests.IR.Own.Body.RecursionBytes
