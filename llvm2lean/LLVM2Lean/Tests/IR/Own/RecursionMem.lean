import LLVM2Lean.IR.Own.Rec
import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.IR.Own.LoadCheck
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.Concrete
import LLVM2Lean.Frontend.LLDef

/-!
# A recursive function over memory, by the call-level recursion rule

`rsum(a, n)` sums the `n` `i32`s at `a` by recursing on `a + 4`, `n - 1`. Its contract
is a `CallSpec` (`IR/Own/Rec.lean`) over owned memory: the array `ys` at `a₀`, owned at any
permission `π` (`ownInts`, a reader's share), and the call `rsum(a₀ + 4k, n)` with `k + n = |ys|`,
which returns the sum of `ys` from element `k`, gives the array back and the caller its state
(`St.Kept`). Every activation owns the whole array and passes it whole to the recursive call, so no
split of the owned array is needed; the elements' read guards are a fact on the state (`RdOK`),
which the caller's state relation keeps.

`rsum_call` is proved once by `ltripleL_call_rec_keep_total` on the measure `n`: the body
(`rsum_body`) walks each block once by `llvm_lvcgen`, the load of element `k` by its owned array's
specification, the recursive call through the assumed contract at its call site
(`ltripleL_call_keep`), its decrease `(n - 1) < n` and its pointer `a₀ + 4 (k + 1)` VCs there.
The contract and the body apply at a concrete state (`Applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.RecursionMem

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

/-- **The `L` elements from `a₀` readable**: no offset past `2⁶⁴`, `a₀`'s block exists, and for
each element room for it (its `getelementptr` to the next) and its read guard at alignment 4. A
fact on the blocks only. -/
def RdOK (m : Mem) (a₀ : Ptr) (L : Nat) : Prop :=
  a₀.off.toNat + L * 4 < 2 ^ 64 ∧ (m.meta? a₀.blk).isSome = true ∧
    ∀ i < L, Room m (a₀.add (i * 4)) 4 ∧ AccessOK (globOf m) (a₀.add (i * 4)) 4 4 .read

/-- What every block keeps inside the call from `s₀`: an empty frame inside the call, `rsum` on
top, no activation restricting an untagged pointer, `a₀` untagged, the array readable. -/
structure Fr (s₀ : St) (a₀ : Ptr) (L : Nat) (s : St) : Prop where
  top : TopFrameEmpty s.mem
  inc : InCall s₀ s
  active : s.active = 0 :: s₀.active
  untagged : s.untaggedFree = true
  tags : a₀.tags = []
  rd : RdOK s.mem a₀ L
  /-- The caller's state has no `errno` object (the module is not linked), so neither has the
  call's (`InCall.errno`). -/
  errno₀ : s₀.addrs.errno = none

/-- The logical call `rsum(q, n)`: the pointer passed and the count, the array's base `a₀`, its
elements `ys` owned at `π`, the index `k` of the first element the call sums, the call site's
types. -/
structure Arg where
  q : Ptr
  n : BitVec 64
  a₀ : Ptr
  ys : List (BitVec 32)
  k : Nat
  π : Perm
  tys : List Ty

/-- The call of a logical call. -/
abbrev call (g : Arg) : CallTarget := ⟨.fn 0, [.ptr (.val g.q), .int 64 (.val g.n)], g.tys, {}⟩

/-- The caller's facts: the pointer is element `k`'s, `k + n` is the length, the active functions
are the module's, no activation restricts an untagged pointer, `a₀` untagged, the array
readable. -/
abbrev Pre (g : Arg) (s : St) : Prop :=
  g.q = g.a₀.add (g.k * 4) ∧ g.k + g.n.toNat = g.ys.length ∧ activeOK rsMod s ∧
    s.untaggedFree = true ∧ g.a₀.tags = [] ∧ RdOK s.mem g.a₀ g.ys.length ∧ s.addrs.errno = none

/-- The cut map of the activation summing `ys` from `k` (`n` left) called from `s₀`. Labels:
0 `%entry`, 1 `%rec`, 2 `%zero`. The array owned throughout. -/
def cut (s₀ : St) (a₀ : Ptr) (π : Perm) (ys : List (BitVec 32)) (k : Nat) (n : BitVec 64) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.ptr (.val (a₀.add (k * 4))), .int 64 (.val n)] ∧
      Fr s₀ a₀ ys.length s ∧ ownInts 32 a₀ π ys r
  | (1, ρ), _, s, _, r => ∃ c, ρ = #[.ptr (.val (a₀.add (k * 4))), .int 64 (.val n), c] ∧
      k < ys.length ∧ Fr s₀ a₀ ys.length s ∧ ownInts 32 a₀ π ys r
  | (2, ρ), _, s, _, r => ∃ c, ρ = #[.ptr (.val (a₀.add (k * 4))), .int 64 (.val n), c] ∧
      k = ys.length ∧ Fr s₀ a₀ ys.length s ∧ ownInts 32 a₀ π ys r
  | _, _, _, _, _ => False

/-- The block measure: the entry above the two exits. -/
def μ : Label × Env → Nat
  | (0, _) => 1
  | _ => 0

end

section
variable {w : Who}

theorem RdOK.congr {m m' : Mem} {a₀ : Ptr} {L : Nat} (h : RdOK m a₀ L)
    (hb : m'.blocks = m.blocks) : RdOK m' a₀ L := by
  have e : ∀ b, m'.meta? b = m.meta? b := fun b => by simp only [Mem.meta?, hb]
  refine ⟨h.1, by rw [e]; exact h.2.1, fun i hi => ⟨?_,
    AccessOK.congr (h.2.2 i hi).2 (by simp only [globOf, hb])⟩⟩
  obtain ⟨h0, k, hk, h1, h2⟩ := (h.2.2 i hi).1
  exact ⟨h0, k, by rw [e]; exact hk, h1, h2⟩

theorem Fr.kept {s₀ s s' : St} {a₀ : Ptr} {L : Nat} (h : Fr s₀ a₀ L s) (hk : St.Kept s s') :
    Fr s₀ a₀ L s' := by
  obtain ⟨fr, frs, hf, he⟩ := h.top
  exact ⟨⟨fr, frs, hk.frames.trans hf, he⟩, h.inc.kept hk, hk.active.trans h.active,
    hk.untaggedFree.trans h.untagged, h.tags, h.rd.congr hk.blocks, h.errno₀⟩

theorem Fr.activeOK {s₀ s : St} {a₀ : Ptr} {L : Nat} (hfr : Fr s₀ a₀ L s)
    (ha : activeOK rsMod s₀) : activeOK rsMod s :=
  fun g hg => by
    rw [hfr.active] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · decide
    · exact ha g hg

/-- A read through the array's pointer passes the policy: no activation restricts it. -/
theorem Fr.reads {s₀ s : St} {a₀ : Ptr} {L : Nat} (h : Fr s₀ a₀ L s) (d n : Nat) :
    PolRead s (a₀.add d) n :=
  polRead_of_passesPtr n (St.passesPtr_of_passes (by
    show s.passes a₀.tags false = true
    rw [h.tags]; exact St.passes_nil_of_untaggedFree h.untagged false)
    (StG.errnoAt_of_none (h.inc.errno.trans h.errno₀)))

/-- **The load of element `k`** of the owned array, inside the call. -/
theorem ltripleL_load_elem (s₀ : St) (a₀ : Ptr) (π : Perm) (ys : List (BitVec 32)) (k : Nat)
    (hk : k < ys.length) (hnw : a₀.off.toNat + ys.length * 4 < 2 ^ 64) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (loadInt 32 (.val (a₀.add (k * 4))) 4)
      (fun _ s _ r => Fr s₀ a₀ ys.length s ∧ (ownInts 32 a₀ π ys ∗ F) r)
      (fun v _ s _ r => v = .int 32 (.val ys[k]) ∧ Fr s₀ a₀ ys.length s ∧
        (ownInts 32 a₀ π ys ∗ F) r) QE D :=
  ltripleL_loadInt_ownInts (w := 32) (a := 4) (π := π) (by decide) hk hnw (Fr s₀ a₀ ys.length)
    (fun _ h => (h.rd.2.2 k hk).2) F QE D

theorem rsumV_drop {ys : List (BitVec 32)} {k : Nat} (hk : k < ys.length) :
    rsumV (ys.drop k) = ys[k] + rsumV (ys.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk, rsumV]

/-- **`rsum`'s body inside the call from `s₀`**, summing `ys` from `k` with `n` left, given the
contract of every call with a smaller count over the same array: it returns the sum, gives the array
back and the caller its state. -/
theorem rsum_body (s₀ : St) (ha : activeOK rsMod s₀) (a₀ : Ptr) (π : Perm) (ys : List (BitVec 32))
    (k : Nat) (n : BitVec 64) (hk : k + n.toNat = ys.length)
    (hnw : a₀.off.toNat + ys.length * 4 < 2 ^ 64)
    (hC : ∀ q k' n' tys, CallSpec
      (Module.call {} rsMod ⟨.fn 0, [.ptr (.val q), .int 64 (.val n')], tys, {}⟩)
      (fun s => n'.toNat < n.toNat ∧ (q = a₀.add (k' * 4) ∧ k' + n'.toNat = ys.length ∧
        activeOK rsMod s ∧ s.untaggedFree = true ∧ a₀.tags = [] ∧ RdOK s.mem a₀ ys.length ∧
        s.addrs.errno = none))
      (fun v => v = .ret (.int 32 (.val (rsumV (ys.drop k'))))) St.Kept (ownInts 32 a₀ π ys)
      (fun _ => ownInts 32 a₀ π ys) DivPost.total) :
    LTriple stL (runBM (fnBody {} rsMod (Module.call {} rsMod) 0 rsMod.f0)
        (0, #[.ptr (.val (a₀.add (k * 4))), .int 64 (.val n)]))
      (fun _ s _ r => Fr s₀ a₀ ys.length s ∧ ownInts 32 a₀ π ys r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (rsumV (ys.drop k)))) ∧ St.Kept s₀ s) ∧
        ownInts 32 a₀ π ys r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut s₀ a₀ π ys k n) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hf, he⟩ => ⟨rfl, hf, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [cut]
    all_goals simp [μ]
  | 1 =>
    by_cases hkl : k < ys.length
    · llvm_lvcgen [cut] specs [ltripleL_checkInstEffect_load_policed
          (Φ := Fr s₀ a₀ ys.length),
        ltripleL_load_elem s₀ a₀ π ys k hkl hnw,
        fun q n' tys (hlt : n'.toNat < n.toNat) (hq : q = a₀.add ((k + 1) * 4))
          (hk' : k + 1 + n'.toNat = ys.length) => ltripleL_call_keep
          (Φ := Fr s₀ a₀ ys.length)
          (A := fun s => n'.toNat < n.toNat ∧ (q = a₀.add ((k + 1) * 4) ∧
            k + 1 + n'.toNat = ys.length ∧ activeOK rsMod s ∧ s.untaggedFree = true ∧
            a₀.tags = [] ∧ RdOK s.mem a₀ ys.length ∧ s.addrs.errno = none))
          (fun _ h => ⟨hlt, hq, hk', h.activeOK ha, h.untagged, h.tags, h.rd,
            h.inc.errno.trans h.errno₀⟩)
          (fun _ _ h hk => h.kept hk) (hC q (k + 1) n' tys),
        ltripleL_popFrame_keptU s₀ (Fr s₀ a₀ ys.length) (fun _ h => ⟨h.inc, h.top⟩)]
        using Fr.top, Fr.reads
      case checkArg.h_1.hR => exact ptrArgsOK_of_meta (‹Fr s₀ a₀ ys.length _›).rd.2.1
      all_goals first
        | (simpa using ((‹Fr s₀ a₀ ys.length _›).rd.2.2 k hkl).1)
        | (rw [Ptr.add_add, Nat.add_mul, Nat.one_mul])
        | (rw [rsumV_drop hkl])
    · exact LTriple.of_false fun _ _ _ _ ⟨_, _, h, _⟩ => hkl h
  | 2 =>
    llvm_lvcgen [cut] specs [ltripleL_popFrame_keptU s₀ (Fr s₀ a₀ ys.length)
      (fun _ h => ⟨h.inc, h.top⟩)] using Fr.top
    all_goals simp [rsumV]
  | _ + 3 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **`rsum` over owned memory, total correctness**, by the call-level recursion rule on the count
`n`: from a caller state whose active functions are the module's, with no activation restricting
an untagged pointer, `rsum(a₀ + 4k, n)` with `k + n = |ys|` over the array `ys` at `a₀` owned at
`π` returns the sum of `ys` from `k`, gives the array back and the caller its state; no outcome, no
divergence. -/
theorem rsum_call : ∀ g : Arg, CallSpec (Module.call {} rsMod (call g)) (Pre g)
    (fun v => v = .ret (.int 32 (.val (rsumV (g.ys.drop g.k))))) St.Kept
    (ownInts 32 g.a₀ g.π g.ys) (fun _ => ownInts 32 g.a₀ g.π g.ys) DivPost.total :=
  ltripleL_call_rec_keep_total {} rsMod call (fun g => g.n.toNat) Pre
    (fun g v => v = .ret (.int 32 (.val (rsumV (g.ys.drop g.k))))) (fun _ => St.Kept)
    (fun g => ownInts 32 g.a₀ g.π g.ys) (fun g _ => ownInts 32 g.a₀ g.π g.ys)
    fun g hC s₀ => by
      obtain ⟨q, n, a₀, ys, k, π, tys⟩ := g
      dsimp only [call, Pre] at hC ⊢
      refine ltripleL_call_of_body (cfg := {}) (f := 0) (fn := rsMod.f0) rfl rfl
        (A := fun s => s = s₀ ∧ (q = a₀.add (k * 4) ∧ k + n.toNat = ys.length ∧
          activeOK rsMod s ∧ s.untaggedFree = true ∧ a₀.tags = [] ∧ RdOK s.mem a₀ ys.length ∧
          s.addrs.errno = none))
        ?_ ?_
      · rintro _ ⟨_, rfl, _, ha, _, _, hrd, -⟩
        exact ⟨NorecOK.of_module rfl ha, .cons (ArgOK.forEntry_ptr rfl rfl
          (PtrArgOK.of_meta hrd.2.1 rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _)), trivial⟩
      · rintro s₁ ⟨rfl, rfl, hk, ha, hu, ht, hrd, hnone⟩
        rw [enterR_of_unrooted s₁ (by
          simp only [rootsNeeded, needsRoot, argPairs]
          first | decide | (simp; intro _; decide))]
        exact (rsum_body s₁ ha a₀ π ys k n hk hrd.1
          fun q' k' n' tys' => hC ⟨q', n', a₀, ys, k', π, tys'⟩).pre fun _ _ _ _ ⟨hs, he⟩ =>
            ⟨hs ▸ ⟨enterSt_topFrameEmpty .., InCall.enter .., rfl,
              untaggedFree_enterSt hu _ rfl, ht, hrd.congr rfl, hnone⟩, he⟩

end

/-! ## At a concrete state -/

/-- The array. -/
def xs : List (BitVec 32) := [5, 7]

/-- One writable global block, aligned to 4, holding `xs`. -/
def arrMem : Mem := globalsMem [.ints 32 xs 4]

/-- The caller's state: the memory holding the array, no active function, no activation. -/
def s₁ : St := { mem := arrMem }

instance (m : Mem) (a₀ : Ptr) (L : Nat) : Decidable (RdOK m a₀ L) := by
  unfold RdOK; infer_instance

section
variable {w : Who}

theorem own_arr : own (ownInts 32 (gptr 0) Perm.full xs) arrMem :=
  own_ownArr_of_holds (by decide +kernel)

theorem rdOK_arr : RdOK arrMem (gptr 0) xs.length := by decide +kernel

/-- `ltripleL_load_elem`'s precondition holds at the state entering `rsum(a, 2)` from `s₁`, element
`0`, nothing framed. -/
example :
    Applies (ltripleL_load_elem s₁ (gptr 0) Perm.full xs 0 (by decide) (by decide +kernel)
        MProp.emp (fun _ _ _ _ => False) DivPost.total)
      (enterSt {} 0 {} s₁) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB (globalsMem_wf _ _) (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨⟨enterSt_topFrameEmpty .., InCall.enter .., rfl, rfl, rfl,
      rdOK_arr.congr rfl, rfl⟩, h⟩) (own_sep_emp own_arr)⟩

/-- `rsum_call`'s precondition holds at `s₁`, the whole array summed from its start. -/
example :
    Applies (rsum_call (w := w) ⟨gptr 0, 2#64, gptr 0, xs, 0, Perm.full, []⟩ s₁) s₁ :=
  fun _ _ => ⟨globalsMem_wf _ _, own_mono (fun _ h => ⟨⟨rfl, by simp [Ptr.add_zero], rfl,
    fun _ hg => by simp [s₁] at hg, rfl, rfl, rdOK_arr, rfl⟩, h⟩) own_arr⟩

/-- `rsum_body`'s precondition holds at the state entering `rsum(a, 2)` from `s₁`, with the
contract of every call taken from `rsum_call`. -/
example :
    Applies (rsum_body (w := w) s₁ (fun _ hg => by simp [s₁] at hg) (gptr 0) Perm.full xs 0 2#64
        rfl (by decide +kernel) fun q k' n' tys s₂ =>
          (rsum_call ⟨q, n', gptr 0, xs, k', Perm.full, tys⟩ s₂).pre
            fun _ _ _ _ ⟨⟨hs, _, h⟩, he⟩ => ⟨⟨hs, h⟩, he⟩)
      (enterSt {} 0 {} s₁) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB (globalsMem_wf _ _) (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨⟨enterSt_topFrameEmpty .., InCall.enter .., rfl, rfl, rfl,
      rdOK_arr.congr rfl, rfl⟩, h⟩) own_arr⟩

end

end LLVM2Lean.Tests.IR.Own.RecursionMem
