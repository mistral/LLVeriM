import LLVM2Lean.Tests.Bench.B2.StrLen

/-!
# B2 `str_len`'s body on the effect check's fast path

The body of `LLVM2Lean/Tests/Bench/B2/StrLen.lean`'s `str_len` as a local triple through `stL`, proved by
`llvm_lvcgen` block by block, with the loop by `LTriple.runBM_total` and a cut map: no whole-state
proof underneath. The string and its terminator are a guarded byte string (`ownBytesG`, at any
permission, its read guards read off a snapshot `m₀` whose guards the state keeps), read by the
load's local specification (`ltripleL_loadInt8G`). The facts on the state (`Inv`) pass the gep (its
guarded whole-state specification keeps the precondition) and the load (a step that reads the
memory and keeps the state). The effect check takes the fast path (`StG.accessFree`), so this is
the body under an activation that restricts nothing, not the `-O1` callee's own
`memory(argmem: read)` activation, whose check is the policy's (`StrLen.lean`'s
`str_len_body_rooted`). Its precondition holds at a concrete state (`StrLenConcrete.lean`'s
`str_len_body_applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.OwnTests.StrLenFast

open BenchProofs.B2 BenchProofs.B2.StrLen MProp

section
variable [Who]

/-- What every block keeps of the state: the fast path, the guards of the snapshot `m₀`, the
innermost frame owning no block. -/
def Inv (m₀ : Mem) (s : St) : Prop :=
  s.accessFree = true ∧ GuardsKept m₀ s.mem ∧ TopFrameEmpty s.mem

/-- The cut map; labels (`lenMod.labels_f0`): 0 `%entry`, 1 `%while.cond`, 2 `%while.end`. -/
def cutL (m₀ : Mem) (q : Ptr) (π : Perm) (xs : List (BitVec 8)) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.ptr (.val q)] ∧ Inv m₀ s ∧ ownBytesG m₀ q π .read (Str xs) r
  | (1, ρ), _, s, _, r => (∃ i : BitVec 64, ρ = #[.ptr (.val q), .int 64 (.val i)] ∧
      i.toNat ≤ xs.length) ∧ Inv m₀ s ∧ ownBytesG m₀ q π .read (Str xs) r
  | (2, ρ), _, s, _, r => (∃ g x c d, ρ = #[.ptr (.val q),
      .int 64 (.val (BitVec.ofNat 64 xs.length)), g, x, c, d]) ∧ Inv m₀ s ∧
      ownBytesG m₀ q π .read (Str xs) r
  | _, _, _, _, _ => False

end

section
variable {w : Who}

theorem Inv.fast {m₀ : Mem} {s : St} (h : Inv m₀ s) : s.accessFree = true := h.1

theorem Inv.kept {m₀ : Mem} {s : St} (h : Inv m₀ s) : GuardsKept m₀ s.mem := h.2.1

/-- Room to byte `i ≤ |xs|` of the string (`getelementptr`), from its guards. -/
theorem Inv.room {m₀ : Mem} {q : Ptr} {xs : List (BitVec 8)} {s : St} {i : BitVec 64}
    {acc : Mem.Access} (h : Inv m₀ s) (hA : IntsOK m₀ 8 q 1 (Str xs).length acc)
    (hi : i.toNat ≤ xs.length) : Room s.mem q (i.toNat * (Ty.int 8).allocSize) :=
  h.kept.room (hA.room (by rw [LLVM2Lean.IR.Logic.allocSize_i8]; simp only [StrLen.Str,
    List.length_append, List.length_singleton, show (Ty.int 8).storeSize = 1 from rfl]; omega))

theorem Inv.top {m₀ : Mem} {s : St} (h : Inv m₀ s) : TopFrameEmpty s.mem := h.2.2

/-- **`str_len`'s body over an owned string**, total: from the entry with the string `xs` (no zero
byte) and its terminator owned at `π` with their read guards, the body returns `|xs|` and gives the
string back; no UB. -/
theorem str_len_body (m₀ : Mem) (q : Ptr) (π : Perm) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (hL : xs.length < 2 ^ 62) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} lenMod call 0 lenMod.f0) (0, #[.ptr (.val q)]))
      (fun _ s _ r => Inv m₀ s ∧ ownBytesG m₀ q π .read (Str xs) r)
      (fun v _ _ _ r => v = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧
        ownBytesG m₀ q π .read (Str xs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cutL m₀ q π xs) (μ xs.length) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutL] using Inv.fast, Inv.top
    vcs_eq 1
    simp [μ, Env.jump]
  | 1 =>
    llvm_lvcgen [cutL]
      specs [ltripleL_loadInt8G (π := π) (Inv m₀) (fun _ h => h.kept)]
      using Inv.fast, Inv.room, Inv.top
    vcs_eq 3
    · simp [μ]; omega
    · have hw := zero_at xs hnz (by assumption) (by assumption)
      subst hw
      env_eq
    · simp [μ, Env.jump]; omega
  | 2 =>
    llvm_lvcgen [cutL] using Inv.fast, Inv.top
  | _ + 3 => exact LTriple.of_false fun _ _ _ _ h => h

end

end BenchProofs.OwnTests.StrLenFast
