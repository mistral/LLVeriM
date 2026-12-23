import FVM.Core.Memory.Body
import LLVM2Lean.IR.Own.StoredInts
import LLVM2Lean.IR.Own.Ret
import LLVM2Lean.IR.Own.GepSigned
import LLVM2Lean.IR.Own.WriterPair
import LLVM2Lean.IR.Own.Writers
import LLVM2Lean.IR.Own.PolicyCall
import FVM.Core.Choice.Partial
import FVM.Core.Memory.ProgTotal
import FVM.Core.Trace.Step

/-!
# The local specifications of `IR/Own`, in the body view's shape

`LTriple.bodySpecAt` and `LTriple.bodySpec0` (`FVM/Core/Memory/Body.lean`) take a local spec in one
shape: at every frame `F`, from `(Φ s ∧ C s) ∧ (A ∗ F) r` to `(v = e ∧ Ψ s) ∧ (A' ∗ F) r` (or `F r`
alone for a step that touches no atom). This module restates the `IR/Own` specs a body uses in that
shape, each by `LTriple.conseq` from the spec it names:

* `body_loadInt32G_stored`: the load of element `i` of an `i32` array owned as its guarded stored
  bytes (`ownStoredG`, the atom), from `ltripleL_loadInt32G_ownArr`;
* `body_loadInt64G_stored`, `body_loadInt64G_stored_base`: the same of a 64-bit array (a `load i64`
  or a `load double`), element `i` or element `0` at the array's own pointer;
* `body_loadInt32G_eq`: the load of element `k` of an `i32` array at a pointer a step computed,
  equal to its address, from `ltripleL_loadInt32G_eq`;
* `body_loadInt32G_negIdx`: the load of `end[-k]` below a pointer `e`, its atom the guarded stored
  bytes below `e`, from `ltripleL_loadInt32G_negIdx`;
* `body_loadInt32J`, `body_storeInt32S`: a writer's load of element `j / 4` of its source (atom
  `ownArr`) and store of slot `j / 4` of its destination (atom `ownSlots`), their guards given;
* `body_checkInstEffect_pol`: an access's effect check through the policy, no atom touched;
* `body_popFrame_kept`, `body_popFrame_keptG`: the `ret`'s frame pop, the state facts `Φ` becoming `St.KeptR s₀`, from
  `ltripleL_popFrame_kept`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable {w : Who}

/-- The guarded stored bytes under a frame, their guards pulled out. -/
theorem sep_ownStoredG {m₀ : Mem} {wd : Nat} {q : Ptr} {π : Perm} {acc : Mem.Access}
    {al L : Nat} {bs : List Byte} {F : LProp} {r : Memory.Res BlockId (BlockId × Nat) (Option Byte) Live} :
    (ownStoredG m₀ wd q π acc al L bs ∗ F) r ↔ IntsOK m₀ wd q al L acc ∧ (ownArr q π bs ∗ F) r :=
  ⟨fun ⟨a, b, hj, ⟨hok, ha⟩, hF⟩ => ⟨hok, a, b, hj, ha, hF⟩,
    fun ⟨hok, a, b, hj, ha, hF⟩ => ⟨a, b, hj, ⟨hok, ha⟩, hF⟩⟩

/-- **The load of element `i` of a guarded `i32` array**, its atom the guarded stored bytes
(`ownStoredG`), in the body view's shape: no side condition, the value `xs[i]`, the facts and the
atom kept (`ltripleL_loadInt32G_ownArr`). -/
theorem body_loadInt32G_stored {m₀ : Mem} {q : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 32)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsInts 32 (globOf s.mem) q bs xs)
    (i : Nat) (hi : i < xs.length) (hL : xs.length = L) (D : DivPost Event) (F : LProp) :
    LTriple stL (loadInt 32 (.val (q.add (i * 4))) 4)
      (fun _ s _ r => (Φ s ∧ True) ∧ (ownStoredG m₀ 32 q π acc 4 L bs ∗ F) r)
      (fun v _ s _ r => (v = .int 32 (.val (xs.getD i 0)) ∧ Φ s) ∧
        (ownStoredG m₀ 32 q π acc 4 L bs ∗ F) r)
      (fun _ _ _ _ => False) D :=
  (ltripleL_loadInt32G_ownArr (m₀ := m₀) (π := π) (acc := acc) Φ hK hR i F
    (fun _ _ _ _ => False) D hi hL).conseq
    (fun _ _ _ _ ⟨⟨hΦ, _⟩, hr⟩ => let ⟨hok, hr⟩ := sep_ownStoredG.1 hr; ⟨hΦ, hok, hr⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hok, hr⟩ => ⟨⟨hv, hΦ⟩, sep_ownStoredG.2 ⟨hok, hr⟩⟩)
    (fun _ _ _ _ h => h)

/-- **The load of element `i` of a guarded 64-bit array at alignment 8** (a `load i64` or a
`load double`), its atom the guarded stored bytes (`ownStoredG`), in the body view's shape
(`ltripleL_loadInt64G_ownArr`). -/
theorem body_loadInt64G_stored {m₀ : Mem} {q : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 64)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsInts 64 (globOf s.mem) q bs xs)
    (i : Nat) (hi : i < xs.length) (hL : xs.length = L) (D : DivPost Event) (F : LProp) :
    LTriple stL (loadInt 64 (.val (q.add (i * 8))) 8)
      (fun _ s _ r => (Φ s ∧ True) ∧ (ownStoredG m₀ 64 q π acc 8 L bs ∗ F) r)
      (fun v _ s _ r => (v = .int 64 (.val (xs.getD i 0)) ∧ Φ s) ∧
        (ownStoredG m₀ 64 q π acc 8 L bs ∗ F) r)
      (fun _ _ _ _ => False) D :=
  (ltripleL_loadInt64G_ownArr (m₀ := m₀) (π := π) (acc := acc) Φ hK hR i F
    (fun _ _ _ _ => False) D hi hL).conseq
    (fun _ _ _ _ ⟨⟨hΦ, _⟩, hr⟩ => let ⟨hok, hr⟩ := sep_ownStoredG.1 hr; ⟨hΦ, hok, hr⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hok, hr⟩ => ⟨⟨hv, hΦ⟩, sep_ownStoredG.2 ⟨hok, hr⟩⟩)
    (fun _ _ _ _ h => h)

/-- **The load of element `0` of a guarded 64-bit array at alignment 8**, at the array's own
pointer, in the body view's shape (`ltripleL_loadInt64G_ownArr_base`). -/
theorem body_loadInt64G_stored_base {m₀ : Mem} {q : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 64)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsInts 64 (globOf s.mem) q bs xs)
    (h0 : 0 < xs.length) (hL : xs.length = L) (D : DivPost Event) (F : LProp) :
    LTriple stL (loadInt 64 (.val q) 8)
      (fun _ s _ r => (Φ s ∧ True) ∧ (ownStoredG m₀ 64 q π acc 8 L bs ∗ F) r)
      (fun v _ s _ r => (v = .int 64 (.val (xs.getD 0 0)) ∧ Φ s) ∧
        (ownStoredG m₀ 64 q π acc 8 L bs ∗ F) r)
      (fun _ _ _ _ => False) D :=
  (ltripleL_loadInt64G_ownArr_base (m₀ := m₀) (π := π) (acc := acc) Φ hK hR F
    (fun _ _ _ _ => False) D h0 hL).conseq
    (fun _ _ _ _ ⟨⟨hΦ, _⟩, hr⟩ => let ⟨hok, hr⟩ := sep_ownStoredG.1 hr; ⟨hΦ, hok, hr⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hok, hr⟩ => ⟨⟨hv, hΦ⟩, sep_ownStoredG.2 ⟨hok, hr⟩⟩)
    (fun _ _ _ _ h => h)

/-- **The load of element `k` of a guarded `i32` array at a pointer `r` equal to its address** (a
pointer a step computed, `r = q + 4k`), its atom the guarded stored bytes, in the body view's shape
(`ltripleL_loadInt32G_eq`). -/
theorem body_loadInt32G_eq {m₀ : Mem} {q r : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 32)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsInts 32 (globOf s.mem) q bs xs)
    {k : Nat} (hr : r = q.add (k * 4)) (hk : k < xs.length) (hL : xs.length = L)
    (D : DivPost Event) (F : LProp) :
    LTriple stL (loadInt 32 (.val r) 4)
      (fun _ s _ r => (Φ s ∧ True) ∧ (ownStoredG m₀ 32 q π acc 4 L bs ∗ F) r)
      (fun v _ s _ r => (v = .int 32 (.val (xs.getD k 0)) ∧ Φ s) ∧
        (ownStoredG m₀ 32 q π acc 4 L bs ∗ F) r)
      (fun _ _ _ _ => False) D :=
  (ltripleL_loadInt32G_eq (m₀ := m₀) (π := π) (acc := acc) Φ hK hR hr F
    (fun _ _ _ _ => False) D hk hL).conseq
    (fun _ _ _ _ ⟨⟨hΦ, _⟩, hr⟩ => let ⟨hok, hr⟩ := sep_ownStoredG.1 hr; ⟨hΦ, hok, hr⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hok, hr⟩ => ⟨⟨hv, hΦ⟩, sep_ownStoredG.2 ⟨hok, hr⟩⟩)
    (fun _ _ _ _ h => h)

/-- **The load of `end[-k]`**, the `k`-th element back from `e` (`1 ≤ k ≤ |xs|`), its atom the
guarded stored bytes below `e`, in the body view's shape (`ltripleL_loadInt32G_negIdx`). -/
theorem body_loadInt32G_negIdx {m₀ : Mem} {e : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 32)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem)
    (hR : ∀ s, Φ s → ReadsInts 32 (globOf s.mem) (ptrBelow e (L * 4)) bs xs)
    (k : BitVec 64) (hk0 : 0 < k.toNat) (hk : k.toNat ≤ xs.length) (hL : xs.length = L)
    (D : DivPost Event) (F : LProp) :
    LTriple stL (loadInt 32 (.val (ptrAddZ e ((0#64 - k).toInt * ((4 : Nat) : Int)))) 4)
      (fun _ s _ r => (Φ s ∧ True) ∧ (ownStoredG m₀ 32 (ptrBelow e (L * 4)) π acc 4 L bs ∗ F) r)
      (fun v _ s _ r => (v = .int 32 (.val (xs.getD (xs.length - k.toNat) 0)) ∧ Φ s) ∧
        (ownStoredG m₀ 32 (ptrBelow e (L * 4)) π acc 4 L bs ∗ F) r)
      (fun _ _ _ _ => False) D :=
  (ltripleL_loadInt32G_negIdx (m₀ := m₀) (π := π) (acc := acc) Φ hK hR k F
    (fun _ _ _ _ => False) D hk0 hk hL).conseq
    (fun _ _ _ _ ⟨⟨hΦ, _⟩, hr⟩ => let ⟨hok, hr⟩ := sep_ownStoredG.1 hr; ⟨hΦ, hok, hr⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hok, hr⟩ => ⟨⟨hv, hΦ⟩, sep_ownStoredG.2 ⟨hok, hr⟩⟩)
    (fun _ _ _ _ h => h)

/-- **The `ret`'s frame pop** in the body view's shape: no atom touched, the facts `Φ` (inside the
call from `s₀`) becoming `St.KeptR s₀` (`ltripleL_popFrame_kept`). -/
theorem body_popFrame_kept {f : FnId} (s₀ : St) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → InCallKept f s₀ s) (D : DivPost Event) (F : LProp) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ r => (Φ s ∧ True) ∧ F r)
      (fun v _ s _ r => (v = () ∧ St.KeptR s₀ s) ∧ F r) (fun _ _ _ _ => False) D :=
  (ltripleL_popFrame_kept s₀ Φ hΦ F (fun _ _ _ _ => False) D).conseq
    (fun _ _ _ _ ⟨⟨hΦ, _⟩, hr⟩ => ⟨hΦ, hr⟩) (fun _ _ _ _ _ ⟨hk, hr⟩ => ⟨⟨rfl, hk⟩, hr⟩)
    (fun _ _ _ _ h => h)

/-- **A writer's load of element `j / 4` of its source** (atom `ownArr`), its guards given, in the
body view's shape (`ltripleL_loadInt32J`). -/
theorem body_loadInt32J {m₀ : Mem} {q : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 32)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsInts 32 (globOf s.mem) q bs xs)
    (hA : IntsOK m₀ 32 q 4 L acc) (j : Nat) (hj : j / 4 < xs.length) (hj4 : j % 4 = 0)
    (hL : xs.length = L) (D : DivPost Event) (F : LProp) :
    LTriple stL (loadInt 32 (.val (q.add j)) 4)
      (fun _ s _ r => (Φ s ∧ True) ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => (v = .int 32 (.val (xs.getD (j / 4) 0)) ∧ Φ s) ∧ (ownArr q π bs ∗ F) r)
      (fun _ _ _ _ => False) D :=
  (ltripleL_loadInt32J (m₀ := m₀) (π := π) (acc := acc) Φ hK hR j F (fun _ _ _ _ => False) D
    hj hj4 hL).conseq
    (fun _ _ _ _ ⟨⟨hΦ, _⟩, hr⟩ => ⟨hΦ, hA, hr⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, _, hr⟩ => ⟨⟨hv, hΦ⟩, hr⟩) (fun _ _ _ _ h => h)

/-- **A writer's store of slot `j / 4` of its destination** (atom `ownSlots`, the prefix `zs`
written), its guards given, in the body view's shape (`ltripleL_storeInt32S`). -/
theorem body_storeInt32S {m₀ : Mem} {a : Ptr} {n : Nat} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (hA : IntsOK m₀ 32 a 4 n .write) (zs : List (BitVec 32)) (j : Nat) (v : Val)
    (hj : zs.length = j / 4) (hj4 : j % 4 = 0) (hn : j / 4 < n)
    (hv : v = .int 32 (.val (i32D v))) (D : DivPost Event) (F : LProp) :
    LTriple stL (memWrite (·.store (.int 32) (.val (a.add j)) v 4) : M Unit)
      (fun _ s _ r => (Φ s ∧ True) ∧ (ownSlots a n zs ∗ F) r)
      (fun u _ s _ r => (u = () ∧ Φ s) ∧ (ownSlots a n (zs ++ [i32D v]) ∗ F) r)
      (fun _ _ _ _ => False) D :=
  (ltripleL_storeInt32S Φ hK hkeep zs j v F (fun _ _ _ _ => False) D hj hj4 hn hv).conseq
    (fun _ _ _ _ ⟨⟨hΦ, _⟩, hr⟩ => ⟨hΦ, hA, hr⟩)
    (fun _ _ _ _ _ ⟨hΦ, _, hr⟩ => ⟨⟨rfl, hΦ⟩, hr⟩) (fun _ _ _ _ h => h)

/-- **An access's effect check through the policy**, no atom touched, in the body view's shape:
the side condition the policy's verdict (`PolAt`), the facts `Φ` kept
(`ltripleL_checkInstEffect_pol`). -/
theorem body_checkInstEffect_pol (ρ : Env) (i : Inst) (Φ : St → Prop) (D : DivPost Event)
    (F : LProp) :
    LTriple stL (checkInstEffect ρ i : M (List Nat × Option InitPz))
      (fun _ s _ r => (Φ s ∧ PolAt Φ s ρ i) ∧ F r)
      (fun d _ s _ r => (d = ([], none) ∧ Φ s) ∧ F r) (fun _ _ _ _ => False) D :=
  (ltripleL_checkInstEffect_pol ρ i Φ F (fun _ _ _ _ => False) D).conseq (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨hd, hΦ, hr⟩ => ⟨⟨hd, hΦ⟩, hr⟩) (fun _ _ _ _ h => h)

/-- **The `ret`'s frame pop** under a writer's facts, in the body view's shape: no atom touched,
the facts `Φ` (inside the call from `s₀`, `InCallG`) becoming `KeptG s₀` (`ltripleL_popFrame_keptG`). -/
theorem body_popFrame_keptG {f : FnId} (s₀ : St) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → InCallG f s₀ s) (D : DivPost Event) (F : LProp) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ r => (Φ s ∧ True) ∧ F r)
      (fun v _ s _ r => (v = () ∧ KeptG s₀ s) ∧ F r) (fun _ _ _ _ => False) D :=
  (ltripleL_popFrame_keptG s₀ Φ hΦ F (fun _ _ _ _ => False) D).conseq
    (fun _ _ _ _ ⟨⟨hΦ, _⟩, hr⟩ => ⟨hΦ, hr⟩) (fun _ _ _ _ _ ⟨hk, hr⟩ => ⟨⟨rfl, hk⟩, hr⟩)
    (fun _ _ _ _ h => h)

end

end LLVM2Lean.IR.Own
