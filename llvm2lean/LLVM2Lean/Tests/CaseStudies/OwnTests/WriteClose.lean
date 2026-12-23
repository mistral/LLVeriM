import LLVM2Lean.IR.Own.Sys.Write
import LLVM2Lean.IR.Own.Sys.Close
import LLVM2Lean.IR.Own.Sys.Free
import Interp

/-!
# `write`, `close`, `write`: the second `write` fails with `EBADF`

A C program writes to a stream, closes its descriptor, then writes to it again:

```c
#include <errno.h>
#include <unistd.h>

int main(void) {
  write(1, "hi", 2);
  close(1);
  if (write(1, "hi", 2) == -1)
    return errno;
  return 100;
}
```

* **The run** (`#guard`, the interpreter's default mode): the first `write` puts `hi` on standard
  output, the second returns `-1`, and `main` returns `errno`, `EBADF` (9).
* **The contract** (`calls_ebadf`): the three calls `main` makes, chained, through the pair of the
  memory and the OS state (`stOsL`), from the contracts of the POSIX entry
  (`ltripleO_call_write_stream`, `ltripleO_call_close_stream`, `ltripleO_call_write_free`), each
  proved through the rules of a POSIX call and of its later steps (`ltripleO_call_posix`,
  `ltripleO_frame_posix`). The table and the description are owned whole, the description with
  its last reference (`descLast`): the first `write` gives back its exact cell, `close` frees the
  slot and closes the description for good, and the last `write` finds the slot free. It returns
  `-1` and `errno` holds `9`; the buffer and any frame are kept.
* **Each call's facts at the state it starts in** come from the caller's (`PosixCall.kept`,
  `errnoW_pushEnv`, `errnoUnaliased_of_acts`), since each contract keeps the activations, the
  addresses, the global part and the started OS state (`PosixKept`). The argument checks are asked
  to read no memory; R2 on the last `write`'s buffer follows from the bytes still owned.
-/

open LLVM2Lean FVM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open scoped FVM.Memory.Product

namespace CaseStudies.OwnTests.WriteClose

/-- The program in LLVM IR, written in the shape Clang gives for the C source above (C library
calls through declarations, `errno` through `__errno_location`): `main` returns `errno` when the
second `write` fails. -/
def src : String := "
; ModuleID = 'write_close.c'
source_filename = \"write_close.c\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [3 x i8] c\"hi\\00\", align 1

declare i64 @write(i32, ptr, i64)
declare i32 @close(i32)
declare ptr @__errno_location()

define i32 @main() {
entry:
  %n1 = call i64 @write(i32 1, ptr @.str, i64 2)
  %c = call i32 @close(i32 1)
  %n2 = call i64 @write(i32 1, ptr @.str, i64 2)
  %bad = icmp eq i64 %n2, -1
  br i1 %bad, label %err, label %ok
err:
  %e = call ptr @__errno_location()
  %v = load i32, ptr %e, align 4
  ret i32 %v
ok:
  ret i32 100
}
"

-- The run: `hi` on standard output, then `errno` = `EBADF` (9) from the second `write`.
#guard let r := LLVM2Lean.Interp.runFile 1000000 "write_close.ll" src.toUTF8
  r.verdict == "ret" && r.stdout == "hi" && r.value matches .num 9

/-- `write`'s arguments: descriptor `k`, `cnt` bytes at `q`. -/
abbrev wArgs (k : Nat) (q : Ptr) (cnt : BitVec 64) : List Val :=
  writeArgs (BitVec.ofNat 32 k) q cnt

section
variable [Who]

/-- **The calls `main` makes**: `write(k, q, cnt)` through declaration `dW`, `close(k)` through
`dC`, then `write(k, q, cnt)` again, whose result is the run's. -/
def calls (cfg : SemCfg) (m : Module) (dW dC : DeclId) (k : Nat) (q : Ptr) (cnt : BitVec 64)
    (tysW tysC : List Ty) (siteW siteC : FnAttrs) : M Ret :=
  Module.call cfg m ⟨.decl dW, wArgs k q cnt, tysW, siteW⟩ >>= fun _ =>
    Module.call cfg m ⟨.decl dC, [fdArg k], tysC, siteC⟩ >>= fun _ =>
      Module.call cfg m ⟨.decl dW, wArgs k q cnt, tysW, siteW⟩

/-- **`write`, `close`, `write` on a stream's last descriptor: the last call fails with `EBADF`.**
From the caller's state `s₀`, where both declarations are POSIX entries (`PosixCall`) whose
argument checks read no memory, `errno` is block `b` and may be stored (`hwW`, `hwC`, no live
`noalias` parameter on `b`), owning the table whole with slot `k` naming description `dd`, that
description whole with its last reference (`descLast`), open for writing on outside stream `x`
without an offset, `0 < cnt` owned bytes at `q` and `errno ↦ w₀`: the three calls return `-1`,
`errno` holds `9`, slot `k` is free and the description closed for good; the bytes and any frame
`F` are kept, and so are the caller's activations, addresses and global part (`PosixKept`). -/
theorem calls_ebadf {cfg : SemCfg} {m : Module} {dW dC : DeclId} {dcW dcC : Decl}
    {tysW tysC : List Ty} {siteW siteC : FnAttrs} {s₀ : St} {k : Nat} (hk : k < 2 ^ 32)
    {q : Ptr} {cnt : BitVec 64}
    (hW : PosixCall m dW dcW .write (wArgs k q cnt) tysW siteW s₀)
    (hC : PosixCall m dC dcC .close [fdArg k] tysC siteC s₀)
    (hWa : ∀ o (t : St), t.acts = s₀.acts →
      (checkArgs "library call argument" Libc.builtinChecks dcW.paramAttrs (wArgs k q cnt) :
        M (List Val)).run o t = .ret [] (.ok (wArgs k q cnt), t))
    (hCa : ∀ o (t : St), t.acts = s₀.acts →
      (checkArgs "library call argument" Libc.builtinChecks dcC.paramAttrs [fdArg k] :
        M (List Val)).run o t = .ret [] (.ok [fdArg k], t))
    {b : BlockId} (hE : ErrnoAt s₀ b)
    (hwW : ((envOf dW dcW (wArgs k q cnt) tysW siteW).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf dW dcW (wArgs k q cnt) tysW siteW) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hwC : ((envOf dC dcC [fdArg k] tysC siteC).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf dC dcC [fdArg k] tysC siteC) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : s₀.acts.all (fun a => a.params.all fun pr => !(pr.noalias && pr.blk == b)) = true)
    {π : Perm} {xs : List (BitVec 8)} (hlen : xs.length = cnt.toNat) (hpos : 0 < cnt.toNat)
    (hmax : cnt.toNat ≤ OS.Linux.largestSigned) (hG : RangeOK (globOf s₀.mem) q xs.length)
    (hpass : (pushEnv (envOf dW dcW (wArgs k q cnt) tysW siteW) s₀).passesPtr q false = true)
    (hbulk : cfg.bulkLimit.any (· < cnt.toNat) = false) (hsrc : cfg.osSource = .oracle)
    {slots : List OS.Slot} {dd : Nat} {fl : Bool} (hslot : slots.getD k .free = .open dd fl)
    {de : OS.Description} {x : Nat} (hmode : OS.Linux.ReadWrite.writable de.mode = true)
    (htgt : de.target = .stream x) (hoff : de.offset = none) (w₀ : BitVec 32) (F : OProp) :
    LTriple stOsL (calls cfg m dW dC k q cnt tysW tysC siteW siteC)
      (fun _ s _ r => s = s₀ ∧ (fdTable Perm.full slots ∗ descLast dd de ∗
        (ownBytes q π xs).inl ∗ (ownErrno b w₀).inl ∗ F) r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (BitVec.ofInt 64 (-1)))) ∧ PosixKept s₀ s) ∧
        (fdTable Perm.full (slots.set k .free) ∗ osRec (.description dd) Perm.full .closed ∗
          (ownBytes q π xs).inl ∗ (ownErrno b (BitVec.ofNat 32 9)).inl ∗ F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hfd : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hk
  have hn0 : cnt.toNat ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
  -- The owned resources between the calls, rearranged.
  have e₀ : ∀ c : OS.Contents PosixExt,
      (fdTable Perm.full slots ∗ (osPt (.description dd) Perm.full c ∗
        osRec (.description dd) Perm.full .open) ∗ (ownBytes q π xs).inl ∗ (ownErrno b w₀).inl ∗
        F : OProp) =
      (fdTable Perm.full slots ∗ (osPt (.description dd) Perm.full c ∗
        osRec (.description dd) Perm.full .open) ∗ (ownErrno b w₀).inl ∗
        ((ownBytes q π xs).inl ∗ F)) := fun _ => by ac_rfl
  have e₁ : ∀ (c : OS.Contents PosixExt) (w : BitVec 32),
      (fdTable Perm.full slots ∗ osPt (.description dd) Perm.full c ∗
        (ownBytes q π xs ∗ ownErrno b w).inl ∗ (osRec (.description dd) Perm.full .open ∗ F) :
        OProp) =
      (fdTable Perm.full slots ∗ (osPt (.description dd) Perm.full c ∗
        osRec (.description dd) Perm.full .open) ∗ (ownErrno b w).inl ∗
        ((ownBytes q π xs).inl ∗ F)) := fun _ _ => by rw [MProp.inl_sep]; ac_rfl
  have e₂ : ∀ v : BitVec 32,
      (fdTable Perm.full (slots.set k .free) ∗ osRec (.description dd) Perm.full .closed ∗
        (ownErrno b v).inl ∗ ((ownBytes q π xs).inl ∗ F) : OProp) =
      ((osRec (.description dd) Perm.full .closed ∗ (ownBytes q π xs).inl ∗ F) ∗
        (fdTable Perm.full (slots.set k .free) ∗ (ownErrno b v).inl)) := fun _ => by ac_rfl
  have e₃ : ∀ v : BitVec 32,
      (fdTable Perm.full (slots.set k .free) ∗ osRec (.description dd) Perm.full .closed ∗
        (ownBytes q π xs).inl ∗ (ownErrno b v).inl ∗ F : OProp) =
      ((osRec (.description dd) Perm.full .closed ∗ (ownBytes q π xs).inl ∗ F) ∗
        (fdTable Perm.full (slots.set k .free) ∗ (ownErrno b v).inl)) := fun _ => by ac_rfl
  unfold calls
  -- The description's cell, out of `descLast`.
  refine (LTriple.exists (P := fun c _ s _ r =>
      (c.object = .description de ∧ c.counters (.referenceCount dd) = 1) ∧ s = s₀ ∧
      (fdTable Perm.full slots ∗ (osPt (.description dd) Perm.full c ∗
        osRec (.description dd) Perm.full .open) ∗ (ownErrno b w₀).inl ∗
        ((ownBytes q π xs).inl ∗ F)) r) fun c => ?body).pre ?pre
  case pre =>
    rintro _ s _ r ⟨hs, a₁, a₂, hj, hT, a₃, a₄, hj', ⟨c, hco, hcn, hD⟩, hrest⟩
    refine ⟨c, ⟨hco, hcn⟩, hs, ?_⟩
    rw [← e₀]
    exact ⟨a₁, a₂, hj, hT, a₃, a₄, hj', hD, hrest⟩
  refine LTriple.pure_pre fun ⟨hce, hcn⟩ => ?_
  -- 1. `write` to the stream: the description's cell given back as it was.
  have h₁ := ltripleO_call_write_stream (p := Perm.full) (qd := Perm.full) (π := π) hW hE hwW
    (errnoUnaliased_of_acts hN) hlen hpos hmax hG hpass hbulk hsrc (by rw [hfd]; exact hslot) hmode
    htgt hoff hce (osRec (.description dd) Perm.full .open ∗ F) w₀
  refine LTriple.bind (h₁.conseq (Q' := fun _ _ s _ r => ∃ t : St × BitVec 32,
      PosixKept s₀ t.1 ∧ s = t.1 ∧
      (fdTable Perm.full slots ∗ (osPt (.description dd) Perm.full c ∗
        osRec (.description dd) Perm.full .open) ∗ (ownErrno b t.2).inl ∗
        ((ownBytes q π xs).inl ∗ F)) r) ?_ ?_ (fun _ _ _ _ h => h)) fun _ => ?_
  · rintro _ s _ r ⟨hs, hr⟩
    exact ⟨hs, by rw [e₁]; exact hr⟩
  · rintro _ _ s _ r ⟨hK, _, w, -, -, hr⟩
    exact ⟨(s, w), hK, rfl, by rw [← e₁]; exact hr⟩
  refine LTriple.exists fun t => LTriple.pure_pre fun hK₁ => ?_
  -- 2. `close` of the last descriptor: the slot freed, the description closed for good.
  have h₂ := ltripleO_call_close_stream (cfg := cfg) hk (hC.kept hCa hK₁)
    (hE.congr (by rw [hK₁.2.1]) (by rw [hK₁.2.2.1])) (errnoW_pushEnv hK₁.1 hwC)
    (errnoUnaliased_of_acts (by rw [hK₁.1]; exact hN)) hslot htgt t.2
    ((ownBytes q π xs).inl ∗ F) hsrc
  refine LTriple.bind (h₂.conseq (Q' := fun _ _ s _ r => ∃ t' : St × BitVec 32,
      PosixKept s₀ t'.1 ∧ s = t'.1 ∧
      ((osRec (.description dd) Perm.full .closed ∗ (ownBytes q π xs).inl ∗ F) ∗
        (fdTable Perm.full (slots.set k .free) ∗ (ownErrno b t'.2).inl)) r) ?_ ?_
      (fun _ _ _ _ h => h)) fun _ => ?_
  · rintro _ s _ r ⟨hs, a₁, a₂, hj, hT, a₃, a₄, hj', hD, hrest⟩
    exact ⟨hs, a₁, a₂, hj, hT, a₃, a₄, hj', ⟨c, hce, hcn, hD⟩, hrest⟩
  · rintro _ _ s _ r ⟨⟨-, hK⟩, a₁, a₂, hj, hT, a₃, a₄, hj', hR, a₅, a₆, hj'',
      ⟨e, ⟨v', hv⟩, he⟩, hrest⟩
    refine ⟨(s, v'), hK₁.trans hK, rfl, ?_⟩
    rw [← e₂]
    exact ⟨a₁, a₂, hj, hT, a₃, a₄, hj', hR, a₅, a₆, hj'', ⟨e, hv, he⟩, hrest⟩
  refine LTriple.exists fun t' => LTriple.pure_pre fun hK₂ => ?_
  -- 3. `write` again: R2 on the buffer from its owned bytes, then the free slot's `EBADF`.
  refine LTriple.of_own (φ := fun _ => ∀ o, (Sys.checkBuffer .write dcW (wArgs k q cnt) :
      M Unit).run o (pushEnv (envOf dW dcW (wArgs k q cnt) tysW siteW) t'.1) =
      .ret [] (.ok (), pushEnv (envOf dW dcW (wArgs k q cnt) tysW siteW) t'.1)) ?_ ?_
  · intro R o s hi hown
    have hs : s = t'.1 := own_elim hown fun _ hr => sep_elim_right hr fun _ hb => hb.1
    have hB : own (R ∗ ((osRec (.description dd) Perm.full .closed ∗ (ownBytes q π xs).inl ∗ F) ∗
        (fdTable Perm.full (slots.set k .free) ∗ (ownErrno b t'.2).inl))) (s.mem, s.os) :=
      own_mono (sep_mono fun _ hb => hb.2) hown
    have hb : own (ownBytes q π xs) s.mem :=
      own_inl_fst (own_weaken (own_right (own_weaken (own_right hB))))
    subst hs
    obtain ⟨kk, hck, hkl⟩ := check_ownBytes (k := cnt.toNat) hb
      (by rw [hK₂.2.2.1]; exact hG) (Nat.le_of_eq hlen.symm)
    exact fun o => run_checkBuffer_write (t := pushEnv (envOf dW dcW (wArgs k q cnt) tysW siteW)
      t'.1) hck (by rw [hkl]; decide) hn0
  refine LTriple.pure_pre fun hR2 => ?_
  have h₃ := (ltripleO_call_write_free (cfg := cfg) (p := Perm.full) (hW.kept hWa hK₂) rfl hk hR2
    (getD_set_free slots k) (hE.congr (by rw [hK₂.2.1]) (by rw [hK₂.2.2.1]))
    (errnoW_pushEnv hK₂.1 hwW) (errnoUnaliased_of_acts (by rw [hK₂.1]; exact hN)) t'.2 hsrc).frame
    (osRec (.description dd) Perm.full .closed ∗ (ownBytes q π xs).inl ∗ F)
  refine h₃.conseq ?_ ?_ fun _ _ _ _ ⟨_, _, _, _, hf⟩ => hf.elim
  · rintro _ s _ r ⟨hs, a₁, a₂, hj, hG', hX⟩
    exact ⟨a₁, a₂, hj, hG', hs, hX⟩
  · rintro _ _ s _ r ⟨a₁, a₂, hj, hG', ⟨hv, hK⟩, hX⟩
    refine ⟨⟨hv, hK₂.trans hK⟩, ?_⟩
    rw [e₃]
    exact ⟨a₁, a₂, hj, hG', hX⟩

end

end CaseStudies.OwnTests.WriteClose
