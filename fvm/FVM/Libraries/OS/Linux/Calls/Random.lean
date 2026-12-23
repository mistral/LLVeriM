import FVM.Libraries.OS.Linux.Calls.Basic

/-!
# `getrandom`

Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

`getrandom` fills the caller's buffer with random bytes, in one section that touches no kernel
location: the bytes are the environment's answer (`Ask.random`), and the generator's locks are no
thread's object (`drivers/char/random.c:1385-1412`, Linux v6.18.66) (docs: operating system,
"Calls of their own"). Its flags and lengths are reading K10:

* **Flags**: any flag outside `GRND_NONBLOCK`, `GRND_RANDOM` and `GRND_INSECURE`, or
  `GRND_RANDOM` with `GRND_INSECURE`, fails with `EINVAL` before anything else.
* **The length** is cut to `MAX_RW_COUNT`; the call returns as many bytes as the answer gives, at
  most that length.
* **The answers Linux gives** (`admits`): before the generator is ready, `EAGAIN` under
  `GRND_NONBLOCK` and `EINTR` when a signal ends the wait without it, even where Linux restarts
  the call (K10), neither under `GRND_INSECURE`; once ready, the whole length when it is at most a
  page, and otherwise the whole length or a positive multiple of a page below it, where a signal
  stops the copy (`drivers/char/random.c:434-481`). An instance that draws Linux's answers only
  draws those; each fits the question (`fits_of_admits`).
-/

namespace FVM.OS.Linux.Random

open X86_64

variable {X P C : Type}

/-- **Whether `getrandom`'s flags are valid**: none outside the three, and not `GRND_RANDOM` with
`GRND_INSECURE` (`drivers/char/random.c:1390-1398`). -/
def valid (flags : Nat) : Bool :=
  flags < 8 &&
    flags &&& (GetRandom.GRND_INSECURE ||| GetRandom.GRND_RANDOM) !=
      (GetRandom.GRND_INSECURE ||| GetRandom.GRND_RANDOM)

/-- The length asked: `len` cut to `MAX_RW_COUNT`. -/
def count (len : Nat) : Nat := min len MAX_RW_COUNT

/-- **The answers Linux gives** to a `getrandom` of `len` bytes under `flags` (reading K10): the
whole length; when it exceeds a page, a positive multiple of a page below it; `EAGAIN` under
`GRND_NONBLOCK` and `EINTR` without it, even where Linux restarts the call, neither under
`GRND_INSECURE`. -/
def admits (len flags : Nat) : Answer → Bool
  | .bytes b =>
    b.length == count len ||
      (4096 < count len && 0 < b.length && b.length < count len && b.length % 4096 == 0)
  | .fail e =>
    flags &&& GetRandom.GRND_INSECURE == 0 &&
      ((flags &&& GetRandom.GRND_NONBLOCK != 0 && e.code == ErrorNumber.EAGAIN) ||
        (flags &&& GetRandom.GRND_NONBLOCK == 0 && e.code == ErrorNumber.EINTR))
  | _ => false

/-- **Every answer Linux gives fits the question.** -/
theorem fits_of_admits {len flags : Nat} {a : Answer} (h : admits len flags a = true) :
    Answer.fits (.random (count len)) a = true := by
  cases a with
  | bytes b =>
    simp only [admits, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Answer.fits, decide_eq_true_eq]
    omega
  | fail e => rfl
  | _ => simp [admits] at h

/-- **`getrandom`** of `len` bytes into the buffer at `buf`, under `flags`
(`drivers/char/random.c:1385-1412`): invalid flags fail with `EINVAL`; otherwise the environment
answers at most `count len` bytes, which are written at `buf` and counted in the result, or a
failure, which is the result. -/
def getrandom (buf : P) (len flags : Nat) : Spec X Unit P (Next C) where
  ask _ _ _ := if valid flags then .random (count len) else .none
  step _ ans _ s :=
    if valid flags then
      match ans with
      | .bytes b =>
        let b := b.take (count len)
        (s, { result := .done (.value b.length),
              copyOut := if b.isEmpty then none else some (buf, b) })
      | .fail e => give s (.done (.error e))
      | _ => give s .unsupported
    else give s (.fail ErrorNumber.EINVAL)

/-- **`getrandom` touches no kernel location.** -/
theorem getrandom_touchesOk (buf : P) (len flags : Nat) :
    (getrandom (X := X) (C := C) buf len flags).TouchesOk :=
  .of_quiet (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ _ => by
    simp only [getrandom]
    repeat' split
    all_goals rfl

end FVM.OS.Linux.Random
