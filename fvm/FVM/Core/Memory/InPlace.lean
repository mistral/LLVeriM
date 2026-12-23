import FVM.Core.Memory.Thread

/-!
# Memory updates in place: a request as its check, then its write

A request runs on the memory that the language state holds (`memOp`,
`FVM.Core.Memory.ProgUnknown`): the handler gets the memory through the lens while the state still
holds it, so in compiled code the memory is held twice while the handler updates it, and an update
of an array or a hash map inside it copies the whole of it. This module gives the form of a request
that lets compiled code update the memory in place, and the equation that installs it in compiled
code only (docs: building a language on FVM, "Running fast"):

1. **The memory taken out of the state** (`Lens.take`): the memory, and the state with a hole in
   its place. If the state held the only reference to the memory, the memory is then held once, and
   an update of it runs in place. Not inlined: inlined, the compiler could merge the hole's write
   with the later write of the new memory, and the state would hold the old memory during the
   update.
2. **A request as its check, then its write** (`memOpInPlace L ι check write`): the check reads the
   memory in the state and may fail; on success, the write runs on the memory taken out, and cannot
   fail. A failed check leaves the state as it was, memory included, as `memOp` does. A run that
   ends in an error keeps the state of the throw, so the memory cannot be taken out before the
   request is known to succeed.
3. **One equation per request** (`Splits o check write`): at every memory, the handler's answer to
   `o` is the write mapped over the check. From it, `memOp_eq_inPlace`: the request through the
   lens is its form in place. A request that never fails splits with the check that always passes
   (`Splits.of_ok`).
4. **A threaded access in place** (`memOpTInPlace`): the running thread's state read, then the
   request it selects run as its check and its write in place, then the new thread state written
   back; equal to the threaded access `memOpT` when the request splits at every thread state
   (`memOpT_eq_inPlace`). FVM's compiled `memOpT` calls `memOp`, which no language's `@[csimp]`
   lemma reaches, so a language sends its threaded accesses through a function of its own too.

**How a language uses it.** It sends every request through one function of its own, a plain `def`
such as `access o := memOp L ι o`; it writes its form in place, `accessFast`, by cases on the
request, `memOpInPlace L ι check write` for the requests that update the memory and `memOp L ι o`
for the others; and it proves `@[csimp] theorem access_eq_fast : @access = @accessFast` from the
splits, right after the two definitions. Every definition compiled after the theorem then runs
`accessFast` where it calls `access`; proofs, `decide` and the kernel keep `access`, hence
`memOp`, and every rule of the program logic applies to them unchanged. Its threaded accesses go
through a function of its own in the same way, whose form in place is `memOpTInPlace`, proved from
`memOpT_eq_inPlace`. The tests do both for an array memory (`FVM.Tests.Core.Memory.InPlace`).

**When the write runs in place.** Only when nothing else holds the memory: the state is held once
(the run loop's observer reads a summary of each configuration, not the configuration,
`FVM.Core.Trace.Exec`); the check's answer holds no part of the memory that the write updates; no
earlier read of the memory is still live, as it is in a handler that reads the memory before the
request once the request has run, such as one that logs each request's accesses; and the write
reads what it needs of the memory before it updates it. No theorem states any of this, since
compiled code is not in the logic: the tests check it as Lean's interpreter runs a request, and a
language checks it in its own compiled code by measuring.

**Credits.** Compiled Lean code updates a value in place when it holds the only reference to it
(Ullrich and de Moura, 2019); a `@[csimp]` lemma has Lean's compiler run a definition proved equal
to another in its place; and Lean's `Array.modifyM` puts a placeholder in an array's cell before
it updates the cell's element, so that the element stays unshared. Here the placeholder is a value
of the memory's type and the form in place is proved equal to the request (docs: credits, "Lean").
-/

namespace FVM.Memory

open MemModel

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type}

/-- **The memory taken out of the state**: the memory that `L` reaches, and the state with `hole`
in its place. In compiled code the memory is then held once if the state held it once. Not
inlined, so that the compiler cannot merge the write of `hole` with a later write of the memory
through `L`, which would keep the old memory in the state while it is updated. -/
@[noinline] def Lens.take {σ μ : Type} (L : Lens σ μ) (hole : μ) (s : σ) : μ × σ :=
  (L.get s, L.set hole s)

/-- **A request splits into a check and a write**: at every memory, the handler's answer to `o`
is the write mapped over the check. The check reads the memory and may fail; the write cannot fail
and gets what the check passes it. -/
def Splits {β γ : Type} (o : Op β) (check : μ → Except Err γ) (write : μ → γ → β × μ) : Prop :=
  ∀ m, MemModel.run o m = write m <$> check m

/-- A request that never fails splits with the check that always passes. -/
theorem Splits.of_ok {β : Type} {o : Op β} {write : μ → β × μ}
    (h : ∀ m, MemModel.run o m = .ok (write m)) :
    Splits o (fun _ => (.ok () : Except Err Unit)) (fun m _ => write m) :=
  fun m => h m

/-- **A request run as its check, then its write in place**: the check on the memory in the
state; on success, the write on the memory taken out of the state (`Lens.take`, with the model's
initial memory as the hole), its new memory put back; on failure, the error injected by `ι` and the
state as it was. Equal to the request through the lens when the request splits so
(`memOp_eq_inPlace`). -/
def memOpInPlace (L : Lens σ μ) (ι : Err → ε) {β γ : Type} (check : μ → Except Err γ)
    (write : μ → γ → β × μ) : SemM ε σ E β :=
  fun _ => ExceptT.mk fun s => T.ret [] (match check (L.get s) with
    | .ok g =>
      match L.take (MemModel.init (μ := μ)) s with
      | (m, s₀) =>
        match write m g with
        | (v, m') => (.ok v, L.set m' s₀)
    | .error e => (.error (ι e), s))

theorem run_memOpInPlace (L : Lens σ μ) (ι : Err → ε) {β γ : Type} (check : μ → Except Err γ)
    (write : μ → γ → β × μ) (orc : Orc) (s : σ) :
    (memOpInPlace L ι check write : SemM ε σ E β).run orc s = T.ret [] (match check (L.get s) with
      | .ok g => (Except.ok (write (L.get s) g).1, L.set (write (L.get s) g).2 s)
      | .error e => (.error (ι e), s)) := by
  show T.ret [] _ = T.ret [] _
  cases check (L.get s) with
  | error e => rfl
  | ok g =>
    show T.ret [] ((Except.ok (write (L.get s) g).1 : Except ε β),
      L.set (write (L.get s) g).2 (L.set MemModel.init s)) = _
    rw [L.set_set]

/-- **The request through the lens is its form in place**, for a request that splits into
`check` and `write`. A language's `@[csimp]` lemma for its requests is proved from it, one request
at a time. -/
theorem memOp_eq_inPlace (L : Lens σ μ) (ι : Err → ε) {β γ : Type} {o : Op β}
    {check : μ → Except Err γ} {write : μ → γ → β × μ} (h : Splits o check write) :
    (memOp L ι o : SemM ε σ E β) = memOpInPlace L ι check write := by
  apply SemM.ext
  intro orc s
  rw [run_memOp, run_memOpInPlace, h]
  cases check (L.get s) with
  | error e => rfl
  | ok g => rfl

/-! ## Threaded accesses in place -/

/-- **A threaded access in place**: the running thread's state `t` read through `LT`, then the
request it selects run as its check `check t` and its write `write t` in place (`memOpInPlace`),
then the new thread state that the answer carries written back. Equal to the threaded access when
the request splits so at every thread state (`memOpT_eq_inPlace`). -/
def memOpTInPlace (L : Lens σ μ) {τ : Type} (LT : Lens σ τ) (ι : Err → ε) {β γ : Type}
    (check : τ → μ → Except Err γ) (write : τ → μ → γ → (β × τ) × μ) : SemM ε σ E β := do
  let t ← getT LT
  let r ← memOpInPlace L ι (check t) (write t)
  setT LT r.2
  pure r.1

/-- **The threaded access is its form in place**, for a family whose request splits into
`check t` and `write t` at every thread state `t`. A language's `@[csimp]` lemma for its threaded
accesses is proved from it. -/
theorem memOpT_eq_inPlace (L : Lens σ μ) {τ : Type} (LT : Lens σ τ) (ι : Err → ε) {β γ : Type}
    {f : τ → Op (β × τ)} {check : τ → μ → Except Err γ} {write : τ → μ → γ → (β × τ) × μ}
    (h : ∀ t, Splits (f t) (check t) (write t)) :
    (memOpT L LT ι f : SemM ε σ E β) = memOpTInPlace L LT ι check write := by
  have hs : ∀ t, (memOp L ι (f t) : SemM ε σ E (β × τ)) = memOpInPlace L ι (check t) (write t) :=
    fun t => memOp_eq_inPlace L ι (h t)
  simp only [memOpT, memOpTInPlace, hs]

end FVM.Memory
