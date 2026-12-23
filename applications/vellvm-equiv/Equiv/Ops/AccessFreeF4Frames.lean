import Equiv.Ops.AccessFreeF4
import Equiv.Whole.RelF3

/-!
# `accessFree_preserved_F4`: F4's call steps keep `FramesF3`'s `accessFree` field

`RelF3.FramesF3` carries `s.accessFree = true` as its last field: the F3 run
invariant that the effect-check fast path holds. `R_F4` inherits it. These lemmas state the
preservation of `AccessFreeF4` against that field, for the steps F4 adds:

* `framesF3_memsetOut`: a memory intrinsic (`llvm.memset`/`memcpy`/`memmove`) at F4's call shape
  runs as `memsetOut s r` (`memsetExec_run'`, `copyExec_run`); on success it only replaces the
  memory by one with the same frames, so the whole `FramesF3` is kept. The frame premise `hfr`
  is the op's frame law (`Mem.memset`/`memcpy`/`memmove` only `writeBytes`, which keeps
  `frames`); it is discharged at the call-site wrapper.
* `accessFree_preserved_F4`: the builtin step (`withLimits e (Libc.exec ..)`, as `envStep` runs
  it) of `malloc`/`free`/`puts`/`putchar` keeps the `accessFree` field from a `FramesF3` state,
  under `he` (the attributes' uniform `memory(...)` is `readwrite`). The other fields of
  `FramesF3` across a builtin step, and `he` from the deciders, are open.
-/

namespace Equiv.Ops
open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.RelF3 (FramesF3)

/-- The `accessFree` field of `FramesF3`. -/
theorem FramesF3.accessFree {m : Module} {g : FnId} {s0 s : St} (h : FramesF3 m g s0 s) :
    s.accessFree = true :=
  h.2.2.2.2.2.1

/-- Replacing the memory by one with the same frames keeps `FramesF3`. -/
theorem framesF3_setMem {m : Module} {g : FnId} {s0 s : St} {m' : Mem}
    (h : FramesF3 m g s0 s) (hfr : m'.frames = s.mem.frames) : FramesF3 m g s0 (s.setMem m') := by
  obtain ⟨⟨fr, hf⟩, ha, hx, hat, hok, hfree, htop⟩ := h
  refine ⟨⟨fr, ?_⟩, ha, hx, hat, hok, ?_, ?_⟩
  · simpa [StG.setMem, hfr] using hf
  · rw [accessFree_iff] at hfree ⊢; exact hfree
  · intro fn hfn hna
    obtain ⟨t, ts, hts, ht⟩ := htop fn hfn hna
    exact ⟨t, ts, by simpa [StG.setMem, hfr] using hts, ht⟩

/-- **A memory intrinsic's result keeps `FramesF3`**: `memsetOut s r` either fails (the state is
unchanged) or installs a memory with the same frames. -/
theorem framesF3_memsetOut {m : Module} {g : FnId} {s0 s : St} {r : Except Outcome (Unit × Mem)}
    {es : List Event} {e : Except Outcome Val} {s' : St} (h : FramesF3 m g s0 s)
    (hfr : ∀ u m', r = .ok (u, m') → m'.frames = s.mem.frames)
    (hr : memsetOut s r = .ret es (e, s')) : FramesF3 m g s0 s' := by
  cases r with
  | ok p => obtain ⟨u, m'⟩ := p; cases hr; exact framesF3_setMem h (hfr u m' rfl)
  | error _ => cases hr; exact h

/-- **The builtin step keeps `FramesF3`'s `accessFree` field** (`accessFree_preserved_F4`): for
F4's builtins under `withLimits`, from a `FramesF3` state, when the attributes' uniform
`memory(...)` is `readwrite`. -/
theorem accessFree_preserved_F4 [Who] (cfg : SemCfg) {f : Libc.Fn} (hf : F4Builtin f)
    (e : EnvFrame) (dc : Decl) (args : List Val)
    (he : e.attrs.mem.uniform?.getD .readwrite = .readwrite)
    {m : Module} {g : FnId} {s0 : St} {o : Orc} {s s' : St} {l : List Event}
    {r : Except Outcome Libc.Res} (hF : FramesF3 m g s0 s)
    (hr : (withLimits e (Libc.exec cfg m f e dc args) Libc.Res.endsRun : M Libc.Res).run o s =
      .ret l (r, s')) : s'.accessFree = true :=
  accessFree_builtin_F4 cfg m hf e dc args he (FramesF3.accessFree hF) hr

/-- **`he` from the attributes** (the reduction for `he_of_inF4L`): a declaration call runs as an
environment frame with `attrs := dc.attrs.meet c.site` (`Frame.lean:1202`, `site := c.attrs`,
`Step.lean:881`), then `underExt` (only `nosync`, `EnvFrame.firstChecks`). With the call site's
attributes `{}` (F4's `callL4`) and the declaration's `memory` the default, the activation is
`readwrite`. -/
theorem he_of_meet (a : FnAttrs) (ls : List (Nat × ExtLimits)) (ha : a.mem = {}) :
    ((a.meet ({} : FnAttrs)).underExt ls).mem.uniform?.getD .readwrite = .readwrite := by
  have : ((a.meet ({} : FnAttrs)).underExt ls).mem = a.mem.meet ({} : FnAttrs).mem := by
    unfold FnAttrs.underExt; split <;> rfl
  rw [this, ha]; decide

/-- A declaration's `memory` other than the default can leave the fast path: `memory(read)` met
with `{}` is not `readwrite` (so `he_of_meet`'s premise is needed). -/
theorem he_of_meet_read :
    ((({ mem := { other := .read, argmem := .read, inaccessiblemem := .read, errnomem := .read } }
      : FnAttrs).meet ({} : FnAttrs)).underExt []).mem.uniform?.getD .readwrite ≠ .readwrite := by
  decide

end Equiv.Ops
