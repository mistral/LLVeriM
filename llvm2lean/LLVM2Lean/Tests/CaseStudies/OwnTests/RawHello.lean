import LLVM2Lean.IR.Own.SysRaw.Write
import Interp

/-!
# TinyGo's raw system calls: `hello` on standard output, then `exit_group`

A module in the shape TinyGo gives for a program that writes a line and exits, through its
`syscall` templates (`compiler/syscall.go`) rather than a C library: the three-argument template
with a `~{memory}` clobber added, which TinyGo's template lacks (without it the call is UB),
writes `hello\n` to descriptor 1; the six-argument template calls `exit_group` with status 3. The
front end's `syscall` row (`Frontend/Elab/Asm.lean`) makes each call one of the raw entry's
intrinsic (`Intrinsic.syscall 3 true`, `Intrinsic.syscall 6 false`).

* **The run** (`#guard`): the module elaborates to the two intrinsic calls, and the interpreter
  prints `hello\n` and ends the process with status 3.
* **The contract** (`hello_calls`): the two calls `main` makes, chained, through the pair of the
  memory and the OS state (`stOsL`), from the raw entry's contracts (`ltripleO_raw_write`,
  `ltripleO_raw_exit_group`). The table and the stream's description are owned at fractions, the
  message's six bytes at any permission, the signal state whole. The `write` returns a count of at
  most 6 bytes or an error, and keeps every resource; `exit_group` then ends the process with the
  status the signal state records, 3 unless one was recorded before.
* **Its facts**: at the caller's state, the OS state started, the main thread, the message's bytes
  readable and let through; the caller's state is the one `%a = ptrtoint ptr @msg to i64` leaves
  (`StG.expose`), and `a` the integer it gives (`PPtr.toInt`, `Spec.castVal_ptrtoint`). The
  address word then resolves to the message's block (`RawResolves.of_expose`) from the facts of
  the state before the cast: the memory invariant (`Mem.Wf`), the block's record (alive, a
  constant, whose exposure always answers, `StG.exposureStands`, of at least six bytes), no dead
  block of the running thread's stack holding its address, no parameter shadow on it. The
  `exit_group` call's facts follow from what the `write` keeps (`OsTicksOnly`). Like
  `calls_ebadf` (`WriteClose.lean`), the contract covers the calls, not `main`'s whole body: the
  walk does not yet run through the pair; the `#guard` checks the rest.
-/

open LLVM2Lean FVM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open scoped FVM.Memory.Product

namespace CaseStudies.OwnTests.RawHello

/-- The program in LLVM IR, in the shape TinyGo gives: the message's address as an integer, then
the two `syscall` templates; `main` does not return. -/
def src : String := "
target triple = \"x86_64-unknown-linux-gnu\"

@msg = private constant [6 x i8] c\"hello\\0A\"

define i32 @main() {
  %a = ptrtoint ptr @msg to i64
  %w = call i64 asm sideeffect \"syscall\", \
    \"={rax},0,{rdi},{rsi},{rdx},~{rcx},~{r11},~{memory}\"(i64 1, i64 1, i64 %a, i64 6)
  %x = call i64 asm sideeffect \"syscall\", \
    \"={rax},0,{rdi},{rsi},{rdx},{r10},{r8},{r9},~{rcx},~{r11}\"(i64 231, i64 3, \
    i64 0, i64 0, i64 0, i64 0, i64 0)
  unreachable
}
"

/-- The module parsed, its inline assembly recognised, elaborated. -/
def elab? : Except String IR.Module := do
  Frontend.Elab.elabModule (← Frontend.Elab.Asm.recognise (← Frontend.parseModule src))

/-- The `syscall` intrinsics a module's calls invoke, in order. -/
def syscallsOf (m : IR.Module) : List (Nat × Bool) :=
  m.funcs.toList.flatMap fun f => f.blocks.toList.flatMap fun b => b.insts.filterMap fun
    | .call { callee := .intrinsic (.syscall n mem), .. } => some (n, mem)
    | _ => none

-- The two templates become the raw entry: `write` with the clobber, `exit_group` without.
#guard elab?.toOption.map syscallsOf == some [(3, true), (6, false)]

-- The run: `hello` on standard output, then the process ends with status 3.
#guard let r := LLVM2Lean.Interp.runFile 1000000 "raw_hello.ll" src.toUTF8
  r.verdict == "ret" && r.stdout == "hello\n" && r.value matches .num 3

/-- The message's bytes. -/
def hello : List (BitVec 8) := [104, 101, 108, 108, 111, 10]

/-- `exit_group`'s registers after the number: the status 3, then five zeros. -/
abbrev exitRegs : List (BitVec 64) := [3, 0, 0, 0, 0, 0]

/-- The signal state beside a raw `write`'s resources, moved to the front. -/
theorem rawWriteRes_front (p qd : Perm) (slots : List OS.Slot) (dd : Nat)
    (c : OS.Contents PosixExt) (q : Ptr) (π : Perm) (xs : List (BitVec 8)) (S F : OProp) :
    rawWriteRes p qd slots dd c q π xs (S ∗ F) =
      (S ∗ rawWriteRes p qd slots dd c q π xs F) := by
  unfold rawWriteRes
  ac_rfl

variable [Who]

/-- **`main`'s two calls**: from the caller's state `s₀`, the one the `ptrtoint` of the message's
pointer `⟨b, 0, []⟩` leaves from the state `s` (`hs₀`), with `a` the integer it gives (`hv`), on
the main thread, its OS state started, owning the descriptor table whose slot 1 names an outside
stream open for writing (`hsl`, `hmode`, `htgt`, `hoff`, `hce`), the message's bytes (`hG`,
`hpass`), whose block at `s` is an alive constant of at least six bytes, which no dead block of
the running thread's stack and no parameter shadow overlay (`hw`, `hk`, `hkind`, `hlive`, `hsz`,
`hdead`, `hsh`), and the signal state whole: the `write` returns, then `exit_group` ends the
process with `exitStatus g 3`, the signal state recording it, every other resource kept; no
return, no divergence. -/
theorem hello_calls {fty₁ fty₂ : FnTy} {cfg : SemCfg} {a : BitVec 64}
    {s s₀ : St} (hm : Sys.mainOnly ‹Who› = true) (hst : s₀.os.started = true)
    {p qd : Perm} {slots : List OS.Slot} {dd : Nat} {fl : Bool} {e : OS.Description} {x : Nat}
    (hsl : slots.getD 1 .free = .open dd fl) (hmode : OS.Linux.ReadWrite.writable e.mode = true)
    (htgt : e.target = .stream x) (hoff : e.offset = none) {c : OS.Contents PosixExt}
    (hce : c.object = .description e) {b : BlockId} {k : BlockMeta} {π : Perm}
    (hs₀ : s₀ = s.expose ⟨b, 0, []⟩) (hv : (PPtr.val ⟨b, 0, []⟩).toInt s.mem 64 = .val a)
    (hw : s.mem.Wf) (hk : s.mem.meta? b = some k) (hkind : k.kind = .const)
    (hlive : k.live = .alive) (hsz : 6 ≤ k.size) (hsh : s.shadowsBlk b = false)
    (hdead : ∀ b' k', s.mem.meta? b' = some k' → k'.live = .dead →
      HeapView.ownStack s.mem b' = true →
        ¬ (k'.addr.toNat ≤ a.toNat ∧ a.toNat < k'.addr.toNat + k'.size))
    (hG : RangeOK (globOf s₀.mem) ⟨b, 0, []⟩ 6) (hpass : s₀.passesPtr ⟨b, 0, []⟩ false = true)
    (hbulk : cfg.bulkLimit.any (· < 6) = false) (hsrc : cfg.osSource = .oracle)
    (g : OS.ProcessSignals) (F : OProp) :
    LTriple stOsL
      (Intrinsic.exec (.syscall 3 true) (rawWriteRegs 1 a 6) fty₁ cfg >>= fun _ =>
        Intrinsic.exec (.syscall 6 false) (rawReg 231 :: exitRegs.map rawReg) fty₂ cfg :
        M Val)
      (fun _ t _ r => t = s₀ ∧ rawWriteRes p qd slots dd c ⟨b, 0, []⟩ π hello (signalsPt g ∗ F) r)
      (fun _ _ _ _ _ => False)
      (fun ex _ _ r => ex = .exit (BitVec.ofNat 32 (exitStatus g 3)) ∧
        rawWriteRes p qd slots dd c ⟨b, 0, []⟩ π hello (signalsPt (exitSignals g 3) ∗ F) r)
      DivPost.total := by
  have hres : RawResolves s₀ s₀ a.toNat 6 ⟨b, 0, []⟩ := by
    subst hs₀
    exact RawResolves.of_expose hw hk hlive hv (by simp [StG.exposureStands, hkind]) hsh
      (by decide) (by simpa using hsz) hdead
  refine LTriple.bind ((ltripleO_raw_write (n := 3) (fty := fty₁) (cfg := cfg) (fd := 1)
    (cnt := 6) (p := p) (qd := qd) (π := π) hm hst hsl hmode htgt hoff hce (xs := hello) rfl
    (by decide) (by decide) hres hG hpass hbulk hsrc (signalsPt g ∗ F)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h.elim)) fun _ => ?_
  refine ((LTriple.of_state (φ := fun s => OsTicksOnly s₀ s)
    (F := signalsPt g ∗ rawWriteRes p qd slots dd c ⟨b, 0, []⟩ π hello F)
    (Q := fun _ _ _ _ _ _ => False)
    (QE := fun ex _ _ r => ex = .exit (BitVec.ofNat 32 (exitStatus g 3)) ∧
      (signalsPt (exitSignals g 3) ∗ rawWriteRes p qd slots dd c ⟨b, 0, []⟩ π hello F) r)
    fun t ht => ?_).conseq ?_ ?_ ?_)
  · exact ltripleO_raw_exit_group (n := 6) (fty := fty₂) (cfg := cfg) 3 [0, 0, 0, 0, 0] hm
      ht.2 hsrc g (rawWriteRes p qd slots dd c ⟨b, 0, []⟩ π hello F)
  · rintro _ s _ r ⟨⟨hs, _⟩, hr⟩
    exact ⟨hs, by rw [← rawWriteRes_front]; exact hr⟩
  · rintro _ _ _ _ _ ⟨_, _, h⟩
    exact h.elim
  · rintro _ _ _ r ⟨he, hr⟩
    exact ⟨he, by rw [rawWriteRes_front]; exact hr⟩

end CaseStudies.OwnTests.RawHello
