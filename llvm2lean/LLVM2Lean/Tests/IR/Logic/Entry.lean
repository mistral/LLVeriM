import LLVM2Lean.Tests.IR.Logic.Support
import LLVM2Lean.IR.Sem.Exec
import Std.Tactic.Do

/-!
# Entering a function whose arguments get "based on" roots (default `-O1`)

Clang's default `-O1` infers `nofree readonly captures(none)` on a pointer parameter and
`nofree norecurse nosync nounwind memory(argmem: read)` on the function (`bench/b2/README.md`). Entering
such a function gives the argument a root (`bindRoots`) and the activation an id and a shadow:

* `rootArgs` on the literal attribute list of `@f` decides by `simp` (`rootArgs_cons_root`), with the
  argument's block and roots as hypotheses;
* the top activation `rootAct` of `@f` is a literal up to the caller's id and mark: `memory(argmem:
  read)` gives `mem = none`, `argmem = read`; the shadow records `readonly` and `nofree`; the same
  for B2's `copy` (two shadows, a `writeonly` one that tracks writes) and `list_len` (a null
  argument gets no root);
* address-only capture restrictions create no root;
* the entry's facts (`root_simp` on the literal module): the store through a `writeonly` argument
  is noted and the load through a `readonly` one passes (`ArgNote.ofEntered`, `ArgPass.ofEntered`),
  entering keeps the activation ids fresh (`StG.IdsBelow.enterR`, `idsBelow_of_enter`), an
  old-style contract keeps a rooted caller (`InCallR.keptOld`), `norecurse` matters only in a module
  that has such functions (`NorecOK.of_module`), and the old entry conditions are a case of the new
  ones (`entryOKr_of_entryOKp`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Logic
set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Logic.Entry
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

ll_def entryMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @f(ptr nofree noundef readonly captures(none) %a, i32 noundef %n) #0 {
entry:
  ret i32 %n
}
define i32 @g(i32 noundef %x) #1 {
entry:
  ret i32 %x
}
define i32 @h(ptr noundef %a, i32 noundef %n) {
entry:
  %x = call i32 @f(ptr noundef %a, i32 noundef %n)
  ret i32 %x
}
define void @copy(ptr noalias nofree noundef writeonly captures(none) %dst, ptr noalias nofree noundef readonly captures(none) %src, i32 noundef %n) #2 {
entry:
  ret void
}
define i32 @list_len(ptr nofree noundef readonly captures(address_is_null) %p) #3 {
entry:
  ret i32 0
}
attributes #0 = { nofree norecurse nosync nounwind memory(argmem: read) }
attributes #2 = { nofree norecurse nosync nounwind memory(argmem: readwrite) }
attributes #3 = { nofree norecurse nosync nounwind memory(read, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
"

-- The parameter attributes and `memory(...)` the front end gives `@f`.
#guard entryMod.f0.paramAttrs.length == 2
#guard entryMod.f0.attrs.norecurse
#guard entryMod.f0.attrs.mem.argmem == .read && entryMod.f0.attrs.mem.other == .none

-- `memory(argmem: read)` tells `argmem` apart: every pointer argument outside the null block gets
-- a root.
#guard (entryMod.f0.attrs.mem.argmem != entryMod.f0.attrs.mem.other)

/-- **`rootArgs` on `@f`'s literal attributes**: the pointer gets `arg id 0 .none` (`captures(none)`),
the shadow records `readonly` and `nofree`; the integer passes. -/
example (q : Ptr) (hb : q.blk ≠ 0) (ht : q.tags = []) (n : BitVec 32) (acts : List Act) (id : Nat) :
    rootArgs {} true acts id 0 (argPairs entryMod.f0.paramAttrs [.ptr (.val q), .int 32 (.val n)]) =
      ([.ptr (.val { q with tags := [.arg id 0 .none] }), .int 32 (.val n)],
        [{ idx := 0, blk := q.blk, readonly := true, nofree := true, addr := .none }]) := by
  simp [argPairs, rootArgs, needsRoot_ptr, hb, ht, Captures.keep]

/-- **The top activation of `@f`** entered from `s₀` with `q`: `memory(argmem: read)` as the rights
(`mem = none` on other memory, `argmem = read`), `nofree`, `nosync`, the id `s₀.nextAct`, the
shadow of `%a`. -/
example (q : Ptr) (hb : q.blk ≠ 0) (ht : q.tags = []) (n : BitVec 32) (s₀ : St) :
    rootAct {} entryMod.f0 {} [.ptr (.val q), .int 32 (.val n)] s₀ =
      { mem := .none, argmem := .read, nofree := true, nosync := true,
        mark := s₀.mem.blocks.size, id := s₀.nextAct,
        params := [{ idx := 0, blk := q.blk, readonly := true, nofree := true, addr := .none }],
        inaccmem := .none, errnomem := .none } := by
  root_simp [hb, ht]

/-- The argument the body of `@f` receives: `%a` with the root `arg s₀.nextAct 0 .none`. -/
example (q : Ptr) (hb : q.blk ≠ 0) (ht : q.tags = []) (n : BitVec 32) (s₀ : St) :
    rootVals {} entryMod.f0 {} [.ptr (.val q), .int 32 (.val n)] s₀ =
      [.ptr (.val { q with tags := [.arg s₀.nextAct 0 .none] }), .int 32 (.val n)] := by
  root_simp [hb, ht]

/-- **The top activation of B2's `copy`** at default `-O1` (`memory(argmem: readwrite)`, `%dst`
`noalias writeonly`, `%src` `noalias readonly`), at `SemCfg.relaxed`: two shadows; `noalias` is
not kept (the exact check is off, docs: attributes and operand bundles, "noalias as a caller
assumption"); the `writeonly` shadow makes the activation track its writes. -/
example (d r : Ptr) (hd : d.blk ≠ 0) (hr : r.blk ≠ 0) (hdt : d.tags = []) (hrt : r.tags = [])
    (n : BitVec 32) (s₀ : St) :
    rootAct SemCfg.relaxed entryMod.f3 {} [.ptr (.val d), .ptr (.val r), .int 32 (.val n)] s₀ =
      { mem := .none, argmem := .readwrite, nofree := true, nosync := true,
        mark := s₀.mem.blocks.size, id := s₀.nextAct,
        params := [{ idx := 0, blk := d.blk, writeonly := true, nofree := true, addr := .none },
                   { idx := 1, blk := r.blk, readonly := true, nofree := true, addr := .none }],
        inaccmem := .none, errnomem := .none } := by
  root_simp [hd, hr, hdt, hrt]

example (d r : Ptr) (hd : d.blk ≠ 0) (hr : r.blk ≠ 0) (n : BitVec 32) (s₀ : St) :
    (rootAct {} entryMod.f3 {} [.ptr (.val d), .ptr (.val r), .int 32 (.val n)] s₀).tracksWrites =
      true := by
  root_simp [hd, hr]

/-- **B2's `list_len`** at default `-O1`: `memory(read, inaccessiblemem: none, target_mem: none)`
tells no kind apart from `argmem` (both `read`), so only the parameter's attributes root it; a
null `%p` gets no root (`rootsNeeded` false: `Module.call_of_body_unrooted`). -/
example (p : Ptr) (hp : p.blk ≠ 0) (ht : p.tags = []) (s₀ : St) :
    rootAct {} entryMod.f4 {} [.ptr (.val p)] s₀ =
      { mem := .read, argmem := .read, nofree := true, nosync := true,
        mark := s₀.mem.blocks.size, id := s₀.nextAct,
        params := [{ idx := 0, blk := p.blk, readonly := true, nofree := true, addr := .isNull }],
        inaccmem := .none, errnomem := .read } ∧
    rootVals {} entryMod.f4 {} [.ptr (.val p)] s₀ =
      [.ptr (.val { p with tags := [.arg s₀.nextAct 0 .none] })] := by
  constructor <;> root_simp [hp, ht]

example : rootsNeeded {} entryMod.f4 {} [.ptr (.val Ptr.null)] = false := by
  root_simp [Ptr.null]

/-! ## Capture restrictions and roots

An address-only restriction (`captures(provenance)`, `captures(address_is_null, provenance)`) roots
the parameter too: its shadow records the address it allows (`ParamShadow.addr`), which a
conversion of a pointer based on it consults while the call runs (`StG.addrCaptureBarred`). No
restriction, no root. -/

example (q : Ptr) (s : St) (o : Orc) :
    (bindRoots {} {} [{ captures := ⟨.all, .all⟩ }] [.ptr (.val q)]).run o s =
      .ret [] (.ok [.ptr (.val q)], s) := by
  have hn : bindRoots {} {} [{ captures := ⟨.all, .all⟩ }] [.ptr (.val q)] =
      pure [.ptr (.val q)] := by
    simp [bindRoots, needsRoot, ParamAttrs.rooted]
  rw [hn]
  rfl

example (q : Ptr) :
    rootsNeeded {} { entryMod.f2 with paramAttrs := [{ captures := ⟨.all, .all⟩ }, {}] }
      {} [.ptr (.val q), .int 32 (.val 0)] = false := by
  root_simp

-- An address-only restriction: rooted, and at a call site no longer refused by `unchecked` (a call
-- to a definition refuses it at the call, `siteAddrRefusal?`; an external call needs no check).
#guard ([CaptureAddress.none, .isNull].all fun address =>
  let a : ParamAttrs := { captures := ⟨address, .all⟩ }
  a.rooted {} && a.unchecked == none && a.forEntry.ptrOK)
#guard ([CaptureAddress.none, .isNull, .all].all fun address =>
  [CaptureProvenance.none, .read].all fun provenance =>
    ({ captures := ⟨address, provenance⟩ } : ParamAttrs).rooted {})

/-! ## Facts of the entry and of the caller's state -/

/-- **`copy`'s entered state** (`entryMod.f3`) at `SemCfg.relaxed`: the store through `%dst` is
noted (`ArgNote`, its `writeonly` shadow), the load through `%src` passes (`ArgPass`, its `readonly`
shadow). -/
example (d r : Ptr) (hd : d.blk ≠ 0) (hr : r.blk ≠ 0) (n : BitVec 32) (s₀ s : St)
    (he : EnteredR SemCfg.relaxed 3 entryMod.f3 {} [.ptr (.val d), .ptr (.val r), .int 32 (.val n)] s₀ s)
    (hu : s₀.untaggedFree = true) (hids : s₀.IdsBelow) :
    ArgNote 0 { d with tags := [.arg s₀.nextAct 0 .none] } s ∧
      ArgPass 1 false { r with tags := [.arg s₀.nextAct 1 .none] } s :=
  ⟨ArgNote.ofEntered he hu hids rfl (by root_simp [hd, hr]),
    ArgPass.ofEntered he hu hids rfl (by root_simp [hd, hr])⟩

/-- Entering keeps the ids fresh (`StG.IdsBelow.enterR`), with or without roots. -/
example (s : St) (h : s.IdsBelow) (q : Ptr) (n : BitVec 32) :
    (enterR {} 0 entryMod.f0 {} [.ptr (.val q), .int 32 (.val n)] s).2.IdsBelow :=
  h.enterR {} 0 entryMod.f0 {} _

/-- A callee with an old-style contract (`St.Kept`), given that the next activation id did not drop
(`hn`: `St.Kept` does not say it), keeps a rooted caller inside its call (`InCallR.keptOld`), and
leaves its global part (`St.GlobKept.of_kept`). -/
example (f : FnId) (s₀ s s' : St) (h : InCallR f s₀ s) (hk : St.Kept s s')
    (hn : s.nextAct ≤ s'.nextAct) : InCallR f s₀ s' ∧ St.GlobKept s s' :=
  ⟨h.keptOld hk hn, .of_kept hk⟩

/-- **The program's start has fresh ids** (`St.init`, where `runSetup` begins: no activation,
`nextAct = 1`): what a B2 contract asks of its caller (`StG.IdsBelow`) holds at the top level,
and a call that keeps the stack keeps it (`StG.IdsBelow.stackKept`). -/
example : StG.IdsBelow St.init := StG.IdsBelow.of_acts_nil rfl Nat.one_pos

example (s : St) (hk : St.StackKept St.init s) : s.IdsBelow :=
  (StG.IdsBelow.of_acts_nil rfl Nat.one_pos).stackKept hk

/-- Entering without a root (`main`, `memory(none)`: an activation of id `0`) keeps them fresh
(`idsBelow_of_enter`), so its body can pass a pointer on to a rooted callee. -/
example (s₀ s : St) (a : FnAttrs) (mark : Nat) (hi : InCallR 0 s₀ s)
    (hs : s.acts = a.act mark :: s₀.acts) (hids : s₀.IdsBelow) : s.IdsBelow :=
  idsBelow_of_enter hs hi.nextAct hids

/-- In a module without `norecurse` functions, no cycle matters (`NorecOK.of_module`): the entry's
`norecurse` condition holds of every caller state whose active functions are the module's. -/
example (m : Module) (f : FnId) (s : St) (hm : m.funcs.toList.all (fun g => !g.attrs.norecurse))
    (ha : activeOK m s) : NorecOK m f s :=
  .of_module hm ha

/-- The old entry conditions are a case of the new ones (`entryOKr_of_entryOKp`): a contract proved
with the old entry rule needs nothing more of the new one. -/
example (m : Module) (fn : Func) (args : List Val) (site : FnAttrs)
    (h : entryOKp {} m fn args site = true) : entryOKr {} fn args site = true :=
  entryOKr_of_entryOKp h

end LLVM2Lean.Tests.IR.Logic.Entry
