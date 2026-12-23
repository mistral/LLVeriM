import Equiv.Whole.LibOkExact
import Equiv.Ops.HeapCallClose
import Equiv.Corr.FragmentF4

/-!
# The start link's `errno` object and library state (obligation (d))

The start link (`Start.link`, llvm2lean IR/Sem/Libc/Start.lean:399) adds the library-state
objects (`Libc.libStateObjects`) and, when the module may reach it, the `errno` object
(`Start.errnoGlobal`). Initialisation then records the object's address in `Addrs.errno`. v0.3.1's
`startL`/`mainArgsL` run (`Equiv/Whole/Defs.lean`) has neither: there, `addrs.errno = none`.
This file states the three facts the start-link correspondence (`StartLink`) needs
on that difference:

* (d1) `libState_stmt`: an F4 module (`DeclsBuiltin`: malloc/free/puts/putchar only) gets no
  library-state object;
* (d2) `accessFree_errno_stmt`: under plain activations (`PlainActs`, each `errnomem = readwrite`),
  `StG.accessFree` (State.lean:1314) does not depend on `addrs.errno`;
* (d3) `errno_step_stmt`: the first step of a built-in's environment frame that takes no D-0047
  failing answer (`LibChoiceOk`, as `LibStepOk`) gives the same result, with the same events and
  the post-state's `errno` entry carried over, whether `addrs.errno` is `none` or `some q`: the
  only reader is `errnoStore`, which `errnoSet` runs only when `failed`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkErrno

/-- The state `s` with the `errno` entry of its address table set to `q`. -/
def withErrno (q : Option Ptr) (s : St) : St := s.setAddrs { s.addrs with errno := q }

/-- `withErrno q` on the state of a machine step's result. -/
def postWithErrno (q : Option Ptr) : MCfg ⊕ MEnd → MCfg ⊕ MEnd
  | .inl (c, s) => .inl (c, withErrno q s)
  | .inr (r, s) => .inr (r, withErrno q s)

/-- **(d1) No library-state object in F4**: `strtok` and `strerror` are not among F4's built-ins. -/
def libState_stmt : Prop :=
  ∀ m : Module, Equiv.Corr.DeclsBuiltin m → Libc.libStateObjects m = []

/-- **(d2) `accessFree` does not see `errno` under plain activations**: every live activation has
`errnomem = readwrite` (`PlainActs`, `Act.kindsFree`), so `accessFree`'s `errno` clause holds
whether `addrs.errno` is `none` or not. -/
def accessFree_errno_stmt : Prop :=
  ∀ (s : St) (q : Option Ptr), Equiv.Ops.HeapSite.PlainActs s.acts →
    (withErrno q s).accessFree = s.accessFree

/-- **(d3) A non-failing built-in step does not depend on `errno`**: at an F4 module, the first
step of an environment frame (not in exit processing, not started) of the declaration `dc` that
finishes at `o` with `y` and takes no D-0047 failing answer (`LibChoiceOk`, as in `LibStepOk`)
finishes with the same events and `postWithErrno (some q) y` from `withErrno (some q) s`, where
`q`'s block is one of `s`'s (the linked side's `errno` global) and no argument points into it.

**The `malloc` size premise** (added after a review of the statement): a `malloc` of
`n ≥ Mem.maxAlloc = 2^63` bytes returns null at every oracle (`Mem.malloc`, IR/Memory/Mem.lean:1693,
`!succeed || maxAlloc ≤ size`), so `execAlloc`'s `errnoSet e dc (isNullVal r && n != 0)`
(Libc/Stdlib.lean:47) fails and `errnoStore` writes `ENOMEM` into `q.blk` on the linked side only;
the post-states then differ beyond `withErrno`. `LibChoiceOk` reads only `allocSucceeds`'s answer and
cannot exclude it (GlueF4's item 5). The premise is `MallocStrHyp`'s (ArgvStrStepAlloc:86); it is
internal to (d3): the main lemma discharges it from the run hypothesis `MallocBound` (`RunHypF4`;
F5 and F6 through `RunHypF4At`), whose `AllocOk` gives `req < 2^63`, as the malloc sites already do
(`MallocSim4`, `LibSiteF5`, `HeapF6Sites`). -/
def errno_step_stmt : Prop :=
  ∀ (m : Module) (o : Orc) (e : EnvFrame) (st : List CallFrame) (s : St) (dc : Decl) (q : Ptr),
    Equiv.Corr.DeclsBuiltin m → m.decls[e.decl]? = some dc →
    e.exit = none → e.started = false → s.addrs.errno = none →
    s.accessFree = true → Equiv.Ops.HeapSite.PlainActs s.acts →
    -- the `errno` object's block exists and no argument points into it (`StG.errnoArg`)
    q.blk < s.mem.blocks.size → (∀ p : Ptr, Val.ptr (.val p) ∈ e.args → p.blk ≠ q.blk) →
    -- a `malloc` asks for less than `Mem.maxAlloc` (`MallocStrHyp`'s form; `MallocBound`)
    (∀ w : BitVec 64, dc.builtin? = some .malloc → e.args.head? = some (.int 64 (.val w)) →
      w.toNat < Mem.maxAlloc) →
    ∀ l y, machineT {} m o (.exec (.env e) st, s) = .ret l y →
      LibChoiceOk o e dc s (postSt y) →
      machineT {} m o (.exec (.env e) st, withErrno (some q) s) = .ret l (postWithErrno (some q) y)

end Equiv.Whole.StartLinkErrno
