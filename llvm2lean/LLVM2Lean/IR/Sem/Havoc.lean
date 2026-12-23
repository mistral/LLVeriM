import LLVM2Lean.IR.Sem.Effect

/-!
# Escape and havoc: what an external call does to memory

(docs: calls, "What an external call does to memory")

An external call is an environment frame; each of its steps first escapes, then havocs:

* **Escape** (`Mem.envEscape`). The environment holds the symbols it can name (`Addrs.named`:
  the declarations, and the globals and functions of a linkage other than `internal` or
  `private`, or that an alias, an ifunc or `@llvm.used` names), the pointer arguments it may
  capture (whose `captures(...)` includes provenance, `Captures.escapes`), and whatever escaped
  at earlier calls.
  It can load any pointer stored in a block it holds, so the escaped set is closed under "holds a
  fragment of": a worklist over the bytes of every escaped block, at each step of the environment
  (the module may have stored new pointers into escaped memory since the last one). The flag is
  sticky: the environment may keep a pointer after the call. Pointers it is given only
  temporarily (`captures(none)` arguments) do not escape, but the pointers *stored in* their
  blocks do, since `captures` restricts only the argument itself (LangRef "Pointer Capture"):
  argument blocks are scanned without being escaped, and so are the blocks a live environment
  frame holds (`envHeldBlocks`, `Sem/Callback.lean`). The closure does not follow a copy the
  environment may not use for good (`Ptr.revokedFor`, `Byte.reachBlk?`): one whose pointer carries
  the root of a parameter that does not capture provenance (`captures(none)`, `captures(address…)`;
  a module function's or an environment frame's) once that activation has ended, or the root of a
  live environment frame, which holds the block anyway: the copy's permissions end at the return
  (`LangRef c46feed:3914-3917`). A copy of a live module activation's parameter is followed, and
  its block escapes for good: an over-approximation, since the environment may use it only until
  the activation ends. Nor does the closure follow a fragment into the null block.
  **Precision**: exact reachability in the memory at the time of each environment step, but for
  that over-approximation. A pointer hidden in an integer is not followed:
  `ptrtoint` escapes its block when it runs (`castVal`, `LangRef c46feed:13518`: it captures the
  provenance), `ptrtoaddr` captures only the address.
* **Havoc** (`Mem.envApply`). One environment answer (`chooseEnv`) is read per byte of every
  *candidate* block (`Mem.envCandidate`: live, not hidden by a `tail` call, not read-only, escaped
  or a scanned block: a pointer argument's, or one a live environment frame holds), in block and
  offset order (docs: semantics, "Environment answers and their positions"). An answer takes effect
  only on a block the callee may write (`Mem.envWritable`: an argument block under `argmem: write`,
  an escaped block, or one a live environment frame holds through a parameter that lets it write,
  under `other: write`). Answer `0` keeps the byte, so at the zero oracle the
  havoc writes nothing; answer `k + 1` decodes to a data byte with its poison mask, or
  to a fragment of a pointer into an escaped block or one a live environment frame holds
  (`Mem.envFrag`, `Byte.ofEnv`; `LangRef c46feed:3914-3932` lets a callee copy a pointer it does not
  capture, and `Mem.markEnvFrags` gives the copy the frames' roots): the environment cannot forge
  provenance (CompCert `ec_mem_inject`, Alive2 `memory.cpp:1117-1124`). Then one answer per
  candidate heap block decides whether the environment frees it, if it may write it and is not
  `nofree` (stack blocks of live frames are never freed).

`inaccessiblemem` covers no block the module can reach, so its writes have no effect here.
Where the running thread has an `errno` object (in a linked program the initial thread's, or a
spawned thread's own, `Addrs.errno`), `errnomem: write` lets the environment write that object, escaped or not, apart from
the havoc (`envErrnoEffect`, `Sem/Callback.lean`), and the havoc reads `other` alone
(`FnAttrs.forHavoc`). Where it has none (a module the link has not seen, a GPU launch), the havoc
treats `errno` as environment memory, which reaches the module only as an escaped block (a callback
argument, a pointer an external call returns), so `errnomem: write` lets it write escaped blocks,
like `other: write`. Which escaped block holds `errno` is not modelled, so a step whose writes only
that right allows is then `unsupported` (`errnoOnlyBlocks`, `checkEnvStep`); an environment that
writes nothing there stays defined.

**The number of answers a step reads depends neither on data values nor on the attributes**: one
per byte of each candidate block and one per candidate heap block (`havocPlan`), the candidates
being the live blocks, not hidden, not read-only and not a C++ exception object, that are escaped,
a pointer argument's, or held by a live environment frame (`Mem.envCandidate`, `StG.envScan`).
That set depends only on block metadata (sizes, liveness, escape flags) and on the blocks live
environment frames hold; `memory(...)`, `readonly` and `nofree` decide which answers take effect,
so two programs that differ only in inferred attributes read the environment at the same positions
at a step where their block metadata and the blocks their live environment frames hold agree (docs:
semantics, "Environment answers and their positions"). The attributes change the metadata and the
held blocks of later steps: `captures` which blocks escape and which a frame holds
(`Captures.escapes`, `heldArgs`), `memory(...)`, `readonly` and `nofree` which blocks the
environment may free.

**Laws** (pure, on the real `Mem`), for every environment answer; `envEffects_run` transfers them
to every run of the monadic `envEffects`. They are laws of **one environment step's memory
effect**, not of an external call: a call may take many steps, and between them the environment
may call back into the module (`Sem/Callback.lean`), whose code writes any memory it reaches
whatever the external's `memory(...)` says, and may allocate fresh environment blocks. Call-level
laws would need `nocallback` and a statement over the whole frame (`EnvFrame.step`, `callBig`):
* `escExt_envEscape` (`Mem.EscExt`): escape changes only escape flags, monotonically;
* `envEscape_subset`: the escaped set after escape is contained in any set `S` that contains the
  roots, the escaped blocks and the pointees of the scanned blocks, and is closed under stored
  fragments the escape follows (`EnvClosed`, which also asks for the module's static blocks; a
  copy the environment may not use for good is not followed, `Ptr.revokedFor`) — so a block
  outside such an `S` (a local whose address is stored only in other private memory, in copies the
  environment may no longer use, or nowhere) does not escape;
* `envApply_frame`: a block the callee may not write keeps its bytes and metadata;
* `envWritable_argmem`: under `memory(argmem: …)` alone, only argument blocks are writable (the
  blocks a live frame holds are written through `other`);
* `EnvClosed.envApply`: the havoc writes only fragments of escaped blocks and of the blocks live
  frames hold (`frags`), so `S` stays closed when it holds those;
* `EnvClosed.envCall`, `envCall_private`, `envCall_argmem`: `S` is an invariant of the step; a
  block outside it that is neither an argument nor held for writing keeps its bytes and metadata;
* `envCall_unreferenced`: a local whose address is stored nowhere, that is not captured and that no
  live frame holds stays unescaped and unreferenced, and keeps its bytes if it is not an argument
  (its metadata too; an argument may be freed). A `captures(none)` argument of a running external
  call is not such a local: the call's frame holds it at each of its steps (`envHold`);
* `envCall_held`: a local a live frame holds (`frags`) stays unescaped, but the havoc may store
  copies of its address; each copy the escape would follow is a fragment the step wrote, with no
  root, which `Mem.markEnvFrags` (`checkEnvStep`, `Sem/Callback.lean`) then gives the holding
  frames' roots;
* `envCall_unreachable`: once every stored copy of a local's address is one the environment may
  not use for good (the root of an environment frame, or of a module function's `captures(none)`
  parameter whose call has returned), a later step that does not hold it keeps it unescaped and
  unreachable, and keeps its bytes if it is not an argument: a `captures(none)` local keeps its
  bytes across the next external call not given it;
* `Byte.reachBlk?_frag_revoked`, `Byte.reachBlk?_ne_null`: the escape follows no copy the
  environment may not use for good, and no fragment into the null block.

That `Mem.markEnvFrags` roots every copy `envCall_held` describes inside its block is the law
`Mem.envCall_held_marked` (`Sem/EnvMarkLaws.lean`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H]

mutual
/-- The blocks the pointer leaves of a value point into (pointers with provenance only), and the
blocks of the pointer fragments a value of a byte type holds. -/
def Val.ptrBlocks : Val → List BlockId
  | .ptr (.val p) => [p.blk]
  | .byte bs => (Bytes.ptrs bs).map (·.blk)
  | .vec vs | .agg vs => Val.ptrBlocksList vs
  | _ => []
/-- `Val.ptrBlocks` of a list. -/
def Val.ptrBlocksList : List Val → List BlockId
  | [] => []
  | v :: vs => Val.ptrBlocks v ++ Val.ptrBlocksList vs
end

/-- The block a byte is a fragment of a pointer into. -/
def Byte.fragBlk? : Byte → Option BlockId
  | .frag p _ _ => some p.blk
  | .bits .. | .unspec => none

/-- The byte an environment answer decodes to (answer `k + 1`, so `k` here): even `k` is data
`k / 2` with poison mask `k / 512`; odd `k` is fragment `r % 8` of the pointer
`⟨r / 8 / 2⁶⁴, r / 8⟩` (`r = k / 2`), poison unless `esc` holds of that block (`Mem.envFrag`:
escaped, or held by a live environment frame). Total and onto data, poison, and the fragments of
the blocks `esc` holds of. Unknown code writes generic pointers: its fragments
are of space 0. -/
def Byte.ofEnv (esc : BlockId → Bool) (k : Nat) : Byte :=
  if k % 2 = 0 then .bits (BitVec.ofNat 8 (k / 2)) (BitVec.ofNat 8 (k / 512))
  else
    let r := k / 2
    let blk := r / 8 / 2 ^ 64
    if esc blk then .frag ⟨blk, BitVec.ofNat 64 (r / 8), []⟩ (Fin.ofNat 8 r) 0 else Byte.poison

/-- **Whether a stored copy of pointer `p` is one the environment may not use for good**: `p`
carries a root `arg fa _ none` whose activation `fa` is not a live activation of the module
(`live fa = false`; `StG.liveModAct`, `Sem/Callback.lean`). Such a root is a parameter's that does
not capture provenance (`Captures.keep`: `captures(none)`, `captures(address…)`), or an environment
frame's (`frameRootsOf`, `Mem.markEnvFrags`): "all access permissions are removed once the function
returns (or unwinds)" (`LangRef c46feed:3914-3917`), so through the copy the environment may access
nothing once `fa` has ended, and an ended activation never runs again (ids are never reused,
`St.nextAct`). A live environment frame's root counts too: the frame holds the block, which each
of its steps scans anyway (`envHeldBlocks`). A live module activation's root does not: the
environment may use the copy while it runs, and the escape over-approximates that use as one for
good. Nor does a `read` root (`captures(read_provenance)`), which still allows reads after the
return. -/
def Ptr.revokedFor (live : Nat → Bool) (p : Ptr) : Bool :=
  p.tags.any fun
    | .arg fa _ .none => !live fa
    | .arg _ _ .read | .arg _ _ .all | .inr .. | .env | .mask .. => false

/-- The block a stored byte lets the environment reach for good: a fragment's, unless the fragment
points into the null block (zero-sized and never accessible, `BlockMeta.null`), or its pointer is a
copy the environment may not use for good (`Ptr.revokedFor`), which the escape does not follow
(`Mem.closeFrom`). A root never leads elsewhere than the fragment's own block
(`Byte.fragBlk?_of_reachBlk?`): it only stops the escape, so a rooted null pointer reaches no block
(`Byte.reachBlk?_ne_null`). -/
def Byte.reachBlk? (live : Nat → Bool) : Byte → Option BlockId
  | .frag p _ _ => if p.blk == 0 || p.revokedFor live then none else some p.blk
  | .bits .. | .unspec => none

theorem Ptr.revokedFor_of_mem {live : Nat → Bool} {p : Ptr} {fa i : Nat}
    (hm : Root.arg fa i .none ∈ p.tags) (hl : live fa = false) : p.revokedFor live = true :=
  List.any_eq_true.mpr ⟨_, hm, by simp [hl]⟩

/-- The escape does not follow a copy the environment may not use for good (`Ptr.revokedFor`): a
copy of a `captures(none)` parameter's pointer once its activation has ended, or of a pointer an
environment frame held. -/
theorem Byte.reachBlk?_frag_revoked {live : Nat → Bool} {p : Ptr} {j : Fin 8} {as : AddrSpace}
    (h : p.revokedFor live = true) : (Byte.frag p j as).reachBlk? live = none := by
  simp [Byte.reachBlk?, h]

/-- No stored byte lets the environment reach the null block. -/
theorem Byte.reachBlk?_ne_null {live : Nat → Bool} :
    ∀ {x : Byte} {d : BlockId}, x.reachBlk? live = some d → d ≠ 0
  | .frag p _ _, d, h => by
    simp only [Byte.reachBlk?] at h
    split at h
    · cases h
    · rename_i hc
      cases h
      intro h0
      exact hc (by simp [h0])
  | .bits .., _, h => by simp [Byte.reachBlk?] at h
  | .unspec, _, h => by simp [Byte.reachBlk?] at h

theorem Byte.fragBlk?_of_reachBlk? {live : Nat → Bool} :
    ∀ {x : Byte} {d : BlockId}, x.reachBlk? live = some d → x.fragBlk? = some d
  | .frag p _ _, d, h => by
    simp only [Byte.reachBlk?] at h
    split at h
    · cases h
    · exact h
  | .bits .., _, h => by simp [Byte.reachBlk?] at h
  | .unspec, _, h => by simp [Byte.reachBlk?] at h

namespace Mem

/-- Escape every block a pointer leaf of `v` points into. -/
def escapeVal (m : Mem) (v : Val) : Mem := v.ptrBlocks.foldl Mem.escape m

/-! ## Escape -/

/-- The blocks that fragments among the bytes `[o, o + n)` of block `b` let the environment reach
for good (`Byte.reachBlk?`: not through a copy it may not use for good), prepended to `acc`. -/
def fragTargets (m : Mem) (live : Nat → Bool) (b : BlockId) :
    Nat → Nat → List BlockId → List BlockId
  | _, 0, acc => acc
  | o, n + 1, acc =>
    m.fragTargets live b (o + 1) n (((m.byteAt b o).reachBlk? live).toList ++ acc)

/-- Escape the blocks of `ts` that exist and have not escaped yet; also return them. -/
def escapeNew (m : Mem) : List BlockId → Mem × List BlockId
  | [] => (m, [])
  | c :: cs =>
    if (m.meta? c).isSome && !m.isEscaped c then
      let r := (m.escape c).escapeNew cs
      (r.1, c :: r.2)
    else m.escapeNew cs

/-- The size of block `b` (`0` if there is none). -/
def sizeOf (m : Mem) (b : BlockId) : Nat := ((m.meta? b).map (·.size)).getD 0

/-- Close the escaped set under stored fragments, from the worklist `work` of escaped blocks, except
through a copy the environment may not use for good (`Ptr.revokedFor`, `Byte.reachBlk?`).
Each block joins the worklist at most once after the initial list, so `work.length +
blocks.size + 1` steps suffice; running out of fuel is `unsupported`, never a silent stop. `lim`
is the interpreter-only budget of bytes to scan (`SemCfg.bulkLimit`, as for the eager libc
steps; `none` in the reference semantics): over it, `unsupported`. -/
def closeFrom (m : Mem) (live : Nat → Bool) : Option Nat → Nat → List BlockId → Except Outcome Mem
  | _, _, [] => .ok m
  | _, 0, _ :: _ => .error (.unsupported "escape analysis ran out of fuel")
  | lim, fuel + 1, c :: work =>
    if lim.any (· < m.sizeOf c) then
      .error (.unsupported "escape analysis: reachable memory too large for the interpreter")
    else
      let r := m.escapeNew (m.fragTargets live c 0 (m.sizeOf c) [])
      r.1.closeFrom live (lim.map (· - m.sizeOf c)) fuel (r.2 ++ work)

/-- The escaped blocks. -/
def escapedBlocks (m : Mem) : List BlockId := (List.range m.blocks.size).filter m.isEscaped

/-- The escape step of an environment frame (docs: calls, "Escape: what the environment can reach"):
the `roots` escape (the blocks the environment can name, `Addrs.named`, those of captured arguments,
and the caught exceptions' pointees), then everything reachable through stored pointers from an
escaped block or from a `scan` block (an argument block the callee may read without capturing it:
`captures(none)` restricts only the argument itself, not the pointers stored where it points; or a
block a live environment frame holds), except through a copy
the environment may not use for good (`Ptr.revokedFor`; `live`: the live module activations). -/
def envEscape (m : Mem) (live : Nat → Bool) (lim : Option Nat) (roots scan : List BlockId) :
    Except Outcome Mem :=
  let m₁ := roots.foldl Mem.escape m
  let work := m₁.escapedBlocks ++ scan
  m₁.closeFrom live lim (work.length + m₁.blocks.size + 1) work

/-! ## Havoc -/

/-- Whether `memory(...)` lets the havoc write escaped memory: `other`, or `errnomem`, since the
`errno` location is environment memory the module may have been handed (a callback argument), and
it is not a block of its own here. A write only `errnomem` allows is `unsupported` after the fact
(`errnoOnlyBlocks`, `Sem/Callback.lean`). Where the running thread has an `errno` object, the
step passes attributes without `errnomem` (`FnAttrs.forHavoc`), so this is `other` alone. -/
def _root_.LLVM2Lean.IR.MemEffects.othersWrite (e : MemEffects) : Bool :=
  e.other.writes || e.errnomem.writes

/-- Whether the environment may write block `b` (LangRef `memory`; docs: calls, "What an external
call does to memory"): a live block, not hidden by a `tail` call, not read-only, that is an argument
block (`args`) under `argmem: write`, or under `other: write` (or `errnomem: write`, `othersWrite`)
an escaped block or one a live environment frame holds through a parameter that lets it write
(`held`, `envHeldBlocks`): the environment reaches such a block through a pointer that is not an
argument of this call. -/
def envWritable (e : MemEffects) (args held : List BlockId) (m : Mem) (b : BlockId) : Bool :=
  match m.meta? b with
  | some k =>
    k.live == .alive && !k.hidden && !k.readOnly &&
      ((e.argmem.writes && args.contains b) || (e.othersWrite && (k.escaped || held.contains b)))
  | none => false

/-- Whether block `b` is a candidate for havoc whatever the attributes: a live block, not hidden,
not read-only, that is a scanned block (`cands`: a pointer argument's, or one a live environment
frame holds) or escaped. A C++ exception object (family
`exc`) is not: its header is the runtime's and only the runtime frees it, so the environment
frame havocs its thrown value apart (`envExcEffects`, `Sem/Callback.lean`). -/
def envCandidate (cands : List BlockId) (m : Mem) (b : BlockId) : Bool :=
  match m.meta? b with
  | some k => k.live == .alive && !k.hidden && !k.readOnly && k.kind != .heap .exc &&
    (cands.contains b || k.escaped)
  | none => false

/-- The candidate blocks with their sizes, in block order: one environment answer is read per
byte of each, whatever the attributes, so that two programs that differ only in (inferred)
attributes read the environment at the same positions at a step where their block metadata agree
(docs: semantics, "Environment answers and their positions"); the attributes decide which answers
take effect (`envApply`), and so the metadata of later steps (`captures` which blocks escape,
`memory(...)`, `readonly` and `nofree` which blocks the environment may free). -/
def havocPlan (cands : List BlockId) (m : Mem) : List (BlockId × Nat) :=
  (List.range m.blocks.size).filterMap fun b =>
    if m.envCandidate cands b then some (b, m.sizeOf b) else none

/-- Havoc block `b` from offset `o` with one answer per byte: `0` keeps the byte, `k + 1` writes
`Byte.ofEnv esc k`. -/
def havocBlock (esc : BlockId → Bool) (b : BlockId) : Mem → Nat → List Nat → Mem
  | m, _, [] => m
  | m, o, c :: cs =>
    havocBlock esc b (if c = 0 then m else m.writeBytes b o [Byte.ofEnv esc (c - 1)]) (o + 1) cs

/-- Havoc each listed block with its answers. -/
def havocAll (esc : BlockId → Bool) : Mem → List (BlockId × List Nat) → Mem
  | m, [] => m
  | m, (b, cs) :: rest => havocAll esc (havocBlock esc b m 0 cs) rest

/-- The heap blocks of a plan: those the environment may free. -/
def heapBlocks (m : Mem) (plan : List (BlockId × Nat)) : List BlockId :=
  (plan.map (·.1)).filter fun b => match (m.meta? b).map (·.kind) with
    | some (Kind.heap _) => true
    | _ => false

/-- Free the listed blocks whose answer is nonzero, unless `nofree`. -/
def envFrees (nofree : Bool) : Mem → List (BlockId × Nat) → Mem
  | m, [] => m
  | m, (b, c) :: rest => envFrees nofree (if nofree || c = 0 then m else m.setLive b .freed) rest

/-- Whether the environment may write a fragment of a pointer into block `b` (`Byte.ofEnv`): `b` has
escaped, or is one of `frags`, the blocks live environment frames hold (`StG.envFrags`,
`Sem/Callback.lean`). A callee may copy a pointer it does not capture to memory that outlives the
call; only accesses through the copy after the return are UB (`LangRef c46feed:3914-3932`). Such a
fragment gets the holding frames' roots after the step (`Mem.markEnvFrags`), which revoke it when
the first of them returns. -/
def envFrag (m : Mem) (frags : List BlockId) (b : BlockId) : Bool :=
  m.isEscaped b || frags.contains b

/-- The memory effect of one environment step after its escape step (docs: calls, "What an external
call does to memory"): `ans` (one list of byte answers per candidate block of `cands`) and `fs` (one
answer per candidate heap block) take effect on the blocks the callee may write (`envWritable`,
`args` its argument blocks, `held` those live frames hold for writing): havoc, then frees.
A fragment it writes points into an escaped block or one of `frags` (`envFrag`). -/
def envApply (a : FnAttrs) (args held frags cands : List BlockId) (m : Mem) (ans : List (List Nat))
    (fs : List Nat) : Mem :=
  let plan := m.havocPlan cands
  (m.havocAll (m.envFrag frags) (((plan.map (·.1)).zip ans).filter fun bx =>
      m.envWritable a.mem args held bx.1)).envFrees a.nofree
    (((m.heapBlocks plan).zip fs).filter fun bx => m.envWritable a.mem args held bx.1)

/-- Escape, then havoc: one environment step's memory effect, as a function of the answers. The
`scan` blocks (all pointer arguments' blocks, and those live frames hold) are also the havoc
candidates. The havoc may write fragments of the `frags` blocks beside the escaped ones
(`envFrag`), and the escape does not follow the copies the environment may not use for good
(`closeFrom`, `Ptr.revokedFor`). -/
def envCall (a : FnAttrs) (args held frags roots scan : List BlockId) (live : Nat → Bool)
    (lim : Option Nat) (m : Mem) (ans : List (List Nat)) (fs : List Nat) : Except Outcome Mem :=
  (m.envEscape live lim roots scan).map fun m₁ => m₁.envApply a args held frags scan ans fs

end Mem

/-! ## Laws -/

/-- Block metadata up to the escape flag: what escape does not change. -/
def BlockMeta.unesc (k : BlockMeta) : BlockMeta := { k with escaped := false }

theorem BlockMeta.eq_of_unesc {k k' : BlockMeta} (h : k.unesc = k'.unesc)
    (he : k.escaped = k'.escaped) : k = k' := by
  have e : ∀ k : BlockMeta, k = { k.unesc with escaped := k.escaped } := fun k => by cases k; rfl
  rw [e k, e k', h, he]

theorem BlockMeta.moduleLevel_unesc {k k' : BlockMeta} (h : k.unesc = k'.unesc) :
    k.moduleLevel = k'.moduleLevel := by
  have : k.kind = k'.kind := by
    have := congrArg (·.kind) h
    simpa [unesc] using this
  simp [moduleLevel, this]

theorem Byte.fragBlk?_ofEnv {esc : BlockId → Bool} {k d : Nat}
    (h : (Byte.ofEnv esc k).fragBlk? = some d) : esc d = true := by
  unfold Byte.ofEnv at h
  by_cases hk : k % 2 = 0
  · simp [hk, Byte.fragBlk?] at h
  · simp only [hk, ite_false] at h
    by_cases he : esc (k / 2 / 8 / 2 ^ 64) = true
    · simp only [he, ite_true, Byte.fragBlk?, Option.some.injEq] at h; exact h ▸ he
    · simp [he, Byte.fragBlk?, Byte.poison] at h

/-- An environment byte that is a fragment of a pointer into `d` is a fragment of a pointer with no
root: `Mem.markEnvFrags` gives it its roots after the step. -/
theorem Byte.ofEnv_frag {esc : BlockId → Bool} {k d : Nat}
    (h : (Byte.ofEnv esc k).fragBlk? = some d) : ∃ x j, Byte.ofEnv esc k = .frag ⟨d, x, []⟩ j 0 := by
  unfold Byte.ofEnv at h ⊢
  by_cases hk : k % 2 = 0
  · simp [hk, Byte.fragBlk?] at h
  · simp only [hk, ite_false] at h ⊢
    by_cases he : esc (k / 2 / 8 / 2 ^ 64) = true
    · simp only [he, ite_true, Byte.fragBlk?, Option.some.injEq] at h ⊢
      subst h; exact ⟨_, _, rfl⟩
    · simp [he, Byte.fragBlk?, Byte.poison] at h

/-- `S` over-approximates what the environment can reach in `m` (docs: calls, "What an external call
does to memory"): it contains the escaped blocks and the module's static blocks (a superset of those
it can name), and every block a fragment stored in an `S`-block points into, unless the fragment's
pointer is a copy the environment may not use for good (`Byte.reachBlk?`, `Ptr.revokedFor`; `live`:
the live module activations), which the escape does not follow, or points into the null block. A
block outside such an `S` is private to the module. With `live = fun _ => true` every stored
fragment but the null block's counts. -/
structure EnvClosed (S : BlockId → Prop) (live : Nat → Bool) (m : Mem) : Prop where
  escaped : ∀ c, m.isEscaped c = true → S c
  module : ∀ c k, m.meta? c = some k → k.moduleLevel = true → S c
  closed : ∀ c, S c → ∀ o d, (m.byteAt c o).reachBlk? live = some d → S d

namespace Mem

theorem byteAt_of_contents {m m' : Mem} (h : m'.contents = m.contents) (b : BlockId) (o : Nat) :
    m'.byteAt b o = m.byteAt b o := by simp [byteAt, h]

/-! ### Escape changes escape flags only -/

/-- What escape keeps: contents, frames, the number of blocks, metadata up to the flag; and the
flag only grows. -/
structure EscExt (m m' : Mem) : Prop where
  contents : m'.contents = m.contents
  frames : m'.frames = m.frames
  size : m'.blocks.size = m.blocks.size
  unesc : ∀ c, (m'.meta? c).map BlockMeta.unesc = (m.meta? c).map BlockMeta.unesc
  mono : ∀ c, m.isEscaped c = true → m'.isEscaped c = true

theorem EscExt.refl (m : Mem) : EscExt m m := ⟨rfl, rfl, rfl, fun _ => rfl, fun _ h => h⟩

theorem EscExt.trans {m₁ m₂ m₃ : Mem} (h₁ : EscExt m₁ m₂) (h₂ : EscExt m₂ m₃) : EscExt m₁ m₃ :=
  ⟨h₂.contents.trans h₁.contents, h₂.frames.trans h₁.frames, h₂.size.trans h₁.size,
   fun c => (h₂.unesc c).trans (h₁.unesc c), fun c h => h₂.mono c (h₁.mono c h)⟩

theorem EscExt.byteAt {m m' : Mem} (h : EscExt m m') (b : BlockId) (o : Nat) :
    m'.byteAt b o = m.byteAt b o := byteAt_of_contents h.contents b o

/-- Kinds, hence module membership, are kept. -/
theorem EscExt.module {m m' : Mem} (h : EscExt m m') {c : BlockId} {k' : BlockMeta}
    (hk : m'.meta? c = some k') : ∃ k, m.meta? c = some k ∧ k.moduleLevel = k'.moduleLevel := by
  have := h.unesc c
  rw [hk] at this
  cases hm : m.meta? c with
  | none => rw [hm] at this; cases this
  | some k =>
    rw [hm] at this
    exact ⟨k, rfl, (BlockMeta.moduleLevel_unesc (Option.some.inj this)).symm⟩

/-- A block whose flag did not change has the same metadata. -/
theorem EscExt.meta?_eq {m m' : Mem} (h : EscExt m m') {c : BlockId}
    (he : m'.isEscaped c = m.isEscaped c) : m'.meta? c = m.meta? c := by
  have hu := h.unesc c
  unfold isEscaped at he
  cases h1 : m'.meta? c <;> cases h2 : m.meta? c <;>
    simp only [h1, h2, Option.map_none, Option.map_some, Option.getD_some, reduceCtorEq,
      Option.some.injEq] at hu he ⊢
  exact BlockMeta.eq_of_unesc hu he

theorem escExt_escape (m : Mem) (b : BlockId) : EscExt m (m.escape b) where
  contents := rfl
  frames := rfl
  size := size_modifyMeta ..
  unesc c := by
    simp only [escape, meta?_modifyMeta]
    split
    · cases m.meta? c <;> simp [BlockMeta.unesc]
    · rfl
  mono c h := by
    simp only [isEscaped, escape, meta?_modifyMeta] at h ⊢
    split
    · cases hm : m.meta? c <;> simp [hm] at h ⊢
    · exact h

theorem isEscaped_escape {m : Mem} {b c : BlockId} (h : (m.escape b).isEscaped c = true) :
    m.isEscaped c = true ∨ c = b := by
  simp only [isEscaped, escape, meta?_modifyMeta] at h ⊢
  split at h
  · rename_i hbc; exact .inr hbc.symm
  · exact .inl h

theorem escExt_foldl_escape (m : Mem) (l : List BlockId) : EscExt m (l.foldl Mem.escape m) := by
  induction l generalizing m with
  | nil => exact EscExt.refl m
  | cons b l ih => exact (escExt_escape m b).trans (ih _)

theorem isEscaped_foldl_escape {m : Mem} {l : List BlockId} {c : BlockId}
    (h : (l.foldl Mem.escape m).isEscaped c = true) : m.isEscaped c = true ∨ c ∈ l := by
  induction l generalizing m with
  | nil => exact .inl h
  | cons b l ih =>
    rcases ih h with h | h
    · rcases isEscaped_escape h with h | h
      · exact .inl h
      · exact .inr (h ▸ List.mem_cons_self ..)
    · exact .inr (List.mem_cons_of_mem _ h)

theorem escExt_escapeNew (m : Mem) (ts : List BlockId) : EscExt m (m.escapeNew ts).1 := by
  induction ts generalizing m with
  | nil => exact EscExt.refl m
  | cons c cs ih =>
    simp only [escapeNew]
    split
    · exact (escExt_escape m c).trans (ih _)
    · exact ih m

theorem isEscaped_escapeNew {m : Mem} {ts : List BlockId} {c : BlockId}
    (h : (m.escapeNew ts).1.isEscaped c = true) : m.isEscaped c = true ∨ c ∈ ts := by
  induction ts generalizing m with
  | nil => exact .inl h
  | cons b l ih =>
    simp only [escapeNew] at h
    split at h
    · rcases ih h with h | h
      · rcases isEscaped_escape h with h | h
        · exact .inl h
        · exact .inr (h ▸ List.mem_cons_self ..)
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases ih h with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_escapeNew {m : Mem} {ts : List BlockId} {c : BlockId}
    (h : c ∈ (m.escapeNew ts).2) : c ∈ ts := by
  induction ts generalizing m with
  | nil => exact h
  | cons b l ih =>
    simp only [escapeNew] at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · exact h ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_of_mem _ (ih h)

theorem mem_fragTargets {m : Mem} {live : Nat → Bool} {b : BlockId} {o n : Nat}
    {acc : List BlockId} {c : BlockId} (h : c ∈ m.fragTargets live b o n acc) :
    c ∈ acc ∨ ∃ o', (m.byteAt b o').reachBlk? live = some c := by
  induction n generalizing o acc with
  | zero => exact .inl h
  | succ n ih =>
    rcases ih h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact .inr ⟨o, by
          cases hb : (m.byteAt b o).reachBlk? live with
          | none => rw [hb] at h; cases h
          | some d =>
            rw [hb] at h; simp at h; subst h; rfl⟩
      · exact .inl h
    · exact .inr h

theorem escExt_closeFrom {live : Nat → Bool} :
    ∀ (fuel : Nat) {lim : Option Nat} {m m' : Mem} {work : List BlockId},
    m.closeFrom live lim fuel work = .ok m' → EscExt m m'
  | _, _, m, m', [], h => by simp only [closeFrom] at h; cases h; exact EscExt.refl m
  | 0, _, _, _, _ :: _, h => by cases h
  | fuel + 1, _, m, m', c :: work, h => by
    simp only [closeFrom] at h
    split at h
    · cases h
    · exact (escExt_escapeNew m _).trans (escExt_closeFrom fuel h)

/-- The worklist closure stays inside any `S` that contains the escaped blocks and the pointees
of the worklist, and is closed under the stored fragments it follows (`Byte.reachBlk?`). -/
theorem closeFrom_subset {S : BlockId → Prop} {live : Nat → Bool} :
    ∀ (fuel : Nat) {lim : Option Nat} {m m' : Mem} {work : List BlockId},
    (∀ c, m.isEscaped c = true → S c) →
    (∀ c ∈ work, ∀ o d, (m.byteAt c o).reachBlk? live = some d → S d) →
    (∀ c, S c → ∀ o d, (m.byteAt c o).reachBlk? live = some d → S d) →
    m.closeFrom live lim fuel work = .ok m' → ∀ c, m'.isEscaped c = true → S c
  | _, _, m, m', [], hE, _, _, h => by simp only [closeFrom] at h; cases h; exact hE
  | 0, _, _, _, _ :: _, _, _, _, h => by cases h
  | fuel + 1, _, m, m', c :: work, hE, hW, hC, h => by
    simp only [closeFrom] at h
    split at h
    · cases h
    · have hT : ∀ d ∈ m.fragTargets live c 0 (m.sizeOf c) [], S d := fun d hd => by
        rcases mem_fragTargets hd with hd | ⟨o, ho⟩
        · cases hd
        · exact hW c (List.mem_cons_self ..) o d ho
      have hX := escExt_escapeNew m (m.fragTargets live c 0 (m.sizeOf c) [])
      refine closeFrom_subset fuel ?_ ?_ ?_ h
      · intro d hd
        rcases isEscaped_escapeNew hd with hd | hd
        · exact hE d hd
        · exact hT d hd
      · intro d hd o e he
        rw [hX.byteAt] at he
        rcases List.mem_append.mp hd with hd | hd
        · exact hC d (hT d (mem_escapeNew hd)) o e he
        · exact hW d (List.mem_cons_of_mem _ hd) o e he
      · intro d hd o e he
        rw [hX.byteAt] at he
        exact hC d hd o e he

theorem escExt_envEscape {m m' : Mem} {roots scan : List BlockId} {live : Nat → Bool}
    {lim : Option Nat}
    (h : m.envEscape live lim roots scan = .ok m') : EscExt m m' :=
  (escExt_foldl_escape m _).trans (escExt_closeFrom _ h)

theorem mem_escapedBlocks {m : Mem} {c : BlockId} (h : c ∈ m.escapedBlocks) :
    m.isEscaped c = true := (List.mem_filter.mp h).2

/-- The pointees of the blocks of `scan` are in `S`, but those of copies the
environment may not use for good (`Byte.reachBlk?`), which the escape does not follow. -/
def PointeesIn (S : BlockId → Prop) (live : Nat → Bool) (m : Mem) (scan : List BlockId) : Prop :=
  ∀ c ∈ scan, ∀ o d, (m.byteAt c o).reachBlk? live = some d → S d

/-- **Escape stays inside any closed over-approximation** containing the roots and the pointees
of the scanned blocks. -/
theorem envEscape_subset {S : BlockId → Prop} {m m' : Mem} {roots scan : List BlockId}
    {live : Nat → Bool} {lim : Option Nat}
    (hS : EnvClosed S live m) (hr : ∀ r ∈ roots, S r) (hs : PointeesIn S live m scan)
    (h : m.envEscape live lim roots scan = .ok m') : ∀ c, m'.isEscaped c = true → S c := by
  have hX := escExt_foldl_escape m roots
  have hE : ∀ c, (roots.foldl Mem.escape m).isEscaped c = true → S c := by
    intro c hc
    rcases isEscaped_foldl_escape hc with hc | hc
    · exact hS.escaped c hc
    · exact hr c hc
  refine closeFrom_subset _ hE ?_ ?_ h
  · intro c hc o d hd
    rw [hX.byteAt] at hd
    rcases List.mem_append.mp hc with hc | hc
    · exact hS.closed c (hE c (mem_escapedBlocks hc)) o d hd
    · exact hs c hc o d hd
  · intro c hc o d hd
    rw [hX.byteAt] at hd
    exact hS.closed c hc o d hd

theorem _root_.LLVM2Lean.IR.EnvClosed.of_escExt {S : BlockId → Prop} {live : Nat → Bool} {m m' : Mem}
    (hS : EnvClosed S live m) (hX : EscExt m m') (hE : ∀ c, m'.isEscaped c = true → S c) :
    EnvClosed S live m' where
  escaped := hE
  module c k hk hm := by
    obtain ⟨k₀, hk₀, he⟩ := hX.module hk
    exact hS.module c k₀ hk₀ (he.trans hm)
  closed c hc o d hd := by
    rw [hX.byteAt] at hd
    exact hS.closed c hc o d hd

/-! ### Havoc writes only the writable set, and only fragments of escaped or frame-held blocks -/

/-- What havoc keeps: metadata and frames; and each byte is the old one or an environment byte. -/
theorem havocBlock_blocks (esc : BlockId → Bool) (b : BlockId) :
    ∀ (m : Mem) (o : Nat) (cs : List Nat),
      (havocBlock esc b m o cs).blocks = m.blocks ∧ (havocBlock esc b m o cs).frames = m.frames
  | m, _, [] => ⟨rfl, rfl⟩
  | m, o, c :: cs => by
    simp only [havocBlock]
    obtain ⟨h1, h2⟩ := havocBlock_blocks esc b
      (if c = 0 then m else m.writeBytes b o [Byte.ofEnv esc (c - 1)]) (o + 1) cs
    rw [h1, h2]
    split <;> exact ⟨rfl, rfl⟩

theorem havocBlock_byteAt_ne (esc : BlockId → Bool) {b c : BlockId} (hc : c ≠ b) (o' : Nat) :
    ∀ (m : Mem) (o : Nat) (cs : List Nat), (havocBlock esc b m o cs).byteAt c o' = m.byteAt c o'
  | m, _, [] => rfl
  | m, o, d :: cs => by
    simp only [havocBlock]
    rw [havocBlock_byteAt_ne esc hc o']
    split
    · rfl
    · rw [byteAt_writeBytes, dite_eq_right_iff.mpr (fun h => absurd h.1.symm hc)]

theorem havocBlock_byteAt (esc : BlockId → Bool) (b c : BlockId) (o' : Nat) :
    ∀ (m : Mem) (o : Nat) (cs : List Nat),
      (havocBlock esc b m o cs).byteAt c o' = m.byteAt c o' ∨
        ∃ k, (havocBlock esc b m o cs).byteAt c o' = Byte.ofEnv esc k
  | m, _, [] => .inl rfl
  | m, o, d :: cs => by
    simp only [havocBlock]
    rcases havocBlock_byteAt esc b c o' _ (o + 1) cs with h | h
    · rw [h]
      split
      · exact .inl rfl
      · rw [byteAt_writeBytes]
        split
        · rename_i hr
          exact .inr ⟨d - 1, by simp⟩
        · exact .inl rfl
    · exact .inr h

theorem havocAll_blocks (esc : BlockId → Bool) :
    ∀ (m : Mem) (l : List (BlockId × List Nat)),
      (havocAll esc m l).blocks = m.blocks ∧ (havocAll esc m l).frames = m.frames
  | m, [] => ⟨rfl, rfl⟩
  | m, (b, cs) :: rest => by
    simp only [havocAll]
    obtain ⟨h1, h2⟩ := havocAll_blocks esc (havocBlock esc b m 0 cs) rest
    obtain ⟨h3, h4⟩ := havocBlock_blocks esc b m 0 cs
    exact ⟨h1.trans h3, h2.trans h4⟩

theorem havocAll_byteAt_not_mem (esc : BlockId → Bool) {c : BlockId} (o' : Nat) :
    ∀ (m : Mem) (l : List (BlockId × List Nat)), c ∉ l.map (·.1) →
      (havocAll esc m l).byteAt c o' = m.byteAt c o'
  | m, [], _ => rfl
  | m, (b, cs) :: rest, hc => by
    simp only [havocAll]
    simp only [List.map_cons, List.mem_cons, not_or] at hc
    rw [havocAll_byteAt_not_mem esc o' _ rest hc.2, havocBlock_byteAt_ne esc hc.1]

theorem havocAll_byteAt (esc : BlockId → Bool) (c : BlockId) (o' : Nat) :
    ∀ (m : Mem) (l : List (BlockId × List Nat)),
      (havocAll esc m l).byteAt c o' = m.byteAt c o' ∨
        ∃ k, (havocAll esc m l).byteAt c o' = Byte.ofEnv esc k
  | m, [] => .inl rfl
  | m, (b, cs) :: rest => by
    simp only [havocAll]
    rcases havocAll_byteAt esc c o' _ rest with h | h
    · rw [h]; exact havocBlock_byteAt esc b c o' m 0 cs
    · exact .inr h

theorem envFrees_contents (nofree : Bool) :
    ∀ (m : Mem) (l : List (BlockId × Nat)), (envFrees nofree m l).contents = m.contents
  | m, [] => rfl
  | m, (b, c) :: rest => by
    simp only [envFrees]
    rw [envFrees_contents nofree _ rest]
    split <;> rfl

theorem envFrees_frames (nofree : Bool) :
    ∀ (m : Mem) (l : List (BlockId × Nat)), (envFrees nofree m l).frames = m.frames
  | m, [] => rfl
  | m, (b, c) :: rest => by
    simp only [envFrees]
    rw [envFrees_frames nofree _ rest]
    split <;> rfl

theorem envFrees_meta?_not_mem (nofree : Bool) {c : BlockId} :
    ∀ (m : Mem) (l : List (BlockId × Nat)), c ∉ l.map (·.1) →
      (envFrees nofree m l).meta? c = m.meta? c
  | m, [], _ => rfl
  | m, (b, d) :: rest, hc => by
    simp only [envFrees]
    simp only [List.map_cons, List.mem_cons, not_or] at hc
    rw [envFrees_meta?_not_mem nofree _ rest hc.2]
    split
    · rfl
    · exact meta?_modifyMeta_ne m _ (Ne.symm hc.1)

/-- Frees change liveness only. -/
theorem envFrees_meta? (nofree : Bool) (c : BlockId) :
    ∀ (m : Mem) (l : List (BlockId × Nat)),
      ((envFrees nofree m l).meta? c).map (fun k => (k.kind, k.escaped)) =
        (m.meta? c).map (fun k => (k.kind, k.escaped))
  | m, [] => rfl
  | m, (b, d) :: rest => by
    simp only [envFrees]
    rw [envFrees_meta? nofree c _ rest]
    split
    · rfl
    · simp only [setLive, meta?_modifyMeta]
      split
      · cases m.meta? c <;> rfl
      · rfl

theorem envFrees_size (nofree : Bool) :
    ∀ (m : Mem) (l : List (BlockId × Nat)), (envFrees nofree m l).blocks.size = m.blocks.size
  | m, [] => rfl
  | m, (b, c) :: rest => by
    simp only [envFrees]
    rw [envFrees_size nofree _ rest]
    split
    · rfl
    · exact size_modifyMeta ..

/-- **Frame law of the havoc**: a block the callee may not write keeps its bytes and metadata. -/
theorem envApply_frame {a : FnAttrs} {args held frags cands : List BlockId} {m : Mem} {b : BlockId}
    (ans : List (List Nat)) (fs : List Nat) (h : m.envWritable a.mem args held b = false) :
    (∀ o, (m.envApply a args held frags cands ans fs).byteAt b o = m.byteAt b o) ∧
      (m.envApply a args held frags cands ans fs).meta? b = m.meta? b := by
  have hnot : ∀ {β} (l : List (BlockId × β)),
      b ∉ (l.filter fun bx => m.envWritable a.mem args held bx.1).map (·.1) := fun l hb => by
    obtain ⟨⟨x, y⟩, hx, rfl⟩ := List.mem_map.mp hb
    have := (List.mem_filter.mp hx).2
    rw [h] at this; cases this
  refine ⟨fun o => ?_, ?_⟩
  · simp only [envApply]
    rw [byteAt_of_contents (envFrees_contents ..), havocAll_byteAt_not_mem _ _ _ _ (hnot _)]
  · simp only [envApply]
    rw [envFrees_meta?_not_mem _ _ _ (hnot _)]
    simp only [meta?, (havocAll_blocks ..).1]

/-- Under `memory(argmem: …)` with no `other`/`errnomem` writes, only argument blocks are
writable. -/
theorem envWritable_argmem {e : MemEffects} {args held : List BlockId} {m : Mem} {b : BlockId}
    (ho : e.othersWrite = false) (h : m.envWritable e args held b = true) : b ∈ args := by
  simp only [envWritable] at h
  split at h
  · simp only [ho, Bool.false_and, Bool.or_false, Bool.and_eq_true] at h
    exact List.contains_iff_mem.mp h.2.2
  · cases h

/-- Havoc keeps every block's kind and escape flag. -/
theorem envApply_kindEsc (a : FnAttrs) (args held frags cands : List BlockId) {m : Mem}
    (ans : List (List Nat)) (fs : List Nat) (c : BlockId) :
    ((m.envApply a args held frags cands ans fs).meta? c).map (fun k => (k.kind, k.escaped)) =
      (m.meta? c).map (fun k => (k.kind, k.escaped)) := by
  simp only [Mem.envApply]
  rw [envFrees_meta?]
  simp only [meta?, (havocAll_blocks ..).1]

theorem isEscaped_envApply (a : FnAttrs) (args held frags cands : List BlockId) {m : Mem}
    (ans : List (List Nat)) (fs : List Nat) (c : BlockId) :
    (m.envApply a args held frags cands ans fs).isEscaped c = m.isEscaped c := by
  have := congrArg (Option.map Prod.snd)
    (envApply_kindEsc a args held frags cands (m := m) ans fs c)
  simp only [Option.map_map] at this
  exact congrArg (Option.getD · false) this

theorem moduleLevel_envApply {a : FnAttrs} {args held frags cands : List BlockId} {m : Mem}
    {ans : List (List Nat)} {fs : List Nat} {c : BlockId} {k : BlockMeta}
    (hk : (m.envApply a args held frags cands ans fs).meta? c = some k) :
    ∃ k₀, m.meta? c = some k₀ ∧ k₀.moduleLevel = k.moduleLevel := by
  have := envApply_kindEsc a args held frags cands (m := m) ans fs c
  rw [hk] at this
  cases hk₀ : m.meta? c with
  | none => rw [hk₀] at this; cases this
  | some k₀ =>
    rw [hk₀] at this
    have hkind : k.kind = k₀.kind := congrArg Prod.fst (Option.some.inj this)
    exact ⟨k₀, rfl, by simp [BlockMeta.moduleLevel, hkind]⟩

/-- Havoc keeps the escape flags, the module's blocks, and closedness when `S` holds `frags`: the
environment writes only fragments of escaped blocks and of `frags` (`envFrag`), with no root. -/
theorem _root_.LLVM2Lean.IR.EnvClosed.envApply {S : BlockId → Prop} {live : Nat → Bool} {m : Mem}
    (hS : EnvClosed S live m)
    (a : FnAttrs) (args held frags cands : List BlockId) (ans : List (List Nat)) (fs : List Nat)
    (hf : ∀ c ∈ frags, S c) :
    EnvClosed S live (m.envApply a args held frags cands ans fs) ∧
      ∀ c, (m.envApply a args held frags cands ans fs).isEscaped c = m.isEscaped c := by
  have hesc := isEscaped_envApply a args held frags cands ans fs (m := m)
  refine ⟨⟨fun c hc => hS.escaped c ((hesc c).symm ▸ hc), fun c k hk hm => ?_, ?_⟩, hesc⟩
  · obtain ⟨k₀, hk₀, he⟩ := moduleLevel_envApply hk
    exact hS.module c k₀ hk₀ (he.trans hm)
  · intro c hc o d hd
    simp only [Mem.envApply] at hd
    rw [byteAt_of_contents (envFrees_contents ..)] at hd
    rcases havocAll_byteAt (m.envFrag frags) c o m _ with h | ⟨k, h⟩
    · rw [h] at hd; exact hS.closed c hc o d hd
    · rw [h] at hd
      have he := Byte.fragBlk?_ofEnv (Byte.fragBlk?_of_reachBlk? hd)
      simp only [envFrag, Bool.or_eq_true] at he
      rcases he with he | he
      · exact hS.escaped d he
      · exact hf d (List.contains_iff_mem.mp he)

/-! ### The external call's laws -/

theorem envCall_eq_ok {a : FnAttrs} {args held frags roots scan : List BlockId} {live : Nat → Bool}
    {lim : Option Nat}
    {m m' : Mem} {ans : List (List Nat)} {fs : List Nat}
    (h : m.envCall a args held frags roots scan live lim ans fs = .ok m') :
    ∃ m₁, m.envEscape live lim roots scan = .ok m₁ ∧
      m' = m₁.envApply a args held frags scan ans fs := by
  simp only [envCall] at h
  cases he : m.envEscape live lim roots scan with
  | error e => rw [he] at h; cases h
  | ok m₁ => rw [he] at h; cases h; exact ⟨m₁, rfl, rfl⟩

/-- **The environment's reach is an invariant**: if `S` over-approximates it before an external
call whose escaping roots and held blocks (`frags`) are in `S`, it still does after, for every
environment answer. -/
theorem _root_.LLVM2Lean.IR.EnvClosed.envCall {S : BlockId → Prop} {m m' : Mem} {a : FnAttrs}
    {args held frags roots scan : List BlockId} {live : Nat → Bool} {lim : Option Nat}
    {ans : List (List Nat)} {fs : List Nat}
    (hS : EnvClosed S live m) (hr : ∀ r ∈ roots, S r) (hs : PointeesIn S live m scan)
    (hf : ∀ c ∈ frags, S c)
    (h : m.envCall a args held frags roots scan live lim ans fs = .ok m') :
    EnvClosed S live m' := by
  obtain ⟨m₁, h₁, rfl⟩ := envCall_eq_ok h
  exact (hS.of_escExt (escExt_envEscape h₁) (envEscape_subset hS hr hs h₁)).envApply a args held
    frags scan ans fs hf |>.1

/-- **A private block survives an environment step** (docs: calls, "What an external call does to
memory"): a block outside an over-approximation `S` of the environment's reach that is neither an
argument nor held for writing by a live frame keeps its bytes and metadata — in particular it stays
unescaped — for every environment answer, whatever the callee's `memory(...)`. A whole external call
is many steps with callbacks between them (module doc). -/
theorem envCall_private {S : BlockId → Prop} {m m' : Mem} {a : FnAttrs}
    {args held frags roots scan : List BlockId} {live : Nat → Bool} {lim : Option Nat}
    {ans : List (List Nat)} {fs : List Nat}
    {b : BlockId} (hS : EnvClosed S live m) (hr : ∀ r ∈ roots, S r)
    (hs : PointeesIn S live m scan)
    (hb : ¬ S b) (ha : b ∉ args) (hh : b ∉ held)
    (h : m.envCall a args held frags roots scan live lim ans fs = .ok m') :
    (∀ o, m'.byteAt b o = m.byteAt b o) ∧ m'.meta? b = m.meta? b := by
  obtain ⟨m₁, h₁, rfl⟩ := envCall_eq_ok h
  have hX := escExt_envEscape h₁
  have he₁ : m₁.isEscaped b = false := by
    cases hc : m₁.isEscaped b
    · rfl
    · exact absurd (envEscape_subset hS hr hs h₁ b hc) hb
  have he : m.isEscaped b = false := by
    cases hc : m.isEscaped b
    · rfl
    · exact absurd (hS.escaped b hc) hb
  have hw : m₁.envWritable a.mem args held b = false := by
    simp only [envWritable]
    split
    · rename_i k hk
      have hke : k.escaped = false := by simpa [isEscaped, hk] using he₁
      simp [hke, ha, hh]
    · rfl
  obtain ⟨hbytes, hmeta⟩ := envApply_frame ans fs hw
  exact ⟨fun o => (hbytes o).trans (hX.byteAt b o), hmeta.trans (hX.meta?_eq (he₁.trans he.symm))⟩

/-- Under `memory(argmem: …)` with no `other`/`errnomem` writes, a block that is not an argument
keeps its bytes, escaped or not. -/
theorem envCall_argmem {m m' : Mem} {a : FnAttrs} {args held frags roots scan : List BlockId}
    {live : Nat → Bool}
    {lim : Option Nat} {ans : List (List Nat)} {fs : List Nat} {b : BlockId}
    (ho : a.mem.othersWrite = false) (ha : b ∉ args)
    (h : m.envCall a args held frags roots scan live lim ans fs = .ok m') :
    ∀ o, m'.byteAt b o = m.byteAt b o := by
  obtain ⟨m₁, h₁, rfl⟩ := envCall_eq_ok h
  have hw : m₁.envWritable a.mem args held b = false := by
    cases hc : m₁.envWritable a.mem args held b
    · rfl
    · exact absurd (envWritable_argmem ho hc) ha
  intro o
  exact ((envApply_frame ans fs hw).1 o).trans ((escExt_envEscape h₁).byteAt b o)

/-! ### A local whose address is stored nowhere, or only in copies the escape does not follow -/

/-- The simplest over-approximation of the environment's reach: every block but `b`, when `b` has
not escaped, is not the module's, and no stored fragment the escape follows points into it (a local
whose address was never stored, or only in copies the environment may not use for
good, `Ptr.revokedFor`). -/
theorem _root_.LLVM2Lean.IR.EnvClosed.of_unreferenced {live : Nat → Bool} {m : Mem} {b : BlockId}
    (he : m.isEscaped b = false) (hm : ∀ k, m.meta? b = some k → k.moduleLevel = false)
    (hf : ∀ c o, (m.byteAt c o).reachBlk? live ≠ some b) : EnvClosed (· ≠ b) live m where
  escaped c hc h := by subst h; rw [he] at hc; cases hc
  module c k hk hkm h := by subst h; rw [hm k hk] at hkm; cases hkm
  closed c _ o d hd h := by subst h; exact hf c o hd

/-- The escape step does not escape such a local when it is no root. -/
theorem envEscape_unreached {m m₁ : Mem} {roots scan : List BlockId} {live : Nat → Bool}
    {lim : Option Nat} {b : BlockId}
    (he : m.isEscaped b = false) (hm : ∀ k, m.meta? b = some k → k.moduleLevel = false)
    (hf : ∀ c o, (m.byteAt c o).reachBlk? live ≠ some b) (hr : b ∉ roots)
    (h : m.envEscape live lim roots scan = .ok m₁) : m₁.isEscaped b = false := by
  cases hc : m₁.isEscaped b
  · rfl
  · exact absurd rfl (envEscape_subset (EnvClosed.of_unreferenced he hm hf)
      (fun r hr' hrb => hr (hrb ▸ hr')) (fun c _ o d hd hdb => hf c o (hdb ▸ hd)) h b hc)

/-- Each byte after an environment step is the one before, or an environment byte decoded against
the blocks escaped after the escape step and `frags` (`Mem.envFrag`). -/
theorem envCall_byteAt {m m' : Mem} {a : FnAttrs} {args held frags roots scan : List BlockId}
    {live : Nat → Bool} {lim : Option Nat} {ans : List (List Nat)} {fs : List Nat}
    (h : m.envCall a args held frags roots scan live lim ans fs = .ok m') (c : BlockId) (o : Nat) :
    m'.byteAt c o = m.byteAt c o ∨
      ∃ m₁ k, m.envEscape live lim roots scan = .ok m₁ ∧
        m'.byteAt c o = Byte.ofEnv (m₁.envFrag frags) k := by
  obtain ⟨m₁, h₁, rfl⟩ := envCall_eq_ok h
  simp only [envApply]
  rw [byteAt_of_contents (envFrees_contents ..)]
  rcases havocAll_byteAt (m₁.envFrag frags) c o m₁ _ with h' | ⟨k, h'⟩
  · exact .inl (h'.trans ((escExt_envEscape h₁).byteAt c o))
  · exact .inr ⟨m₁, k, h₁, h'⟩

/-- A step in which `b` stays unescaped and no live frame holds it writes no fragment of `b`: each
fragment of `b` after it is the byte that was there before. -/
theorem envCall_fragOf {m m' : Mem} {a : FnAttrs} {args held frags roots scan : List BlockId}
    {live : Nat → Bool} {lim : Option Nat} {ans : List (List Nat)} {fs : List Nat} {b : BlockId}
    (hb : ∀ m₁, m.envEscape live lim roots scan = .ok m₁ → m₁.isEscaped b = false)
    (hg : b ∉ frags) (h : m.envCall a args held frags roots scan live lim ans fs = .ok m') :
    ∀ c o, (m'.byteAt c o).fragBlk? = some b → m'.byteAt c o = m.byteAt c o := by
  intro c o hc
  rcases envCall_byteAt h c o with h' | ⟨m₁, k, h₁, h'⟩
  · exact h'
  · rw [h'] at hc
    have := Byte.fragBlk?_ofEnv hc
    simp only [envFrag, Bool.or_eq_true] at this
    rcases this with this | this
    · rw [hb m₁ h₁] at this; cases this
    · exact absurd (List.contains_iff_mem.mp this) hg

/-- **A local the environment cannot reach**: one that has not escaped, is not the module's, and whose
stored copies are all ones the environment may not use for good (`Byte.reachBlk?`; no copy at all
is `envCall_unreferenced`), across a step that does not capture it (`b ∉ roots`) and in which no
live frame holds it (`b ∉ frags`), stays so, and if it is neither an argument nor held for writing by
a live frame its bytes and metadata are kept too (an argument may be freed) — for every environment
answer and whatever the callee's `memory(...)`. This is the next step after a frame that held it
has returned: the copies of the local that frame's havoc stored carry the frame's root
(`envCall_held`, `Mem.markEnvFrags`), and the environment may not use them any more
(`LangRef c46feed:3914-3917`), so the escape does not follow them. So is every step after a module
function that stored the local's address through a parameter that does not capture provenance
has returned (`Ptr.revokedFor_of_mem`). -/
theorem envCall_unreachable {m m' : Mem} {a : FnAttrs} {args held frags roots scan : List BlockId}
    {live : Nat → Bool}
    {lim : Option Nat} {ans : List (List Nat)} {fs : List Nat} {b : BlockId}
    (he : m.isEscaped b = false) (hm : ∀ k, m.meta? b = some k → k.moduleLevel = false)
    (hf : ∀ c o, (m.byteAt c o).reachBlk? live ≠ some b) (hr : b ∉ roots) (hg : b ∉ frags)
    (h : m.envCall a args held frags roots scan live lim ans fs = .ok m') :
    m'.isEscaped b = false ∧ (∀ k, m'.meta? b = some k → k.moduleLevel = false) ∧
      (∀ c o, (m'.byteAt c o).reachBlk? live ≠ some b) ∧
      (b ∉ args → b ∉ held → (∀ o, m'.byteAt b o = m.byteAt b o) ∧ m'.meta? b = m.meta? b) := by
  have hS := EnvClosed.of_unreferenced he hm hf
  have hr' : ∀ r ∈ roots, r ≠ b := fun r hr' hrb => hr (hrb ▸ hr')
  have hs : PointeesIn (· ≠ b) live m scan := fun c _ o d hd hdb => hf c o (hdb ▸ hd)
  have hg' : ∀ c ∈ frags, c ≠ b := fun c hc hcb => hg (hcb ▸ hc)
  have hS' := hS.envCall hr' hs hg' h
  have he' : m'.isEscaped b = false := by
    cases hc : m'.isEscaped b
    · rfl
    · exact absurd rfl (hS'.escaped b hc)
  refine ⟨he', fun k hk => ?_, fun c o hcb => ?_,
    fun ha hh => envCall_private hS hr' hs (by simp) ha hh h⟩
  · cases hk' : k.moduleLevel
    · rfl
    · exact absurd rfl (hS'.module b k hk hk')
  · have := envCall_fragOf (fun _ h₁ => envEscape_unreached he hm hf hr h₁) hg h c o
      (Byte.fragBlk?_of_reachBlk? hcb)
    rw [this] at hcb
    exact hf c o hcb

/-- **A local whose address is stored nowhere**: across an environment step that does not capture it
(`b ∉ roots`) and in which no live frame holds it (`b ∉ frags`), it stays unescaped and
unreferenced, and if it is neither an argument nor held for writing by a live frame its bytes and
metadata are kept too (an argument may be freed) — for every environment answer and whatever the
callee's `memory(...)`. It does not cover a local passed with `captures(none)` to a running external
call: the call's frame holds it at each of its steps (`envHold`, `StG.envFrags`,
`Sem/Callback.lean`), and the havoc may store copies of its address (`envCall_held`); once the frame
has returned, `envCall_unreachable` covers it. -/
theorem envCall_unreferenced {m m' : Mem} {a : FnAttrs} {args held frags roots scan : List BlockId}
    {live : Nat → Bool}
    {lim : Option Nat} {ans : List (List Nat)} {fs : List Nat} {b : BlockId}
    (he : m.isEscaped b = false) (hm : ∀ k, m.meta? b = some k → k.moduleLevel = false)
    (hf : ∀ c o, (m.byteAt c o).fragBlk? ≠ some b) (hr : b ∉ roots) (hg : b ∉ frags)
    (h : m.envCall a args held frags roots scan live lim ans fs = .ok m') :
    m'.isEscaped b = false ∧ (∀ k, m'.meta? b = some k → k.moduleLevel = false) ∧
      (∀ c o, (m'.byteAt c o).fragBlk? ≠ some b) ∧
      (b ∉ args → b ∉ held → (∀ o, m'.byteAt b o = m.byteAt b o) ∧ m'.meta? b = m.meta? b) := by
  have hf' : ∀ c o, (m.byteAt c o).reachBlk? live ≠ some b := fun c o hd =>
    hf c o (Byte.fragBlk?_of_reachBlk? hd)
  obtain ⟨he', hm', -, hk⟩ := envCall_unreachable he hm hf' hr hg h
  refine ⟨he', hm', fun c o hcb => ?_, hk⟩
  have := envCall_fragOf (fun _ h₁ => envEscape_unreached he hm hf' hr h₁) hg h c o hcb
  rw [this] at hcb
  exact hf c o hcb

/-- **A local a live environment frame holds** (a `captures(none)` argument of a running external
call; `b ∈ frags` is allowed): across a step that does not capture it (`b ∉ roots`), when every
stored copy of its address is one the environment may not use for good (`Byte.reachBlk?`),
it stays unescaped and not the module's, for every environment answer. The havoc may store copies
of its address (`Mem.envFrag`, `LangRef c46feed:3914-3932`): each one the escape would follow is a
byte the step changed, a fragment of a pointer with no root, which `Mem.markEnvFrags`
(`checkEnvStep`, `Sem/Callback.lean`) then gives the holding frames' roots (never a live module activation's), so that
`envCall_unreachable` applies to the next step that does not hold it. -/
theorem envCall_held {m m' : Mem} {a : FnAttrs} {args held frags roots scan : List BlockId}
    {live : Nat → Bool}
    {lim : Option Nat} {ans : List (List Nat)} {fs : List Nat} {b : BlockId}
    (he : m.isEscaped b = false) (hm : ∀ k, m.meta? b = some k → k.moduleLevel = false)
    (hf : ∀ c o, (m.byteAt c o).reachBlk? live ≠ some b) (hr : b ∉ roots)
    (h : m.envCall a args held frags roots scan live lim ans fs = .ok m') :
    m'.isEscaped b = false ∧ (∀ k, m'.meta? b = some k → k.moduleLevel = false) ∧
      ∀ c o, (m'.byteAt c o).reachBlk? live = some b →
        m'.byteAt c o ≠ m.byteAt c o ∧ ∃ x j, m'.byteAt c o = .frag ⟨b, x, []⟩ j 0 := by
  obtain ⟨m₁, h₁, hm'⟩ := envCall_eq_ok h
  have hX := escExt_envEscape h₁
  refine ⟨?_, fun k hk => ?_, fun c o hcb => ?_⟩
  · rw [hm', isEscaped_envApply]; exact envEscape_unreached he hm hf hr h₁
  · rw [hm'] at hk
    obtain ⟨k₁, hk₁, h1⟩ := moduleLevel_envApply hk
    obtain ⟨k₀, hk₀, h0⟩ := hX.module hk₁
    rw [← h1, ← h0]; exact hm k₀ hk₀
  · rcases envCall_byteAt h c o with h' | ⟨m₂, k, -, h'⟩
    · rw [h'] at hcb; exact absurd hcb (hf c o)
    · rw [h'] at hcb ⊢
      obtain ⟨x, j, hx⟩ := Byte.ofEnv_frag (Byte.fragBlk?_of_reachBlk? hcb)
      exact ⟨fun heq => hf c o (heq ▸ hcb), x, j, hx⟩

/-- A write of bytes none of which is a fragment adds no fragment. -/
theorem fragBlk?_writeBytes {m : Mem} {b : BlockId} {o : Nat} {bs : List Byte} {c : BlockId}
    {o' : Nat} {d : BlockId} (h : ((m.writeBytes b o bs).byteAt c o').fragBlk? = some d) :
    (∃ x ∈ bs, x.fragBlk? = some d) ∨ (m.byteAt c o').fragBlk? = some d := by
  rw [byteAt_writeBytes] at h
  split at h
  · exact .inl ⟨_, List.getElem_mem .., h⟩
  · exact .inr h

end Mem

/-! ## The pointers the environment holds (`St.envHeld`) -/

/-- The pointers whose fragments lie among the bytes `[o, o + n)` of block `b`, prepended to
`acc`: those the environment can load from there. -/
def Mem.fragPtrs (m : Mem) (b : BlockId) : Nat → Nat → List Ptr → List Ptr
  | _, 0, acc => acc
  | o, n + 1, acc => m.fragPtrs b (o + 1) n (match m.byteAt b o with
    | .frag p _ _ => p :: acc
    | .bits .. | .unspec => acc)

/-! ## In the semantic monad -/

/-- `n` environment answers. -/
def chooseEnvs : Nat → MG H (List Nat)
  | 0 => pure []
  | n + 1 => do
    let c ← chooseEnv
    return c :: (← chooseEnvs n)

/-- The interpreter-only cap (`SemCfg.bulkLimit`) on the bytes one havoc reads answers for. -/
def envGuard (lim : Option Nat) (n : Nat) : MG H Unit :=
  if lim.any (· < n) then unsupported s!"environment havoc of {n} bytes: too large for the interpreter"
  else pure ()

/-- One environment step's memory effect (docs: calls, "What an external call does to memory"):
escape `roots` and everything reachable (from escaped blocks and from the `scan` blocks), then havoc
the blocks the callee may write (`args` are the argument blocks, `held` those live frames hold for
writing; the fragments it writes point into escaped blocks or `frags`, and the escape does not
follow the copies the environment may not use for good, `Mem.envCall`): one answer per byte of each candidate block
(escaped, or a `scan` block) and one per
candidate heap block, whatever the attributes, which decide the answers that take effect. `lim` is
the interpreter-only byte cap (`envGuard`, `Mem.closeFrom`; `none` in the reference semantics).
`Mem.envCall` is its value for the answers read (`envEffects_run`). -/
def envEffects [HeapMem H] (a : FnAttrs) (args held frags roots scan : List BlockId)
    (live : Nat → Bool) (lim : Option Nat) :
    MG H Unit := do
  let m ← liftExcept ((← getMem).envEscape live lim roots scan)
  let plan := m.havocPlan scan
  envGuard lim (plan.map (·.2)).sum
  let ans ← plan.mapM fun bn => chooseEnvs bn.2
  let fs ← (m.heapBlocks plan).mapM fun _ => chooseEnv
  setMem (m.envApply a args held frags scan ans fs)

/-! ## Every run of `envEffects` is an `envCall` -/

/-- A computation that only reads the oracles: every run returns at once, emits nothing, and
changes nothing but the oracle counters. -/
def OnlyTicks {α : Type} (x : MG H α) : Prop :=
  ∀ o s, ∃ a t, x.run o s = .ret [] (.ok a, s.setTicks t)

theorem OnlyTicks.pure {α : Type} (a : α) : OnlyTicks (pure a : M α) :=
  fun _ s => ⟨a, s.ticks, by cases s; rfl⟩

/-- Binding after a run that returned with no events. -/
theorem run_bind_ret {α β : Type} {x : M α} {f : α → M β} {o : Orc} {s s₁ : St} {a : α}
    (h : x.run o s = .ret [] (.ok a, s₁)) : (x >>= f).run o s = (f a).run o s₁ := by
  rw [SemM.run_bind, h, T.ret_bind, T.prepend_nil]

theorem OnlyTicks.bind {α β : Type} {x : M α} {f : α → M β} (hx : OnlyTicks x)
    (hf : ∀ a, OnlyTicks (f a)) : OnlyTicks (x >>= f) := by
  intro o s
  obtain ⟨a, t, h⟩ := hx o s
  obtain ⟨b, t', h'⟩ := hf a o (s.setTicks t)
  exact ⟨b, t', by rw [run_bind_ret h, h']; rfl⟩

theorem OnlyTicks.chooseEnv : OnlyTicks (chooseEnv : M Nat) := fun _ _ => ⟨_, _, rfl⟩

theorem OnlyTicks.chooseEnvs : ∀ n, OnlyTicks (chooseEnvs n : M (List Nat))
  | 0 => .pure _
  | n + 1 => .bind .chooseEnv fun _ => .bind (.chooseEnvs n) fun _ => .pure _

theorem OnlyTicks.mapM {α β : Type} {f : β → M α} (hf : ∀ b, OnlyTicks (f b)) :
    ∀ l : List β, OnlyTicks (l.mapM f)
  | [] => .pure _
  | b :: l => by
    rw [List.mapM_cons]
    exact .bind (hf b) fun _ => .bind (OnlyTicks.mapM hf l) fun _ => .pure _

/-- **The laws apply to every run**: a run of `envEffects` that returns ends in the memory of
`Mem.envCall` at some answers, so every law about `Mem.envCall` holds for every oracle. -/
theorem envEffects_run {a : FnAttrs} {args held frags roots scan : List BlockId}
    {live : Nat → Bool} {lim : Option Nat}
    {o : Orc} {s s' : St} {t : List Event} {u : Unit}
    (h : (envEffects a args held frags roots scan live lim).run o s = .ret t (.ok u, s')) :
    ∃ ans fs, s.mem.envCall a args held frags roots scan live lim ans fs = .ok s'.mem := by
  unfold envEffects at h
  rw [run_bind_ret (s₁ := s) (a := s.mem) rfl] at h
  cases he : s.mem.envEscape live lim roots scan with
  | error e =>
    rw [he, liftExcept_error, SemM.run_bind, SemM.run_throw, T.ret_bind, T.prepend_nil] at h
    cases h
  | ok m =>
    rw [he, liftExcept_ok, run_bind_ret (SemM.run_pure _ _ _)] at h
    by_cases hg : (lim.any (· < ((m.havocPlan scan).map (·.2)).sum)) = true
    · rw [SemM.run_bind, show envGuard lim ((m.havocPlan scan).map (·.2)).sum = unsupported _
        from ite_eq_left_of_eq_true _ _ (eq_true hg), unsupported, SemM.run_throw, T.ret_bind,
        T.prepend_nil] at h
      cases h
    · rw [run_bind_ret (s₁ := s) (a := ()) (by simp only [envGuard, hg]; rfl)] at h
      obtain ⟨ans, t₁, h₁⟩ := OnlyTicks.mapM (fun bn => OnlyTicks.chooseEnvs bn.2)
        (m.havocPlan scan) o s
      rw [run_bind_ret h₁] at h
      obtain ⟨fs, t₂, h₂⟩ := OnlyTicks.mapM (fun _ => OnlyTicks.chooseEnv)
        (m.heapBlocks (m.havocPlan scan)) o (s.setTicks t₁)
      rw [run_bind_ret h₂] at h
      have hs : (setMem (m.envApply a args held frags scan ans fs) : M Unit).run o
          ((s.setTicks t₁).setTicks t₂) =
          .ret [] (.ok (), ((s.setTicks t₁).setTicks t₂).setMem
            (m.envApply a args held frags scan ans fs)) :=
        rfl
      rw [hs] at h
      cases h
      exact ⟨ans, fs, by simp [Mem.envCall, he, Except.map]⟩

end LLVM2Lean.IR
