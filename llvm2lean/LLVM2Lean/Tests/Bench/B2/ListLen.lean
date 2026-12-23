import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.IR.Sem.Harness
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.ListSeg

/-!
# B2 `list_len`: the length of a singly linked list

```c
struct node { int val; struct node *next; };
int list_len(const struct node *p) {
  int n = 0;
  while (p) { n++; p = p->next; }
  return n;
}
```

Clang's default `-O1` (`bench/b2/ll/list_len.O1.ll`; `-O2` gives the same body): `p->next` is
`getelementptr inbounds nuw i8, ptr %p, i64 8` then `load ptr`, and the loop test is
`icmp eq ptr %next, null`. The inferred attributes are `nofree readonly captures(address_is_null)`
on `%p` and `nofree norecurse nosync nounwind memory(read, inaccessiblemem: none, target_mem:
none)` on the function. A head outside the null block gets a root (`arg id 0 .none`) above its own
roots, pruned (`rootVals`), and the activation `llAct`; a null head gets none. The first load reads
through the rooted head (`St.passesPtr_enter`); the others through node pointers read from memory,
which carry the roots they were stored with (a load of a pointer keeps its roots), none of them
`list_len`'s: its `memory(read)` judges them as based on none of its parameters, the caller's
activations as they judge a read by the caller (`passesPtr_cons`, `IR/Own/PtrLoad.lean`).

**Contract** (`list_len_rel`): for `p` heading a null-terminated list of `k < 2³¹` nodes whose
pointers may carry roots (`LSegR`: each one a node the caller lets be read, `StG.CallerPasses`, and
compared with null, `NullCmpFree`; a list linked by `-O1` code is one for a caller whose activations
restrict nothing, `callerPasses_of_ended` and `nullCmpFree_of_ended`), from a caller state with a
well-formed memory (`Mem.Wf`) where
`list_len` is not active (its `norecurse`), the call returns `k` and gives the caller its stack,
blocks and contents back (`St.KeptR`; with them the list, `LSegR.keptR`); total, no UB. Its
corollary `list_len_spec` takes a list without roots (`LSeg`) under a caller whose activations
restrict nothing.

**Proof, over owned memory** (local triples through `stL`, `llvm_lvcgen` block by block, no
whole-state proof underneath): the list owns its nodes' `next` fields, in whatever blocks they lie,
with what they hold (`ownCells`, `IR/Own/ListSeg.lean`), and its shape is a fact on those values
(`LSegO`: each link decodes to the next node, `ptrAns`). Each `load ptr` is the link's local
specification (`ltripleL_loadPtr_ownCells`), its effect check the access policy's `read` request
(`ltripleL_checkInstEffect_load_policed`), the comparison with `null` decided by the pointer
(`triple_icmp_null`).

- **`list_len_call_own`**: the native contract, in every module that has `list_len`, from either
  entry (a null head unrooted, a node rooted); one body serves both (`list_len_body`), generic in
  the top activation and the head's roots, given that the loads through the head and through the
  nodes pass (`LoadsOK`) and that their comparisons with null read nothing a `captures` keeps
  private (`CmpsOK`).
- **The whole-state statements** (`list_len_rel`, `list_len_spec`), with `Mem.Wf` at the call: the
  list as loads see it gives its link fields, owned in full with what the memory holds, as an owned
  segment (`own_lsegO_of_ptrChain`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR

namespace BenchProofs.B2.ListLen

ll_def llMod "; ModuleID = 'list_len.c'
source_filename = \"list_len.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nofree norecurse nosync nounwind memory(read, inaccessiblemem: none, target_mem: none) uwtable
define dso_local i32 @list_len(ptr nofree noundef readonly captures(address_is_null) %p) local_unnamed_addr #0 {
entry:
  %tobool.not3 = icmp eq ptr %p, null
  br i1 %tobool.not3, label %while.end, label %while.body

while.body:                                       ; preds = %entry, %while.body
  %n.05 = phi i32 [ %inc, %while.body ], [ 0, %entry ]
  %p.addr.04 = phi ptr [ %0, %while.body ], [ %p, %entry ]
  %inc = add nuw nsw i32 %n.05, 1
  %next = getelementptr inbounds nuw i8, ptr %p.addr.04, i64 8
  %0 = load ptr, ptr %next, align 8, !tbaa !9
  %tobool.not = icmp eq ptr %0, null
  br i1 %tobool.not, label %while.end, label %while.body, !llvm.loop !13

while.end:                                        ; preds = %while.body, %entry
  %n.0.lcssa = phi i32 [ 0, %entry ], [ %inc, %while.body ]
  ret i32 %n.0.lcssa
}

attributes #0 = { nofree norecurse nosync nounwind memory(read, inaccessiblemem: none, target_mem: none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{!\"Homebrew clang version 23.1.3\"}
!4 = !{!5, !6, i64 0}
!5 = !{!\"__libc_errno\", !6, i64 0}
!6 = !{!\"int\", !7, i64 0}
!7 = !{!\"omnipotent char\", !8, i64 0}
!8 = !{!\"Simple C/C++ TBAA\"}
!9 = !{!10, !11, i64 8}
!10 = !{!\"node\", !6, i64 0, !11, i64 8}
!11 = !{!\"p1 _ZTS4node\", !12, i64 0}
!12 = !{!\"any pointer\", !7, i64 0}
!13 = distinct !{!13, !14, !15}
!14 = !{!\"llvm.loop.mustprogress\"}
!15 = !{!\"llvm.loop.unroll.disable\"}
"

section
variable [Who]

/-- `p` heads a null-terminated list of `k` nodes in `m`: each a pointer with provenance, at a
nonzero address and carrying no root, with room for the node (16 bytes), whose `next` field
(offset 8) loads the next node. A caller whose activations restrict nothing lets a read through
such a node pass (`LSeg.toR`); `LSegR` lets the nodes carry roots, as `-O1` code links them. -/
def LSeg (m : Mem) : PPtr → Nat → Prop
  | p, 0 => p = .val Ptr.null
  | p, k + 1 => ∃ q : Ptr, p = .val q ∧ Room m q 16 ∧
      (∃ ad, m.addrOf q = some ad ∧ ad ≠ 0 ∧ q.tags = []) ∧
      ∃ nx, m.load .ptr (.val (q.add 8)) 8 = .ok (.ptr nx) ∧ LSeg m nx k

end

section
variable {w : Who}

/-- `LSeg` reads only the blocks and the contents. -/
theorem LSeg.congr {m m' : Mem} (hb : m'.blocks = m.blocks) (hc : m'.contents = m.contents) :
    ∀ {p : PPtr} {k : Nat}, LSeg m p k → LSeg m' p k
  | _, 0, h => h
  | _, k + 1, ⟨q, hq, hr, ⟨ad, had, h0⟩, nx, hl, hs⟩ =>
    ⟨q, hq, hr.congr hb, ⟨ad, by simpa [Mem.addrOf, Mem.meta?, hb] using had, h0⟩, nx,
      by rw [Mem.load_congr hb hc]; exact hl, LSeg.congr hb hc hs⟩

/-- A list's head has an address (the null block's, or its node's). -/
theorem LSeg.addr {m : Mem} (hn : NullBlk m) : ∀ {p : PPtr} {k : Nat}, LSeg m p k →
    (p.addr? m).isSome = true
  | _, 0, h => by
    subst h; obtain ⟨k, hk, -, -⟩ := hn; simp [Mem.addrOf, hk, Ptr.null]
  | _, _ + 1, ⟨q, hq, _, ⟨ad, had, _⟩, _⟩ => by subst hq; simp [had]

/-- A list's head carries no `inrange` window. -/
theorem LSeg.inrFree {m : Mem} : ∀ {p : PPtr} {k : Nat}, LSeg m p k → p.inrFree = true
  | _, 0, h => by subst h; rfl
  | _, _ + 1, ⟨q, hq, _, ⟨_, _, _, hi⟩, _⟩ => by subst hq; simp [PPtr.inrFree, Ptr.inrFree, hi]

/-- The head is null exactly for the empty list. -/
theorem LSeg.null_iff {m : Mem} (hn : NullBlk m) {p : PPtr} {k : Nat} (h : LSeg m p k) :
    (p.addr? m == some 0) = true ↔ k = 0 := by
  cases k with
  | zero =>
    subst h; obtain ⟨k, hk, hka, -⟩ := hn; simp [Mem.addrOf, hk, hka, Ptr.null]
  | succ k =>
    obtain ⟨q, rfl, -, ⟨ad, had, h0⟩, -⟩ := h
    simp only [PPtr.addr?_val, had, beq_iff_eq, Option.some.injEq]
    exact ⟨fun h => absurd h h0.1, fun h => absurd h (by omega)⟩

end

/-! ## Lists linked by `-O1` code: node pointers with roots

A store keeps a pointer's roots and a load gives them back (`Mem.load` of a `ptr`), so the nodes of
a list that Clang's default `-O1` code links carry roots: `push(struct node **h, struct node *n)`
stores `%n` with the root of `push`'s parameter (`arg id 1 .all`: no `captures` is inferred for
it, so the root lets everything through once `push` has returned, `Root.live`). `LSeg` asks for
root-free nodes; `LSegR` lets them carry roots and asks instead that the caller let a read through
each node pass (`StG.CallerPasses`) and that no caller's activation keep whether a node is null
private (`NullCmpFree`). Inside `list_len`, a node pointer it loads carries the roots it
was stored with, none of them `list_len`'s own: its `memory(read)` judges the load as based on none
of its parameters, and the caller's activations judge it as they judge a read by the caller
(`passesPtr_cons`). -/

section
variable [Who]

/-- **A node `list_len` can read, for a caller in state `s`**: at `q` in `m`, room for the node
(16 bytes), a nonzero address (so that it compares with null), a read through `q`, with the
roots `q` carries, passing the caller's activations (`StG.CallerPasses q false`), and no caller's
activation keeping whether `q` is null private (`NullCmpFree`: `list_len` compares it with null). -/
def Node (s : St) (m : Mem) (q : Ptr) : Prop :=
  Room m q 16 ∧ (∃ ad, m.addrOf q = some ad ∧ ad ≠ 0) ∧ s.CallerPasses q false ∧
    NullCmpFree s (.val q)

/-- **A null-terminated list of `k` nodes that `list_len` can read from a caller in state `s`**: the
chain of `Node s` through the `next` field at offset 8 (`PtrChain`, whose frame lemmas apply:
`PtrChain.writesOnly`, `PtrChain.and`). `LSeg`, with root-free nodes, is the case of a caller whose
activations restrict nothing (`LSeg.toR`). -/
def LSegR (s : St) (m : Mem) (p : PPtr) (k : Nat) : Prop := PtrChain (Node s) 8 8 m p k

end

section
variable {w : Who}

/-- A pointer through which a caller lets a read pass carries no `inrange` window (`Root.live`
refuses one), so it compares with null. -/
theorem callerPasses_inrFree {s : St} {q : Ptr} {w : Bool} (h : s.CallerPasses q w) :
    q.inrFree = true :=
  List.all_eq_true.mpr fun r hr => by
    have := List.all_eq_true.mp (St.live_of_passesPtr h.2.2) r hr
    cases r <;> simp_all [Root.live]

/-- `LSegR` reads the blocks and the contents of memory. -/
theorem LSegR.congr {s : St} {m m' : Mem} (hb : m'.blocks = m.blocks)
    (hc : m'.contents = m.contents) : ∀ {p : PPtr} {k : Nat}, LSegR s m p k → LSegR s m' p k
  | _, 0, h => h
  | _, _ + 1, ⟨q, hq, ⟨hr, ⟨ad, had, h0⟩, hcp, hnc⟩, nx, hl, hs⟩ =>
    ⟨q, hq, ⟨hr.congr hb, ⟨ad, by simpa [Mem.addrOf, Mem.meta?, hb] using had, h0⟩, hcp, hnc⟩, nx,
      by rw [Mem.load_congr hb hc]; exact hl, LSegR.congr hb hc hs⟩

/-- **A call that keeps its caller's state keeps the list** (`St.KeptR`: the blocks, the contents,
and what `StG.CallerPasses` reads): the caller of `list_len` has it after the call. -/
theorem LSegR.keptR {s s' : St} (hk : St.KeptR s s') {p : PPtr} {k : Nat}
    (h : LSegR s s.mem p k) : LSegR s' s'.mem p k :=
  LSegR.congr hk.blocks hk.contents (PtrChain.mono
    (fun _ h => ⟨h.1, h.2.1, h.2.2.1.keptR hk, NullCmpFree.of_acts hk.acts h.2.2.2⟩) h)

/-- **`LSeg` is `LSegR`** under a caller whose activations restrict nothing and whose ids are
fresh: its root-free nodes pass (`StG.CallerPasses.of_untaggedFree`).
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem LSeg.toR {s : St} (hu : s.untaggedFree = true) (hids : s.IdsBelow)
    (hen : s.addrs.errno = none) {m : Mem} :
    ∀ {p : PPtr} {k : Nat}, LSeg m p k → LSegR s m p k
  | _, 0, h => h
  | _, _ + 1, ⟨q, hq, hr, ⟨ad, had, h0, ht⟩, nx, hl, hs⟩ =>
    ⟨q, hq, ⟨hr, ⟨ad, had, h0⟩, .of_untaggedFree hu hids ht false (StG.errnoAt_of_none hen),
      NullCmpFree.of_ended fun t htq => by simp [ht] at htq⟩, nx, hl, LSeg.toR hu hids hen hs⟩

/-- **A node linked by `-O1` code, from a caller whose activations restrict nothing**: a pointer
whose roots are those of parameters of ended activations that keep everything (`arg x i .all`, `x`
an id taken and no live activation's) lets a read pass. They are the roots Clang's default `-O1`
`push` leaves on the nodes it links (its `%n`, without `captures`): two calls of it from a caller
without activation leave nodes rooted `arg 2 1 .all` and `arg 1 1 .all` with `nextAct = 3`, and
the list meets `list_len_rel`'s precondition but for `Mem.Wf` (`pushMod`, `pushed`, the checks at
the end of this file). For such a caller, a list `push` links is an `LSegR`.
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem callerPasses_of_ended {s : St} (hu : s.untaggedFree = true) (hids : s.IdsBelow)
    (hen : s.addrs.errno = none) {q : Ptr}
    (hq : ∀ r ∈ q.tags, ∃ x i, r = .arg x i .all ∧ x < s.nextAct ∧ s.acts.all (·.id != x) = true) :
    s.CallerPasses q false := by
  refine ⟨hids, List.all_eq_true.mpr fun r hr => ?_, St.passesPtr_of_passes ?_
    (StG.errnoAt_of_none hen)⟩
  · obtain ⟨x, i, rfl, hx, -⟩ := hq r hr
    simpa [Root.below] using hx
  · simp only [StG.passes, Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr fun r hr => ?_, List.all_eq_true.mpr fun a ha => ?_⟩
    · obtain ⟨x, i, rfl, -, -⟩ := hq r hr
      rfl
    · refine Act.passes_of_laxFor ?_
      simp only [Act.laxFor, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨List.all_eq_true.mp hu a ha, List.any_eq_false.mpr fun r hr h => ?_⟩
      obtain ⟨x, i, rfl, -, hl⟩ := hq r hr
      have := List.all_eq_true.mp hl a ha
      simp only [Root.ofAct, beq_iff_eq] at h
      simp [h] at this


/-- **The same roots keep nothing private**: none of their activations is live, so `list_len` may
compare such a node with null (`NullCmpFree.of_ended`). -/
theorem nullCmpFree_of_ended {s : St} {q : Ptr}
    (hq : ∀ r ∈ q.tags, ∃ x i, r = .arg x i .all ∧ x < s.nextAct ∧ s.acts.all (·.id != x) = true) :
    NullCmpFree s (.val q) :=
  NullCmpFree.of_ended fun t ht x i k he => by
    obtain ⟨x', i', rfl, -, hl⟩ := hq t ht
    cases he
    exact hl
end

section
variable [Who]

/-- The activations the entry prunes the head's roots over (`rootArgs`): the new one above the
caller's. -/
abbrev acts (s₀ : St) : List Act := (llMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The roots `%p` has in the body, entered from `s₀` with a root (`rootVals`): the caller's head's,
pruned (`Ptr.pruneRoots`), under the root of parameter 0 (`captures(address_is_null)` keeps
nothing, `.none`). -/
abbrev rt (s₀ : St) (p : Ptr) : List Root :=
  .arg s₀.nextAct 0 .none :: (p.pruneRoots (acts s₀)).tags

end

section
variable {w : Who}

theorem rootVals_eq (p : Ptr) (hb : p.blk ≠ 0) (s₀ : St) :
    rootVals {} llMod.f0 {} [.ptr (.val p)] s₀ =
      [.ptr (.val { p.pruneRoots (acts s₀) with tags := rt s₀ p })] := by
  simp [rootVals, argPairs, rootArgs, needsRoot, hb, FnAttrs.meet_default, Captures.keep,
    ParamAttrs.rooted]
  exact ⟨rfl, rfl, rfl⟩

end

section
variable [Who]

/-- **The top activation of `list_len` entered from `s₀` with a root** for `%p` in block `b`
(`rootAct`): `memory(read, inaccessiblemem: none, target_mem: none)` as the rights (`mem` and
`argmem` read, `inaccmem` none), `nofree`, `nosync`, the id `s₀.nextAct`, the shadow of `%p`
(`readonly`, `nofree`). -/
def llAct (s₀ : St) (b : Nat) : Act :=
  { mem := .read, argmem := .read, nofree := true, nosync := true,
    mark := s₀.mem.blocks.size, id := s₀.nextAct,
    params := [{ idx := 0, blk := b, readonly := true, nofree := true, addr := .isNull }],
    inaccmem := .none, errnomem := .read }

/-- **The loads the body makes pass the effect check**, in a state with the top activation `a`
above the caller's and with the caller's blocks' metadata: through the head `p` with the roots `T₀`
it has in the body, and through a node pointer, with the roots it was stored with, that the caller
lets be read. Only a nonempty list is read. -/
def LoadsOK (s₀ : St) (a : Act) (p : Ptr) (T₀ : List Root) (k : Nat) : Prop :=
  0 < k → ∀ s : St, s.acts = a :: s₀.acts → (∀ b, s.mem.meta? b = s₀.mem.meta? b) →
    s.addrs.errno = s₀.addrs.errno →
    s.passesPtr { p with tags := T₀ } false = true ∧
      ∀ q : Ptr, s₀.CallerPasses q false → s.passesPtr q false = true

/-- **The comparisons with null read nothing a `captures` keeps private**, in a state with the top
activation `a` above the caller's: the head with the roots `T₀` it has in the body, and, for a
nonempty list, a node of the caller's (`Node`, with the roots it was stored with). -/
def CmpsOK (s₀ : St) (a : Act) (p : Ptr) (T₀ : List Root) (k : Nat) : Prop :=
  ∀ s : St, s.acts = a :: s₀.acts →
    NullCmpFree s (.val { p with tags := T₀ }) ∧
      (0 < k → ∀ q : Ptr, Node s₀ s₀.mem q → NullCmpFree s (.val q))

/-- The postcondition: the length, the caller's stack, blocks and contents (with them the list,
`LSegR.keptR`). -/
abbrev Post (s₀ : St) (k : Nat) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (.val (BitVec.ofNat 32 k))) ∧ St.KeptR s₀ s

end

/-! ## The contract over owned memory -/

section Native

open FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

section
variable [Who]

/-- **The list the native contract owns**, from a caller in state `s₀`: an owned segment
(`LSegO`) of nodes `list_len` can read (`Node s₀ s₀.mem`), linked through the `next` field at
offset 8, read at alignment 8, its links owned in `S` with the values `f`. -/
abbrev Seg (s₀ : St) (f : BlockId × Nat → Option Byte) (S : BlockId × Nat → Prop)
    (B : BlockId → Prop) : PPtr → Nat → Prop :=
  LSegO (Node s₀ s₀.mem) (globOf s₀.mem) 8 8 f S B

/-- **What every block keeps inside the call of `list_len`** (function `g`) from `s₀`, with the
top activation `a`: the state inside the call, unchanged (`InCallKept`), the null block, the
activations. -/
structure InvL (g : FnId) (s₀ : St) (a : Act) (s : St) : Prop where
  inK : InCallKept g s₀ s
  null : NullBlk s.mem
  acts : s.acts = a :: s₀.acts

/-- **The current node as the loop holds it**: the head with its roots in the body on the first
iteration, a node with its own roots (those it was stored with) after. Not unfolded by the walk,
which would otherwise pick the first disjunct at every jump. -/
def CurOK (p : Ptr) (T₀ : List Root) (cur : Ptr) (T : List Root) : Prop :=
  T = T₀ ∧ cur = p ∨ T = cur.tags

/-- **The functional part of the cut map**; labels (`llMod.labels_f0`): 0 `%entry`, 1
`%while.body`, 2 `%while.end`. The head `%p` is the caller's `p` with the roots `T₀`; the current
node `cur` (heading the rest of the list, `P`) is held with the roots `T`: the head's on the first
iteration, its own (those it was stored with) after. -/
def envL (p : Ptr) (T₀ : List Root) (k : Nat) (P : PPtr → Nat → Prop) :
    Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.ptr (.val { p with tags := T₀ })] ∧ K
  | (1, ρ), K => ∃ c n cur T, ρ = #[.ptr (.val { p with tags := T₀ }), c, .int 32 (.val n),
      .ptr (.val { cur with tags := T })] ∧ CurOK p T₀ cur T ∧ n.toNat < k ∧
      P (.val cur) (k - n.toNat) ∧ K
  | (2, ρ), K => ∃ c, ρ = #[.ptr (.val { p with tags := T₀ }), c,
      .int 32 (.val (BitVec.ofNat 32 k))] ∧ K
  | _, _ => False

/-- The measure: the loop runs `k - n` more times. -/
def μ (k : Nat) : Label × Env → Nat
  | (0, _) => k + 3
  | (1, ρ) => k + 1 - Val.natD (ρ.getD 2 .unit)
  | _ => 0

/-- **`list_len`'s block `l` inside the call from `s₀`** (`BlockTriple`): from the cut map to a
jump into it with the measure down, or to the return of the length, the links given back and the
caller its state (`St.KeptR s₀`). -/
abbrev BT (mdl : Module) (g : FnId) (s₀ : St) (a : Act) (p : Ptr) (T₀ : List Root) (k : Nat)
    (π : Perm) (f : BlockId × Nat → Option Byte) (S : BlockId × Nat → Prop) (B : BlockId → Prop)
    (call : CallTarget → M Ret) (l : Label) (ρ : Env) : Prop :=
  BlockTriple stL (fnBody {} mdl call g llMod.f0)
    (cutOf (envL p T₀ k (Seg s₀ f S B)) (InvL g s₀ a) (ownCells S B π f)) (μ k)
    (fun v _ s _ r => (v = .ret (.int 32 (.val (BitVec.ofNat 32 k))) ∧ St.KeptR s₀ s) ∧
      ownCells S B π f r)
    (fun _ _ _ _ => False) DivPost.total (l, ρ)

end

-- The measure is unfolded only where a proof asks for it (`simp [μ]`).
attribute [local irreducible] μ

section
variable {w : Who}

/-- A node of the caller's list is null or has an address other than 0 in a memory with the
caller's blocks. -/
theorem Node.nullOr {s₀ : St} {m : Mem} (hb : m.blocks = s₀.mem.blocks) {q : Ptr}
    (h : Node s₀ s₀.mem q) : NullOr m (.val q) := by
  obtain ⟨-, ⟨ad, had, h0⟩, hc, -⟩ := h
  exact .inr ⟨q, ad, rfl, by simpa [Mem.addrOf, Mem.meta?, hb] using had, h0,
    callerPasses_inrFree hc⟩

/-- A node of the caller's list is not null (its block is not the null block). -/
theorem Node.ne_null {s₀ : St} {q : Ptr} (h : Node s₀ s₀.mem q) : q ≠ Ptr.null :=
  fun he => h.1.1 (by rw [he]; rfl)

section
variable {g : FnId} {s₀ : St} {a : Act} {p : Ptr} {T₀ : List Root} {k : Nat}
  {f : BlockId × Nat → Option Byte} {S : BlockId × Nat → Prop} {B : BlockId → Prop}

/-- The current node of the loop heads a non-empty rest. -/
theorem Seg.cur {cur : Ptr} {n : BitVec 32} (hn : n.toNat < k)
    (hP : Seg s₀ f S B (.val cur) (k - n.toNat)) :
    ∃ j, k - n.toNat = j + 1 ∧ Node s₀ s₀.mem cur ∧ FieldO (globOf s₀.mem) S B 8 (cur.add 8) ∧
      Seg s₀ f S B (ptrAns (globOf s₀.mem) (cur.add 8) f) j := by
  obtain ⟨j, hj⟩ : ∃ j, k - n.toNat = j + 1 := ⟨k - n.toNat - 1, by omega⟩
  rw [hj] at hP
  exact ⟨j, hj, LSegO.node hP⟩

/-- The head, held with its roots in the body. -/
theorem CurOK.head : CurOK p T₀ p T₀ := .inl ⟨rfl, rfl⟩

/-- A node, held with the roots it was stored with. -/
theorem CurOK.node (q : Ptr) : CurOK p T₀ q q.tags := .inr rfl

/-- **The loads of the loop pass the policy** (`LoadsOK`): through the head with its roots in the
body on the first iteration, through a node with the roots it was stored with after. -/
theorem LoadsOK.polRead (hE : LoadsOK s₀ a p T₀ k) {s : St} (hI : InvL g s₀ a s) {cur : Ptr}
    {T : List Root} (hT : CurOK p T₀ cur T) {n : BitVec 32} (hn : n.toNat < k)
    (hP : Seg s₀ f S B (.val cur) (k - n.toNat)) (d m : Nat) :
    PolRead s ({ cur with tags := T }.add d) m := by
  obtain ⟨-, -, ⟨-, -, hc, -⟩, -⟩ := Seg.cur hn hP
  obtain ⟨hh, hnd⟩ := hE (by omega) s hI.acts (fun b => by simp only [Mem.meta?, hI.inK.blocks])
    hI.inK.inCall.errno
  refine polRead_of_passesPtr _ ?_
  rcases hT with ⟨rfl, rfl⟩ | rfl
  · exact (St.passesPtr_of_blk_tags s (q := { cur with tags := T }) rfl rfl false).trans hh
  · exact (St.passesPtr_of_blk_tags s (q := cur) rfl rfl false).trans (hnd cur hc)

/-- The `getelementptr` to the current node's `next` field stays in the node. -/
theorem Seg.room {s : St} (hI : InvL g s₀ a s) {cur : Ptr} {n : BitVec 32} (hn : n.toNat < k)
    (hP : Seg s₀ f S B (.val cur) (k - n.toNat)) (T : List Root) {d : Nat} (hd : d ≤ 16) :
    Room s.mem { cur with tags := T } d := by
  obtain ⟨-, -, ⟨hr, -⟩, -⟩ := Seg.cur hn hP
  exact (hr.congr hI.inK.blocks).mono hd

/-- The current node's `next` field is a readable owned field, through the pointer the body holds
(`CurOK`): the head with the roots `T₀`, which keep `p`'s `llvm.ptrmask` anchors (`hM`), or a node
with its own roots; the guard reads no other root (`AccessOK.retag_kept`). -/
theorem Seg.field (hM : p.MasksKept { p with tags := T₀ }) {cur : Ptr} {T : List Root}
    (hT : CurOK p T₀ cur T) {n : BitVec 32} (hn : n.toNat < k)
    (hP : Seg s₀ f S B (.val cur) (k - n.toNat)) :
    FieldO (globOf s₀.mem) S B 8 ({ cur with tags := T }.add 8) := by
  obtain ⟨-, -, -, hf, -⟩ := Seg.cur hn hP
  refine ⟨hf.1.retag_kept rfl rfl ?_, hf.2.1, hf.2.2⟩
  rcases hT with ⟨rfl, rfl⟩ | rfl
  · exact hM
  · exact fun _ _ h => h

/-- The pointer the current node's `next` field holds is null or a node. -/
theorem Seg.next_nullOr {s : St} (hI : InvL g s₀ a s) {cur : Ptr} {n : BitVec 32}
    (hn : n.toNat < k) (hP : Seg s₀ f S B (.val cur) (k - n.toNat)) (T : List Root) :
    NullOr s.mem (ptrAns (globOf s₀.mem) ({ cur with tags := T }.add 8) f) := by
  obtain ⟨j, -, -, -, hs⟩ := Seg.cur hn hP
  rw [ptrAns_retag]
  exact LSegO.nullOr (fun q hq => Node.nullOr hI.inK.blocks hq) hs

/-- So that pointer is no poison, whatever the state the invariant holds of (`NullOr.ne_poison`):
the bytes the load reads need no refusal. -/
theorem Seg.next_ne_poison {cur : Ptr} {n : BitVec 32} (hn : n.toNat < k)
    (hP : Seg s₀ f S B (.val cur) (k - n.toNat)) (T : List Root) :
    ∀ s, InvL g s₀ a s → ptrAns (globOf s₀.mem) ({ cur with tags := T }.add 8) f ≠ .poison :=
  fun _ hI => (Seg.next_nullOr hI hn hP T).ne_poison

/-- The pointer the current node's `next` field holds has an address. -/
theorem Seg.next_addr {s : St} (hI : InvL g s₀ a s) {cur : Ptr} {n : BitVec 32}
    (hn : n.toNat < k) (hP : Seg s₀ f S B (.val cur) (k - n.toNat)) (T : List Root) :
    ((ptrAns (globOf s₀.mem) ({ cur with tags := T }.add 8) f).addr? s.mem).isSome = true := by
  obtain ⟨j, -, -, -, hs⟩ := Seg.cur hn hP
  rw [ptrAns_retag]
  refine LSegO.addr hI.null (fun q hq => ?_) hs
  obtain ⟨-, ⟨ad, had, -⟩, -⟩ := hq
  have : s.mem.addrOf q = some ad := by simpa [Mem.addrOf, Mem.meta?, hI.inK.blocks] using had
  simp [this]


/-- The head, compared with null in the entry block (`CmpsOK`). -/
theorem CmpsOK.head (hC : CmpsOK s₀ a p T₀ k) {s : St} (hI : InvL g s₀ a s) :
    NullCmpFree s (.val { p with tags := T₀ }) :=
  (hC s hI.acts).1

/-- The pointer the current node's `next` field holds, compared with null in the loop: null, or a
node of the caller's list (`CmpsOK`). -/
theorem CmpsOK.next (hC : CmpsOK s₀ a p T₀ k) {s : St} (hI : InvL g s₀ a s) {cur : Ptr}
    {n : BitVec 32} (hn : n.toNat < k) (hP : Seg s₀ f S B (.val cur) (k - n.toNat))
    (T : List Root) :
    NullCmpFree s (ptrAns (globOf s₀.mem) ({ cur with tags := T }.add 8) f) := by
  obtain ⟨j, -, -, -, hs⟩ := Seg.cur hn hP
  rw [ptrAns_retag]
  cases j with
  | zero =>
    rw [show ptrAns (globOf s₀.mem) (cur.add 8) f = .val Ptr.null from hs]
    exact NullCmpFree.null s
  | succ j =>
    obtain ⟨q, hq, hN, -⟩ := hs
    rw [hq]
    exact (hC s hI.acts).2 (by omega) q hN

end

section Blocks
variable (mdl : Module) (g : FnId) (s₀ : St) (a : Act) (p : Ptr) (T₀ : List Root) (k : Nat)
  (π : Perm) (f : BlockId × Nat → Option Byte) (S : BlockId × Nat → Prop) (B : BlockId → Prop)
  (call : CallTarget → M Ret)

theorem blk0 (hP : Seg s₀ f S B (.val p) k) (hN0 : NullOr s₀.mem (.val { p with tags := T₀ }))
    (hz : PPtr.val { p with tags := T₀ } = .val Ptr.null ↔ k = 0) (hC : CmpsOK s₀ a p T₀ k)
    (ρ : Env) : BT mdl g s₀ a p T₀ k π f S B call 0 ρ := by
  llvm_lvcgen [cutOf, envL] using CurOK.head, hC.head
  case icmpVal.h_1.h.h.hR.left => exact ‹InvL _ _ _ _›.null
  case icmpVal.h_1.h.h.hR.right => exact hN0.congr ‹InvL _ _ _ _›.inK.blocks
  case bb2.left => simp [μ]
  case bb2.right.left =>
    have hk0 : k = 0 := hz.mp (of_decide_eq_true ‹_›)
    subst hk0
    exact ⟨_, by env_eq⟩
  case bb1.left => simp [μ, Env.jump]

theorem blk1 (hE : LoadsOK s₀ a p T₀ k) (hC : CmpsOK s₀ a p T₀ k)
    (hM : p.MasksKept { p with tags := T₀ }) (hk : k < 2 ^ 31) (ρ : Env) :
    BT mdl g s₀ a p T₀ k π f S B call 1 ρ := by
  llvm_lvcgen [cutOf, envL]
    specs [ltripleL_checkInstEffect_load_policed (Φ := InvL g s₀ a),
      ltripleL_loadPtr_ownCells (π := π) (f := f) (InvL g s₀ a) (globOf s₀.mem)
        (fun _ h => globOf_blocks_congr h.inK.blocks)]
    using hE.polRead, Seg.room, Seg.field hM, Seg.next_nullOr, Seg.next_ne_poison, Seg.next_addr,
      InvL.null, hC.next
  all_goals
    have hn : n.toNat < k := ‹_›
    have hP : Seg s₀ f S B (.val cur) (k - n.toNat) := ‹_›
    obtain ⟨j, hj, -, -, hs⟩ := Seg.cur hn hP
    have hs1 := saddOverflow_one32 n (by omega)
    have hu1 := uaddOverflow_one32 n (by omega)
    have hn1 := toNat_add_one32 n (by omega)
    simp only [ptrAns_retag, hs1, hu1, Bool.or_false, PVal.poisonIf_false] at *
  case bb2.left => simp [μ]; omega
  case bb1.left => simp [μ, Env.jump, hn1]; omega
  case bb2.right.left =>
    have hj0 : j = 0 := (LSegO.null_iff (fun _ h => Node.ne_null h) hs).mp (of_decide_eq_true ‹_›)
    have : n + 1#32 = BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toNat_eq; rw [hn1]; simp; omega
    rw [← this]
    exact ⟨c, by env_eq⟩
  case bb1.right =>
    have hj0 : j ≠ 0 := fun h =>
      ‹¬_› (decide_eq_true ((LSegO.null_iff (fun _ h => Node.ne_null h) hs).mpr h))
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, -⟩ := id hs
    rw [hq] at hs
    simp only [hq]
    refine ⟨c, n + 1#32, by rw [hn1]; omega, q,
      by rw [hn1, show k - (n.toNat + 1) = j' + 1 by omega]; exact hs, q.tags, ?_, CurOK.node q⟩
    env_eq

theorem blk2 (ρ : Env) : BT mdl g s₀ a p T₀ k π f S B call 2 ρ := by
  have htop : ∀ s, InvL g s₀ a s → TopFrameEmpty s.mem := fun _ h => h.inK.frame
  llvm_lvcgen [cutOf, envL] specs [ltripleL_popFrame_kept s₀ (InvL g s₀ a) (fun _ h => h.inK)]
    using htop

end Blocks

/-- **`list_len`'s body inside the call from `s₀`**, as function `g` of any module, for either
entry: from the head `p` with the roots `T₀` (none, or the entry's), null exactly for the empty
list, under the top activation `a` letting the loads pass (`LoadsOK`) and the comparisons with null
(`CmpsOK`), over the owned links of the list (`Seg`), total: it returns `k`, gives the links back
and the caller its state (`St.KeptR s₀`); no UB. Each block is its own lemma (`blk0`-`blk2`). -/
theorem list_len_body (mdl : Module) (g : FnId) (s₀ : St) (a : Act) (p : Ptr) (T₀ : List Root)
    (k : Nat) (hk : k < 2 ^ 31) (π : Perm) (f : BlockId × Nat → Option Byte)
    (S : BlockId × Nat → Prop) (B : BlockId → Prop) (hP : Seg s₀ f S B (.val p) k)
    (hN0 : NullOr s₀.mem (.val { p with tags := T₀ }))
    (hz : PPtr.val { p with tags := T₀ } = .val Ptr.null ↔ k = 0) (hE : LoadsOK s₀ a p T₀ k)
    (hC : CmpsOK s₀ a p T₀ k) (hM : p.MasksKept { p with tags := T₀ })
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g llMod.f0) (0, #[.ptr (.val { p with tags := T₀ })]))
      (fun _ s _ r => InvL g s₀ a s ∧ ownCells S B π f r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (BitVec.ofNat 32 k))) ∧ St.KeptR s₀ s) ∧
        ownCells S B π f r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total_of (cutOf (envL p T₀ k (Seg s₀ f S B)) (InvL g s₀ a)
    (ownCells S B π f)) (μ k) _ (fun ⟨l, ρ⟩ => ?_) _).pre fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 => exact blk0 mdl g s₀ a p T₀ k π f S B call hP hN0 hz hC ρ
  | 1 => exact blk1 mdl g s₀ a p T₀ k π f S B call hE hC hM hk ρ
  | 2 => exact blk2 mdl g s₀ a p T₀ k π f S B call ρ
  | _ + 3 => exact LTriple.of_cutOf_false fun _ h => h

/-- The call from an entry that gives the body its environment and its state facts. -/
theorem list_len_call_of (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some llMod.f0) (q : Ptr)
    (k : Nat) (hk : k < 2 ^ 31) (π : Perm) (f : BlockId × Nat → Option Byte)
    (S : BlockId × Nat → Prop) (B : BlockId → Prop) (tys : List Ty) (s₀ : St) (a : Act)
    (T₀ : List Root) (hP : Seg s₀ f S B (.val q) k)
    (hN0 : NullOr s₀.mem (.val { q with tags := T₀ }))
    (hz : PPtr.val { q with tags := T₀ } = .val Ptr.null ↔ k = 0) (hE : LoadsOK s₀ a q T₀ k)
    (hC : CmpsOK s₀ a q T₀ k) (hM : q.MasksKept { q with tags := T₀ })
    (hent : Triple (enterFn {} mdl g [.ptr (.val q)] {} : M Env)
      (fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ NullBlk s.mem ∧ Seg s₀ f S B (.val q) k)
      (fun ρ _ s _ => ρ = #[.ptr (.val { q with tags := T₀ })] ∧ InvL g s₀ a s)
      (fun _ _ _ => False, DivPost.total)) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val q)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ NullBlk s.mem ∧ Seg s₀ f S B (.val q) k) ∧
        ownCells S B π f r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (BitVec.ofNat 32 k))) ∧ St.KeptR s₀ s) ∧
        ownCells S B π f r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val { q with tags := T₀ })] ∧ InvL g s₀ a s ∧ ownCells S B π f r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val q)] {} hent (ownCells S B π f)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ =>
    LTriple.pure_pre fun hρ => by
      subst hρ
      exact (list_len_body mdl g s₀ a q T₀ k hk π f S B hP hN0 hz hE hC hM _).pre
        fun _ _ _ _ ⟨hI, hr⟩ => ⟨hI, hr⟩

/-- **`list_len` over owned links**, total correctness, at default `-O1`: in every module `mdl` that
has `list_len` as its function `g`, from a caller state `s₀` where `list_len` is not active
(`norecurse`), with the null block, on an owned segment of `k < 2³¹` nodes the caller lets be read
and compared with null (`Seg`: the links owned at `π` in `S`, with the values `f`), the call returns
`k`, gives the links back and the caller its stack, blocks and contents (`St.KeptR`); no run has UB
or diverges. Any other owned memory passes the call (the frame rule). -/
theorem list_len_call_own (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some llMod.f0)
    (p : PPtr) (k : Nat) (hk : k < 2 ^ 31) (π : Perm) (f : BlockId × Nat → Option Byte)
    (S : BlockId × Nat → Prop) (B : BlockId → Prop) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr p], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ NullBlk s.mem ∧ Seg s₀ f S B p k) ∧
        ownCells S B π f r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (BitVec.ofNat 32 k))) ∧ St.KeptR s₀ s) ∧
        ownCells S B π f r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2.2.2) fun hP => ?_
  obtain ⟨q, rfl⟩ : ∃ q, p = .val q := by
    cases k with
    | zero => exact ⟨_, hP⟩
    | succ k => obtain ⟨q, hq, -⟩ := hP; exact ⟨q, hq⟩
  have hex : ∀ s : St, NullBlk s.mem → Seg s₀ f S B (.val q) k → s.mem.blocks = s₀.mem.blocks →
      (s.mem.meta? q.blk).isSome = true := fun s hn hs hb => by
    cases k with
    | zero =>
      cases PPtr.val.inj hs; obtain ⟨k0, hk0, -⟩ := hn; simp [Ptr.null, hk0]
    | succ k =>
      obtain ⟨⟨-, kk, hkk, -⟩, -, -⟩ := (LSegO.node hs).1
      rw [show s.mem.meta? q.blk = s₀.mem.meta? q.blk by simp only [Mem.meta?, hb], hkk]; rfl
  by_cases hb : q.blk = 0
  · -- a null head, the empty list: no root; the body never loads
    have hk0 : k = 0 := by
      cases k with
      | zero => rfl
      | succ k => exact absurd hb (LSegO.node hP).1.1.1
    subst hk0
    have hq0 : q = Ptr.null := PPtr.val.inj hP
    subst hq0
    refine list_len_call_of mdl g hg Ptr.null 0 hk π f S B tys s₀
      ((llMod.f0.attrs.meet {}).act s₀.mem.blocks.size) [] hP (.inl rfl) ⟨fun _ => rfl, fun _ => rfl⟩
      (fun h => absurd h (Nat.lt_irrefl 0))
      (fun s _ => ⟨NullCmpFree.null s, fun h => absurd h (Nat.lt_irrefl 0)⟩)
      (Ptr.masksKept_of_nil rfl) ⟨fun o s h ⟨hs, hna, hn, hseg⟩ => ?_⟩
    subst hs
    have hroot : rootsNeeded {} llMod.f0 {} [.ptr (.val Ptr.null)] = false := by
      root_simp [hb]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta (hex s hn hseg rfl) rfl rfl rfl rfl)) (.nil _ _), trivial, ?_, ?_⟩
    · rw [enterR_of_unrooted s hroot]; rfl
    · have hbk : (enterR {} g llMod.f0 {} [.ptr (.val Ptr.null)] s).2.mem.blocks = s.mem.blocks := by
        rw [enterR_mem]; rfl
      exact ⟨⟨InCallR.enter _ _ _ _ _ s,
        by rw [enterR_mem]; exact enterSt_topFrameEmpty {} g (llMod.f0.attrs.meet {}) s, hbk,
        by rw [enterR_mem]; rfl⟩, NullBlk.congr hbk hn, by rw [enterR_of_unrooted s hroot]; rfl⟩
  · -- a node: `%p` gets a root
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
      cases k with
      | zero => exact absurd (by rw [PPtr.val.inj hP]; rfl) hb
      | succ j => exact ⟨j, rfl⟩
    obtain ⟨hN, -, -⟩ := LSegO.node hP
    have hc : s₀.CallerPasses q false := hN.2.2.1
    have hN4 : NullCmpFree s₀ (.val q) := hN.2.2.2
    -- `list_len`'s `%p` is `captures(address_is_null)`: its shadow lets the null check through.
    have hll : ∀ sh ∈ (llAct s₀ q.blk).params, CaptureAddress.isNull ≤ sh.addr := by
      intro sh hsh
      simp only [llAct, List.mem_singleton] at hsh
      subst hsh
      exact Or.inr (Or.inl rfl)
    have hroot : rootsNeeded {} llMod.f0 {} [.ptr (.val q)] = true := by root_simp [hb]
    have hact : rootAct {} llMod.f0 {} [.ptr (.val q)] s₀ = llAct s₀ q.blk := by
      root_simp [llAct, hb]
    have hi₀ : ({ q with tags := rt s₀ q } : Ptr).inrFree = true :=
      List.all_eq_true.mpr fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · rfl
        · exact List.all_eq_true.mp (callerPasses_inrFree hc) r (List.mem_filter.mp hr).1
    obtain ⟨-, ⟨ad, had, h0⟩, -⟩ := hN
    -- The head's roots in the body: the entry's, whose id no caller activation has, and the
    -- caller's, pruned (`rt`).
    have hC : CmpsOK s₀ (llAct s₀ q.blk) q (rt s₀ q) (j + 1) := fun s hs =>
      ⟨NullCmpFree.cons hs hll (NullCmpFree.of_sub hN4 fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · refine .inr fun x i kp he => ?_
            cases he
            exact List.all_eq_true.mpr fun b hb => by simpa using Nat.ne_of_lt (hc.1.2 b hb)
          · exact .inl (List.mem_filter.mp ht).1),
        fun _ q' hN' => NullCmpFree.cons hs hll hN'.2.2.2⟩
    refine list_len_call_of mdl g hg q (j + 1) hk π f S B tys s₀ (llAct s₀ q.blk) (rt s₀ q) hP
      (.inr ⟨_, ad, rfl, had, h0, hi₀⟩)
      ⟨fun he => absurd (congrArg Ptr.blk (PPtr.val.inj he)) hb, fun h => absurd h (by omega)⟩
      ?_ hC (Ptr.masksKept_argRoot q _ _ _ _) ⟨fun o s h ⟨hs, hna, hn, hseg⟩ => ?_⟩
    · intro _ s hs hmeta hen
      have hm : ∀ q : Ptr, (s.mem.meta? q.blk).map (·.kind) = (s₀.mem.meta? q.blk).map (·.kind) :=
        fun q => by rw [hmeta]
      refine ⟨St.passesPtr_enter hs (St.passesPtr_pruneRoots hc.2.2 (acts := acts s₀)
          fun _ h => List.mem_cons_of_mem _ h) (Ptr.pruneRoots_not_ofAct hc.2.1 _)
          (Nat.pos_iff_ne_zero.mp hc.1.1)
          (List.all_eq_true.mpr fun b hb => by simpa [llAct] using Nat.ne_of_lt (hc.1.2 b hb))
          (i := 0) (keep := .none) rfl rfl rfl (hm _),
        fun q hq => passesPtr_cons hs hq.2.2 ?_ (hm q)⟩
      rw [Act.passes_of_foreign (List.any_eq_false.mpr fun r hr => by
        simp [llAct, Root.ofAct_eq_false_of_below (List.all_eq_true.mp hq.2.1 r hr)])]
      rfl
    · subst hs
      have he := EnteredR.enter (f := g) s hroot
      refine (Spec.enterFnR hg rfl _ _).le_wp o s h
        ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
          (PtrArgOK.of_meta (hex s hn hseg rfl) rfl rfl rfl rfl)) (.nil _ _), trivial, ?_, ?_⟩
      · rw [enterR_of_rooted s hroot, rootVals_eq q hb s]; rfl
      · have hbk : (enterR {} g llMod.f0 {} [.ptr (.val q)] s).2.mem.blocks = s.mem.blocks := by
          rw [enterR_mem]; rfl
        exact ⟨⟨he.inCall, he.frame, hbk, by rw [enterR_mem]; rfl⟩, NullBlk.congr hbk hn,
          he.acts.trans (by rw [hact])⟩

/-! ## The whole-state statements, from the native contract

`list_len_rel` asks the list as loads see it (`LSegR`, a `PtrChain`). Its links, owned in full
with what the memory holds there, form an owned segment of the same nodes
(`own_lsegO_of_ptrChain`), which is what `list_len_call_own` asks. The one added hypothesis is
`Mem.Wf` at the call: a local triple says nothing of a memory outside the invariant. -/

/-- **`list_len`, total correctness, at default `-O1`, on a list linked by any code**: on a
null-terminated list of `k < 2³¹` nodes whose pointers may carry roots (`LSegR`: each node one the
caller lets be read, `StG.CallerPasses`, and compared with null, `NullCmpFree`; with the null block
at address 0), from a caller state `s₀` with a well-formed memory where `list_len` is not active
(`norecurse`), the call returns `k` and gives the caller its stack, blocks and contents back
(`St.KeptR`; with them the list, `LSegR.keptR`); no run has UB or diverges.

A list linked by Clang's default `-O1` code qualifies: its node pointers carry the roots of the
activations that stored them, and the caller lets reads through them pass and lets them be compared
with null (for one whose activations restrict nothing, when those roots name ended activations that
keep everything: `callerPasses_of_ended`, `nullCmpFree_of_ended`). The
loads in the body see each node pointer with the roots it was stored with (a load of a pointer
keeps its roots), the head with the entry's root above the caller's. From the native contract
`list_len_call_own`.

Scope: the module has only this function; any argument types, no call-site attribute. -/
theorem list_len_rel (p : PPtr) (k : Nat) (hk : k < 2 ^ 31) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ NullBlk s.mem ∧ LSegR s s.mem p k ∧ s.mem.Wf⦄
      Module.call {} llMod ⟨.fn 0, [.ptr p], tys, {}⟩
    ⦃Post s₀ k; ET⦄ := by
  refine ⟨fun o s h hp => ?_⟩
  obtain ⟨hs, hna, hn, hseg, hW⟩ := hp
  subst hs
  obtain ⟨hown, hO⟩ := own_lsegO_of_ptrChain hseg
  refine (triple_of_ltripleL_pure (list_len_call_own llMod 0 llMod.get_f0 p k hk Perm.full
    (fun l => s.mem.contents[l]?) (chainCells 8 8 s.mem p k) (chainBlks 8 8 s.mem p k) tys s)
    (Φ := fun _ s' _ => s' = s) (Ψ := Post s k) (fun _ s' _ hs' => ?_)
    (fun _ _ _ _ _ _ _ _ h => h)).le_wp o s h rfl
  subst hs'
  exact ⟨hW, ⟨rfl, hna, hn, hO⟩, hown⟩

end

end Native

section
variable {w : Who}

/-- **`list_len` from a caller whose activations restrict nothing, on a list with root-free nodes**
(`list_len_rel` with `LSeg.toR`): from a caller state `s₀` with a well-formed memory where
`list_len` is not active, whose activations restrict no access based on none of their parameters
(`StG.untaggedFree`) and whose activation ids are fresh (`StG.IdsBelow`), on a null-terminated list
of `k < 2³¹` nodes without roots (`LSeg`), the call returns `k`; the list is unchanged and the
caller gets its stack, blocks and contents back (`St.KeptR`); no run has UB or diverges.
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem list_len_spec (p : PPtr) (k : Nat) (hk : k < 2 ^ 31) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
        s.addrs.errno = none) ∧ NullBlk s.mem ∧ LSeg s.mem p k ∧ s.mem.Wf⦄
      Module.call {} llMod ⟨.fn 0, [.ptr p], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (BitVec.ofNat 32 k))) ∧ LSeg s.mem p k ∧
      St.KeptR s₀ s; ET⦄ :=
  ⟨fun o s h ⟨hs, hna, ⟨hu, hids, hen⟩, hn, hseg, hW⟩ =>
    Triple.entails_wp_of_post (list_len_rel p k hk tys s₀)
      (fun _ _ _ _ ⟨hr, hkr⟩ => ⟨hr, (hs ▸ hseg).congr hkr.blocks hkr.contents, hkr⟩) o s h
      ⟨hs, hna, hn, hseg.toR hu hids hen, hW⟩⟩

end

/-! ## A list linked by Clang's default `-O1` `push` meets the precondition but for `Mem.Wf`

```c
struct node { int val; struct node *next; };
void push(struct node **h, struct node *n) { n->next = *h; *h = n; }
```

`pushMod` is Clang's default `-O1` output of it (`bench/b2/gen.sh`'s flags): `%h` is `nofree
noundef captures(none)`, `%n` `noundef initializes((8, 16))` without `captures`, so entering `push`
roots `%n` with `arg id 1 .all` and the store `*h = n` keeps that root (`Root.live`: it lets
everything through once `push` has returned). `pushBuild` is an unattributed caller at the
program's start, without activation: three stack blocks `h`, `n1`, `n2`, `*h = NULL`, then
`push(&h, n1)` and `push(&h, n2)`. At the zero oracle (`IR/Sem/Harness.lean`), the state it
ends in and its head `*h` meet `list_len_rel`'s precondition with `k = 2` but for `Mem.Wf`
(decided by `listPreB`, sound by `listPreB_sound`). `Mem.Wf` is not checked here: it is expected
of the harness's run from `Mem.Wf.empty`, the stack allocations, the store and `Module.call_wf`,
but not proved for it (`runAt_wf` covers `IR.runAt`'s returning runs only). Each node carries the
root of an ended `push` activation that keeps everything (the form `callerPasses_of_ended` takes),
and `list_len` called from that state returns `2`. A check at one oracle and one caller, not a
proof for every caller. -/

ll_def pushMod "; ModuleID = 'push.c'
source_filename = \"push.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable
define dso_local void @push(ptr nofree noundef captures(none) %h, ptr noundef initializes((8, 16)) %n) local_unnamed_addr #0 {
entry:
  %0 = load ptr, ptr %h, align 8, !tbaa !9
  %next = getelementptr inbounds nuw i8, ptr %n, i64 8
  store ptr %0, ptr %next, align 8, !tbaa !12
  store ptr %n, ptr %h, align 8, !tbaa !9
  ret void
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{!\"Homebrew clang version 23.1.3\"}
!4 = !{!5, !6, i64 0}
!5 = !{!\"__libc_errno\", !6, i64 0}
!6 = !{!\"int\", !7, i64 0}
!7 = !{!\"omnipotent char\", !8, i64 0}
!8 = !{!\"Simple C/C++ TBAA\"}
!9 = !{!10, !10, i64 0}
!10 = !{!\"p1 _ZTS4node\", !11, i64 0}
!11 = !{!\"any pointer\", !7, i64 0}
!12 = !{!13, !10, i64 8}
!13 = !{!\"node\", !6, i64 0, !10, i64 8}
"

section
variable [Who]

/-- `Node`, decided (`nodeB_sound`). -/
def nodeB (s : St) (m : Mem) (q : Ptr) : Bool :=
  q.blk != 0 &&
    (match m.meta? q.blk with
     | some k => decide (q.off.toNat + 16 ≤ k.size) && decide (q.off.toNat + 16 < 2 ^ 63)
     | none => false) &&
    (match m.addrOf q with
     | some ad => ad != 0
     | none => false) &&
    q.tags.all (Root.below s.nextAct) && s.passesPtr q false &&
    !s.addrCaptureBarredAt .isNull q

end

section
variable {w : Who}

theorem nodeB_sound {s : St} {m : Mem} {q : Ptr} (hids : s.IdsBelow) (h : nodeB s m q = true) :
    Node s m q := by
  simp only [nodeB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, hr⟩, ha⟩, ht⟩, hp⟩, hn⟩ := h
  refine ⟨⟨h0, ?_⟩, ?_, ⟨hids, ht, hp⟩, fun r hr => by cases hr; simpa using hn⟩
  · split at hr
    · rename_i k hk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact ⟨k, hk, hr⟩
    · cases hr
  · split at ha
    · rename_i ad had; exact ⟨ad, had, by simpa using ha⟩
    · cases ha

end

section
variable [Who]

/-- `LSegR`, decided (`lsegB_sound`). -/
def lsegB (s : St) (m : Mem) : PPtr → Nat → Bool
  | p, 0 => p == .val Ptr.null
  | .val q, k + 1 => nodeB s m q &&
      match m.load .ptr (.val (q.add 8)) 8 with
      | .ok (.ptr nx) => lsegB s m nx k
      | _ => false
  | _, _ + 1 => false

end

section
variable {w : Who}

theorem lsegB_sound {s : St} {m : Mem} (hids : s.IdsBelow) :
    ∀ {p : PPtr} {k : Nat}, lsegB s m p k = true → LSegR s m p k
  | p, 0, h => show p = .val Ptr.null by simpa [lsegB] using h
  | .val q, k + 1, h => by
    simp only [lsegB, Bool.and_eq_true] at h
    obtain ⟨hn, hl⟩ := h
    split at hl
    · rename_i nx hnx; exact ⟨q, rfl, nodeB_sound hids hn, nx, hnx, lsegB_sound hids hl⟩
    · cases hl
  | .noprov _ .., _ + 1, h => by simp [lsegB] at h
  | .poison, _ + 1, h => by simp [lsegB] at h

end

section
variable [Who]

/-- **`list_len_rel`'s precondition but for `Mem.Wf`, on the caller's state `s` and a head `p` of
`k` nodes, decided** (`listPreB_sound`): fresh activation ids, `list_len` not active, the null
block, the list. -/
def listPreB (s : St) (p : PPtr) (k : Nat) : Bool :=
  decide (0 < s.nextAct) && s.acts.all (·.id < s.nextAct) && !s.active.contains 0 &&
    (match s.mem.meta? 0 with
     | some b => b.addr == 0 && !b.unnamed && !b.label
     | none => false) &&
    lsegB s s.mem p k

end

section
variable {w : Who}

theorem listPreB_sound {s : St} {p : PPtr} {k : Nat} (h : listPreB s p k = true) :
    0 ∉ s.active ∧ NullBlk s.mem ∧ LSegR s s.mem p k := by
  simp only [listPreB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h0, ha⟩, hna⟩, hn⟩, hl⟩ := h
  have hids : s.IdsBelow := ⟨h0, fun b hb => by simpa using List.all_eq_true.mp ha b hb⟩
  refine ⟨by simpa using hna, ?_, lsegB_sound hids hl⟩
  split at hn
  · rename_i b hb
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hn
    exact ⟨b, hb, hn.1.1, hn.1.2, hn.2⟩
  · cases hn

end

section
variable [Who]

/-- An `alloca` of `size` bytes in the top frame (`Mem.alloca`, at the oracle's address `0`). -/
def allocM (size : Nat) : M Ptr := do
  let (p, m) ← IR.liftExcept ((← getMem).alloca size 8 false 0)
  setMem m
  return p

/-- **A caller linking a list through `push`**, without activation: `h`, `n1`, `n2` on its stack,
`*h = NULL`, `push(&h, n1)`, `push(&h, n2)`; it returns `h`. -/
def pushBuild : M Ptr := do
  let h ← allocM 8
  let n1 ← allocM 16
  let n2 ← allocM 16
  memWrite (·.store .ptr (.val h) (.ptr (.val Ptr.null)) 8)
  let _ ← Module.call {} pushMod ⟨.fn 0, [.ptr (.val h), .ptr (.val n1)], [], {}⟩
  let _ ← Module.call {} pushMod ⟨.fn 0, [.ptr (.val h), .ptr (.val n2)], [], {}⟩
  return h

/-- The state `pushBuild` ends in at the zero oracle, run by the main thread, and the head `*h` there. -/
def pushed : Option (St × PPtr) :=
  match LLVM2Lean.IR.Harness.runAt (haveI : Who := Who.main; pushBuild) with
  | some (_, .ok h, s) =>
    match s.mem.load .ptr (.val h) 8 with
    | .ok (.ptr p) => some (s, p)
    | _ => none
  | _ => none

end

-- `list_len_rel`'s precondition but for `Mem.Wf` holds there for the head and `k = 2`
-- (`listPreB_sound`)
#guard (pushed.map fun (s, p) => listPreB s p 2) == some true
-- the nodes carry the roots `push` gave its `%n`, of activations `2` and `1`, both ended (no
-- activation left, `nextAct = 3`): `callerPasses_of_ended`'s form
#guard (pushed.map fun (s, p) => (s.acts.isEmpty, s.nextAct, match p with
  | .val q => (q.tags, match s.mem.load .ptr (.val (q.add 8)) 8 with
    | .ok (.ptr (.val q')) => q'.tags
    | _ => [])
  | _ => ([], []))) == some (true, 3, [.arg 2 1 .all], [.arg 1 1 .all])
-- and `list_len` called from there returns `2`
#guard (pushed.bind fun (s, p) =>
  LLVM2Lean.IR.Harness.value? (haveI : Who := Who.main; Module.call {} llMod ⟨.fn 0, [.ptr p], [], {}⟩)
    Orc.zero s).map
    (fun | .ret v => v == .int 32 (.val 2) | _ => false) == some true

end BenchProofs.B2.ListLen
