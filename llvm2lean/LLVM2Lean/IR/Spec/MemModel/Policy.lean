import LLVM2Lean.IR.Spec.MemModel.Lens
import FVM.Core.Memory.Policy
import LLVM2Lean.IR.Sem.Frame
import LLVM2Lean.IR.Memory.Model.Sep
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# LLVM's access policy: an instance of the Core's `Policy`

(coverage class 4(a); docs: what LLVM2Lean takes from FVM, "The access policy")

The checks LLVM makes of each memory access against its activations (`accessCheck`, `checkEffect`,
`IR/Sem/State.lean`, `IR/Sem/Effect.lean`) as one access policy of the Core (`Policy`,
`FVM/Core/Memory/Policy.lean`), over LLVM's memory instance at the semantic state
`St`:

1. **The policy state** `PolSt`: the thread-local part, the running thread's activations with their
   shadows (`St.acts`: the `initializes` marks and the exact `noalias` shadows among them), the
   pointers the environment holds (`St.envHeld`), the next activation id and the `tagged` flag. It
   is reached by the lens `polA`, disjoint from the memory's lens `stL` (`polA_disj`), and writing
   the two commutes (`polA_comm`). At `St` the shared part is empty: no other thread's activation
   reaches the whole memory (`instHeapRegMem`).
2. **The requests** `LReq β`, each with its answer type `β`.
3. **The observer** `obs`: the operation that reads what a request's check needs, the fixed
   fields of the block it names (`Op.fixedOf`), which are settled where the block exists. It
   answers a function of the global part and leaves the memory as it is (`run_obs`), so the
   observed step is the policy step of the policy read through that function
   (`policyStepObs_eq_comap`): the Core's rules then apply (`LTriple.policedObs`).
4. **The policy** `pol`, at the policy state and the fixed fields the observer answers. The
   semantics' check is the policy, request by request (`pol_check`).

**Exact `noalias`.** The activations' `noalias` shadows are part of the policy state. The
semantics gives a parameter one only under `SemCfg.noaliasExact` (`bindRoots`), so the same policy
judges both modes: it refuses an access that a shadow refuses (`naAccess`) and only then, which is
what the semantics does in each mode, since every check is the semantics' own (`pol_check`).

**What is not a policy step yet.** The checks are (`checkEffect_eq_policy` and the equations
after it), but the semantics also writes the policy state outside them:
* `StG.noteHeld` (`exposeR`: `ptrtoint`'s exposure; an external call's captures) adds to
  `envHeld` through `heldAdd`, which reads the block's escape mark. The root sets do not depend on
  that mark (`rootSetsIn_records`), so the checks need no escape observer; the held pointers do,
  and the mark is not settled (`not_settled_escapedBool`), so a `noteHeld` request needs an
  observer wider than `fixedOf`: the block's record, or an escape observer.
* `pushAct`, `bindRoots` and `popFrame` write `acts`, `nextAct` and `tagged`.
A proof that carries a fact on `polA.get s` across `ptrtoint`, a capturing external call or a call
needs those steps as requests, or a call rule that carries it (gap (b) below; the ownership
logic's carries such a fact across a callee whose contract leaves `KeptG`, when the fact reads the
activations exactly and the root flag and the next id only monotonically, `keptGStable_pol`,
`IR/Own/PolicyCall.lean`).
-/

namespace LLVM2Lean.Memory

open FVM FVM.Memory FVM.SemM MemModel

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type}
  {PS : Type} {Req : Type → Type} {Err' : Type}

/-- **A policy read through a function** `f` of what the memory gives: the check at `f g`. -/
def Policy.comap {G G' : Type} (f : G' → G) (pol : Policy PS G Req Err') : Policy PS G' Req Err' :=
  fun p g r => pol p (f g) r

/-- **The observed step is a policy step** when the request's observer answers a function `f` of
the global part and leaves the memory as it is: the step of the policy read through `f`. The
case `f = id` is `observe_policyStepAt`. -/
theorem policyStepObs_eq_comap {L : Lens σ μ} {ι : Err → ε} {A : Lens σ PS}
    {ιp : Err' → ε} {G : Type} {obs : {β : Type} → Req β → Op G} {pol : Policy PS G Req Err'}
    {β : Type} {r : Req β} {f : Γ → G}
    (hobs : ∀ m : μ, MemModel.run (obs r) m = .ok (f (glob m), m)) :
    (policyStepObs L ι A ιp obs pol r : SemM ε σ E β) = policyStep L A ιp (Policy.comap (pol := pol) f) r :=
  SemM.ext fun o s => by
    rw [policyStepObs, run_bind, run_memOp, hobs]
    dsimp only
    rw [L.set_get]
    rfl

/-- **A policed access at the observed step**: the observed policy step, then the memory operation
its answer selects, from that operation's `LocalG` (`LTriple.policed`, through
`policyStepObs_eq_comap`). The policy state `p` and a fact `φ` on the global part fix the verdict
at what the observer reads (`f g`). -/
theorem LTriple.policedObs [LawfulMemModel μ] {L : Lens σ μ} {A : Lens σ PS}
    {ιp : Err' → ε} {G : Type} {obs : {β : Type} → Req β → Op G} {pol : Policy PS G Req Err'}
    {β : Type} {r : Req β} {f : Γ → G} {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (hA : LensDisjoint L A) {γ : Type} {ι : Err → ε}
    (hobs : ∀ m : μ, MemModel.run (obs r) m = .ok (f (glob m), m)) {p p' : PS} {d : β}
    {φ : Γ → Prop} (hpol : ∀ g, φ g → pol p (f g) r = .ok (p', d)) (op : β → Op γ)
    {G₀ : Γ → Prop} {pre : MProp Blk Loc Cell Info} {post : γ → MProp Blk Loc Cell Info}
    {G' : γ → Γ → Γ → Prop} {fails : Err → Prop} {ψ : γ → Γ → Prop}
    (hloc : LocalG μ (op d) G₀ pre post G' fails) (hG : ∀ g, φ g → G₀ g)
    (hψ : ∀ v g g', φ g → G' v g g' → ψ v g')
    (hE : ∀ e, fails e → ∀ s hi res, pre res → QE (ι e) s hi res) :
    LTriple L (policyStepObs L ι A ιp obs pol r >>= fun d => (FVM.Memory.memOp L ι (op d) : SemM ε σ E γ))
      (fun _ s _ res => (A.get s = p ∧ φ (glob (L.get s))) ∧ pre res)
      (fun v _ s _ res => (A.get s = p' ∧ ψ v (glob (L.get s))) ∧ post v res) QE D := by
  rw [policyStepObs_eq_comap hobs]
  exact LTriple.policed (pol := Policy.comap (pol := pol) f) hA hpol op hloc hG hψ hE

end LLVM2Lean.Memory

namespace LLVM2Lean.IR.MemInst

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.Memory LLVM2Lean.Memory MemModel

/-! ## The policy state -/

/-- **LLVM's policy state, its thread-local part**: the running thread's
activations, innermost first, with their limits and shadows (`St.acts`); the pointers the
environment holds (`St.envHeld`); the id of the next activation that makes roots (`St.nextAct`);
whether a pointer may carry a root (`St.tagged`); the running thread's `errno` object
(`Addrs.errno`), whose accesses the activations judge under `errnomem` (`StG.errnoAt`). -/
structure PolSt where
  acts : List Act := []
  envHeld : List (BlockId × List Root) := []
  nextAct : Nat := 1
  tagged : Bool := false
  errno : Option Ptr := none
  deriving Inhabited

/-- `s` with the policy state `p`. -/
def PolSt.setIn (p : PolSt) (s : St) : St :=
  { s with acts := p.acts, envHeld := p.envHeld, nextAct := p.nextAct, tagged := p.tagged,
           addrs := { s.addrs with errno := p.errno } }

/-- **The lens to the policy state** of `St`: its five fields. -/
def polA : Lens St PolSt where
  get s := ⟨s.acts, s.envHeld, s.nextAct, s.tagged, s.addrs.errno⟩
  set := PolSt.setIn
  get_set _ _ := rfl
  set_get s := by cases s; rfl
  set_set _ _ _ := rfl

/-- The policy state and the memory are disjoint components of `St`. -/
theorem polA_disj : LensDisjoint stL polA := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Writing the policy state and writing the memory commute. -/
theorem polA_comm (p : PolSt) (m : Mem) (s : St) :
    polA.set p (stL.set m s) = stL.set m (polA.set p s) := rfl

@[simp] theorem polA_get_acts (s : St) : (polA.get s).acts = s.acts := rfl
@[simp] theorem polA_get_errno (s : St) : (polA.get s).errno = s.addrs.errno := rfl

/-! ## The requests and the observer -/

/-- **The requests of LLVM's policy**, each with its answer type:
* `check b x cands n write mark`: the verdict on an access of the bytes `[x, x + n)` of block `b`
  through a pointer carrying one of the root sets `cands` (a write when `write`; `mark`: a store
  may mark `initializes` bytes), `accessCheck`'s: nothing to note (`none`: no such block, or every
  activation quiet), or the block's fixed fields and the offsets of the unmarked `initializes`
  bytes a read reads; the activations' new shadows go to the policy state;
* `access p n write`: the effect check of an access of `n` bytes through `p` (`checkEffect`): the
  offsets of the bytes the read sees as poison, `[]` for a write;
* `read p n`: the effect check of a read (`checkRead`): a read only a right `none` forbids judged
  with those rights read as `read` (`readAccessAt`); its mask, and what it leaves for after the
  read (`readInitsAt`: the unmarked `initializes` bytes, also in the mask, and the reason of a
  deferred `unsupported`, which the read site throws, `poisonInits`);
* `atomicWrite p n`: the effect check of an atomic write (`checkAtomicWrite`: an atomic `store`,
  the module's and the thread library's, and a volatile one): undefined behaviour on an unmarked `initializes` byte
  (LangRef `initializes`: "If the byte is stored with a volatile or atomic write, the behavior is
  undefined"), else the write's check; nothing masked, nothing to poison;
* `storeBack q n`: the read of a `writable` argument's store-back (`storeBackRead`): the offsets
  stored back poison, none for `n = 0` or on the fast path, the read's mask when the activations
  let the read pass, every byte when they refuse it. Never undefined behaviour itself: the
  store-back's write, checked after every argument's read (`checkStoreBacks`), is;
* `free b via`: the `nofree` check of a free of block `b` through `via` (`checkFree`);
* `stackFree`: the other threads' judgement of the free of a thread's stack at `pthread_exit`
  (`checkStackFree`), which no other thread's activation makes at `St`; the other stack ends are
  not frees and are not judged;
* `exit i`: at a normal return, the `initializes` shadow of parameter `i` of the returning
  activation (`finalizeInit`), whose unmarked ranges the exit writes poison. -/
inductive LReq : Type → Type where
  | check (b : BlockId) (x : Nat) (cands : List (List Root)) (n : Nat) (write mark : Bool) :
      LReq (Option (Fixed × List Nat))
  | access (p : PPtr) (n : Nat) (write : Bool) : LReq (List Nat)
  | read (p : PPtr) (n : Nat) : LReq (List Nat × Option InitPz)
  | atomicWrite (p : PPtr) (n : Nat) : LReq (List Nat × Option InitPz)
  | storeBack (q : Ptr) (n : Nat) : LReq (List Nat)
  | free (b : BlockId) (via : Option Ptr) : LReq Unit
  | stackFree : LReq Unit
  | exit (i : Nat) : LReq (Option ParamShadow)

/-- The block a pointer names, `0` for one without provenance. -/
def ptrBlk : PPtr → BlockId
  | .val q => q.blk
  | _ => 0

/-- The block a request names, whose fixed fields its check reads (`0` when it reads none). -/
def LReq.blk : {β : Type} → LReq β → BlockId
  | _, .check b .. => b
  | _, .access p .. => ptrBlk p
  | _, .read p _ => ptrBlk p
  | _, .atomicWrite p _ => ptrBlk p
  | _, .storeBack q _ => q.blk
  | _, .free b _ => b
  | _, .stackFree => 0
  | _, .exit _ => 0

/-- **The observer**: a request's check reads the fixed fields of the block it names. -/
def obs {β : Type} (r : LReq β) : Op (Option Fixed) := .fixedOf r.blk

/-- The fixed fields of block `b`, read off the global part (`fixedOf_glob`). -/
def Glob.fixedOf (g : Glob) (b : BlockId) : Option Fixed := (g.blocks[b]?).map (·.fixed)

/-- The fixed fields read off the global part are the memory's. -/
theorem glob_fixedOf (m : Mem) (b : BlockId) : (globOf m).fixedOf b = m.fixedOf b :=
  (fixedOf_glob m b).symm

/-- **The observer answers a function of the global part** and leaves the memory as it is. -/
theorem run_obs {β : Type} (r : LReq β) (m : Mem) :
    MemModel.run (obs r) m = .ok ((globOf m).fixedOf r.blk, m) := by
  show withMem m (.ok (m.fixedOf r.blk)) = _
  rw [fixedOf_glob]; rfl

/-! ## The policy -/

/-- The block record the checks see for fixed fields `f`: they read its kind and size only. -/
def recOf (f : Fixed) : BlockMeta := { f with live := .alive }

/-- **The verdict on an access, at the activations `acts` and the fixed fields `k?` of the
accessed block**: `accessCheck`'s, the activations' mark test being the block id's
(`Mem.since`). -/
def checkAt (acts : List Act) (k? : Option Fixed) (b : BlockId) (x : Nat)
    (cands : List (List Root)) (n : Nat) (write mark : Bool) :
    Except String (Option (Fixed × List Act × List Nat)) := do
  if let some why := cands.findSome? (rootsForbid acts · x n write) then throw why
  let some f := k? | return none
  if acts.any (fun a => cands.any fun T => a.forbids Mem.since (a.basedOn T) b (recOf f) write)
  then
    throw s!"memory(...): the function {if write then "writes" else "reads"} memory it may not \
      access"
  if acts.all (·.quiet) then return none
  let (acts', pz) ← Act.accessAll b cands x n write mark acts
  return some (f, if write then acts'.map (Act.noteWrite Mem.since b (recOf f) x n) else acts',
    pz)

/-- Block `b` holds the `errno` object of the policy state `p` (`StG.errnoAt`). -/
def PolSt.errnoAt (p : PolSt) (b : BlockId) : Bool :=
  match p.errno with
  | some q => q.blk == b
  | none => false

/-- `accessCheck` at the policy state `p` and the fixed fields `k?` of block `b`: `checkAt` with
the activations' rights read as an access to the `errno` object reads them (`Act.errnoView`),
set back after (`Act.unerrno`). -/
def checkAtE (p : PolSt) (k? : Option Fixed) (b : BlockId) (x : Nat) (cands : List (List Root))
    (n : Nat) (write mark : Bool) : Except String (Option (Fixed × List Act × List Nat)) :=
  if p.errnoAt b && k?.any (·.kind.errnoKind) then
    (·.map fun (f, acts, pz) => (f, Act.unerrno p.acts acts, pz)) <$>
      checkAt (p.acts.map Act.errnoView) k? b x cands n write mark
  else checkAt p.acts k? b x cands n write mark

/-- A root's verdict reads the activations' ids alone. -/
theorem rootsForbid_map_ids (acts : List Act) (g : Act → Act) (hg : ∀ a, (g a).id = a.id)
    (T : List Root) (x n : Nat) (w : Bool) :
    rootsForbid (acts.map g) T x n w = rootsForbid acts T x n w := by
  have h : ∀ i : Nat, (acts.map g).any (·.id == i) = acts.any (·.id == i) := by
    intro i; simp [List.any_map, Function.comp_def, hg]
  unfold rootsForbid
  simp only [h]

/-- **The root sets pointer `q` may carry**, the environment holding `held` (`rootSetsIn`, which
does not depend on the block records: `rootSetsIn_records`). -/
def candsOf (held : List (BlockId × List Root)) (q : Ptr) : List (List Root) :=
  rootSetsIn held (fun _ => none) q

/-- **The root sets do not depend on the block records**: a pointer the environment produced into
a block it holds no entry for carries its own roots, whether the block escaped or not. -/
theorem rootSetsIn_records (held : List (BlockId × List Root)) (rd : BlockId → Option BlockMeta)
    (q : Ptr) : rootSetsIn held rd q = candsOf held q := by
  unfold candsOf rootSetsIn heldIn
  cases q.tags.contains .env with
  | false => rfl
  | true =>
    cases held.filter (·.1 == q.blk) with
    | cons e es => rfl
    | nil =>
      cases recEscaped rd q.blk with
      | false => rfl
      | true => simp [recEscaped]

/-- `accessVerdict` at the policy state `p` and the fixed fields `k?` of `q`'s block. -/
def verdictAt (p : PolSt) (k? : Option Fixed) (q : Ptr) (n : Nat) (write mark : Bool) :
    Except String (Option (Fixed × List Act × List Nat × List Nat)) := do
  let cands := candsOf p.envHeld q
  match ← checkAtE p k? q.blk q.off.toNat cands n write mark with
  | none => return none
  | some (f, acts, pz) =>
    return some (f, acts, pz, if write then [] else
      cands.flatMap fun T =>
        unreadBytes Mem.since { q with tags := T } (recOf f) q.off.toNat n
          (if p.errnoAt q.blk && k?.any (·.kind.errnoKind) then acts.map Act.errnoView
            else acts))

/-- The fast path at the policy state (`StG.accessFree` at `St`): no pointer carries a root and
no activation restricts memory. -/
def PolSt.accessFree (p : PolSt) : Bool :=
  !p.tagged && p.acts.all (·.mem == .readwrite) &&
    (p.errno.isNone || p.acts.all (·.errnomem == .readwrite))

/-- `checkEffect`'s verdict at the policy state `p` and the fixed fields `k?` of `ptr`'s block. -/
def accessAt (p : PolSt) (k? : Option Fixed) (ptr : PPtr) (n : Nat) (write : Bool) :
    Except Outcome (PolSt × List Nat) :=
  if p.accessFree then .ok (p, []) else
  match ptr with
  | .val q =>
    match verdictAt p k? q n write true with
    | .error why => .error (.ub why)
    | .ok none => .ok (p, [])
    | .ok (some (_, acts, pz, ur)) => .ok ({ p with acts }, if pz.isEmpty then ur else ur ++ pz)
  | _ => .ok (p, [])

/-- `StG.unmarkedInits` at the policy state `p` and the fixed fields `k?` of `ptr`'s block. -/
def unmarkedAt (p : PolSt) (k? : Option Fixed) (ptr : PPtr) (n : Nat) : Option InitPz :=
  if p.accessFree then none else
  match ptr with
  | .val q =>
    match verdictAt p k? q n false true with
    | .ok (some (f, _, pz, _)) =>
      if pz.isEmpty then none else some { blk := q.blk, size := f.size, offs := pz }
    | _ => none
  | _ => none

/-- The policy state with its activations' rights `none` read as `read` (`StG.relaxNone`). -/
def PolSt.relaxNone (p : PolSt) : PolSt := { p with acts := p.acts.map Act.relaxNone }

/-- `StG.noneRead` at the policy state `p` and the fixed fields `k?` of `q`'s block. -/
def noneReadAt (p : PolSt) (k? : Option Fixed) (q : Ptr) (n : Nat) : Option String :=
  match verdictAt p k? q n false true with
  | .error _ =>
    match verdictAt p.relaxNone k? q n false true with
    | .ok _ => some noneReadWhy
    | .error _ => none
  | .ok _ => none

/-- `checkEffect`'s deferred verdict on a read (`checkRead`) at the policy state `p`: a read only a
right `none` forbids is judged without those rights (`PolSt.relaxNone`) and passes. -/
def readAccessAt (p : PolSt) (k? : Option Fixed) (ptr : PPtr) (n : Nat) :
    Except Outcome (PolSt × List Nat) :=
  if p.accessFree then .ok (p, []) else
  match ptr with
  | .val q =>
    match verdictAt p k? q n false true with
    | .error _ =>
      match verdictAt p.relaxNone k? q n false true with
      | .error why' => .error (.ub why')
      | .ok none => .ok (p, [])
      | .ok (some (_, acts, pz, ur)) =>
        .ok ({ p with acts := Act.keepRights p.acts acts }, if pz.isEmpty then ur else ur ++ pz)
    | .ok none => .ok (p, [])
    | .ok (some (_, acts, pz, ur)) => .ok ({ p with acts }, if pz.isEmpty then ur else ur ++ pz)
  | _ => .ok (p, [])

/-- `StG.readInits` at the policy state `p` and the fixed fields `k?` of `ptr`'s block. -/
def readInitsAt (p : PolSt) (k? : Option Fixed) (ptr : PPtr) (n : Nat) : Option InitPz :=
  match ptr with
  | .val q =>
    if p.accessFree then none else
    match noneReadAt p k? q n with
    | none => unmarkedAt p k? ptr n
    | some why =>
      match unmarkedAt p.relaxNone k? ptr n with
      | some z => some { z with noneRead := some why }
      | none =>
        match k? with
        | some _ => some { blk := q.blk, size := 0, offs := [], noneRead := some why }
        | none => none
  | _ => unmarkedAt p k? ptr n

/-- With no block, relaxing the rights `none` changes no verdict: only the roots judge. -/
theorem verdictAt_relaxNone_noBlock (p : PolSt) (q : Ptr) (n : Nat) (w mk : Bool) :
    verdictAt p.relaxNone none q n w mk = verdictAt p none q n w mk := by
  have h1 := rootsForbid_map_ids p.acts Act.relaxNone (fun _ => rfl)
  have h2 := rootsForbid_map_ids (p.acts.map Act.relaxNone) Act.errnoView (fun _ => rfl)
  have h3 := rootsForbid_map_ids p.acts Act.errnoView (fun _ => rfl)
  simp only [verdictAt, checkAtE, checkAt, PolSt.relaxNone, PolSt.errnoAt, h1, h2, h3]
  cases (candsOf p.envHeld q).findSome? (rootsForbid p.acts · q.off.toNat n w) <;>
    split <;> rfl

/-- **A read the policy lets pass with nothing left for after it** passes the strict check
(`accessAt`) with the same answer, and finds no unmarked `initializes` byte. -/
theorem accessAt_of_readNone {p p' : PolSt} {k? : Option Fixed} {ptr : PPtr} {n : Nat}
    {d : List Nat}
    (h : (readAccessAt p k? ptr n).map (fun x => (x.1, (x.2, readInitsAt p k? ptr n))) =
      .ok (p', d, none)) :
    accessAt p k? ptr n false = .ok (p', d) ∧ unmarkedAt p k? ptr n = none := by
  cases ptr with
  | val q =>
    unfold readAccessAt readInitsAt at h
    unfold accessAt
    cases hA : p.accessFree
    · simp only [hA, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hv : verdictAt p k? q n false true with
      | ok v =>
        have hn : noneReadAt p k? q n = none := by simp [noneReadAt, hv]
        simp only [hv, hn] at h ⊢
        rcases v with _ | ⟨f, acts, pz, ur⟩
        · simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, hu⟩ := h
          exact ⟨rfl, hu⟩
        · simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, hu⟩ := h
          exact ⟨rfl, hu⟩
      | error e =>
        exfalso
        cases hv' : verdictAt p.relaxNone k? q n false true with
        | error e' =>
          rw [hv, hv'] at h
          simp [Except.map] at h
        | ok v' =>
          have hn : noneReadAt p k? q n = some noneReadWhy := by simp [noneReadAt, hv, hv']
          rw [hv, hv', hn] at h
          cases k? with
          | none =>
            rw [verdictAt_relaxNone_noBlock, hv] at hv'; cases hv'
          | some f =>
            rcases v' with _ | ⟨f', acts, pz, ur⟩ <;>
              (simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
               obtain ⟨-, -, h3⟩ := h
               revert h3
               cases unmarkedAt p.relaxNone (some f) (.val q) n <;> simp)
    · simp only [hA, ↓reduceIte, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨rfl, by simp [unmarkedAt, hA]⟩
  | noprov a r sl st =>
    have h' : (p, ([] : List Nat), unmarkedAt p k? (.noprov a r sl st) n) = (p', d, none) := by
      simp only [readAccessAt, readInitsAt] at h
      split at h <;> simpa [Except.map] using h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, hu⟩ := h'
    exact ⟨by unfold accessAt; split <;> rfl, hu⟩
  | poison =>
    have h' : (p, ([] : List Nat), unmarkedAt p k? .poison n) = (p', d, none) := by
      simp only [readAccessAt, readInitsAt] at h
      split at h <;> simpa [Except.map] using h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, hu⟩ := h'
    exact ⟨by unfold accessAt; split <;> rfl, hu⟩

/-- Relaxing the rights `none` keeps the policy state's fast path. -/
theorem PolSt.accessFree_relaxNone (p : PolSt) : p.relaxNone.accessFree = p.accessFree := by
  have h : ∀ x : Access, (x.relaxNone == .readwrite) = (x == .readwrite) := fun x => by
    cases x <;> rfl
  simp [PolSt.accessFree, PolSt.relaxNone, List.all_map, Function.comp_def, Act.relaxNone, h]

/-- **A read refused with the rights `none` read as `read` too** is refused deferred
(`readAccessAt`): UB, with the relaxed check's reason. -/
theorem readAccessAt_of_errors {p : PolSt} {k? : Option Fixed} {q : Ptr} {n : Nat}
    {why why' : String} (h : accessAt p k? (.val q) n false = .error (.ub why))
    (h' : accessAt p.relaxNone k? (.val q) n false = .error (.ub why')) :
    readAccessAt p k? (.val q) n = .error (.ub why') := by
  unfold accessAt at h h'
  unfold readAccessAt
  rw [PolSt.accessFree_relaxNone] at h'
  cases hA : p.accessFree
  · simp only [hA, Bool.false_eq_true, ↓reduceIte] at h h' ⊢
    cases hv : verdictAt p k? q n false true with
    | ok v => rw [hv] at h; rcases v with _ | ⟨f, acts, pz, ur⟩ <;> cases h
    | error e =>
      cases hv' : verdictAt p.relaxNone k? q n false true with
      | ok v => rw [hv'] at h'; rcases v with _ | ⟨f, acts, pz, ur⟩ <;> cases h'
      | error e' => rw [hv'] at h'; simp only at h' ⊢; exact h'
  · simp [hA] at h

/-- A read the policy's check passes is judged as before (`readAccessAt`). -/
theorem readAccessAt_of_ok {p : PolSt} {k? : Option Fixed} {ptr : PPtr} {n : Nat}
    {r : PolSt × List Nat} (h : accessAt p k? ptr n false = .ok r) :
    readAccessAt p k? ptr n = .ok r := by
  unfold readAccessAt
  unfold accessAt at h
  cases hA : p.accessFree
  · simp only [hA, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases ptr with
    | val q =>
      simp only at h ⊢
      cases hv : verdictAt p k? q n false true with
      | error e => rw [hv] at h; cases h
      | ok v =>
        rw [hv] at h
        rcases v with _ | ⟨f, acts, pz, ur⟩
        · exact h
        · exact h
    | noprov _ => exact h
    | poison => exact h
  · simpa [hA] using h

/-- A read the policy's check passes leaves its unmarked `initializes` bytes only
(`readInitsAt`). -/
theorem readInitsAt_of_ok {p : PolSt} {k? : Option Fixed} {ptr : PPtr} {n : Nat}
    {r : PolSt × List Nat} (h : accessAt p k? ptr n false = .ok r) :
    readInitsAt p k? ptr n = unmarkedAt p k? ptr n := by
  unfold readInitsAt
  cases ptr with
  | val q =>
    unfold accessAt at h
    cases hA : p.accessFree
    · simp only [hA, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hn : noneReadAt p k? q n = none := by
        unfold noneReadAt
        cases hv : verdictAt p k? q n false true with
        | error e => rw [hv] at h; cases h
        | ok v => rfl
      rw [hn]
    · simp [unmarkedAt, hA]
  | noprov _ => rfl
  | poison => rfl

/-- The pointers a free through `via` may use, the environment holding `held` (`StG.freeVias`). -/
def freeViasAt (held : List (BlockId × List Root)) : Option Ptr → List (Option Ptr)
  | some q => (candsOf held q).map fun T => some { q with tags := T }
  | none => [none]

/-- An activation of `p` forbids freeing block `b` through `via` (`StG.freeForbiddenVia` at
`St`). -/
def freeForbiddenAt (p : PolSt) (b : BlockId) (via : Option Ptr) : Bool :=
  p.acts.any fun a => (freeViasAt p.envHeld via).any (a.forbidsFree Mem.since b ·)

/-- **LLVM's access policy** at the policy state `p` and the fixed fields `k?` the observer read. A
violated rule is undefined behaviour. -/
def pol : Policy PolSt (Option Fixed) LReq Outcome := fun p k? r =>
  match r with
  | .check b x cands n write mark =>
    match checkAtE p k? b x cands n write mark with
    | .error why => .error (.ub why)
    | .ok none => .ok (p, none)
    | .ok (some (f, acts, pz)) => .ok ({ p with acts }, some (f, pz))
  | .access ptr n write => accessAt p k? ptr n write
  | .read ptr n => (readAccessAt p k? ptr n).map fun (p', ur) => (p', (ur, readInitsAt p k? ptr n))
  | .atomicWrite ptr n =>
    if (unmarkedAt p k? ptr n).isSome then
      .error (.ub "initializes: an atomic or volatile write to a byte not yet initialized")
    else (accessAt p k? ptr n true).map fun (p', _) => (p', ([], none))
  | .storeBack q n =>
    if n = 0 then .ok (p, []) else
    if p.accessFree then .ok (p, []) else
    match verdictAt p k? q n false true with
    | .ok _ => accessAt p k? (.val q) n false
    | .error _ => .ok (p, (List.range n).map (q.off.toNat + ·))
  | .free b via =>
    if freeForbiddenAt p b via then
      .error (.ub (freeWhyAt p.acts Mem.since b (freeViasAt p.envHeld via)))
    else .ok (p, ())
  | .stackFree => .ok (p, ())
  | .exit i => .ok (p, p.acts.head?.bind fun a => a.params.find? (·.idx == i))

/-! ## The semantics' checks are the policy -/

/-- **`accessCheckIn` is `checkAt`** at the fixed fields of the accessed block, up to the block
record it returns, of which the policy keeps the fixed fields. -/
theorem accessCheckIn_eq_checkAt (s : St) (b : BlockId) (x : Nat) (cands : List (List Root))
    (n : Nat) (write mark : Bool) :
    (accessCheckIn s b x cands n write mark).map (Option.map fun r => (r.1.fixed, r.2)) =
      checkAt s.acts (s.mem.fixedOf b) b x cands n write mark := by
  unfold accessCheckIn checkAt
  simp only [St.liveActsFor_eq, HeapReg.recsOf_mem, HeapReg.since_mem, Mem.fixedOf]
  cases hf : cands.findSome? (rootsForbid s.acts · x n write) with
  | some why => rfl
  | none =>
    cases hk : s.mem.meta? b with
    | none => rfl
    | some k =>
      have hfe : (s.acts.any fun a => cands.any fun T =>
          a.forbids Mem.since (a.basedOn T) b (recOf k.fixed) write) =
          (s.acts.any fun a => cands.any fun T =>
            a.forbids Mem.since (a.basedOn T) b k write) := rfl
      have hnw : Act.noteWrite Mem.since b (recOf k.fixed) x n = Act.noteWrite Mem.since b k x n :=
        rfl
      dsimp only [Option.map]
      rw [hfe, hnw]
      cases (s.acts.any fun a => cands.any fun T => a.forbids Mem.since (a.basedOn T) b k write)
      · cases s.acts.all (·.quiet)
        · cases Act.accessAll b cands x n write mark s.acts with
          | error e => rfl
          | ok ap => rfl
        · rfl
      · rfl

/-- **`accessCheck` is `checkAtE`** at the policy state and the fixed fields of the accessed block,
up to the block record it returns. -/
theorem accessCheck_eq_checkAt (s : St) (b : BlockId) (x : Nat) (cands : List (List Root))
    (n : Nat) (write mark : Bool) :
    (accessCheck s b x cands n write mark).map (Option.map fun r => (r.1.fixed, r.2)) =
      checkAtE (polA.get s) (s.mem.fixedOf b) b x cands n write mark := by
  unfold accessCheck checkAtE
  have he : ((polA.get s).errnoAt b && (s.mem.fixedOf b).any (·.kind.errnoKind)) =
      s.errnoAt b := by
    unfold PolSt.errnoAt StG.errnoAt Mem.fixedOf
    simp only [polA_get_errno, HeapReg.recsOf_mem]
    cases s.mem.meta? b <;> rfl
  rw [he]
  split
  · have h := accessCheckIn_eq_checkAt s.errnoView b x cands n write mark
    simp only [StG.errnoView, StG.setActs, polA_get_acts] at h ⊢
    rw [← h]
    cases accessCheckIn { s with acts := s.acts.map Act.errnoView } b x cands n write mark with
    | error e => rfl
    | ok r => cases r <;> rfl
  · exact accessCheckIn_eq_checkAt s b x cands n write mark

/-- **The access check is the policy**: at the policy state of `s` and the fixed fields of block
`b`, the policy answers `accessCheck`'s verdict, its new activations in the policy state and a
violated rule as undefined behaviour. -/
theorem pol_check (s : St) (b : BlockId) (x : Nat) (cands : List (List Root)) (n : Nat)
    (write mark : Bool) :
    pol (polA.get s) (s.mem.fixedOf b) (.check b x cands n write mark) =
      (match accessCheck s b x cands n write mark with
      | .error why => .error (.ub why)
      | .ok none => .ok (polA.get s, none)
      | .ok (some (k, acts, pz)) => .ok ({ polA.get s with acts }, some (k.fixed, pz)) :
        Except Outcome (PolSt × Option (Fixed × List Nat))) := by
  have h := accessCheck_eq_checkAt s b x cands n write mark
  show (match checkAtE (polA.get s) (s.mem.fixedOf b) b x cands n write mark with
    | .error why => .error (.ub why)
    | .ok none => .ok (polA.get s, none)
    | .ok (some (f, acts, pz)) => .ok ({ polA.get s with acts }, some (f, pz)) :
      Except Outcome (PolSt × Option (Fixed × List Nat))) = _
  rw [← h]
  cases accessCheck s b x cands n write mark with
  | error e => rfl
  | ok r =>
    cases r with
    | none => rfl
    | some r => rfl

/-! ## The sites are the observed policy step -/

@[simp] theorem polA_get_envHeld (s : St) : (polA.get s).envHeld = s.envHeld := rfl

theorem St.rootSets_eq (s : St) (q : Ptr) : s.rootSets q = candsOf s.envHeld q :=
  rootSetsIn_records _ _ _

/-- **`accessVerdict` is `verdictAt`** at the policy state of `s` and the fixed fields of `q`'s
block, up to the block record it returns. -/
theorem accessVerdict_eq_verdictAt (s : St) (q : Ptr) (n : Nat) (write mark : Bool) :
    (accessVerdict s q n write mark).map (Option.map fun r => (r.1.fixed, r.2)) =
      verdictAt (polA.get s) (s.mem.fixedOf q.blk) q n write mark := by
  unfold accessVerdict accessVerdictIn verdictAt
  simp only [St.rootSets_eq, polA_get_envHeld]
  rw [← accessCheck_eq_checkAt]
  have he : ((polA.get s).errnoAt q.blk && (s.mem.fixedOf q.blk).any (·.kind.errnoKind)) =
      s.errnoAt q.blk := by
    unfold PolSt.errnoAt StG.errnoAt Mem.fixedOf
    simp only [polA_get_errno, HeapReg.recsOf_mem]
    cases s.mem.meta? q.blk <;> rfl
  rw [he]
  cases accessCheck s q.blk q.off.toNat (candsOf s.envHeld q) n write mark with
  | error e => rfl
  | ok r =>
    cases r with
    | none => rfl
    | some r => rfl

/-- The fast path at `St` is the policy state's. -/
theorem St.accessFree_eq (s : St) : s.accessFree = (polA.get s).accessFree := rfl

/-- **The observed step at `St`**, run: the policy at the policy state and the fixed fields of the
block the request names; on success the new policy state, on an error the state as it was. -/
theorem run_policyStepObs {β : Type} (r : LReq β) (o : Orc) (s : St) :
    (policyStepObs stL id polA id obs pol r : M β).run o s =
      T.ret [] (match pol (polA.get s) (s.mem.fixedOf r.blk) r with
        | .ok (p', d) => (.ok d, polA.set p' s)
        | .error e => (.error e, s)) := by
  rw [policyStepObs_eq_comap (f := fun g : Glob => g.fixedOf r.blk) (run_obs r), run_policyStep]
  simp only [Policy.comap]
  rw [show (glob (stL.get s) : Glob) = globOf s.mem from rfl, glob_fixedOf]
  cases pol (polA.get s) (s.mem.fixedOf r.blk) r with
  | ok pd => rfl
  | error e => rfl

private theorem run_get_bind' {α : Type} (f : St → M α) (o : Orc) (s : St) :
    (get >>= f).run o s = (f s).run o s := by
  rw [SemM.run_bind]
  show (T.ret [] (Except.ok s, s) >>= _) = _
  simp

/-- **The effect check is the observed policy step** (`access`). -/
theorem checkEffect_eq_policy (ptr : PPtr) (n : Nat) (write : Bool) :
    (checkEffect ptr n write : M (List Nat)) =
      policyStepObs stL id polA id obs pol (.access ptr n write) :=
  SemM.ext fun o s => by
    rw [run_policyStepObs]
    unfold checkEffect
    rw [run_get_bind']
    dsimp only [pol, LReq.blk]
    unfold accessAt
    rw [← St.accessFree_eq]
    cases hA : s.accessFree with
    | true => simp only [↓reduceIte, polA.set_get]; rfl
    | false =>
      cases ptr with
      | val q =>
        simp only [Bool.false_eq_true, ↓reduceIte, ptrBlk]
        rw [← accessVerdict_eq_verdictAt]
        cases hv : accessVerdict s q n write true with
        | error e => rfl
        | ok r =>
          cases r with
          | none => simp only [Except.map, Option.map, polA.set_get]; rfl
          | some r => rfl
      | noprov a => simp only [Bool.false_eq_true, ↓reduceIte, polA.set_get]; rfl
      | poison => simp only [Bool.false_eq_true, ↓reduceIte, polA.set_get]; rfl

/-- `StG.unmarkedInits` at `St` is `unmarkedAt` at the policy state and the fixed fields of the
block. -/
theorem unmarkedInits_eq (s : St) (ptr : PPtr) (n : Nat) :
    s.unmarkedInits ptr n = unmarkedAt (polA.get s) (s.mem.fixedOf (ptrBlk ptr)) ptr n := by
  unfold StG.unmarkedInits unmarkedAt
  rw [← St.accessFree_eq]
  cases s.accessFree with
  | true => rfl
  | false =>
    cases ptr with
    | val q =>
      simp only [Bool.false_eq_true, ↓reduceIte, ptrBlk]
      rw [← accessVerdict_eq_verdictAt]
      cases accessVerdict s q n false true with
      | error e => rfl
      | ok r =>
        cases r with
        | none => rfl
        | some r => rfl
    | noprov a => rfl
    | poison => rfl

/-- `StG.relaxNone` at `St` is `PolSt.relaxNone` at its policy state. -/
@[simp] theorem polA_get_relaxNone (s : St) : polA.get s.relaxNone = (polA.get s).relaxNone := rfl

/-- `StG.noneRead` at `St` is `noneReadAt` at the policy state and the fixed fields of the block. -/
theorem noneRead_eq (s : St) (q : Ptr) (n : Nat) :
    s.noneRead q n = noneReadAt (polA.get s) (s.mem.fixedOf q.blk) q n := by
  have h1 := accessVerdict_eq_verdictAt s q n false true
  have h2 : (accessVerdict s.relaxNone q n false true).map
      (Option.map fun r => (r.1.fixed, r.2)) =
      verdictAt (polA.get s).relaxNone (s.mem.fixedOf q.blk) q n false true :=
    accessVerdict_eq_verdictAt s.relaxNone q n false true
  unfold StG.noneRead noneReadAt
  rw [← h1, ← h2]
  cases accessVerdict s q n false true <;> cases accessVerdict s.relaxNone q n false true <;> rfl

/-- `StG.readInits` at `St` is `readInitsAt` at the policy state and the fixed fields of the
block. -/
theorem readInits_eq (s : St) (ptr : PPtr) (n : Nat) :
    s.readInits ptr n = readInitsAt (polA.get s) (s.mem.fixedOf (ptrBlk ptr)) ptr n := by
  cases ptr with
  | val q =>
    have hr : s.relaxNone.unmarkedInits (.val q) n =
        unmarkedAt (polA.get s).relaxNone (s.mem.fixedOf q.blk) (.val q) n :=
      unmarkedInits_eq s.relaxNone (.val q) n
    have hu := unmarkedInits_eq s (.val q) n
    simp only [ptrBlk] at hu
    simp only [StG.readInits, readInitsAt, ptrBlk, noneRead_eq, hr, hu, HeapReg.recsOf_mem]
    unfold Mem.fixedOf
    cases s.mem.meta? q.blk <;> rfl
  | noprov a r sl st => exact unmarkedInits_eq s (.noprov a r sl st) n
  | poison => exact unmarkedInits_eq s .poison n

/-- **The effect check of a read is the observed policy step** (`read`): its mask, a read only a
right `none` forbids judged without those rights (`readAccessAt`), and what it leaves for after the
read (`readInitsAt`: the unmarked `initializes` bytes, the deferred `unsupported`), from the state
the check starts from. -/
theorem checkRead_eq_policy (ptr : PPtr) (n : Nat) :
    (checkRead ptr n : M (List Nat × Option InitPz)) =
      policyStepObs stL id polA id obs pol (.read ptr n) :=
  SemM.ext fun o s => by
    rw [run_policyStepObs]
    unfold checkRead
    rw [run_get_bind']
    dsimp only [pol, LReq.blk]
    rw [readInits_eq]
    unfold checkEffect readAccessAt
    rw [run_bind, run_get_bind', ← St.accessFree_eq]
    cases hA : s.accessFree with
    | true => simp only [↓reduceIte]; rfl
    | false =>
      cases ptr with
      | val q =>
        simp only [Bool.false_eq_true, ↓reduceIte, ptrBlk, checkForeign_mem]
        have h2 : (accessVerdict s.relaxNone q n false true).map
            (Option.map fun r => (r.1.fixed, r.2)) =
            verdictAt (polA.get s).relaxNone (s.mem.fixedOf q.blk) q n false true :=
          accessVerdict_eq_verdictAt s.relaxNone q n false true
        rw [← accessVerdict_eq_verdictAt, ← h2]
        cases accessVerdict s q n false true with
        | error e =>
          cases accessVerdict s.relaxNone q n false true with
          | error e' => rfl
          | ok r =>
            cases r with
            | none => simp only [Except.map, Option.map, polA.set_get]; rfl
            | some r => rfl
        | ok r =>
          cases r with
          | none => simp only [Except.map, Option.map, polA.set_get]; rfl
          | some r => rfl
      | noprov a => simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      | poison => simp only [Bool.false_eq_true, ↓reduceIte]; rfl

/-- **The effect check of an atomic write is the observed policy step** (`atomicWrite`): the
`initializes` UB from the state the check starts from, then the write's check. -/
theorem checkAtomicWrite_eq_policy (ptr : PPtr) (n : Nat) :
    (checkAtomicWrite ptr n : M (List Nat × Option InitPz)) =
      policyStepObs stL id polA id obs pol (.atomicWrite ptr n) :=
  SemM.ext fun o s => by
    rw [run_policyStepObs]
    unfold checkAtomicWrite
    rw [run_get_bind']
    dsimp only [pol, LReq.blk]
    rw [unmarkedInits_eq]
    cases (unmarkedAt (polA.get s) (s.mem.fixedOf (ptrBlk ptr)) ptr n).isSome with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold checkWrite
      rw [checkEffect_eq_policy, run_bind, run_policyStepObs]
      dsimp only [pol, LReq.blk]
      cases accessAt (polA.get s) (s.mem.fixedOf (ptrBlk ptr)) ptr n true with
      | error e => rfl
      | ok pd => rfl

/-- **The read of a `writable` argument's store-back is the observed policy step**
(`storeBack`). -/
theorem storeBackRead_eq_policy (q : Ptr) (n : Nat) :
    (storeBackRead q n : M (List Nat)) = policyStepObs stL id polA id obs pol (.storeBack q n) :=
  SemM.ext fun o s => by
    rw [run_policyStepObs]
    unfold storeBackRead
    dsimp only [pol, LReq.blk]
    by_cases hn : n = 0
    · subst hn
      rfl
    · simp only [hn, ↓reduceIte]
      rw [run_get_bind', ← St.accessFree_eq]
      cases hA : s.accessFree with
      | true => simp only [↓reduceIte, polA.set_get]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← accessVerdict_eq_verdictAt]
        cases hv : accessVerdict s q n false true with
        | error e => simp only [Except.map, polA.set_get]; rfl
        | ok r =>
          dsimp only [Except.map]
          rw [checkEffect_eq_policy, run_policyStepObs]
          rfl

/-- The `nofree` verdict at `St` is the policy state's. -/
theorem freeForbiddenVia_eq (s : St) (b : BlockId) (via : Option Ptr) :
    s.freeForbiddenVia b via = freeForbiddenAt (polA.get s) b via := by
  cases via with
  | some q =>
    simp only [StG.freeForbiddenVia, StG.freeForbidden, freeForbiddenAt, freeViasAt,
      St.rootSets_eq, HeapReg.foreignFree_mem, HeapReg.newer_mem, Bool.false_or, polA_get_acts,
      polA_get_envHeld]
  | none => rfl

/-- The rule a forbidden free breaks at `St` is the policy state's. -/
theorem freeWhy_eq_policy (s : St) (b : BlockId) (via : Option Ptr) :
    s.freeWhy b via =
      freeWhyAt (polA.get s).acts Mem.since b (freeViasAt (polA.get s).envHeld via) := by
  rw [StG.freeWhy_mem]
  cases via with
  | some q =>
    simp only [StG.freeVias, freeViasAt, St.rootSets_eq, polA_get_acts, polA_get_envHeld]
  | none => rfl

/-- **The `nofree` check is the observed policy step** (`free`). -/
theorem checkFree_eq_policy (b : BlockId) (via : Option Ptr) :
    (checkFree b via : M Unit) = policyStepObs stL id polA id obs pol (.free b via) :=
  SemM.ext fun o s => by
    rw [run_policyStepObs]
    unfold checkFree
    rw [run_get_bind']
    dsimp only [pol, LReq.blk]
    rw [freeForbiddenVia_eq, freeWhy_eq_policy, St.freeAgeUnknown_eq]
    cases freeForbiddenAt (polA.get s) b via with
    | true => rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte, polA.set_get]; rfl

/-- **The other threads' judgement of a stack free is the observed policy step** (`stackFree`):
at `St` it judges nothing. -/
theorem checkStackFree_eq_policy (bs : Stack → List BlockId) (note : Bool) :
    (checkStackFree bs note : M Unit) = policyStepObs stL id polA id obs pol .stackFree :=
  SemM.ext fun o s => by
    rw [checkStackFree_mem bs note, run_policyStepObs]
    dsimp only [pol]
    rw [polA.set_get]
    rfl

variable {w : Who}

/-- **The `initializes` write at a normal return is the observed policy step** (`exit`), then,
where no limit forbids the write (`StG.exitAt`), the effect checks of the poison it writes
(`checkFinalize`, each a policed access, `checkEffect_eq_policy`) and the write of the shadow it
answers (`CReq.finalize`, which the one map leaves out). -/
theorem finalizeInit_eq_policy (i : Nat) (x : Option Val) :
    (finalizeInit i x : M Unit) = (policyStepObs stL id polA id obs pol (.exit i) >>= fun pr? =>
      match pr? with
      | none => pure ()
      | some pr => get >>= fun s => match s.exitAt pr x with
        | .twoWays => unsupported exitAtWhy
        | .write => checkFinalize pr x >>= fun _ => LHeap.access ‹Who› (.finalize pr)) :=
  SemM.ext fun o s => by
    rw [run_bind, run_policyStepObs]
    unfold finalizeInit
    rw [run_get_bind']
    dsimp only [pol, LReq.blk]
    rw [polA.set_get]
    simp only [polA_get_acts, T.ret_bind]
    cases s.acts.head? with
    | none => rfl
    | some a =>
      simp only [Option.bind_some, T.prepend_nil]
      cases a.params.find? (·.idx == i) with
      | none => rfl
      | some pr =>
        dsimp only
        rw [run_get_bind']
        try rfl

/-! ## Coverage class 4(a): the policed accesses

Each site of the access policy is the observed policy step (above), so the site followed by the
memory operation its answer selects is a policed access (`LTriple.policedObs`): the policy state
`p` and a fact `φ` on the global part fix the verdict at the fixed fields the observer reads. -/

section Rows

variable {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
  {γ : Type} {p p' : PolSt} {φ : Glob → Prop} {G₀ : Glob → Prop}
  {pre : MProp BlockId (BlockId × Nat) (Option Byte) Live}
  {post : γ → MProp BlockId (BlockId × Nat) (Option Byte) Live} {G' : γ → Glob → Glob → Prop}
  {fails : Outcome → Prop} {ψ : γ → Glob → Prop}

/-- **An access with its effect check** (`checkEffect`, then the operation its mask selects). -/
theorem LTriple.checkEffect_policed {ptr : PPtr} {n : Nat} {write : Bool} {d : List Nat}
    (hpol : ∀ g, φ g → pol p (g.fixedOf (ptrBlk ptr)) (.access ptr n write) = .ok (p', d))
    (op : List Nat → Op γ) (hloc : LocalG Mem (op d) G₀ pre post G' fails)
    (hG : ∀ g, φ g → G₀ g) (hψ : ∀ v g g', φ g → G' v g g' → ψ v g')
    (hE : ∀ e, fails e → ∀ s hi res, pre res → QE e s hi res) :
    LTriple stL (checkEffect ptr n write >>= fun d => (FVM.Memory.memOp stL id (op d) : M γ))
      (fun _ s _ res => (polA.get s = p ∧ φ (glob (stL.get s))) ∧ pre res)
      (fun v _ s _ res => (polA.get s = p' ∧ ψ v (glob (stL.get s))) ∧ post v res) QE D := by
  rw [checkEffect_eq_policy]
  exact LTriple.policedObs polA_disj (f := fun g : Glob => g.fixedOf (ptrBlk ptr)) (run_obs _)
    hpol op hloc hG hψ hE

/-- **A read with its effect check** (`checkRead`, then the operation its answer selects: with no
mask and nothing to poison, the read itself, `CReq.toOp`). -/
theorem LTriple.checkRead_policed {ptr : PPtr} {n : Nat} {d : List Nat × Option InitPz}
    (hpol : ∀ g, φ g → pol p (g.fixedOf (ptrBlk ptr)) (.read ptr n) = .ok (p', d))
    (op : List Nat × Option InitPz → Op γ) (hloc : LocalG Mem (op d) G₀ pre post G' fails)
    (hG : ∀ g, φ g → G₀ g) (hψ : ∀ v g g', φ g → G' v g g' → ψ v g')
    (hE : ∀ e, fails e → ∀ s hi res, pre res → QE e s hi res) :
    LTriple stL (checkRead ptr n >>= fun d => (FVM.Memory.memOp stL id (op d) : M γ))
      (fun _ s _ res => (polA.get s = p ∧ φ (glob (stL.get s))) ∧ pre res)
      (fun v _ s _ res => (polA.get s = p' ∧ ψ v (glob (stL.get s))) ∧ post v res) QE D := by
  rw [checkRead_eq_policy]
  exact LTriple.policedObs polA_disj (f := fun g : Glob => g.fixedOf (ptrBlk ptr)) (run_obs _)
    hpol op hloc hG hψ hE

/-- **An atomic write with its effect check** (`checkAtomicWrite`, the `initializes` UB then the
write's check, then the operation its answer selects). -/
theorem LTriple.checkAtomicWrite_policed {ptr : PPtr} {n : Nat} {d : List Nat × Option InitPz}
    (hpol : ∀ g, φ g → pol p (g.fixedOf (ptrBlk ptr)) (.atomicWrite ptr n) = .ok (p', d))
    (op : List Nat × Option InitPz → Op γ) (hloc : LocalG Mem (op d) G₀ pre post G' fails)
    (hG : ∀ g, φ g → G₀ g) (hψ : ∀ v g g', φ g → G' v g g' → ψ v g')
    (hE : ∀ e, fails e → ∀ s hi res, pre res → QE e s hi res) :
    LTriple stL (checkAtomicWrite ptr n >>= fun d => (FVM.Memory.memOp stL id (op d) : M γ))
      (fun _ s _ res => (polA.get s = p ∧ φ (glob (stL.get s))) ∧ pre res)
      (fun v _ s _ res => (polA.get s = p' ∧ ψ v (glob (stL.get s))) ∧ post v res) QE D := by
  rw [checkAtomicWrite_eq_policy]
  exact LTriple.policedObs polA_disj (f := fun g : Glob => g.fixedOf (ptrBlk ptr)) (run_obs _)
    hpol op hloc hG hψ hE

/-- **A `writable` argument's store-back read with what follows** (`storeBackRead`, then an
operation of its answer, the offsets stored back poison). -/
theorem LTriple.storeBackRead_policed {q : Ptr} {n : Nat} {d : List Nat}
    (hpol : ∀ g, φ g → pol p (g.fixedOf q.blk) (.storeBack q n) = .ok (p', d))
    (op : List Nat → Op γ) (hloc : LocalG Mem (op d) G₀ pre post G' fails)
    (hG : ∀ g, φ g → G₀ g) (hψ : ∀ v g g', φ g → G' v g g' → ψ v g')
    (hE : ∀ e, fails e → ∀ s hi res, pre res → QE e s hi res) :
    LTriple stL (storeBackRead q n >>= fun d => (FVM.Memory.memOp stL id (op d) : M γ))
      (fun _ s _ res => (polA.get s = p ∧ φ (glob (stL.get s))) ∧ pre res)
      (fun v _ s _ res => (polA.get s = p' ∧ ψ v (glob (stL.get s))) ∧ post v res) QE D := by
  rw [storeBackRead_eq_policy]
  exact LTriple.policedObs polA_disj (f := fun g : Glob => g.fixedOf q.blk) (run_obs _)
    hpol op hloc hG hψ hE

/-- **A free with its `nofree` check** (`checkFree`, then the free). -/
theorem LTriple.checkFree_policed {b : BlockId} {via : Option Ptr}
    (hpol : ∀ g, φ g → pol p (g.fixedOf b) (.free b via) = .ok (p', ()))
    (op : Unit → Op γ) (hloc : LocalG Mem (op ()) G₀ pre post G' fails)
    (hG : ∀ g, φ g → G₀ g) (hψ : ∀ v g g', φ g → G' v g g' → ψ v g')
    (hE : ∀ e, fails e → ∀ s hi res, pre res → QE e s hi res) :
    LTriple stL (checkFree b via >>= fun d => (FVM.Memory.memOp stL id (op d) : M γ))
      (fun _ s _ res => (polA.get s = p ∧ φ (glob (stL.get s))) ∧ pre res)
      (fun v _ s _ res => (polA.get s = p' ∧ ψ v (glob (stL.get s))) ∧ post v res) QE D := by
  rw [checkFree_eq_policy]
  exact LTriple.policedObs polA_disj (f := fun g : Glob => g.fixedOf b) (run_obs _)
    hpol op hloc hG hψ hE

/-- **A stack free with the other threads' judgement** (`checkStackFree`, then the operation that
frees, as `pthread_exit`'s end of the thread's stack). -/
theorem LTriple.checkStackFree_policed {bs : Stack → List BlockId} {note : Bool}
    (op : Unit → Op γ) (hloc : LocalG Mem (op ()) G₀ pre post G' fails)
    (hG : ∀ g, φ g → G₀ g) (hψ : ∀ v g g', φ g → G' v g g' → ψ v g')
    (hE : ∀ e, fails e → ∀ s hi res, pre res → QE e s hi res) :
    LTriple stL (checkStackFree bs note >>= fun d => (FVM.Memory.memOp stL id (op d) : M γ))
      (fun _ s _ res => (polA.get s = p ∧ φ (glob (stL.get s))) ∧ pre res)
      (fun v _ s _ res => (polA.get s = p ∧ ψ v (glob (stL.get s))) ∧ post v res) QE D := by
  rw [checkStackFree_eq_policy]
  exact LTriple.policedObs polA_disj (f := fun g : Glob => g.fixedOf 0) (run_obs _)
    (fun _ _ => rfl) op hloc hG hψ hE

end Rows

/-! ## A store under a policy invariant (gap (b))

A store's effect check may change the policy state: it marks an `initializes` shadow, writes an
exact `noalias` shadow (`naAccess`), notes the bytes a `writeonly` or `memory(write)` activation
wrote (`Act.noteWrite`); and its verdict depends on the stored block's kind (`Act.exempt`: a
function's own allocas). So the rule takes a predicate `Inv` on the policy state and a predicate
`K` on the stored block's fixed fields, which the precondition fixes (the block exists by
`AccessOK`, and the store keeps the global part): under both, the check passes to a state where
`Inv'` holds.

What the rule does not give is a way to carry `Inv` across a call. `Module.call_rule` frames no
policy fact: it carries facts on the global part only, the callee's accesses
update every live activation's shadows (`Act.accessAll`), and `initFn`, `bindRoots` and
`popFrame` write `acts`, `nextAct` and `tagged` outside any policy step. The fast path's invariant
(`accessFree`) is lost by any call that makes roots (`bindRoots` sets `tagged`, which nothing
resets). The ownership logic's call rule (`ltripleL_frame_keptG`, `IR/Own/PolicyCall.lean`)
carries a fact on the policy state across a callee whose contract leaves `KeptG` (the caller's
stack and activations and the global part's block records unchanged) when the fact reads the
activations exactly and the root flag and the next id only monotonically (`keptGStable_pol`). This
excludes `accessFree`, since the flag may be set, and any fact on `envHeld`. -/

/-- **A policed store under a policy invariant**: the store's effect check, then the store, from
the store's local spec (`store_localG`). `hpass` is asked at the fixed fields the stored block may
have (`K`), not at every answer of the observer: at a block that does not exist the check answers
the policy state unchanged, which no state-changing store can match. -/
theorem LTriple.policedStore {t : Ty} {r : Ptr} {v : Val} {a : Nat} (ht : t.storable = true)
    (hv : t.admits v = true) (q : Perm) (f : BlockId × Nat → Option Byte)
    {Inv Inv' : PolSt → Prop} {K : Fixed → Prop}
    (hpass : ∀ p k, Inv p → K k → ∃ p' d, Inv' p' ∧
      pol p (some k) (.access (.val r) t.storeSize true) = .ok (p', d))
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event} :
    LTriple stL (checkEffect (.val r) t.storeSize true >>= fun _ =>
        (FVM.Memory.memOp stL id (Op.store {} t (.val r) v a) : M Unit))
      (fun _ s _ res => (Inv (polA.get s) ∧ AccessOK (glob (stL.get s)) r t.storeSize a .write ∧
          ∀ k, (glob (stL.get s)).fixedOf r.blk = some k → K k) ∧
        blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full f r.blk q .alive res)
      (fun _ _ s _ res => (Inv' (polA.get s) ∧ AccessOK (glob (stL.get s)) r t.storeSize a .write ∧
          ∀ k, (glob (stL.get s)).fixedOf r.blk = some k → K k) ∧
        blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full
          (fun l => (encode t v)[l.2 - r.off.toNat]?) r.blk q .alive res) QE D := by
  -- the global fact the store keeps: the block's fixed fields `k`, its access guard, `K`
  let φ : Fixed → Glob → Prop := fun k g => g.fixedOf r.blk = some k ∧
    AccessOK g r t.storeSize a .write ∧ ∀ k', g.fixedOf r.blk = some k' → K k'
  refine (LTriple.exists (A := PolSt × Fixed) (P := fun pk _ s _ res =>
      (polA.get s = pk.1 ∧ ((Inv pk.1 ∧ K pk.2) ∧ φ pk.2 (glob (stL.get s)))) ∧
        blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full f r.blk q .alive res)
      fun pk => ?_).conseq
    (fun _ s _ _ ⟨⟨hInv, hA, hK⟩, hb⟩ => by
      obtain ⟨-, k, hk, -⟩ := id hA
      have hfx : (glob (stL.get s)).fixedOf r.blk = some k.fixed := by
        simp only [Glob.fixedOf, hk, Option.map_some]
      exact ⟨(polA.get s, k.fixed), ⟨rfl, ⟨hInv, hK _ hfx⟩, hfx, hA, hK⟩, hb⟩)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  obtain ⟨p, k⟩ := pk
  by_cases hp : Inv p ∧ K k
  · obtain ⟨p', d, hInv', hpol⟩ := hpass p k hp.1 hp.2
    refine (LTriple.checkEffect_policed (p' := p') (d := d)
      (φ := fun g => (Inv p ∧ K k) ∧ φ k g) (ψ := fun _ g => (Inv p ∧ K k) ∧ φ k g)
      (fun g hg => by
        show pol p (g.fixedOf r.blk) _ = _
        rw [hg.2.1]
        exact hpol)
      (fun _ => Op.store {} t (.val r) v a)
      (store_localG t r v a ht hv q f) (fun _ h => h.2.2.1) (fun _ _ _ h hg => hg ▸ h)
      (fun _ he => he.elim)).conseq (fun _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h)
    rintro _ _ s _ _ ⟨⟨hs, -, -, hA, hK⟩, hb⟩
    exact ⟨⟨hs ▸ hInv', hA, hK⟩, hb⟩
  · refine (LTriple.checkEffect_policed (p' := p) (d := [])
      (φ := fun g => (Inv p ∧ K k) ∧ φ k g) (ψ := fun _ g => (Inv p ∧ K k) ∧ φ k g)
      (fun _ h => absurd h.1 hp) (fun _ => Op.store {} t (.val r) v a)
      (store_localG t r v a ht hv q f) (fun _ h => h.2.2.1) (fun _ _ _ h hg => hg ▸ h)
      (fun _ he => he.elim)).conseq (fun _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h)
    rintro _ _ _ _ _ ⟨⟨-, h, -⟩, -⟩
    exact absurd h hp

/-- **The fast path passes every access unchanged**: the policy state is kept, no byte masked. -/
theorem pol_access_free {p : PolSt} (h : p.accessFree = true) (k? : Option Fixed) (ptr : PPtr)
    (n : Nat) (write : Bool) : pol p k? (.access ptr n write) = .ok (p, []) := by
  show accessAt p k? ptr n write = _
  simp [accessAt, h]

end LLVM2Lean.IR.MemInst
