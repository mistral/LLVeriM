import Equiv.Whole.UBFreeOracleIndepBWalk
/-!
# Oracle independence (B): memory leaves under an address renaming

Loads and stores of `Mem` agree across `AddrRen` (equal blind memories), given every
non-null block is alive (`AllAlive`) and the loaded bytes are not pointer fragments
(`NotFrag`). Consumed by the SelfR walk of `UBFreeOracleIndepBWalk`.
-/
namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false

theorem BlockMeta.eq_of_blind {k k' : BlockMeta} (h : BlockMeta.blind k = BlockMeta.blind k') :
    k' = { k with addr := k'.addr } := by
  rcases k with ⟨⟨⟩⟩; rcases k' with ⟨⟨⟩⟩
  simp only [BlockMeta.blind, BlockMeta.mk.injEq, Fixed.mk.injEq] at h ⊢
  simp_all

/-- Same block record up to the address. -/
theorem AddrRen.meta?_eq {m m' : Mem} (h : AddrRen m m') (b : BlockId) :
    (m.meta? b = none ∧ m'.meta? b = none) ∨
      ∃ k a, m.meta? b = some k ∧ m'.meta? b = some { k with addr := a } := by
  have hb := h.meta?_blind b
  cases h1 : m.meta? b <;> cases h2 : m'.meta? b <;> rw [h1, h2] at hb <;> simp at hb
  · exact .inl ⟨rfl, rfl⟩
  · rename_i k k'
    exact .inr ⟨k, k'.addr, rfl, congrArg some (BlockMeta.eq_of_blind hb)⟩

theorem spaceCheck_ren {m m' : Mem} (h : AddrRen m m') (sp : AccSpace) (p : PPtr) :
    m.spaceCheck sp p = m'.spaceCheck sp p := by
  cases p with
  | val q =>
    rcases h.meta?_eq q.blk with ⟨h1, h2⟩ | ⟨k, a, h1, h2⟩
    · simp [Mem.spaceCheck, h1, h2]
    · dsimp only [Mem.spaceCheck]; rw [h1, h2]
  | _ => rfl

end Equiv.Whole.UBFreeOracleIndepB
namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false

/-- Every non-null block is alive (`MemInv.alive`). -/
def AllAlive (m : Mem) : Prop := ∀ b k, m.meta? b = some k → b ≠ 0 → k.live = .alive

/-- `check` at renamed memories whose blocks are alive: the same outcome, or the same record up to
its address. -/
theorem check_ren {m m' : Mem} (h : AddrRen m m') (ha : AllAlive m)
    (q : Ptr) (n a : Nat) (acc : Mem.Access) :
    ∃ ad, m'.check q n a acc = (m.check q n a acc).map fun k => { k with addr := ad } := by
  by_cases h0 : q.blk = 0
  · exact ⟨0, by simp [Mem.check, h0, Mem.ub, Except.map]⟩
  rcases h.meta?_eq q.blk with ⟨h1, h2⟩ | ⟨k, ad, h1, h2⟩
  · exact ⟨0, by simp [Mem.check, h0, h1, h2, Mem.ub, Except.map]⟩
  · have hl := ha _ _ h1 h0
    have hr : m.reused k = false := Mem.reused_of_live_ne (by rw [hl]; decide)
    have hr' : m'.reused { k with addr := ad } = false := Mem.reused_of_live_ne (by simp [hl])
    refine ⟨ad, ?_⟩
    unfold Mem.check
    simp only [h0, h1, h2, hr, hr', ite_false]
    by_cases hn : n = 0
    · subst hn
      simp only [ite_true]
      have hz : Mem.checkZero ({ k with addr := ad } : BlockMeta).fixed
          ⟨k.live, k.hidden, false, k.noModRef⟩ q a acc =
          Mem.checkZero k.fixed ⟨k.live, k.hidden, false, k.noModRef⟩ q a acc := by
        unfold Mem.checkZero Mem.zeroRefused Mem.zeroRefusal; rfl
      rw [hz]
      cases Mem.checkZero k.fixed ⟨k.live, k.hidden, false, k.noModRef⟩ q a acc <;> rfl
    · simp only [hn, ite_false]
      simp only [BlockMeta.readOnly, BlockMeta.alignsFor]
      repeat' split
      all_goals first | rfl | simp_all [Mem.ub, Except.map]


/-- Not a pointer fragment. -/
def NotFrag : Byte → Prop
  | .frag .. => False
  | _ => True

theorem resolveByte_notFrag (fx : BlockId → Option Fixed) {b : Byte} (h : NotFrag b) :
    Fixed.resolveByte fx b = b := by
  cases b <;> simp_all [NotFrag, Fixed.resolveByte]

theorem any_congr_mem {α : Type} {l : List α} {P Q : α → Bool} (h : ∀ a ∈ l, P a = Q a) :
    l.any P = l.any Q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, h x List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem leafHidesAddr_congr (fx fx' : BlockId → Option Fixed) (lt : Ty) {lb : List Byte}
    (h : ∀ b ∈ lb, NotFrag b) : Fixed.leafHidesAddr fx lt lb = Fixed.leafHidesAddr fx' lt lb := by
  have key : ∀ (X : Byte → Bool), (lb.any fun b => match b with
      | .frag .. => X b
      | .bits .. | .unspec => false) = false := by
    intro X; rw [List.any_eq_false]; intro b hb; have := h b hb; cases b <;> simp_all [NotFrag]
  have hlast : lb.getLast?.map (Fixed.resolveByte fx) = lb.getLast?.map (Fixed.resolveByte fx') := by
    cases hg : lb.getLast? with
    | none => rfl
    | some b =>
      have hb : b ∈ lb := List.mem_of_getLast? hg
      simp [resolveByte_notFrag _ (h b hb)]
  have k1 := key (fun b => Fixed.resolveByte fx b == Byte.poison)
  have k2 := key (fun b => Fixed.resolveByte fx' b == Byte.poison)
  have hany : ∀ (P Q : Byte → Bool), (∀ b ∈ lb, P b = Q b) → lb.any P = lb.any Q :=
    fun P Q hpq => any_congr_mem hpq
  unfold Fixed.leafHidesAddr
  have hP : ∀ (b : Byte), b ∈ lb → (match b with
      | .frag .. => Fixed.resolveByte fx b == Byte.poison
      | .bits .. | .unspec => false) = (match b with
      | .frag .. => Fixed.resolveByte fx' b == Byte.poison
      | .bits .. | .unspec => false) := by
    intro b hb; have := h b hb; cases b <;> simp_all [NotFrag]
  cases lt <;> dsimp only <;> (try split) <;>
    first
    | rfl
    | exact hany _ _ hP
    | (rw [hlast]; congr 1; exact hany _ _ hP)

theorem loadHidesAddr_congr (fx fx' : BlockId → Option Fixed) (t : Ty) {bs : List Byte}
    (h : ∀ b ∈ bs, NotFrag b) : Fixed.loadHidesAddr fx t bs = Fixed.loadHidesAddr fx' t bs := by
  unfold Fixed.loadHidesAddr
  split
  · -- a pointer load asks `Fixed.ptrHidesAddr` (llvm2lean IR/Memory/Mem.lean:1236-1246,
    -- 1253-1257); with no fragment no byte is `lost`, so both sides are `false`
    have hl : ∀ (X : BlockId → Option Fixed) as, Fixed.ptrHidesAddr X as bs = false := by
      intro X as
      unfold Fixed.ptrHidesAddr
      simp only [Bool.and_eq_false_iff]; right
      rw [List.any_eq_false]; intro b hb; have := h b hb; cases b <;> simp_all [NotFrag]
    rw [hl fx, hl fx']
  · congr 1; funext x
    exact leafHidesAddr_congr fx fx' _ fun b hb =>
      h b (List.mem_of_mem_drop (List.mem_of_mem_take hb))

theorem loadRefusal_congr (fx fx' : BlockId → Option Fixed) (t : Ty) {bs : List Byte}
    (h : ∀ b ∈ bs, NotFrag b) : Fixed.loadRefusal fx t bs = Fixed.loadRefusal fx' t bs := by
  unfold Fixed.loadRefusal; rw [loadHidesAddr_congr fx fx' t h]


theorem AddrRen.byteAt {m m' : Mem} (h : AddrRen m m') (b : BlockId) (o : Nat) :
    m.byteAt b o = m'.byteAt b o := by
  simp only [Mem.byteAt, h.contents]

theorem AddrRen.readBytes {m m' : Mem} (h : AddrRen m m') (b : BlockId) (o n : Nat) :
    m.readBytes b o n = m'.readBytes b o n := by
  simp only [Mem.readBytes, h.byteAt]

/-- **`loadU` is blind** at a block without fragment bytes. -/
theorem loadU_ren {m m' : Mem} (h : AddrRen m m') (ha : AllAlive m) (t : Ty) (p : PPtr) (a : Nat)
    (hnf : ∀ q, p = .val q → ∀ o, NotFrag (m.byteAt q.blk o)) :
    m'.loadU t p a = m.loadU t p a := by
  cases p with
  | noprov => rfl
  | poison => rfl
  | val q =>
    obtain ⟨ad, hc⟩ := check_ren h ha q t.storeSize a .read
    simp only [Mem.loadU, Mem.deref, bind, Except.bind, pure, Except.pure]
    split <;> try rfl
    rw [hc]
    cases hk : m.check q t.storeSize a .read with
    | error e => rfl
    | ok k =>
      simp only [Except.map]
      have hb : m'.bytesOf { k with addr := ad } q t.storeSize = m.bytesOf k q t.storeSize := by
        simp only [Mem.bytesOf, h.readBytes]
      rw [hb]
      have hbs : ∀ x ∈ m.bytesOf k q t.storeSize, NotFrag x := by
        intro x hx
        simp only [Mem.bytesOf] at hx
        split at hx
        · simp only [Byte.poisons, List.mem_replicate] at hx
          rw [hx.2]; trivial
        · simp only [Mem.readBytes, List.mem_map] at hx
          obtain ⟨i, -, rfl⟩ := hx
          exact hnf q rfl _
      rw [loadRefusal_congr m'.fixedOf m.fixedOf t hbs]
      simp only [Mem.loadBytes, Mem.resolveByte]
      rw [loadBytesBy_congr t (r₁ := Fixed.resolveByte m'.fixedOf) (r₂ := Fixed.resolveByte m.fixedOf)
        (fun x hx => by rw [resolveByte_notFrag _ (hbs x hx), resolveByte_notFrag _ (hbs x hx)])]


theorem loadViaU_ren {m m' : Mem} (h : AddrRen m m') (ha : AllAlive m) (sp : AccSpace) (t : Ty)
    (p : PPtr) (a : Nat) (hnf : ∀ q, p = .val q → ∀ o, NotFrag (m.byteAt q.blk o)) :
    m'.loadViaU sp t p a = m.loadViaU sp t p a := by
  unfold Mem.loadViaU
  split
  · exact loadU_ren h ha t p a hnf
  · rw [spaceCheck_ren h.symm, loadU_ren h ha t p a hnf]

theorem store_ren {m m' : Mem} (h : AddrRen m m') (ha : AllAlive m) (t : Ty) (p : PPtr) (v : Val)
    (a : Nat) :
    (∃ e, m.store t p v a = .error e ∧ m'.store t p v a = .error e) ∨
      ∃ m1 m1', m.store t p v a = .ok m1 ∧ m'.store t p v a = .ok m1' ∧ AddrRen m1 m1' := by
  cases p with
  | noprov => exact .inl ⟨_, rfl, rfl⟩
  | poison => exact .inl ⟨_, rfl, rfl⟩
  | val q =>
    obtain ⟨ad, hc⟩ := check_ren h ha q t.storeSize a .write
    simp only [Mem.store, Mem.deref, bind, Except.bind, pure, Except.pure]
    split
    · split
      · rw [hc]
        cases m.check q t.storeSize a .write with
        | error e => exact .inl ⟨_, rfl, rfl⟩
        | ok k => exact .inr ⟨_, _, rfl, rfl, h.writeBytes _ _ _⟩
      · exact .inl ⟨_, rfl, rfl⟩
    · exact .inl ⟨_, rfl, rfl⟩

theorem storeVia_ren {m m' : Mem} (h : AddrRen m m') (ha : AllAlive m) (sp : AccSpace) (t : Ty)
    (p : PPtr) (v : Val) (a : Nat) :
    (∃ e, m.storeVia sp t p v a = .error e ∧ m'.storeVia sp t p v a = .error e) ∨
      ∃ m1 m1', m.storeVia sp t p v a = .ok m1 ∧ m'.storeVia sp t p v a = .ok m1' ∧
        AddrRen m1 m1' := by
  unfold Mem.storeVia
  split
  · exact store_ren h ha t p v a
  · rw [← spaceCheck_ren h]
    cases m.spaceCheck sp p with
    | error e => exact .inl ⟨_, rfl, rfl⟩
    | ok u => exact store_ren h ha t p v a

/-! ## The walk's shared invariant -/

/-- **The memory invariant of the M3 walk**, outside the argv blocks `A` (`@main`'s `arr` and its
strings, which hold pointer fragments and which F4's `argvUnused` makes unreachable): `MemInv`
(placed, every non-null block alive), no pointer fragment in any other block, and no frame owns a
block (F4 under `NoDynAlloc`: no `alloca`/`stacksave`), so `popFrame`'s `endAll` kills nothing,
and no block is a heap block: nothing calls `malloc`, so a
non-null `free` is UB on both sides by `Mem.free`'s kind test, whatever the layout). -/
structure MemJ (A : List BlockId) (m : Mem) : Prop where
  inv : MemInv m
  noFrag : ∀ b, b ∉ A → ∀ o, NotFrag (m.byteAt b o)
  noFrame : ∀ fr ∈ m.frames, fr.blks = []
  noHeap : Equiv.Ops.NoHeap m

/-- `NoHeap` depends only on the block table. -/
theorem noHeap_of_blocks {m m' : Mem} (hb : m'.blocks = m.blocks) (h : Equiv.Ops.NoHeap m) :
    Equiv.Ops.NoHeap m' := fun b k fam hk => h b k fam (by simpa [Mem.meta?, hb] using hk)

/-- A pointer that does not point into the argv blocks `A`, and is no address without provenance
(`.noprov a r s st`). At v0.3.1 resolving any `.noprov a ..` with `a ≠ 0` reads the
blocks' addresses (`PPtr.resolveR` by exposure: `unexposedAt`/`blocksAt`), and `gep` on `.noprov 0`
gives a nonzero `.noprov`, so no `.noprov` is blind. No F4 step makes one: F4 has no `inttoptr`, no
`freeze` (`InF4`, `fr = false`), loads only at `memTyL` types (no `ptr`), and its constants are `.val`
or `.poison`. -/
def PAvoid (A : List BlockId) (p : PPtr) : Prop :=
  (∀ q, p = .val q → q.blk ∉ A) ∧ ∀ a r s st, p ≠ .noprov a r s st

/-- A `.val` pointer outside `A` avoids `A`. -/
theorem PAvoid.val {A : List BlockId} {q : Ptr} (h : q.blk ∉ A) : PAvoid A (.val q) :=
  ⟨fun _ hq => (by cases hq; exact h), fun _ _ _ _ h => (by cases h)⟩

/-- `poison` avoids `A`. -/
theorem PAvoid.poison (A : List BlockId) : PAvoid A .poison :=
  ⟨fun _ hq => (by cases hq), fun _ _ _ _ h => (by cases h)⟩

/-- `PAvoid.noprov_none` is excluded: no `.noprov`, not even the null address without provenance,
avoids `A`. -/
example (A : List BlockId) : ¬ PAvoid A (.noprov 0 none false none) :=
  fun h => h.2 0 none false none rfl

/-- A value none of whose pointers points into `A` (the register invariant of the walk). -/
inductive VAvoid (A : List BlockId) : Val → Prop
  | int (w : Nat) (v : PVal w) : VAvoid A (.int w v)
  | ptr (p : PPtr) : PAvoid A p → VAvoid A (.ptr p)
  | byte (bs : List Byte) : VAvoid A (.byte bs)
  | vec (vs : List Val) : (∀ v ∈ vs, VAvoid A v) → VAvoid A (.vec vs)
  | agg (vs : List Val) : (∀ v ∈ vs, VAvoid A v) → VAvoid A (.agg vs)
  | unit : VAvoid A .unit

/-- A call target whose arguments avoid `A`. -/
def CTAvoid (A : List BlockId) (c : CallTarget) : Prop := ∀ v ∈ c.args, VAvoid A v

/-- **`@main`'s `argv` level**: level `1` of a
frame of a definition named `main` with two parameters. The set-up passes `argv`, a pointer into
the argv blocks `A`, there (`mainArgsL`), `initFn` binds it at level `1` and `Env.jump` inherits
it, so a frame of `@main` never has all its registers avoiding `A`. F4 reads no such level
(`Equiv.Corr.argvUnusedL`, in `funcL4`), which is what makes the exemption harmless. -/
def ArgvL (fn : Func) (k : Nat) : Prop := k = 1 ∧ fn.name = "main" ∧ fn.ty.params.length = 2

/-- **The register invariant of a frame of `fn`**: every level avoids `A`, except `@main`'s `argv`
level (`ArgvL`). -/
def EnvAvoidL (A : List BlockId) (fn : Func) (ρ : Env) : Prop :=
  ∀ k v, ρ[k]? = some v → VAvoid A v ∨ ArgvL fn k

/-- Registers that all avoid `A` satisfy the register invariant of any frame. -/
theorem EnvAvoidL.of_all {A : List BlockId} {fn : Func} {ρ : Env} (h : ∀ v ∈ ρ.toList, VAvoid A v) :
    EnvAvoidL A fn ρ :=
  fun _ v hv => .inl (h v (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hv)))

/-- A level other than `argv` avoids `A`. -/
theorem EnvAvoidL.get {A : List BlockId} {fn : Func} {ρ : Env} (h : EnvAvoidL A fn ρ) {k : Nat}
    {v : Val} (hv : ρ[k]? = some v) (hk : ¬ ArgvL fn k) : VAvoid A v :=
  (h k v hv).resolve_right hk

/-- Pushing a value that avoids `A` keeps the register invariant. -/
theorem EnvAvoidL.push {A : List BlockId} {fn : Func} {ρ : Env} (h : EnvAvoidL A fn ρ) {v : Val}
    (hv : VAvoid A v) : EnvAvoidL A fn (ρ.push v) := by
  intro k w hw
  rw [Env.getElem?_push] at hw
  split at hw
  · cases hw; exact .inl hv
  · exact h k w hw

/-- A jump keeps the register invariant: the inherited levels are the source's, the others are
pushed values that avoid `A`. -/
theorem EnvAvoidL.jump {A : List BlockId} {fn : Func} {ρ : Env} (h : EnvAvoidL A fn ρ) (n : Nat)
    {vs : List Val} (hvs : ∀ v ∈ vs, VAvoid A v) : EnvAvoidL A fn (Env.jump ρ n vs) := by
  intro k w hw
  rw [Env.getElem?_jump] at hw
  split at hw
  · exact h k w hw
  · exact .inl (hvs w (List.mem_of_getElem? hw))

/-- The declaration `d` of `m` is neither `malloc` nor `free`:
`NoDynAllocL` bounds the calls of F4, not the declarations, as an unused `declare @malloc` survives
the lowering. For `free`, from
llvm2lean v0.2.0, `Libc.freeChecked` maps a pointer at address 0 to null (`deallocArg`, an address
read), so `free(gep @g, -off(@g))` is a no-op at one layout and UB at another. (B)'s programs call
no `free`: F4's `freeOkD` (D-0042) takes every `free` argument from `mallocRootsD`, which is empty
when no `malloc` is called (`NoDynAlloc`). -/
def NotMallocD (m : Module) (d : DeclId) : Prop :=
  ∀ dc, m.decls[d]? = some dc → dc.name ≠ "malloc" ∧ dc.name ≠ "free"

/-- The argument `i` of call target `c` is `@main`'s `argv` (`ArgvL` of the callee). -/
def ArgvC (m : Module) (c : CallTarget) (i : Nat) : Prop :=
  ∃ f fn, c.code = .fn f ∧ m.funcs[f]? = some fn ∧ ArgvL fn i

/-- **A call target of the walk**: its arguments avoid `A`, except `@main`'s
`argv` (`ArgvC`), and an external callee is not `malloc`. `CTAvoid` with a non-`malloc` callee
gives it (`CTAvoidM.of`). -/
def CTAvoidM (m : Module) (A : List BlockId) (c : CallTarget) : Prop :=
  (∀ i v, c.args[i]? = some v → VAvoid A v ∨ ArgvC m c i) ∧ ∀ d, c.code = .decl d → NotMallocD m d

theorem CTAvoidM.of {m : Module} {A : List BlockId} {c : CallTarget} (h : CTAvoid A c)
    (hd : ∀ d, c.code = .decl d → NotMallocD m d) : CTAvoidM m A c :=
  ⟨fun _ v hv => .inl (h v (List.mem_of_getElem? hv)), hd⟩

/-- **The shape of an F4 function frame**: what
`fnResume`/`callResult` read of a suspended frame is what `fnStep` stores for an F4 call
(`callL4 false`: a call site without attributes, return attributes or metadata, arguments without
attributes; F4 callees' return attributes and `CalleeLate` are empty; no `byval` copy charged) and
what a running frame has (`initFn`/`takeJump`/`fnResume` reset them). `tail` is left free: F4 has
`tail` calls (`callL4`), and `hideFrame` changes nothing when no frame owns a block (`MemJ`). -/
def FrameF4 (fr : FnFrame) : Prop :=
  (∀ n u, fr.k ≠ .invoke n u) ∧ fr.site.attrs = {} ∧ fr.site.retAttrs = {} ∧ fr.site.md = {} ∧
    (∀ a ∈ fr.site.args, a.attrs = {}) ∧ fr.copyCharge = 0 ∧ fr.calleeRet = {} ∧ fr.calleeLate = {}

/-- A frame with the default call fields (`initFn`, `takeJump`, `fnResume`) has the F4 shape. -/
theorem FrameF4.of_default (fr : FnFrame) (hk : ∀ n u, fr.k ≠ .invoke n u) (hs : fr.site = default)
    (hc : fr.copyCharge = 0) (hr : fr.calleeRet = {}) (hl : fr.calleeLate = {}) : FrameF4 fr :=
  ⟨hk, (by rw [hs]; rfl), (by rw [hs]; rfl), (by rw [hs]; rfl), (by rw [hs]; intro a ha; cases ha), hc, hr, hl⟩

/-- A machine frame of `m` whose registers (`EnvAvoidL`: all but `@main`'s `argv`) and pending call
arguments avoid `A`; for an environment frame, its arguments and the entry function's result it holds
during exit processing (`EnvExit.ret`), and, while it acts
(`exit = none`), a declaration other than `malloc`. -/
def CFAvoid (m : Module) (A : List BlockId) : CallFrame → Prop
  | .fn fr => (∀ fn, m.funcs[fr.fn]? = some fn → EnvAvoidL A fn fr.env) ∧
      (∀ v ∈ fr.callArgs, VAvoid A v) ∧ FrameF4 fr
  | .env e => (∀ v ∈ e.args, VAvoid A v) ∧ (∀ v, e.exit = some (.ret v) → VAvoid A v) ∧
      (e.exit = none → NotMallocD m e.decl)

/-- A frame result whose value avoids `A`. -/
def RetAvoid (A : List BlockId) : Ret → Prop
  | .ret v => VAvoid A v
  | .unwind e => VAvoid A e

/-- **The walk's relation**: the same run at two oracles (`Eq` on the result) under `MemJ A`,
with an avoidance postcondition `P` on the result. Every M3 share proves its piece in this form. -/
def SelfA {α : Type} (A : List BlockId) (P : α → Prop) (x : M α) : Prop :=
  RSI (fun s => MemJ A s.mem) (fun a b => a = b ∧ P a) x x

/-- **The address table avoids `A`**: the null block and the blocks of
every global, function, declaration and block address are not argv blocks. `MemJ` alone does not give it, and
`Const.eval` reads the table (`@g` is `(← getAddrs).globals[g]?`, `null` is block `0`). It holds
after the set-up, since `initModule` places every entry of the table before `argvSetupL` allocates
`A`, and the table never changes after that (`Equiv.Ops.AddrsKeep`). -/
structure AddrsA (A : List BlockId) (a : Addrs) : Prop where
  null : 0 ∉ A
  globals : ∀ p ∈ a.globals.toList, p.blk ∉ A
  funcs : ∀ p ∈ a.funcs.toList, p.blk ∉ A
  decls : ∀ p ∈ a.decls.toList, p.blk ∉ A
  blocks : ∀ e ∈ a.blocks, e.2.blk ∉ A

/-- **The walk's relation for steps that evaluate operands**: `SelfA` under the invariant
`MemJ A ·.mem ∧ AddrsA A ·.addrs`. It is share J's `SelfAK A (AddrsA A)` (definitionally), and J's
`SelfA.addrsK` lifts a `SelfA` that keeps the address table to it. -/
def SelfAA {α : Type} (A : List BlockId) (P : α → Prop) (x : M α) : Prop :=
  RSI (fun s => MemJ A s.mem ∧ AddrsA A s.addrs) (fun a b => a = b ∧ P a) x x

/-- **The frame-level invariant**: `MemJ A` and `AddrsA A`, and no exit handler registered
(`St.atexit.handlers = []`), so
that exit processing (`envStep`'s `exitStep`) runs none. `init`, `fnStep`, `fnResume`, `leave`
keep `St.atexit` (`IR.keeps_init`/`keeps_fnStep`/`keeps_fnResume`/`keeps_leave`), `envStep` keeps
`handlers = []` under `Equiv.Corr.DeclsBuiltin` (`UBFreeVCNoHandlers.envStep_noHandlersLib`), and
`EnvFrame.resume` keeps it (`IR.envResume_noHandlers`). -/
def InvB (A : List BlockId) (s : St) : Prop :=
  MemJ A s.mem ∧ AddrsA A s.addrs ∧ s.atexit.handlers = []

/-- The walk's relation at the frame level: `SelfA` under `InvB A`. -/
def SelfB {α : Type} (A : List BlockId) (P : α → Prop) (x : M α) : Prop :=
  RSI (InvB A) (fun a b => a = b ∧ P a) x x

end Equiv.Whole.UBFreeOracleIndepB
