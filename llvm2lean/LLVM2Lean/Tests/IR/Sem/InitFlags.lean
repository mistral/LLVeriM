import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Sem.Exec
import LLVM2Lean.IR.Sem.RunSimp

/-!
# Module initialisation gives the flags at allocation

`IR.initModule` gives a block its `unnamed` and `label` flags when it allocates it
(`Mem.allocGlobal`, `Mem.allocFunc`), so that a block's static fields never change once it
exists, as the rely `GRel` of the generic memory layer's LLVM instance requires (docs: what
LLVM2Lean takes from FVM, "The memory as an instance of the generic layer"). It used to allocate
every block without flags and then set them on the existing blocks with `Mem.modifyMeta`.
`initModuleOld` keeps that version. **The two behave alike** (`initModule_agrees`): at every oracle
and from every state, the same events and outcome (or the same divergence), and the same final state
when initialisation succeeds (`initModule_ok_iff`). When it fails (`oom` on a global), the blocks
the new version allocated before the failure may already carry `unnamed`/`label` flags, which the
old one sets only after the last allocation: the new state is the old one except that blocks this
initialisation allocated before the failure may carry flags (`FlagsGiven` bounds which blocks may
carry flags, not which flags). The `#guard` checks at the end run both on modules with
`unnamed_addr` constants and functions and with block addresses, at several oracles, including that
failure (`oomSrc`).
-/

namespace LLVM2Lean.Tests.IR.Sem.InitFlags

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM LLVM2Lean.Frontend
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## The previous initialisation -/

/-- `allocCode` before the change: `n` code blocks without flags. -/
def allocCodeOld (n : Nat) : M (Array Ptr) := do
  let mut ps := #[]
  for _ in [0:n] do
    let c ← chooseInt
    ps := ps.push (← liftMem (·.allocFunc c))
  return ps

/-- `initModule` before the change: allocate every block without flags, fill the address table,
then set `label` on the block addresses and `unnamed` on the `unnamed_addr` constants and
functions, then write the initialisers and, in a declaration's block, the environment's bytes. -/
def initModuleOld (m : Module) : M Unit := do
  let mut globals := #[]
  for g in m.globals do
    let c ← chooseInt
    globals := globals.push
      (← liftMem (·.allocGlobal g.ty.allocSize g.blockAlign g.isConst c false g.space))
  let funcs ← allocCodeOld m.funcs.size
  let decls ← allocCodeOld m.decls.size
  let mut blocks := []
  for (fn, f) in m.funcs.toList.zipIdx do
    for l in List.range fn.addrCount do
      let c ← chooseInt
      blocks := ((f, l), (← liftMem (·.allocFunc c))) :: blocks
  modify fun s => s.setAddrs
    { globals, funcs, decls, blocks, named := m.namedBlocks globals funcs decls,
      allOptnone := m.allOptnone, errno := LLVM2Lean.IR.Start.errnoAddr m globals }
  for (_, p) in blocks do
    memWrite fun mm => .ok (mm.modifyMeta p.blk fun k => { k with label := true })
  for (g, p) in m.globals.toList.zip globals.toList do
    if g.isConst && g.unnamedAddr then
      memWrite fun mm => .ok (mm.modifyMeta p.blk fun k => { k with unnamed := true })
  for f in m.unnamedFns do
    if let some p := funcs[f]? then
      memWrite fun mm => .ok (mm.modifyMeta p.blk fun k => { k with unnamed := true })
  for (g, p) in m.globals.toList.zip globals.toList do
    match g.init with
    | some c =>
      let v ← c.eval
      memWrite (·.initGlobal p.blk g.ty v)
    | none =>
      let ks ← chooseEnvs g.ty.allocSize
      memWrite (·.initGlobal p.blk (.arr g.ty.allocSize (.int 8)) (Val.ofEnv g.ty.allocSize ks))

/-! ## The new initialisation runs in lockstep with the old one

`initModule_agrees`: at every oracle and from every state, the two have the same events and
outcome (or the same divergence) and the same final state when they succeed; when they fail, the
new state is the old one except that blocks this initialisation allocated before the failure may
carry flags (`FlagsGiven`, `Allocated`).

The proof runs the two side by side (`RT`, `TRel`). During allocation the new state is the old one
with the flags the old one will give later, to blocks allocated so far (`Rel`, `Φ`, `Allocated`):
`orFlags fu fl` gives block `b` the flags `fu b` and `fl b`. Allocation reads no flag
(`orFlags_alloc`), so both allocate the same blocks at the same addresses, the new one with the
flags of the block it allocates (`RT.alloc_rel`). The old version's loops then give exactly those
flags (`run_forIn_mem`, `foldl_orFlags`), and the initialisers run from equal states
(`RT.of_run`).
-/

/-! ### Giving flags to existing blocks -/

/-- Give block `b` the flags `fu b` (`unnamed`) and `fl b` (`label`), keeping those it has. -/
def orMeta (fu fl : BlockId → Bool) (b : BlockId) (k : BlockMeta) : BlockMeta :=
  { k with unnamed := k.unnamed || fu b, label := k.label || fl b }

/-- `orMeta` on every block. -/
def orFlags (fu fl : BlockId → Bool) (mm : Mem) : Mem :=
  { mm with blocks := mm.blocks.mapIdx (orMeta fu fl) }

/-- `f`, also true at `b` when `x` is. -/
def upd (f : BlockId → Bool) (b : BlockId) (x : Bool) : BlockId → Bool :=
  fun b' => f b' || (x && b' == b)

theorem mapIdx_filter_map {α β : Type} {l : List α} {f : Nat → α → α} {p : α → Bool}
    {r : α → β} (hp : ∀ i a, p (f i a) = p a) (hr : ∀ i a, r (f i a) = r a) :
    ((l.mapIdx f).filter p).map r = (l.filter p).map r := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapIdx_cons, List.filter_cons, List.filter_cons, hp]
    split <;> simp [hr, ih (f := fun i => f (i + 1)) (fun i => hp (i + 1)) (fun i => hr (i + 1))]

theorem orFlags_occupied (fu fl : BlockId → Bool) (mm : Mem) :
    (orFlags fu fl mm).occupied = mm.occupied := by
  simp only [Mem.occupied, orFlags, Array.toList_mapIdx]
  exact mapIdx_filter_map (fun _ _ => rfl) (fun _ _ => rfl)

theorem orFlags_rivals (fu fl : BlockId → Bool) (mm : Mem) (l : Live) :
    (orFlags fu fl mm).rivals l = mm.rivals l := by
  simp only [Mem.rivals, orFlags_occupied]

theorem orFlags_floor (fu fl : BlockId → Bool) (mm : Mem) :
    (orFlags fu fl mm).floor = mm.floor := by
  simp only [Mem.floor, orFlags, Array.back?_eq_getElem?, Array.size_mapIdx,
    Array.getElem?_mapIdx]
  cases mm.blocks[mm.blocks.size - 1]? <;> rfl

theorem orFlags_hwm (fu fl : BlockId → Bool) (mm : Mem) :
    (orFlags fu fl mm).hwm = mm.hwm := by
  simp only [Mem.hwm, orFlags, Array.back?_eq_getElem?, Array.size_mapIdx,
    Array.getElem?_mapIdx]
  cases mm.blocks[mm.blocks.size - 1]? <;> rfl

theorem orFlags_place (fu fl : BlockId → Bool) (mm : Mem) :
    (orFlags fu fl mm).place = mm.place := by
  funext live size align c
  simp only [Mem.place, orFlags_rivals, orFlags_floor, orFlags_hwm]

/-- **Allocation reads no flag**: allocating with flags `u`, `l` after giving flags that name no
block from the first free id on is allocating without flags, then giving those flags and `u`, `l`
to the new block. -/
theorem orFlags_alloc {fu fl : BlockId → Bool} {mm : Mem} {sp : AddrSpace}
    (hs : ∀ b, mm.blocks.size ≤ b → fu b = false ∧ fl b = false)
    (size align : Nat) (kind : Kind) (live : Live) (c : Nat) (u l : Bool) :
    (orFlags fu fl mm).alloc size align kind live c u l sp =
      match mm.alloc size align kind live c false false sp with
      | .ok (p, mm') => .ok (p, orFlags (upd fu p.blk u) (upd fl p.blk l) mm')
      | .error e => .error e := by
  simp only [Mem.alloc, orFlags_place]
  split
  · simp only [Mem.newBlock, orFlags_hwm]
    simp only [orFlags, Array.size_mapIdx, Except.ok.injEq, Prod.mk.injEq, true_and,
      Array.mapIdx_push]
    obtain ⟨h1, h2⟩ := hs mm.blocks.size (Nat.le_refl _)
    congr 2
    · apply Array.ext (by simp)
      intro i hi _
      simp only [Array.getElem_mapIdx, orMeta, upd]
      simp only [Array.size_mapIdx] at hi
      have hne : (i == mm.blocks.size) = false := by simpa using Nat.ne_of_lt hi
      simp [hne]
    · simp [orMeta, upd, h1, h2]
  · rfl

theorem orFlags_orFlags (fu fl fu' fl' : BlockId → Bool) (mm : Mem) :
    orFlags fu fl (orFlags fu' fl' mm) =
      orFlags (fun b => fu' b || fu b) (fun b => fl' b || fl b) mm := by
  simp only [orFlags, Mem.mk.injEq, and_true]
  apply Array.ext (by simp)
  intro i hi _
  simp [orMeta, Bool.or_assoc]

theorem orFlags_bot (mm : Mem) : orFlags (fun _ => false) (fun _ => false) mm = mm := by
  simp only [orFlags]
  congr 1
  apply Array.ext (by simp)
  intro i hi _
  simp [orMeta]

theorem modifyMeta_label (mm : Mem) (b : BlockId) :
    mm.modifyMeta b (fun k => { k with label := true }) = orFlags (fun _ => false) (· == b) mm := by
  simp only [Mem.modifyMeta, orFlags]
  congr 1
  apply Array.ext (by simp)
  intro i hi _
  simp only [Array.getElem_modify, Array.getElem_mapIdx, orMeta]
  by_cases h : b = i
  · subst h; simp
  · have hne : (i == b) = false := by simpa using Ne.symm h
    simp only [h, ite_false, hne, Bool.or_false]

theorem modifyMeta_unnamed (mm : Mem) (b : BlockId) :
    mm.modifyMeta b (fun k => { k with unnamed := true }) =
      orFlags (· == b) (fun _ => false) mm := by
  simp only [Mem.modifyMeta, orFlags]
  congr 1
  apply Array.ext (by simp)
  intro i hi _
  simp only [Array.getElem_modify, Array.getElem_mapIdx, orMeta]
  by_cases h : b = i
  · subst h; simp
  · have hne : (i == b) = false := by simpa using Ne.symm h
    simp only [h, ite_false, hne, Bool.or_false]

theorem any_false {γ : Type} (l : List γ) : (l.any fun _ => false) = false := by
  induction l <;> simp_all

theorem ite_orFlags (c : Bool) (fu fl : BlockId → Bool) (mm : Mem) :
    (if c = true then orFlags fu fl mm else mm) =
      orFlags (fun b => c && fu b) (fun b => c && fl b) mm := by
  cases c
  · simpa using (orFlags_bot mm).symm
  · simp

theorem match_orFlags (o : Option Ptr) (mm : Mem) :
    (match o with
      | some p => orFlags (· == p.blk) (fun _ => false) mm
      | none => mm) =
      orFlags (fun b => match o with | some p => b == p.blk | none => false) (fun _ => false)
        mm := by
  cases o
  · simpa using (orFlags_bot mm).symm
  · rfl

theorem foldl_orFlags {γ : Type} (xs : List γ) (fu fl : γ → BlockId → Bool) (mm : Mem) :
    xs.foldl (fun mm x => orFlags (fu x) (fl x) mm) mm =
      orFlags (fun b => xs.any (fu · b)) (fun b => xs.any (fl · b)) mm := by
  induction xs generalizing mm with
  | nil => simpa using (orFlags_bot mm).symm
  | cons x xs ih => simp only [List.foldl_cons, ih, orFlags_orFlags, List.any_cons]

/-! ### Two runs side by side -/

/-- Two runs at the same oracle end alike: the same events and outcome, the same value with final
states related by `Q`, the same failure with final states related by `E`, or the same
divergence. -/
def TRel {α : Type} (Q : α → St → St → Prop) (E : St → St → Prop) :
    T Event (Except Outcome α × St) → T Event (Except Outcome α × St) → Prop
  | .ret l (.ok a, s), .ret l' (.ok a', t) => l = l' ∧ a = a' ∧ Q a s t
  | .ret l (.error e, s), .ret l' (.error e', t) => l = l' ∧ e = e' ∧ E s t
  | .div d, .div d' => d = d'
  | _, _ => False

/-- `x` and `y` run alike (`TRel`) at every oracle from states related by `P`. -/
def RT {α : Type} (P : St → St → Prop) (x y : M α) (Q : α → St → St → Prop)
    (E : St → St → Prop) : Prop :=
  ∀ o s t, P s t → TRel Q E (x.run o s) (y.run o t)

section RT
variable {α β : Type} {P P' : St → St → Prop} {x y : M α} {Q Q' : α → St → St → Prop}
  {E : St → St → Prop}

theorem TRel.prepend {r r' : T Event (Except Outcome α × St)} (h : TRel Q E r r')
    (l : List Event) : TRel Q E (r.prepend l) (r'.prepend l) := by
  rcases r with ⟨l₁, ⟨e | a, s⟩⟩ | d <;> rcases r' with ⟨l₂, ⟨e' | a', t⟩⟩ | d' <;>
    simp only [TRel, T.prepend] at h ⊢
  · obtain ⟨rfl, rfl, h⟩ := h; exact ⟨rfl, rfl, h⟩
  · obtain ⟨rfl, rfl, h⟩ := h; exact ⟨rfl, rfl, h⟩
  · rw [h]

theorem RT.pre (h : RT P x y Q E) (hp : ∀ s t, P' s t → P s t) : RT P' x y Q E :=
  fun o s t hst => h o s t (hp s t hst)

theorem RT.post (h : RT P x y Q E) (hq : ∀ a s t, Q a s t → Q' a s t) : RT P x y Q' E := by
  intro o s t hst
  have hr := h o s t hst
  rcases hx : x.run o s with ⟨l₁, ⟨e | a, s₁⟩⟩ | d <;>
    rcases hy : y.run o t with ⟨l₂, ⟨e' | a', t₁⟩⟩ | d' <;>
    rw [hx, hy] at hr <;> simp only [TRel] at hr ⊢
  · exact hr
  · exact ⟨hr.1, hr.2.1, hq _ _ _ hr.2.2⟩
  · exact hr

/-- A pure fact in the precondition. -/
theorem RT.fact {φ : Prop} (h : φ → RT P x y Q E) : RT (fun s t => φ ∧ P s t) x y Q E :=
  fun o s t ⟨hφ, hst⟩ => h hφ o s t hst

theorem RT.false_pre (h : ∀ s t, P s t → False) : RT P x y Q E :=
  fun _ s t hst => (h s t hst).elim

theorem RT.pure (a : α) (h : ∀ s t, P s t → Q a s t) : RT P (pure a) (pure a) Q E :=
  fun _ s t hst => ⟨rfl, rfl, h s t hst⟩

theorem RT.bind {f g : α → M β} {R : β → St → St → Prop} (h : RT P x y Q E)
    (hf : ∀ a, RT (Q a) (f a) (g a) R E) : RT P (x >>= f) (y >>= g) R E := by
  intro o s t hst
  have hr := h o s t hst
  rcases hx : x.run o s with ⟨l₁, ⟨e | a, s₁⟩⟩ | d <;>
    rcases hy : y.run o t with ⟨l₂, ⟨e' | a', t₁⟩⟩ | d' <;>
    rw [hx, hy] at hr <;> simp only [TRel] at hr
  · rw [run_bind_error hx, run_bind_error hy]; exact hr
  · obtain ⟨rfl, rfl, hq⟩ := hr
    rw [run_bind_ok hx, run_bind_ok hy]
    exact (hf a o s₁ t₁ hq).prepend l₁
  · subst hr; rw [run_bind_div hx, run_bind_div hy]; rfl

/-- **Two loops over one list in lockstep**: each pair of steps keeps an invariant of the prefix
done and the accumulator. -/
theorem RT.forIn_prefix {γ : Type} {f g : γ → β → M (ForInStep β)}
    (I : List γ → β → St → St → Prop)
    (hf : ∀ pre x b, RT (I pre b) (f x b) (g x b)
      (fun r s t => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' s t) E) :
    ∀ (xs pre : List γ) (b : β),
      RT (I pre b) (forIn xs b f) (forIn xs b g) (fun b' => I (pre ++ xs) b') E
  | [], pre, b => by
    simp only [List.forIn_nil, List.append_nil]; exact RT.pure b fun _ _ h => h
  | x :: xs, pre, b => by
    simp only [List.forIn_cons]
    refine (hf pre x b).bind fun r => ?_
    cases r with
    | done b' => exact RT.false_pre fun _ _ ⟨_, h, _⟩ => by cases h
    | yield b' =>
      refine ((RT.forIn_prefix I hf xs (pre ++ [x]) b').pre fun s t ⟨b'', h, hst⟩ => ?_).post
        fun _ _ _ h => by simpa using h
      cases h; exact hst

/-- One program runs alike from equal states, when `Q` and `E` hold of equal states. -/
theorem RT.refl (hq : ∀ a s, Q a s s) (he : ∀ s, E s s) : RT (· = ·) x x Q E := by
  rintro o s t rfl
  rcases x.run o s with ⟨l₁, ⟨e | a, s₁⟩⟩ | d
  · exact ⟨rfl, rfl, he _⟩
  · exact ⟨rfl, rfl, hq _ _⟩
  · rfl

/-- `x` from `s` runs as `y` from `F s`, and `F s` is the only state related to `s`. -/
theorem RT.of_run (F : St → St) (hx : ∀ o s, x.run o s = y.run o (F s))
    (hP : ∀ s t, P s t → t = F s) (hq : ∀ a s, Q a s s) (he : ∀ s, E s s) : RT P x y Q E := by
  intro o s t hst
  rw [hx, ← hP s t hst]
  exact RT.refl hq he o t t rfl

theorem RT.liftMem {f g : Mem → Except Outcome (α × Mem)}
    (h : ∀ s t, P s t → match f s.mem, g t.mem with
      | .ok (a, m), .ok (a', m') => a = a' ∧ Q a (s.setMem m) (t.setMem m')
      | .error e, .error e' => e = e' ∧ E s t
      | _, _ => False) : RT P (liftMem f) (liftMem g) Q E := by
  intro o s t hst
  have hr := h s t hst
  rw [run_liftMem, run_liftMem]
  rcases hf : f s.mem with e | ⟨a, m⟩ <;> rcases hg : g t.mem with e' | ⟨a', m'⟩ <;>
    rw [hf, hg] at hr <;> simp only at hr ⊢
  · exact ⟨rfl, hr.1, hr.2⟩
  · exact ⟨rfl, hr.1, hr.1 ▸ hr.2⟩

end RT

/-! ### The relation during allocation -/

/-- No flag. -/
def bot : BlockId → Bool := fun _ => false

/-- `s` with the flags `fu`, `fl` given (`orFlags`). -/
def Φ (fu fl : BlockId → Bool) (s : St) : St := s.setMem (orFlags fu fl s.mem)

/-- `fu`, `fl` name only blocks that initialisation allocated: from `n₀`, the number of blocks it
started with, up to the number of blocks `mm` has. -/
def Allocated (n₀ : Nat) (fu fl : BlockId → Bool) (mm : Mem) : Prop :=
  ∀ b : Nat, (fu b || fl b) = true → n₀ ≤ b ∧ b < mm.blocks.size

/-- During allocation: the new state is the old one with the flags `fu`, `fl` given to blocks
allocated so far (`Allocated`), initialisation having started with `n₀` blocks. -/
def Rel (n₀ : Nat) (fu fl : BlockId → Bool) (s t : St) : Prop :=
  t = Φ fu fl s ∧ n₀ ≤ s.mem.blocks.size ∧ Allocated n₀ fu fl s.mem

/-- After a failure: the new state is the old one with some flags set, only on blocks that
initialisation, started with `n₀` blocks, allocated before the failure. -/
def FlagsGiven (n₀ : Nat) (s t : St) : Prop := ∃ fu fl, t = Φ fu fl s ∧ Allocated n₀ fu fl s.mem

theorem Allocated.above {n₀ : Nat} {fu fl : BlockId → Bool} {mm : Mem} (h : Allocated n₀ fu fl mm)
    (b : BlockId) (hb : mm.blocks.size ≤ b) : fu b = false ∧ fl b = false := by
  have : (fu b || fl b) = false := by
    cases hf : (fu b || fl b)
    · rfl
    · exact absurd (h b hf).2 (Nat.not_lt.mpr hb)
  simpa using this

theorem phi_bot (s : St) : s = Φ bot bot s := by
  show s = s.setMem (orFlags (fun _ => false) (fun _ => false) s.mem); rw [orFlags_bot]; rfl

theorem rel_init (s : St) : Rel s.mem.blocks.size bot bot s s :=
  ⟨phi_bot s, Nat.le_refl _, fun b h => by simp [bot] at h⟩

theorem flagsGiven_refl (n₀ : Nat) (s : St) : FlagsGiven n₀ s s :=
  ⟨bot, bot, phi_bot s, fun b h => by simp [bot] at h⟩

theorem Rel.congr {n₀ : Nat} {fu fl fu' fl' : BlockId → Bool} {s t : St} (h : Rel n₀ fu fl s t)
    (hu : ∀ b, fu b = fu' b) (hl : ∀ b, fl b = fl' b) : Rel n₀ fu' fl' s t := by
  rwa [← funext hu, ← funext hl]

theorem RT.chooseInt_rel {n₀ : Nat} {fu fl : BlockId → Bool} :
    RT (Rel n₀ fu fl) (chooseInt : M Nat) chooseInt (fun _ => Rel n₀ fu fl) (FlagsGiven n₀) := by
  rintro o s t ⟨rfl, hs⟩
  exact ⟨rfl, rfl, rfl, hs⟩

/-- An allocation without flags and one with the flags `u`, `l`: the new block gets them. -/
theorem RT.alloc_rel {n₀ : Nat} {fu fl : BlockId → Bool} {f g : Mem → Except Outcome (Ptr × Mem)}
    {size align c : Nat} {kind : Kind} {live : Live} {u l : Bool} {sp : AddrSpace}
    (hf : ∀ mm, f mm = mm.alloc size align kind live c false false sp)
    (hg : ∀ mm, g mm = mm.alloc size align kind live c u l sp) :
    RT (Rel n₀ fu fl) (IR.liftMem f) (IR.liftMem g)
      (fun (p : Ptr) => Rel n₀ (upd fu p.blk u) (upd fl p.blk l)) (FlagsGiven n₀) := by
  refine RT.liftMem fun s t ⟨ht, hn, hs⟩ => ?_
  subst ht
  simp only [hf, hg, Φ, St.mem_setMem]
  rw [orFlags_alloc hs.above]
  cases ha : s.mem.alloc size align kind live c false false sp with
  | error e => exact ⟨rfl, fu, fl, rfl, hs⟩
  | ok pm =>
    obtain ⟨p, mm⟩ := pm
    obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok ha
    refine ⟨rfl, rfl, by simp only [St.mem_setMem, Array.size_push]; omega, fun b hb => ?_⟩
    simp only [St.mem_setMem, Array.size_push]
    simp only [upd, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
    rcases hb with (h | ⟨-, rfl⟩) | (h | ⟨-, rfl⟩)
    · obtain ⟨h1, h2⟩ := hs b (by simp [h]); constructor <;> omega
    · constructor <;> omega
    · obtain ⟨h1, h2⟩ := hs b (by simp [h]); constructor <;> omega
    · constructor <;> omega

theorem RT.modify_rel {n₀ : Nat} {fu fl : BlockId → Bool} (a : Addrs) :
    RT (Rel n₀ fu fl) (modify fun s => s.setAddrs a : M Unit) (modify fun s => s.setAddrs a)
      (fun _ => Rel n₀ fu fl) (FlagsGiven n₀) := by
  rintro o s t ⟨rfl, hs⟩
  exact ⟨rfl, rfl, rfl, hs⟩

/-- The `unnamed` flags of a loop that allocated `ps` for the prefix `xs`: block `b` is the block
of some `x` of `xs` with `cond x`. -/
def ZP {γ : Type} (cond : γ → Bool) (xs : List γ) (ps : Array Ptr) (b : BlockId) : Bool :=
  (xs.zip ps.toList).any fun x => cond x.1 && b == x.2.blk

theorem ZP_push {γ : Type} {cond : γ → Bool} {pre : List γ} {ps : Array Ptr}
    (h : ps.size = pre.length) (x : γ) (p : Ptr) (b : BlockId) :
    ZP cond (pre ++ [x]) (ps.push p) b = (ZP cond pre ps b || (cond x && b == p.blk)) := by
  simp only [ZP, Array.toList_push]
  rw [List.zip_append (by simpa using h.symm)]
  simp

theorem mem_zip_range' {α : Type} (l : List α) (x : Nat) (p : α) :
    (x, p) ∈ (List.range' 0 l.length).zip l ↔ l[x]? = some p := by
  rw [List.mem_iff_getElem, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [List.getElem_zip, List.getElem_range', Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.length_zip, List.length_range', Nat.min_self] at hi
    simp [hi]
  · rintro ⟨hx, rfl⟩
    exact ⟨x, by simpa using hx, by simp⟩

/-- The `unnamed` flags `allocCode` gives are those the old loop over `unnamedFns` gave. -/
theorem ZP_range {u : Nat → Bool} {fs : List Nat} (hu : ∀ i, u i = fs.contains i)
    (ps : Array Ptr) (b : BlockId) : ZP u (List.range' 0 ps.size) ps b =
      fs.any fun f => match ps[f]? with | some p => b == p.blk | none => false := by
  have hmem : ∀ x p, (x, p) ∈ (List.range' 0 ps.size).zip ps.toList ↔ ps[x]? = some p := by
    intro x p
    simpa using mem_zip_range' ps.toList x p
  apply Bool.eq_iff_iff.mpr
  simp only [ZP, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨x, p⟩, hx, hu', hb⟩
    refine ⟨x, ?_, ?_⟩
    · simpa [hu] using hu'
    · rw [(hmem x p).mp hx]; exact hb
  · rintro ⟨f, hf, h⟩
    cases hp : ps[f]? with
    | none => simp [hp] at h
    | some p =>
      simp only [hp] at h
      exact ⟨(f, p), (hmem f p).mpr hp, by simpa [hu] using hf, h⟩

/-- The `label` flags of the block-address loop: block `b` is in `bl`. -/
def FL (bl : List ((FnId × Label) × Ptr)) (b : BlockId) : Bool := bl.any fun x => b == x.2.blk

/-- `allocCodeOld` and `allocCode` in lockstep. -/
theorem RT.allocCode (n₀ : Nat) (fu fl : BlockId → Bool) (n : Nat) (u : Nat → Bool) :
    RT (Rel n₀ fu fl) (allocCodeOld n) (IR.allocCode n u)
      (fun ps s t => ps.size = n ∧ Rel n₀ (fun b => fu b || ZP u (List.range' 0 n) ps b) fl s t)
      (FlagsGiven n₀) := by
  unfold allocCodeOld IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  refine RT.bind (Q := fun ps s t => ps.size = (List.range' 0 n).length ∧
      Rel n₀ (fun b => fu b || ZP u (List.range' 0 n) ps b) fl s t) ?_ fun ps => ?_
  · refine ((RT.forIn_prefix (fun pre ps s t => ps.size = pre.length ∧
      Rel n₀ (fun b => fu b || ZP u pre ps b) fl s t) (fun pre i ps => ?_) _ [] #[]).pre
      fun s t h => ⟨rfl, h.congr (fun b => by simp [ZP]) fun _ => rfl⟩).post
      fun _ _ _ h => by simpa [Std.Legacy.Range.size] using h
    refine RT.fact fun hsz => ?_
    refine RT.chooseInt_rel.bind fun c => ?_
    refine (RT.alloc_rel (u := u i) (l := false) (fun _ => rfl) (fun _ => rfl)).bind fun p =>
      RT.pure _ fun s t h => ⟨_, rfl, by simp [hsz], h.congr (fun b => ?_) fun b => ?_⟩
    · simp [upd, ZP_push hsz, Bool.or_assoc]
    · simp [upd]
  · exact RT.pure ps fun s t ⟨h1, h2⟩ => ⟨by simpa [Std.Legacy.Range.size] using h1, h2⟩

/-- A loop whose body only updates the memory by `F x`: it ends at once, the memory folded. -/
theorem run_forIn_mem {γ : Type} (xs : List γ) (body : γ → PUnit → M (ForInStep PUnit))
    (F : γ → Mem → Mem)
    (hb : ∀ x o s, (body x ⟨⟩).run o s = .ret [] (.ok (.yield ⟨⟩), s.setMem (F x s.mem)))
    (o : Orc) : ∀ s : St, (forIn xs ⟨⟩ body).run o s =
      .ret [] (.ok ⟨⟩, s.setMem (xs.foldl (fun mm x => F x mm) s.mem)) := by
  induction xs with
  | nil => intro s; rfl
  | cons x xs ih =>
    intro s
    rw [List.forIn_cons, run_bind_ok (hb x o s), T.prepend_nil]
    exact ih _

/-- The `unnamed` flags once every block is allocated. -/
def FUinit (m : Module) (gs funcs decls : Array Ptr) (b : BlockId) : Bool :=
  (ZP (fun g : Global => g.isConst && g.unnamedAddr) m.globals.toList gs b ||
    ZP m.unnamedFns.contains (List.range' 0 m.funcs.size) funcs b) ||
    ZP (fun _ => false) (List.range' 0 m.decls.size) decls b

/-! ### The theorem -/

/-- **The two initialisations run in lockstep**: during allocation the new state is the old one
with the flags the old one gives later; once it has given them, the states are equal. The old
initialisation predates the launch's guard, so the module is one a sequential run initialises
(`Module.launchOnly`). -/
theorem initModule_rt (m : Module) (hl : m.launchOnly = false) (n₀ : Nat) :
    RT (Rel n₀ bot bot) (initModuleOld m) (IR.initModule m) (fun _ s t => t = s)
      (FlagsGiven n₀) := by
  unfold initModuleOld IR.initModule
  rw [ite_eq_right (by simp [hl])]
  dsimp only
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  -- the globals
  refine RT.bind (Q := fun gs s t => gs.size = m.globals.toList.length ∧
    Rel n₀ (ZP (fun g : Global => g.isConst && g.unnamedAddr) m.globals.toList gs) bot s t) ?_
    fun gs => ?_
  · refine ((RT.forIn_prefix (fun pre gs s t => gs.size = pre.length ∧
      Rel n₀ (ZP (fun g : Global => g.isConst && g.unnamedAddr) pre gs) bot s t)
      (fun pre g gs => ?_) _ [] #[]).pre fun s t h => ⟨rfl, h⟩).post
      fun _ _ _ h => by simpa using h
    refine RT.fact fun hsz => ?_
    refine RT.chooseInt_rel.bind fun c => ?_
    refine (RT.alloc_rel (u := g.isConst && g.unnamedAddr) (l := false) (fun _ => rfl)
      (fun _ => rfl)).bind fun p => RT.pure _ fun s t h =>
        ⟨_, rfl, by simp [hsz], h.congr (fun b => ?_) fun b => ?_⟩
    · simp [upd, ZP_push hsz]
    · simp [upd, bot]
  refine RT.fact fun _ => ?_
  -- the functions and declarations
  refine (RT.allocCode n₀ _ bot m.funcs.size m.unnamedFns.contains).bind fun funcs => ?_
  try dsimp only
  refine RT.fact fun hfs => ?_
  refine (RT.allocCode n₀ _ bot m.decls.size fun _ => false).bind fun decls => ?_
  try dsimp only
  refine RT.fact fun _ => ?_
  -- the block addresses
  refine RT.bind (Q := fun bl => Rel n₀ (FUinit m gs funcs decls) (FL bl)) ?_ fun bl => ?_
  · refine ((RT.forIn_prefix (fun _ bl => Rel n₀ (FUinit m gs funcs decls) (FL bl))
      (fun _ x bl => ?_) _ [] []).pre fun s t h => h.congr (fun _ => rfl) fun _ => rfl).post
      fun _ _ _ h => h
    obtain ⟨fn, f⟩ := x
    dsimp only
    refine RT.bind (Q := fun bl => Rel n₀ (FUinit m gs funcs decls) (FL bl)) ?_ fun bl' =>
      RT.pure _ fun s t h => ⟨_, rfl, h⟩
    refine ((RT.forIn_prefix (fun _ bl => Rel n₀ (FUinit m gs funcs decls) (FL bl))
      (fun _ l bl => ?_) _ [] bl).pre fun s t h => h).post fun _ _ _ h => h
    refine RT.chooseInt_rel.bind fun c => ?_
    refine (RT.alloc_rel (u := false) (l := true) (fun _ => rfl) (fun _ => rfl)).bind fun p =>
      RT.pure _ fun s t h => ⟨_, rfl, h.congr (fun b => ?_) fun b => ?_⟩
    · simp [upd]
    · simp [upd, FL, Bool.or_comm]
  -- the address table
  refine (RT.modify_rel _).bind fun _ => ?_
  -- the old version gives the flags, then the initialisers run from equal states
  refine RT.of_run (Φ (FUinit m gs funcs decls) (FL bl)) (fun o s => ?_) (fun s t h => h.1)
    (fun _ _ => rfl) (flagsGiven_refl n₀)
  rw [run_bind_ok (run_forIn_mem _ _
    (fun x mm => mm.modifyMeta x.2.blk fun k => { k with label := true })
    (fun _ _ _ => rfl) o s), T.prepend_nil]
  rw [run_bind_ok (run_forIn_mem _ _ (fun x mm => if (x.1.isConst && x.1.unnamedAddr) = true then
      mm.modifyMeta x.2.blk fun k => { k with unnamed := true } else mm)
    (fun x _ _ => by obtain ⟨g, p⟩ := x; dsimp only; split <;> rfl) o _), T.prepend_nil]
  rw [run_bind_ok (run_forIn_mem _ _ (fun f mm => match funcs[f]? with
      | some p => mm.modifyMeta p.blk fun k => { k with unnamed := true }
      | none => mm)
    (fun f _ _ => by cases funcs[f]? <;> rfl) o _), T.prepend_nil]
  congr 1
  simp only [Φ, StG.setMem]
  congr 1
  simp only [modifyMeta_label, modifyMeta_unnamed, ite_orFlags, match_orFlags, foldl_orFlags,
    orFlags_orFlags]
  congr 1 <;> funext b
  · rw [FUinit, ← hfs, ZP_range (fun _ => rfl) funcs b]
    simp [ZP, any_false]
  · simp [FL, any_false]

/-- **The new initialisation behaves as the old one**, at every oracle and from every state: the
same events and outcome (or the same divergence); the same final state when it succeeds; when it
fails, the new state is the old one with `unnamed`/`label` flags given to blocks that this
initialisation allocated before the failure (ids from `s`'s block count on). -/
theorem initModule_agrees (m : Module) (hl : m.launchOnly = false) (o : Orc) (s : St) :
    TRel (fun _ s' t' => t' = s') (FlagsGiven s.mem.blocks.size) ((initModuleOld m).run o s)
      ((IR.initModule m).run o s) :=
  initModule_rt m hl s.mem.blocks.size o s s (rel_init s)

/-- A successful initialisation ends in the same state and events, either way round. -/
theorem initModule_ok_iff (m : Module) (hl : m.launchOnly = false) (o : Orc) (s s' : St)
    (l : List Event) :
    (IR.initModule m).run o s = .ret l (.ok (), s') ↔
      (initModuleOld m).run o s = .ret l (.ok (), s') := by
  have h := initModule_agrees m hl o s
  rcases ho : (initModuleOld m).run o s with ⟨l₁, ⟨e | a, s₁⟩⟩ | d <;>
    rcases hn : (IR.initModule m).run o s with ⟨l₂, ⟨e' | a', s₂⟩⟩ | d' <;>
    rw [ho, hn] at h <;> simp only [TRel] at h <;>
    simp only [T.ret.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false, iff_self]
  · obtain ⟨rfl, -, rfl⟩ := h; exact Iff.rfl

/-! ## Comparing the two on concrete modules -/

/-- What a run of initialisation determines, in decidable form: the result, the events, every
block's metadata and bytes, the frames and stack accounting, the address table, and the rest of
the state that initialisation could touch. -/
structure Sig where
  /-- The outcome, if the run failed. -/
  err : Option Outcome
  events : List Event
  blocks : List BlockMeta
  bytes : List (List Byte)
  frames : List Frame
  used : Nat
  peak : Nat
  globals : Array Ptr
  funcs : Array Ptr
  decls : Array Ptr
  labels : List ((FnId × Label) × Ptr)
  ticks : Ticks
  active : List FnId
  acts : List Act
  atexit : ExitState
  nextAct : Nat
  tagged : Bool
  deriving BEq

/-- The signature of a run of `x` at `o` from the start state (`IR.runAt`); `none` if it
diverges. -/
def sig (x : M Unit) (o : Orc) : Option Sig :=
  match (x.run o { mem := Mem.empty } : T Event (Except Outcome Unit × St)) with
  | .ret l (r, (s : St)) =>
    let bs := s.mem.blocks.toList
    some { err := (match r with | .ok () => none | .error e => some e), events := l, blocks := bs,
           bytes := bs.zipIdx.map (fun (k, b) => s.mem.readBytes b 0 k.size),
           frames := s.mem.frames, used := s.mem.used, peak := s.mem.peak,
           globals := s.addrs.globals, funcs := s.addrs.funcs, decls := s.addrs.decls,
           labels := s.addrs.blocks, ticks := s.ticks, active := s.active, acts := s.acts,
           atexit := s.atexit, nextAct := s.nextAct, tagged := s.tagged }
  | .div _ => none

/-- The signature with every block's `unnamed` and `label` cleared. -/
def Sig.eraseFlags (g : Sig) : Sig :=
  { g with blocks := g.blocks.map fun k => { k with unnamed := false, label := false } }

/-- An oracle whose `i`-th internal answer is `f i`. -/
def orc (f : Nat → Nat) : Orc := ⟨f, fun _ => 0⟩

/-- The oracles of the checks: bump allocation, answers far apart, answers that collide (the
allocator falls back), and answers high in the address space, below the target's top (`2^47`,
`Target.layout`) and so each admissible (`Layout.Admissible`): every block takes its own answer. An answer never causes `oom`
(`Layout.decode` falls back to the bump candidate); `oomSrc` gets it from a global no address
fits. -/
def orcs : List Orc :=
  [Orc.zero, orc (fun i => 4096 * (i + 1)), orc (fun _ => 64), orc (fun i => 2 ^ 46 + 4096 * i)]

/-- The old and the new initialisation of `src` agree at `o`: the same signature when the run
succeeds, the same one up to the flags when it fails. -/
def agreeAt (m : Module) (o : Orc) : Bool :=
  match sig (initModuleOld m) o, sig (initModule m) o with
  | some g, some g' => if g.err.isNone then g == g' else g.eraseFlags == g'.eraseFlags
  | none, none => true
  | _, _ => false

/-- The old and the new initialisation of `src` agree at every oracle of `orcs`, and the new one
ends without failing at the zero oracle. -/
def agree (src : String) : Bool :=
  match elaborateText src with
  | .ok m => orcs.all (agreeAt m) && (sig (initModule m) Orc.zero).any (·.err.isNone)
  | .error _ => false

/-- The flags of the blocks after the new initialisation of `src` at the zero oracle, in block
order: `(unnamed, label)`. -/
def flags (src : String) : List (Bool × Bool) :=
  match elaborateText src with
  | .ok m => match ((initModule m).run Orc.zero { mem := Mem.empty } :
      T Event (Except Outcome Unit × St)) with
    | .ret _ (_, (s : St)) => s.mem.blocks.toList.map fun (k : BlockMeta) => (k.unnamed, k.label)
    | .div _ => []
  | .error _ => []

/-- `unnamed_addr` constants (one referred to by another global's initialiser), a named
constant, an `unnamed_addr` variable (not a constant: no flag), an `unnamed_addr` and a
`local_unnamed_addr` function, a named function, a declaration, and two block addresses, one
stored in a global. -/
def mixed : String := "
@c_un = private unnamed_addr constant [2 x i32] [i32 1, i32 2], align 4
@c_named = constant i32 7, align 4
@g_un = internal unnamed_addr global i32 0, align 4
@c_loc = local_unnamed_addr constant i64 3, align 8
@tbl = global [3 x ptr] [ptr @c_un, ptr @f, ptr blockaddress(@f, %b)], align 8
declare i32 @ext(i32)
define internal i32 @f(i32 %x) unnamed_addr {
entry:
  br label %b
b:
  ret i32 %x
}
define i32 @g(i32 %x) {
entry:
  ret i32 %x
}
define i32 @main() local_unnamed_addr {
entry:
  %p = getelementptr inbounds i8, ptr @c_named, i64 0
  indirectbr ptr blockaddress(@main, %out), [label %out]
out:
  ret i32 0
}
"

#guard agree mixed
-- The flags are set (the checks above compare something): the null block, `@c_un`, `@c_named`,
-- `@g_un`, `@c_loc`, `@tbl`, the functions `@f`, `@g`, `@main`, the declaration `@ext`, then the
-- block-address blocks (`Func.addrCount`: one per basic block of each defined function).
#guard flags mixed == [(false, false), (true, false), (false, false), (false, false),
  (true, false), (false, false), (true, false), (false, false), (true, false), (false, false)] ++
  List.replicate 5 (false, true)

/-- A module without `unnamed_addr`: only the block-address block of `@main`'s entry has a
flag. -/
def plain : String := "
@x = global i32 5, align 4
define i32 @main() {
entry:
  %v = load i32, ptr @x, align 4
  ret i32 %v
}
"

#guard agree plain
#guard flags plain == [(false, false), (false, false), (false, false), (false, true)]

/-- An `unnamed_addr` constant, then a global of `2⁶⁴` bytes, which no address fits: `oom`. -/
def oomSrc : String := "
@c = private unnamed_addr constant i32 1, align 4
@huge = global [2305843009213693952 x i64] zeroinitializer, align 8
define i32 @main() {
entry:
  ret i32 0
}
"

/-- At `o`, both versions fail with `oom`, with the same events and the same state up to the flags,
and the new one has already flagged `@c`'s block, which the old one has not. -/
def oomAt (o : Orc) : Bool :=
  match elaborateText oomSrc with
  | .ok m => match sig (initModuleOld m) o, sig (initModule m) o with
    | some g, some g' => g.err == some .oom && g'.err == some .oom &&
        g.eraseFlags == g'.eraseFlags && g.blocks.map (·.unnamed) == [false, false] &&
        g'.blocks.map (·.unnamed) == [false, true]
    | _, _ => false
  | .error _ => false

#guard orcs.all oomAt

end LLVM2Lean.Tests.IR.Sem.InitFlags
