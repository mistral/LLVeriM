import Equiv.Whole.GlueF3
import Equiv.Ops.MemInvInitF4

/-!
# F6 glue invariants: the null block and no mapped label block

`Sim/InstrF6Ptr`'s `ptrtoint_step` and `icmpPtr_step` take two facts about
LLVM2Lean's memory that `R_F6`'s `MemF6` does not carry by name (`F6RelIface`):

* `hN : NullBlk s.mem`: block 0 is LLVM2Lean's null block (address 0, not `unnamed_addr`, not a
  label address; `LLVM2Lean.IR.NullBlk`, `Spec/Mem.lean:539`);
* `hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → s.mem.labelAt b = false`: no block that
  the memory map `μ` relates to a Vellvm allocation is a label block (`NoLabelMapped`).

This file states them as `GlueInvF6`, proves them at `@main`'s entry, and proves that every F6
memory step keeps them. `GlueInvF6` is the `MemF6` field `glue`.

**Why they hold.**
* `Mem.empty` has only `BlockMeta.null` (`addr 0`, `unnamed`/`label` false by default). Every
  step either keeps every block's fixed fields (`GlueF3.FixedKept`: `addr`, `unnamed` and `label`
  are fields of `Fixed`) or appends a new block at index `blocks.size ≠ 0`, so block 0's record
  keeps them (`nullBlk_fixedKept`).
* Label blocks are made only by `initModule`'s `allocFunc c false true` (`Run.lean:108`, one per
  `addrCount` of each function), of kind `func` (`LabelFunc`). The globals' blocks, `argv`'s two
  blocks, `alloca`'s stack blocks and `malloc`'s heap blocks have `label = false`. So
  `NoLabelMapped` holds at the entry when the map relates only global, constant and `argv` blocks
  (`noLabelMapped_of_labelFunc`), and a step keeps it when the blocks it newly maps are fresh
  `alloca`/`malloc` blocks (`NoLabelMapped.step`, `label_alloca_new`, `label_malloc_new`).

Note that `NoLabel m` (no label block at all) is **false** at the entry in general: `initModule`
allocates `addrCount` label blocks per function even when no `blockaddress` occurs.

**Results.**
* Definitions: `NoLabelMapped`, `GlueInvF6`, `LabelFunc`.
* Keep lemmas: `nullBlk_fixedKept`, `NoLabelMapped.step`, `LabelFunc.fixedKept_new`, and the
  per-operation facts (`nullBlk_store`, `nullBlk_writeBytes`, `nullBlk_escape`, `nullBlk_setLive`,
  `nullBlk_popFrame`, `nullBlk_pushFrame`, `nullBlk_alloc`, `nullBlk_alloca`, `nullBlk_malloc`,
  `nullBlk_memcpy`, `nullBlk_memmove`).
* Entry: `nullBlk_empty`, `nullBlk_initModule`, `nullBlk_mainSetupL`, `labelFunc_initModule`,
  `labelFunc_mainSetupL`, `noLabelMapped_of_labelFunc`; combined: `glueInvF6_initModule`,
  `glueInvF6_mainSetupL` (for a map onto non-code blocks) and `GlueInvF6.step`.
* `heval` (every initialiser evaluates) is a premise, as in `RelF6Entry.addrLive_entry`; at F4/F5
  it is `MemInvInitF4.heval_of (modF4_of_inF4/inF5 …)`.
* Rule-6 instances and mutations: `GlueF6NullBlkExamples`.
-/

namespace Equiv.Whole.GlueF6NullBlk

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Bridge (MemMap)
open Equiv.Whole.GlueF3 (FixedKept)
open Equiv.Ops.MemInvInitF4 (GChain FChain IChain)

/-! ## The invariants -/

/-- **No mapped block is a label block** (`icmpPtr_step`'s `hlab`). -/
def NoLabelMapped (μ : MemMap) (m : Mem) : Prop :=
  ∀ aid b base, μ.ι.blockOf aid = some (b, base) → m.labelAt b = false

/-- **The F6 glue invariant** (the `MemF6` field `glue`): the null block, and
no mapped label block.
(`NullBlk` reads no `Who`.) -/
def GlueInvF6 (μ : MemMap) (m : Mem) : Prop :=
  NullBlk m ∧ NoLabelMapped μ m

/-- **Every label block is a code block** (an `allocFunc` block): the entry form of
`NoLabelMapped`, kept by every step. -/
def LabelFunc (m : Mem) : Prop :=
  ∀ b k, m.meta? b = some k → k.label = true → k.kind = .func

/-! ## Keep lemmas -/

/-- **A step that keeps the fixed fields keeps the null block.** -/
theorem nullBlk_fixedKept {m m' : Mem} (h : NullBlk m) (hK : FixedKept m m') : NullBlk m' := by
  obtain ⟨k, hk, h1, h2, h3⟩ := h
  obtain ⟨k', hk', e⟩ := hK 0 k hk
  refine ⟨k', hk', ?_, ?_, ?_⟩
  · have := congrArg Fixed.addr e; simpa [h1] using this
  · have := congrArg Fixed.unnamed e; simpa [h2] using this
  · have := congrArg Fixed.label e; simpa [h3] using this

/-- `NullBlk` reads only the block records. -/
theorem nullBlk_of_meta {m m' : Mem} (h : NullBlk m) (hm : m'.meta? 0 = m.meta? 0) :
    NullBlk m' := by
  obtain ⟨k, hk, h1, h2, h3⟩ := h
  exact ⟨k, hm.trans hk, h1, h2, h3⟩

/-- **A step keeps `NoLabelMapped`** when it keeps the fixed fields of every block (`hK`), extends
the map (`hle`), and every block it newly maps is not a label block (`hnew`). The blocks `μ` maps
exist (`hmap`, `MemRel.mapped`). -/
theorem NoLabelMapped.step {μ μ' : MemMap} {m m' : Mem} (h : NoLabelMapped μ m)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (hle : μ.Le μ') (hK : FixedKept m m')
    (hnew : ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      m'.labelAt b = false) :
    NoLabelMapped μ' m' := by
  intro aid b base hb
  cases ho : μ.ι.blockOf aid with
  | none => exact hnew aid b base ho hb
  | some e =>
    obtain ⟨b0, base0⟩ := e
    have he := hle.ι aid _ ho
    rw [hb] at he
    cases he
    have hl := h aid b base ho
    obtain ⟨k, hk⟩ := hmap aid b base ho
    obtain ⟨k', hk', e⟩ := hK b k hk
    have : k'.label = k.label := congrArg Fixed.label e
    simp only [Mem.labelAt, hk, hk', Option.map_some, Option.getD_some] at hl ⊢
    rw [this]; exact hl

/-- `NoLabelMapped` under a map that maps nothing new (a step that allocates no Vellvm block). -/
theorem NoLabelMapped.fixedKept {μ : MemMap} {m m' : Mem} (h : NoLabelMapped μ m)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (hK : FixedKept m m') : NoLabelMapped μ m' :=
  h.step hmap (MemMap.Le.refl μ) hK fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2

/-- **`LabelFunc` is kept** by a step that keeps the fixed fields of the old blocks and whose new
blocks are not label blocks. -/
theorem LabelFunc.fixedKept_new {m m' : Mem} (h : LabelFunc m) (hK : FixedKept m m')
    (hnew : ∀ b k, m.meta? b = none → m'.meta? b = some k → k.label = false) : LabelFunc m' := by
  intro b k hk hl
  cases ho : m.meta? b with
  | none => rw [hnew b k ho hk] at hl; cases hl
  | some k0 =>
    obtain ⟨k', hk', e⟩ := hK b k0 ho
    rw [hk] at hk'; cases hk'
    have e1 : k.label = k0.label := congrArg Fixed.label e
    have e2 : k.kind = k0.kind := congrArg Fixed.kind e
    rw [e2]; exact h b k0 ho (e1 ▸ hl)

/-- **`LabelFunc` and a map onto non-code blocks give `NoLabelMapped`.** -/
theorem noLabelMapped_of_labelFunc {μ : MemMap} {m : Mem} (h : LabelFunc m)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      ∃ k, m.meta? b = some k ∧ k.kind ≠ .func) :
    NoLabelMapped μ m := by
  intro aid b base hb
  obtain ⟨k, hk, hkf⟩ := hmap aid b base hb
  simp only [Mem.labelAt, hk, Option.map_some, Option.getD_some]
  cases hl : k.label
  · rfl
  · exact absurd (h b k hk hl) hkf

/-! ## Per-operation facts -/

theorem nullBlk_writeBytes {m : Mem} (h : NullBlk m) (b : BlockId) (o : Nat) (bs : List Byte) :
    NullBlk (m.writeBytes b o bs) := nullBlk_of_meta h (Mem.meta?_writeBytes ..)

theorem nullBlk_store {m m' : Mem} {t : Ty} {p : PPtr} {v : Val} {a : Nat} (h : NullBlk m)
    (hs : m.store t p v a = .ok m') : NullBlk m' :=
  NullBlk.congr (Mem.store_meta hs).1 h

theorem nullBlk_memcpy {m m' : Mem} {d s : PPtr} {len : Nat} (h : NullBlk m)
    (hs : m.memcpy d s len = .ok m') : NullBlk m' :=
  NullBlk.congr (CallKept.memcpy_blocks hs) h

theorem nullBlk_memmove {m m' : Mem} {d s : PPtr} {len : Nat} (h : NullBlk m)
    (hs : m.memmove d s len = .ok m') : NullBlk m' :=
  NullBlk.congr (CallKept.memmove_blocks hs) h

/-- A record update that keeps the fixed fields keeps `FixedKept`. -/
theorem fixedKept_modifyMeta (m : Mem) (b : BlockId) (f : BlockMeta → BlockMeta)
    (hf : ∀ k, (f k).fixed = k.fixed) : FixedKept m (m.modifyMeta b f) := by
  intro b' k hk
  by_cases hb : b = b'
  · subst hb; exact ⟨f k, by simp [hk], hf k⟩
  · exact ⟨k, by rw [Mem.meta?_modifyMeta_ne _ _ hb]; exact hk, rfl⟩

theorem fixedKept_escape (m : Mem) (b : BlockId) : FixedKept m (m.escape b) :=
  fixedKept_modifyMeta m b _ fun _ => rfl

theorem fixedKept_setLive (m : Mem) (b : BlockId) (l : Live) : FixedKept m (m.setLive b l) :=
  fixedKept_modifyMeta m b _ fun _ => rfl

theorem nullBlk_escape {m : Mem} (h : NullBlk m) (b : BlockId) : NullBlk (m.escape b) :=
  nullBlk_fixedKept h (fixedKept_escape m b)

theorem nullBlk_setLive {m : Mem} (h : NullBlk m) (b : BlockId) (l : Live) :
    NullBlk (m.setLive b l) :=
  nullBlk_fixedKept h (fixedKept_setLive m b l)

theorem nullBlk_pushFrame {m : Mem} (h : NullBlk m) : NullBlk m.pushFrame :=
  nullBlk_of_meta h (Mem.meta?_pushFrame m 0)

theorem fixedKept_popFrame {m m' : Mem} (hp : m.popFrame = .ok m') : FixedKept m m' := by
  obtain ⟨fr, frs, hf, -⟩ := Mem.popFrame_eq_ok hp
  exact (FixedKept.refl m).pop hf hp

theorem nullBlk_popFrame {m m' : Mem} (h : NullBlk m) (hp : m.popFrame = .ok m') : NullBlk m' :=
  nullBlk_fixedKept h (fixedKept_popFrame hp)

/-- **An allocation keeps the old records** and adds one at `m.blocks.size`, with the label it
was given. -/
theorem fixedKept_alloc {m m' : Mem} {size align c : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {s : AddrSpace} {r : Region} {cp : Bool} {p : Ptr}
    (h : m.alloc size align kind live c u l s r cp = .ok (p, m')) : FixedKept m m' := by
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok h
  intro b k hk
  refine ⟨k, ?_, rfl⟩
  rw [Mem.meta?_push, ite_eq_right_iff.2 (fun e => absurd e (Nat.ne_of_lt (Mem.meta?_lt hk)))]
  exact hk

theorem fixedKept_alloca {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) : FixedKept m m' := by
  intro b k hk
  refine ⟨k, ?_, rfl⟩
  have hb : b ≠ p.blk := by
    obtain ⟨-, -, -, -, -, -, rfl, -⟩ := Mem.alloca_eq_ok h
    exact Nat.ne_of_lt (Mem.meta?_lt hk)
  rw [Mem.meta?_alloca h hb]; exact hk

theorem fixedKept_malloc {m m' : Mem} {fam : Fam} {size align c : Nat} {s : Bool} {p : Ptr}
    (h : m.malloc fam size align s c = .ok (p, m')) : FixedKept m m' := by
  unfold Mem.malloc at h
  split at h
  · cases h; exact FixedKept.refl m
  · exact fixedKept_alloc h

theorem nullBlk_alloc {m m' : Mem} {size align c : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {s : AddrSpace} {r : Region} {cp : Bool} {p : Ptr} (hN : NullBlk m)
    (h : m.alloc size align kind live c u l s r cp = .ok (p, m')) : NullBlk m' :=
  nullBlk_fixedKept hN (fixedKept_alloc h)

theorem nullBlk_alloca {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr} (hN : NullBlk m)
    (h : m.alloca size align d c = .ok (p, m')) : NullBlk m' :=
  nullBlk_fixedKept hN (fixedKept_alloca h)

theorem nullBlk_malloc {m m' : Mem} {fam : Fam} {size align c : Nat} {s : Bool} {p : Ptr}
    (hN : NullBlk m) (h : m.malloc fam size align s c = .ok (p, m')) : NullBlk m' :=
  nullBlk_fixedKept hN (fixedKept_malloc h)

/-- **`alloca`'s new block is not a label block.** -/
theorem label_alloca_new {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) : m'.labelAt p.blk = false := by
  obtain ⟨fr, frs, x, -, -, -, rfl, rfl⟩ := Mem.alloca_eq_ok h
  simp [Mem.labelAt, Mem.meta?]

/-- **`malloc`'s new block is not a label block** (a failed `malloc` returns `null`, block 0). -/
theorem label_malloc_new {m m' : Mem} {fam : Fam} {size align c : Nat} {s : Bool} {p : Ptr}
    (h : m.malloc fam size align s c = .ok (p, m')) (hp : p ≠ Ptr.null) :
    m'.labelAt p.blk = false := by
  obtain ⟨-, -, ⟨a, ha⟩, -⟩ := Mem.malloc_fresh h hp
  simp [Mem.labelAt, ha]

/-- **A record update that keeps the fixed fields keeps `labelAt`.** -/
theorem labelAt_of_fixedKept {m m' : Mem} (hK : FixedKept m m') {b : BlockId} {k : BlockMeta}
    (hk : m.meta? b = some k) : m'.labelAt b = m.labelAt b := by
  obtain ⟨k', hk', e⟩ := hK b k hk
  have : k'.label = k.label := congrArg Fixed.label e
  simp [Mem.labelAt, hk, hk', this]

/-! ## Entry -/

theorem nullBlk_empty : NullBlk Mem.empty := ⟨BlockMeta.null, rfl, rfl, rfl, rfl⟩

theorem labelFunc_empty : LabelFunc Mem.empty := by
  intro b k hk hl
  have : k = BlockMeta.null := by
    simp only [Mem.meta?, Mem.empty] at hk
    rcases b with _ | b
    · simpa using hk.symm
    · simp at hk
  subst this; cases hl

theorem LabelFunc.allocGlobal {m m' : Mem} (h : LabelFunc m) {size al c : Nat} {ro u : Bool}
    {sp : AddrSpace} {r : Region} {q : Ptr}
    (hL : m.allocGlobal size al ro c u sp r = .ok (q, m')) : LabelFunc m' := by
  unfold Mem.allocGlobal at hL
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok hL
  intro b k hk hl
  rw [Mem.meta?_push] at hk
  split at hk
  · cases hk; cases hl
  · exact h b k hk hl

theorem LabelFunc.allocFunc {m m' : Mem} (h : LabelFunc m) {c : Nat} {u l : Bool} {q : Ptr}
    (hL : m.allocFunc c u l = .ok (q, m')) : LabelFunc m' := by
  unfold Mem.allocFunc at hL
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok hL
  intro b k hk hl
  rw [Mem.meta?_push] at hk
  split at hk
  · cases hk; rfl
  · exact h b k hk hl

theorem LabelFunc.writeBytes {m : Mem} (h : LabelFunc m) (b : BlockId) (o : Nat) (bs : List Byte) :
    LabelFunc (m.writeBytes b o bs) := h

theorem LabelFunc.gchain {m m' : Mem} {gs : List Global} {ps : List Ptr} (hc : GChain m gs ps m')
    (h : LabelFunc m) : LabelFunc m' := by
  induction hc with
  | nil => exact h
  | cons c e _ ih => exact ih (h.allocGlobal e)

theorem LabelFunc.fchain {m m' : Mem} (hc : FChain m m') (h : LabelFunc m) : LabelFunc m' := by
  induction hc with
  | refl => exact h
  | step c u l p e _ ih => exact ih (h.allocFunc e)

theorem LabelFunc.ichain [Who] {m m' : Mem} {gps : List (Global × Ptr)} (hc : IChain m gps m')
    (h : LabelFunc m) : LabelFunc m' := fun b k hk => h b k (by rw [← hc.meta? b]; exact hk)

/-- Block 0 is kept by the set-up chains. -/
theorem nullBlk_chains {gs : List Global} {ps : List Ptr} {gps : List (Global × Ptr)}
    {mG mC mI : Mem} (hG : GChain Mem.empty gs ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain mC gps mI)) : NullBlk mI := by
  letI : Who := Who.main
  have h0 : (0 : Nat) < Mem.empty.blocks.size := by decide
  obtain ⟨-, -, hGo, -⟩ := hG.blocks
  have hGs : Mem.empty.blocks.size ≤ mG.blocks.size := by
    obtain ⟨-, hsz, -⟩ := hG.blocks; omega
  obtain ⟨-, hFo⟩ := hF.meta?_old
  refine nullBlk_of_meta nullBlk_empty ?_
  rw [hI.meta? 0, hFo 0 (by omega), hGo 0 h0]

/-- **`initModule` ends with the null block.** -/
theorem nullBlk_initModule {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {o : Orc} {s1 : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret l (.ok (), s1)) :
    NullBlk s1.mem := by
  letI : Who := Who.main
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := Equiv.Ops.MemInvInitF4.initModule_run_inv heval hrun
  exact nullBlk_chains hG hF hI

/-- **`initModule`'s label blocks are code blocks.** -/
theorem labelFunc_initModule {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {o : Orc} {s1 : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret l (.ok (), s1)) :
    LabelFunc s1.mem := by
  letI : Who := Who.main
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := Equiv.Ops.MemInvInitF4.initModule_run_inv heval hrun
  exact ((labelFunc_empty.gchain hG).fchain hF).ichain hI

/-- **`mainSetupL m f "todo"` ends with the null block** (`initModule`, then `argv`'s two
`allocGlobal`s and byte writes). -/
theorem nullBlk_mainSetupL {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {f : FnId} {o : Orc} {pl : Ptr} {s1 : St}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1)) :
    NullBlk s1.mem := by
  letI : Who := Who.main
  obtain ⟨ps, mG, mC, mI, hG, hF, -, hI, c, c2, str, m1, mB, h1, h2, hm⟩ :=
    Equiv.Ops.MemInvInitF4.mainSetupL_run_inv heval hrun
  have hN : NullBlk mI := nullBlk_chains hG hF hI
  rw [hm]
  unfold Mem.allocGlobal at h1 h2
  exact nullBlk_writeBytes (nullBlk_alloc (nullBlk_writeBytes (nullBlk_alloc hN h1) _ _ _) h2) _ _ _

/-- **`mainSetupL m f "todo"`'s label blocks are code blocks.** -/
theorem labelFunc_mainSetupL {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {f : FnId} {o : Orc} {pl : Ptr} {s1 : St}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1)) :
    LabelFunc s1.mem := by
  letI : Who := Who.main
  obtain ⟨ps, mG, mC, mI, hG, hF, -, hI, c, c2, str, m1, mB, h1, h2, hm⟩ :=
    Equiv.Ops.MemInvInitF4.mainSetupL_run_inv heval hrun
  have hL : LabelFunc mI := ((labelFunc_empty.gchain hG).fchain hF).ichain hI
  rw [hm]
  exact (((hL.allocGlobal h1).writeBytes _ _ _).allocGlobal h2).writeBytes _ _ _

/-! ## The combined invariant -/

/-- **`GlueInvF6` is kept** by a step that keeps the fixed fields (`hK`), extends the map (`hle`)
and maps only non-label blocks anew (`hnew`). -/
theorem GlueInvF6.step {μ μ' : MemMap} {m m' : Mem} (h : GlueInvF6 μ m)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (hle : μ.Le μ') (hK : FixedKept m m')
    (hnew : ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      m'.labelAt b = false) :
    GlueInvF6 μ' m' :=
  ⟨nullBlk_fixedKept h.1 hK, h.2.step hmap hle hK hnew⟩

/-- **`GlueInvF6` at `i32 main()`'s entry**, for every map onto non-code blocks of `initModule`'s
end memory (the globals' blocks: `MemInvInitF4.post_initG_back`'s last conjunct). -/
theorem glueInvF6_initModule {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {o : Orc} {s1 : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret l (.ok (), s1))
    {μ : MemMap} (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      ∃ k, s1.mem.meta? b = some k ∧ k.kind ≠ .func) :
    GlueInvF6 μ s1.mem :=
  ⟨nullBlk_initModule heval hrun,
    noLabelMapped_of_labelFunc (labelFunc_initModule heval hrun) hmap⟩

/-- **`GlueInvF6` at `i32 main(i32, ptr)`'s entry**, for every map onto non-code blocks of
`mainSetupL`'s end memory (the globals' and `argv`'s blocks). -/
theorem glueInvF6_mainSetupL {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {f : FnId} {o : Orc} {pl : Ptr} {s1 : St}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1))
    {μ : MemMap} (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      ∃ k, s1.mem.meta? b = some k ∧ k.kind ≠ .func) :
    GlueInvF6 μ s1.mem :=
  ⟨nullBlk_mainSetupL heval hrun,
    noLabelMapped_of_labelFunc (labelFunc_mainSetupL heval hrun) hmap⟩

end Equiv.Whole.GlueF6NullBlk
