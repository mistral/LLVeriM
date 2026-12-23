import Equiv.Whole.ArgvStrLow
import Equiv.Ops.HeapNotDeadInit
import Equiv.Whole.MemPtrsEntry6Init
import Equiv.Whole.EntryF6VEntry
import Equiv.Whole.F6Oracle

/-!
# `StrLowStartStmt`

Piece (a) of `ArgvStrLow`: in the setting `StrCtx`, `mainSetupG`'s returning run with
`argcArgsL "todo"` at `oracleOf6` ends in a state satisfying the guarded `StrLow` at the string
block `s1.mem.blocks.size`.

**Route** (`strLowStart`):
* `initModule`'s blocks: `lowOcc_initModule6` (from `¬ BadPlaceInit`, i.e. `RunHypF6`'s entry
  clause at the entry of `oracleFrom6_oracleOf6`) gives `LowOcc`, every *alive* range ends at or
  below `argvLow`. `aliveAll_initModule` (the all-alive invariant `AliveAll`, kept by every
  `initModule` operation, `aak_initModule`) makes that every block. `below_of_lowOcc` combines
  them for blocks of positive size.
* `argvSetupL`'s blocks: `argvSetupL_oracle` splits it into two `allocGlobal`s and a write; its
  two answers are `argvLow` and `argvLow + 2^33` (`initAns6_argv`, at tick `initTicks m`,
  `kt_initModule_tick`), admissible (`admissible_high`), so `allocGlobal_at` places the string
  block at `argvLow` and keeps every older block.

**Status:** proved; `#print axioms strLowStart` gives the three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). No `sorry`, no `native_decide`.

Rule 6 is in `ArgvStrLowStartExamples`.
-/

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept LLVM2Lean.IR.MemInst
open Std.WP Lean.Order Sound SemM

namespace Equiv.Whole.ArgvStrEq

/-- Every block is alive. -/
def AliveAll (m : Mem) : Prop := ∀ b k, m.meta? b = some k → k.live = .alive

section
variable {w : Who}

/-- `Mem.Wf` and every block alive. -/
def AAInv (s : St) : Prop := s.mem.Wf ∧ AliveAll s.mem

/-- `AAInv` is kept by `x` (`KT`). -/
def AAK (α : Type) (x : M α) : Prop := KT AAInv x (fun _ => AAInv)

/-- `AAK` is closed under `pure` and `bind`. -/
instance AAK.closed : Closed AAK where
  pure a := KT.pure a fun _ h => h
  bind hx hf := KT.bind hx hf

/-- An alive allocation keeps `AliveAll`. -/
theorem AliveAll.alloc {m m' : Mem} {size align c : Nat} {kind : Kind} {u l : Bool}
    {sp : AddrSpace} {r : Region} {cp : Bool} {p : Ptr} (h : AliveAll m)
    (hm : m.alloc size align kind .alive c u l sp r cp = .ok (p, m')) : AliveAll m' := by
  obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok hm
  intro b k hb
  rw [Mem.meta?_push] at hb
  split at hb
  · cases hb; rfl
  · exact h b k hb

/-- `Mem.initGlobal` keeps every block's metadata. -/
theorem AliveAll.initGlobal {m m' : Mem} {b : BlockId} {t : Ty} {v : Val} (h : AliveAll m)
    (hm : m.initGlobal b t v = .ok m') : AliveAll m' := by
  unfold Mem.initGlobal at hm
  split at hm
  · cases hm
  split at hm
  · split at hm
    · cases hm; exact fun b k hk => h b k (by simpa using hk)
    · cases hm
  · cases hm

/-- A view operation (`ViewK`) keeps the metadata, so `AAInv`. -/
theorem AAK.of_view {α : Type} {x : M α} (hv : ViewK α x) : AAK α x := by
  refine KT.intro fun s₀ ⟨hw, hn⟩ => ?_
  refine (Equiv.Ops.kt_of_viewK hv s₀.mem).conseq (P' := (· = s₀))
    (fun s hs => by subst hs; exact ⟨hw, rfl, rfl⟩) fun _ s hvw => ⟨hvw.1, ?_⟩
  intro b k hb
  have hi := congrFun hvw.2.2 b
  simp only [infoOf, hb, Option.map_some] at hi
  cases h0 : s₀.mem.meta? b with
  | none => simp [h0] at hi
  | some k0 => simp [h0] at hi; rw [hi]; exact hn b k0 h0

/-- A memory write that keeps `Wf` and `AliveAll`. -/
theorem AAK.memWrite {f : Mem → Except Outcome Mem}
    (hf : ∀ mm mm', mm.Wf → AliveAll mm → f mm = .ok mm' → mm'.Wf ∧ AliveAll mm') :
    AAK Unit (IR.memWrite f) :=
  KT.memWrite fun _ h _ hm => hf _ _ h.1 h.2 hm

/-- A lifted memory operation that keeps `Wf` and `AliveAll`. -/
theorem AAK.liftMem {α : Type} {f : Mem → Except Outcome (α × Mem)}
    (hf : ∀ mm a mm', mm.Wf → AliveAll mm → f mm = .ok (a, mm') → mm'.Wf ∧ AliveAll mm') :
    AAK α (IR.liftMem f) :=
  KT.liftMem fun _ h _ _ hm => hf _ _ _ h.1 h.2 hm

/-- `chooseInt` does not touch memory. -/
theorem AAK.chooseInt : AAK Nat (chooseInt : M Nat) :=
  ST.toKT (ST.chooseInt.post fun _ _ ⟨_, h, hs⟩ => hs ▸ h)

/-- `n` environment answers (`chooseEnvs`, LLVM2Lean `IR/Sem/Havoc.lean`) do not
touch memory: the `init = none` arm of `initModule` (`IR/Sem/Run.lean`). -/
theorem AAK.chooseEnvs : ∀ n, AAK (List Nat) (chooseEnvs n : M (List Nat))
  | 0 => by unfold IR.chooseEnvs; exact Closed.pure _
  | n + 1 => by
    unfold IR.chooseEnvs
    exact Closed.bind (ST.toKT (ST.chooseEnv.post fun _ _ ⟨_, h, hs⟩ => hs ▸ h)) fun _ =>
      Closed.bind (AAK.chooseEnvs n) fun _ => Closed.pure _

/-- A state update that keeps the memory. -/
theorem AAK.modify {f : St → St} (hf : ∀ s, (f s).mem = s.mem) : AAK Unit (modify f) :=
  KT.modify fun s h => by unfold AAInv; rw [hf]; exact h

/-- Sequencing. -/
theorem AAK.bind {α β : Type} {x : M α} {f : α → M β} (hx : AAK α x)
    (hf : ∀ a, AAK β (f a)) :
    AAK β (x >>= f) :=
  Closed.bind hx hf

/-- `unsupported` stops. -/
theorem AAK.unsupported {α : Type} (s : String) : AAK α (IR.unsupported s) := KT.unsupported s

/-- A loop over a list whose body keeps `AAInv`. -/
theorem AAK.forIn_list {β γ : Type} {xs : List γ} {b : β} {f : γ → β → M (ForInStep β)}
    (hf : ∀ x b, AAK (ForInStep β) (f x b)) : AAK β (forIn xs b f) :=
  KT.forIn_list (fun _ => AAInv) fun x _ b => hf x b

/-- `allocCode` allocates alive code blocks. -/
theorem aak_allocCode (n : Nat) (u : Nat → Bool) : AAK _ (IR.allocCode n u : M _) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  repeat' (first
    | with_reducible refine AAK.forIn_list fun _ _ => ?_
    | with_reducible refine AAK.bind ?_ fun _ => ?_
    | simp only [access_mem, memAccess]
    | with_reducible exact Closed.pure _
    | with_reducible exact AAK.chooseInt
    | (refine AAK.liftMem fun _ _ _ h hn hm => ⟨h.alloc hm, hn.alloc hm⟩)
    | split
    | dsimp only)

/-- **Module initialisation keeps every block alive** (and `Mem.Wf`). -/
theorem aak_initModule (m : Module) : AAK Unit (IR.initModule m : M Unit) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  repeat' (first
    | with_reducible refine AAK.forIn_list fun _ _ => ?_
    | with_reducible refine AAK.bind ?_ fun _ => ?_
    | with_reducible exact Closed.pure _
    | with_reducible exact AAK.unsupported _
    | with_reducible exact AAK.chooseInt
    | with_reducible exact AAK.chooseEnvs _
    | with_reducible exact aak_allocCode _ _
    | with_reducible exact AAK.of_view (viewK_constEval _)
    | ((with_reducible refine AAK.modify ?_) <;> (intro _; rfl))
    | (refine AAK.liftMem fun _ _ _ h hn hm => ⟨h.alloc hm, hn.alloc hm⟩)
    | (with_reducible refine AAK.memWrite fun _ _ h hn hm =>
        ⟨h.initGlobal hm, hn.initGlobal hm⟩)
    | simp only [access_mem, memAccess]
    | split
    | dsimp only)


/-- The empty memory (only the null block) is all alive. -/
theorem aliveAll_empty : AliveAll Mem.empty := by
  intro b k h
  simp only [Mem.empty, Mem.meta?, List.getElem?_toArray] at h
  match b, h with
  | 0, h => cases h; rfl

/-- **Every block of `initModule`'s state is alive.** -/
theorem aliveAll_initModule {m : Module} {o : Orc} {l : List Event} {s1 : St}
    (hi : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init =
      .ret l (.ok (), s1)) : AliveAll s1.mem := by
  have := (@aak_initModule Who.main m).run (o := o) (s := St.init)
    ⟨Mem.Wf.empty, aliveAll_empty⟩
  rw [hi] at this
  exact this.2

open Equiv.Whole.MemF6InitArgvHigh (LowOcc) in
/-- An alive block of positive size of a `LowOcc` memory ends at or below `argvLow`. -/
theorem below_of_lowOcc {mm : Mem} (hl : LowOcc mm) (ha : AliveAll mm) {b : BlockId}
    {k : BlockMeta} (hk : mm.meta? b = some k) (hpos : 0 < k.size) :
    k.addr.toNat + k.size ≤ Equiv.Whole.F6.argvLow := by
  have hmem : k.range ∈ mm.occupied := by
    simp only [Mem.occupied, List.mem_map, List.mem_filter]
    refine ⟨k, ⟨Array.mem_toList_iff.2 (Array.mem_of_getElem? hk), by simp [ha b k hk]⟩,
      rfl⟩
  rcases hl _ hmem with h | h
  · simp [BlockMeta.range] at h; omega
  · simpa [BlockMeta.range] using h

open Equiv.Whole (mainSetupG mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (argvLow oracleOf6)


/-- `mainSetupG`'s returning run splits into `initModule`'s run and the arguments' run. -/
theorem mainSetupG_split_args {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    {l : List Event} {c : CallTarget} {s : St}
    (hrun : (mainSetupG m f args).run o St.init = .ret l (.ok c, s)) :
    ∃ l1 s1, (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init =
        .ret l1 (.ok (), s1) ∧ ∃ l2 vs, args.run o s1 = .ret l2 (.ok vs, s) := by
  letI : Who := Who.main
  unfold mainSetupG at hrun
  rw [SemM.run_bind] at hrun
  rcases h1 : (IR.initModule m : M Unit).run o St.init with ⟨l1, ⟨r1, s1⟩⟩ | d
  · rw [h1] at hrun
    cases r1 with
    | error e => simp at hrun
    | ok u =>
      simp only [T.ret_bind] at hrun
      rw [SemM.run_bind] at hrun
      rcases h2 : args.run o s1 with ⟨l2, ⟨r2, s2⟩⟩ | d2
      · rw [h2] at hrun
        cases r2 with
        | error e => simp at hrun
        | ok v =>
          simp at hrun
          obtain ⟨-, -, rfl⟩ := hrun
          exact ⟨l1, s1, rfl, l2, v, h2⟩
      · rw [h2] at hrun; simp at hrun
  · rw [h1] at hrun; simp at hrun

/-- `argcArgsL`'s returning run is `argvSetupL`'s. -/
theorem argcArgsL_run {file : String} {o : Orc} {s1 s : St} {l : List Event} {vs : List Val}
    (h : (argcArgsL file).run o s1 = .ret l (.ok vs, s)) :
    ∃ l' v, (Equiv.Sim.L.argvSetupL file : M Val).run o s1 = .ret l' (.ok v, s) := by
  simp only [argcArgsL] at h
  rw [SemM.run_bind] at h
  rcases h2 : (Equiv.Sim.L.argvSetupL file : M Val).run o s1 with ⟨l2, ⟨r2, s2⟩⟩ | d2
  · rw [h2] at h
    cases r2 with
    | error e => simp at h
    | ok v => simp at h; obtain ⟨-, -, rfl⟩ := h; exact ⟨l2, v, rfl⟩
  · rw [h2] at h; simp at h

/-- **(a) `StrLowStartStmt`**. -/
theorem strLowStart : StrLowStartStmt := by
  intro p m f fn l s1 hc l' c s hrun
  obtain ⟨hp, hcP, hRH, hmi, hf, hty, hi⟩ := hc
  letI : Who := Who.main
  obtain ⟨e, he, ho, -⟩ := Equiv.Whole.F6.oracleFrom6_oracleOf6 hp m "todo"
    (Equiv.Whole.EntryF6Ptr.entry_of_F6p Equiv.Whole.EntryF6VEntry.vEntry6 p m hp hcP).1
  have hbad := hRH.2.1.1 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 he.1 he.2.1 he.2.2.2.2.2
  have hR := Equiv.Whole.MemPtrsEntry6Init.hR_of_corr hcP.1
  have hlow := Equiv.Whole.MemPtrsEntry6Init.lowOcc_initModule6 hR hbad he.2.2.2.1 ho hi
  have hal := aliveAll_initModule hi
  obtain ⟨l1, s1', hi', l2, vs, ha⟩ := mainSetupG_split_args hrun
  rw [hi] at hi'
  obtain ⟨-, -, rfl⟩ : l = l1 ∧ () = () ∧ s1 = s1' := by
    simp only [T.ret.injEq, Prod.mk.injEq] at hi'; exact ⟨hi'.1, rfl, hi'.2.2⟩
  obtain ⟨l3, v, ha⟩ := argcArgsL_run ha
  have ht : s1.ticks.int = 0 + Equiv.Whole.F6OracleTick.initTicks m := by
    have := (Equiv.Whole.F6OracleTick.kt_initModule_tick m 0).run (o := oracleOf6 p m "todo")
      (s := St.init) rfl
    rw [hi] at this; exact this
  rw [Nat.zero_add] at ht
  have hA := Equiv.Whole.MemF6InitArgvHigh.argvSetupL_oracle (oracleOf6 p m "todo") s1 s1 rfl
  rw [ha] at hA
  obtain ⟨str, pl', m1, mB, e1, e2, e3⟩ := hA
  obtain ⟨c0, c1⟩ := Equiv.Whole.MemF6InitArgvHigh.initAns6_argv hmi hf hty e.2.2.2.1 ho
  rw [ht, c0] at e1
  rw [ht, c1] at e2
  have hL : argvLow = 2 ^ 46 := rfl
  have h4 : "todo".toUTF8.toList.length = 4 := by decide +kernel
  rw [h4] at e1
  obtain ⟨-, hs1, hold1, ⟨k1, hk1, ha1'⟩, ho1⟩ :=
    Equiv.Whole.MemF6InitArgvHigh.allocGlobal_at
      (Equiv.Whole.MemF6InitArgvHigh.admissible_high hlow (Nat.le_refl _)
      (by rw [hL] <;> omega) (by rw [hL] <;> omega) (by rw [hL] <;> omega)) e1
  have hlow1 : Equiv.Whole.MemF6InitArgvHigh.LowOccAt (argvLow + 2 ^ 33)
      (m1.writeBytes str.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes "todo")) :=
    Equiv.Whole.MemF6InitArgvHigh.lowOccAt_snoc hlow (by omega) (r := ⟨argvLow, 4 + 1⟩)
      (by simp only; omega)
      (by rw [Equiv.Whole.MemF6InitArgvHigh.occupied_writeBytes, ho1])
  obtain ⟨-, hs2, hold2, -, -⟩ :=
    Equiv.Whole.MemF6InitArgvHigh.allocGlobal_at
      (Equiv.Whole.MemF6InitArgvHigh.admissible_high hlow1 (Nat.le_refl _)
      (by rw [hL] <;> omega) (by rw [hL] <;> omega) (by rw [hL] <;> omega)) e2
  rw [LLVM2Lean.IR.Mem.blocks_writeBytes, hs1] at hs2 hold2
  refine ⟨⟨k1, ?_, ?_⟩, ?_⟩
  · rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes, hold2 _ (Nat.lt_succ_self _),
      LLVM2Lean.IR.Mem.meta?_writeBytes, hk1]
  · rw [ha1', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hL] <;> omega)]
  · intro b k hb hk hpos
    simp only [argvBlks, List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
    rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
    have hlt := Equiv.Ops.MemInvInitF4.lt_of_meta hk
    rw [hs2] at hlt
    obtain ⟨hb1, hb2⟩ := hb
    have hb' : (b : Nat) < s1.mem.blocks.size := by
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp
        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hb2)) hb1
    rw [hold2 b (Nat.lt_succ_of_lt hb'), LLVM2Lean.IR.Mem.meta?_writeBytes, hold1 b hb'] at hk
    exact below_of_lowOcc hlow hal hk hpos

end

end Equiv.Whole.ArgvStrEq
