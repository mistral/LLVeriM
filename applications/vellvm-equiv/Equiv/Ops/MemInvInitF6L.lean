import Equiv.Ops.MemInvInitF4L
import Equiv.Ops.MemInvInitF4N
import Equiv.Ops.AddrsKeep

/-!
# LLVM2Lean's module initialisation, inverted, with pointer initialisers

The LLVM2Lean half needs `heval` for `MemInvInitF4.initModule_run_inv` and
`MemInvInitF4.mainSetupL_run_inv`: every initialiser's `Const.eval` is a state-free
`pure v`. A pointer initialiser (`@p = global ptr @g`) is not: `Const.eval (.global g _)` reads the
address table (`getAddrs`, `Operand.lean:813`), which `initModule` sets (`Run.lean:109`) before the
initialiser loop, and a constant `inttoptr` (`provRes`) reads block records.

`IChain6 A` is `IChain` with the evaluation premise read off the run: `Const.eval c` returned `v`
from a state whose address table is `A` and whose memory is the current one (the loop's state at
that global). A consumer that knows what `Const.eval c` returns at every state with table `A` and
that memory gets `v` by determinism of the run. The statements:

* `initModule_run_inv6`: `initModule_run_inv` without `heval`, with `IChain6` at the final
  address table;
* `mainSetupL_run_inv6`: `mainSetupL_run_inv` without `heval`, the same way;
* `side_L6`: `MemInvInitF4.side_L` without `NoFrag` (a pointer global holds `.frag` bytes) and so
  without `ModF4`.

`initModule_run_inv6` and `mainSetupL_run_inv6` take one premise `hfix`: every initialiser's
`Const.eval` keeps the memory (`Fixes StG.mem`). That is what lets the loop's memory be the one the
initialiser saw. It is not vacuous and not free: a constant `ptrtoint` of a global marks the
block escaped, so `hfix` fails on such a module. Every module of a corpus pair satisfies it:
`initFixes_of_globals` discharges it from `CorrWith.globals` (`GlobalRel`'s `ConstRel` on the
initialiser), through `constEval_fixesMem`, since `ConstRel` excludes the escaping casts.
-/

namespace Equiv.Ops.MemInvInitF6L

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemInvInitMain Equiv.Ops.LiveBound
open Equiv.Corr (ZeroConst ConstRel ConstsRel VExp)

section
variable [Who]

/-- The initialiser loop over the globals and their pointers, at the address table `A`: as
`IChain`, with `Const.eval c` having returned `v` from a state whose table is `A` and whose memory
is the current one. -/
inductive IChain6 (A : Addrs) : Mem → List (Global × Ptr) → Mem → Prop
  | nil (m : Mem) : IChain6 A m [] m
  | none {m m1 m' : Mem} {g : Global} {p : Ptr} {rest} (h : g.init = Option.none) (ks : List Nat)
      (hw : m.initGlobal p.blk (.arr g.ty.allocSize (.int 8)) (Val.ofEnv g.ty.allocSize ks) = .ok m1)
      (tl : IChain6 A m1 rest m') : IChain6 A m ((g, p) :: rest) m'
  | some {m m1 m' : Mem} {g : Global} {p : Ptr} {rest} (c : Const) (v : Val)
      (h : g.init = Option.some c)
      (hv : ∃ (o : Orc) (s s' : St) (l : List Event), s.addrs = A ∧ s.mem = m ∧
        (Const.eval c : M Val).run o s = .ret l (.ok v, s'))
      (hw : m.initGlobal p.blk g.ty v = .ok m1)
      (tl : IChain6 A m1 rest m') : IChain6 A m ((g, p) :: rest) m'

/-- The initialisers write bytes only: the block records are kept. -/
theorem IChain6.blocks_eq {A : Addrs} {m m' : Mem} {gps : List (Global × Ptr)}
    (h : IChain6 A m gps m') : m'.blocks = m.blocks := by
  induction h with
  | nil => rfl
  | none _ _ hw _ ih => rw [ih, initGlobal_blocks hw]
  | some _ _ _ _ hw _ ih => rw [ih, initGlobal_blocks hw]

theorem IChain6.meta? {A : Addrs} {m m' : Mem} {gps : List (Global × Ptr)}
    (h : IChain6 A m gps m') (b : BlockId) : m'.meta? b = m.meta? b := by
  simp only [Mem.meta?, h.blocks_eq]

end

/-! ## Appending a step -/

section
variable [Who]

theorem IChain6.snoc_none {A : Addrs} {m m1 m2 : Mem} {gps : List (Global × Ptr)} {g : Global}
    {p : Ptr} (h : IChain6 A m gps m1) (hg : g.init = Option.none) (ks : List Nat)
    (hw : m1.initGlobal p.blk (.arr g.ty.allocSize (.int 8)) (Val.ofEnv g.ty.allocSize ks) = .ok m2) :
    IChain6 A m (gps ++ [(g, p)]) m2 := by
  induction h with
  | nil => exact .none hg ks hw (.nil _)
  | none h' ks' hw' _ ih => exact .none h' ks' hw' (ih hw)
  | some c v h' hv hw' _ ih => exact .some c v h' hv hw' (ih hw)

theorem IChain6.snoc_some {A : Addrs} {m m1 m2 : Mem} {gps : List (Global × Ptr)} {g : Global}
    {p : Ptr} (h : IChain6 A m gps m1) (c : Const) (v : Val) (hg : g.init = Option.some c)
    (hv : ∃ (o : Orc) (s s' : St) (l : List Event), s.addrs = A ∧ s.mem = m1 ∧
      (Const.eval c : M Val).run o s = .ret l (.ok v, s'))
    (hw : m1.initGlobal p.blk g.ty v = .ok m2) : IChain6 A m (gps ++ [(g, p)]) m2 := by
  induction h with
  | nil => exact .some c v hg hv hw (.nil _)
  | none h' ks' hw' _ ih => exact .none h' ks' hw' (ih hv hw)
  | some c' v' h' hv' hw' _ ih => exact .some c' v' h' hv' hw' (ih hv hw)

/-- An initialiser's evaluation that keeps the memory, as a triple: from a state of the loop, it
returns `v` with the address table and the memory unchanged, and the run itself is `IChain6`'s
evaluation premise. -/
theorem kt_evalInit {c : Const} (hfix : Fixes StG.mem (Const.eval c : M Val)) (J : St → Prop) :
    KT J (Const.eval c : M Val) (fun v s' => ∃ s₀, J s₀ ∧ s'.addrs = s₀.addrs ∧ s'.mem = s₀.mem ∧
      ∃ (o : Orc) (s s'' : St) (l : List Event), s.addrs = s₀.addrs ∧ s.mem = s₀.mem ∧
        (Const.eval c : M Val).run o s = .ret l (.ok v, s'')) := by
  refine KT.of_run fun o s hs => ?_
  split
  · rename_i l v s' e
    exact ⟨s, hs, (AddrsKeep.akeeps_constEval c).run e, hfix.run e, o, s, s', l, rfl, rfl, e⟩
  · trivial
  · trivial

/-- **`initModule`, inverted, with pointer initialisers**: `initModule_inv` without `heval`. Every
initialiser's evaluation keeps the memory (`hfix`) and ends at the address table `initModule` set
before the loop, which is the final one. -/
theorem initModule_inv6 {m : Module}
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c → Fixes StG.mem (Const.eval c : M Val))
    (s0 : St) :
    KT (fun s => s = s0) (IR.initModule m : M Unit) (fun _ s => ∃ ps mG mC,
      GChain s0.mem m.globals.toList ps mG ∧ FChain mG mC ∧ s.addrs.globals.toList = ps ∧
      IChain6 s.addrs mC (m.globals.toList.zip ps) s.mem) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact KT.unsupported _
  -- the globals' blocks
  refine KT.bind (R := fun gs s => GChain s0.mem m.globals.toList gs.toList s.mem) ?_ fun gs => ?_
  · refine ((KT.forIn_prefix (fun _ => True)
      (fun pre gs s => GChain s0.mem pre gs.toList s.mem) (fun pre g gs _ => ?_)
      m.globals.toList [] #[] (fun _ _ => trivial)).conseq
      (fun s hs => by subst hs; exact .nil _) fun _ _ h => by simpa using h)
    refine KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun p s => GChain s0.mem (pre ++ [g]) (gs.toList ++ [p]) s.mem)
      fun s hs p mm e => ?_).bind fun p => KT.pure _ fun s h => ⟨_, rfl, by simpa using h⟩
    obtain ⟨s₀, h₀, rfl⟩ := hs
    exact h₀.snoc c e
  -- the code blocks
  let J : St → Prop := fun s => ∃ mG, GChain s0.mem m.globals.toList gs.toList mG ∧ FChain mG s.mem
  have hb : ∀ s k, J s → J (HasTicks.bump s k) := fun _ _ h => h
  have ha : ∀ s c u l p mm, J s → s.mem.allocFunc c u l = .ok (p, mm) → J (s.setMem mm) :=
    fun _ _ _ _ _ _ ⟨mG, h1, h2⟩ e => ⟨mG, h1, h2.snoc e⟩
  refine (KT.conseq (P' := fun s => GChain s0.mem m.globals.toList gs.toList s.mem)
    (kt_allocCode J hb ha _ _) (fun s h => ⟨s.mem, h, .refl _⟩) fun _ _ h => h).bind fun funcs => ?_
  refine (kt_allocCode J hb ha _ _).bind fun decls => ?_
  refine KT.bind (R := fun _ => J) ?_ fun bl => ?_
  · refine KT.forIn_list (fun _ => J) fun x _ b => ?_
    refine (KT.forIn_list (fun _ => J) fun l _ b' => ?_).bind fun r => KT.pure _ fun s h => h
    refine KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun _ => J) fun s hs a mm e => ?_).bind fun p =>
      KT.pure _ fun s h => h
    obtain ⟨s₀, h₀, rfl⟩ := hs
    exact ha _ _ _ _ _ _ (hb _ _ h₀) e
  -- the address table, kept by the initialisers
  obtain ⟨A, hA⟩ : ∃ A : Addrs, A =
      { globals := gs, funcs := funcs, decls := decls, blocks := bl,
        named := m.namedBlocks gs funcs decls, allOptnone := m.allOptnone,
        errno := Start.errnoAddr m gs } := ⟨_, rfl⟩
  rw [← hA]
  let I : List (Global × Ptr) → PUnit → St → Prop := fun pre _ s => s.addrs = A ∧ ∃ mG mC,
    GChain s0.mem m.globals.toList gs.toList mG ∧ FChain mG mC ∧ IChain6 A mC pre s.mem
  refine (KT.modify (Q := fun _ => I [] PUnit.unit)
    fun s ⟨mG, h1, h2⟩ => ⟨rfl, mG, s.mem, h1, h2, .nil _⟩).bind fun _ => ?_
  have hAg : A.globals = gs := by rw [hA]
  -- the initialisers
  refine (KT.forIn_prefix (fun x => x.1 ∈ m.globals.toList) I
    (fun pre x _ hx => ?_) (m.globals.toList.zip gs.toList) [] PUnit.unit
    (fun x hx => (List.of_mem_zip hx).1)).bind fun _ =>
      KT.pure () fun s ⟨h1, mG, mC, h2, h3, h4⟩ =>
        ⟨gs.toList, mG, mC, h2, h3, by rw [h1, hAg], by rw [h1]; exact h4⟩
  obtain ⟨g, p⟩ := x
  dsimp only at hx ⊢
  split
  · rename_i c hc
    refine (kt_evalInit (hfix g hx c hc) (I pre PUnit.unit)).bind fun v => ?_
    refine (KT.memWrite (Q := fun _ => I (pre ++ [(g, p)]) PUnit.unit)
      fun s ⟨s₀, ⟨h1, mG, mC, h2, h3, h4⟩, hsA, hsM, o, s', s'', l, e1, e2, e3⟩ mm e =>
        ⟨hsA.trans h1, mG, mC, h2, h3, h4.snoc_some c v hc
          ⟨o, s', s'', l, by rw [e1, h1], e2, e3⟩ (by rw [← hsM]; exact e)⟩).bind
      fun _ => KT.pure _ fun s h => ⟨_, rfl, h⟩
  · -- `init = none`: the environment's bytes (LLVM2Lean `IR/Sem/Run.lean`)
    rename_i hc
    refine (KT.chooseEnvs' (fun _ h => h) g.ty.allocSize).bind fun ks => ?_
    refine (KT.memWrite (Q := fun _ => I (pre ++ [(g, p)]) PUnit.unit)
      fun s ⟨h1, mG, mC, h2, h3, h4⟩ mm e => ⟨h1, mG, mC, h2, h3, h4.snoc_none hc ks e⟩).bind
      fun _ => KT.pure _ fun s h => ⟨_, rfl, h⟩

end

/-- **`initModule`, inverted, on a run, with pointer initialisers** (plus `hfix`):
`initModule_run_inv` without `heval`, the
initialisers evaluated at the final address table. `hfix`: every initialiser's evaluation keeps the
memory. It is needed: a constant `ptrtoint` initialiser exposes its block (`castVal`'s `exposeR`,
`Mem.escape`), so the evaluation's memory is not the chain's. `initFixes_of_globals` discharges it
for a module related to a Vellvm one (`GlobalRel`). -/
theorem initModule_run_inv6 {m : Module}
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      (letI : Who := Who.main; Fixes StG.mem (Const.eval c : M Val)))
    {o : Orc} {s0 sL : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o s0 = .ret l (.ok (), sL)) :
    ∃ ps mG mC, GChain s0.mem m.globals.toList ps mG ∧ FChain mG mC ∧
      sL.addrs.globals.toList = ps ∧
      (letI : Who := Who.main; IChain6 sL.addrs mC (m.globals.toList.zip ps) sL.mem) := by
  letI : Who := Who.main
  have := (initModule_inv6 hfix s0).run (o := o) (s := s0) rfl
  rw [hrun] at this
  exact this

/-! ## `hfix` for a related module

A constant `ConstRel` relates keeps the memory: it has no `ptrtoint` (the only constant that
writes memory, through `castVal`'s `exposeR`), and its one conversion, `fp`'s `bitcast` from an
integer, is `bitcastLanesVal`, which reads no state. -/

section
variable {w : Who}
theorem skeeps_throwIllFormed {α : Type} (s : String) : Fixes (id : St → St) (throwIllFormed s : M α) :=
  Fixes.throw' _
attribute [local semwalk] skeeps_throwIllFormed
theorem skeeps_addrOf (s : String) (p : Option Ptr) : Fixes (id : St → St) (addrOf s p : M Val) := by
  cases p <;> simp only [addrOf] <;> keeps
theorem skeeps_getAddrs : Fixes (id : St → St) (getAddrs : M Addrs) := by unfold getAddrs; keeps
attribute [local semwalk] skeeps_addrOf skeeps_getAddrs
theorem skeeps_asInt (n : Nat) (v : Val) : Fixes (id : St → St) (v.asInt n : M (PVal n)) := by
  unfold Val.asInt; keeps
attribute [local semwalk] skeeps_asInt
theorem skeeps_bitLanes (n : Nat) (v : Val) : Fixes (id : St → St) (v.bitLanes n : M _) := by
  unfold Val.bitLanes; keeps
attribute [local semwalk] skeeps_bitLanes
theorem skeeps_bitcastLanesVal (src dst : Ty) (v : Val) :
    Fixes (id : St → St) (bitcastLanesVal src dst v : M Val) := by
  unfold bitcastLanesVal; keeps
attribute [local semwalk] skeeps_bitcastLanesVal

theorem skeeps_evalList_of : ∀ (cs : List Const), (∀ c ∈ cs, Fixes (id : St → St) (Const.eval c : M Val)) →
    Fixes (id : St → St) (Const.evalList cs : M (List Val))
  | [], _ => by rw [Const.evalList]; keeps
  | c :: cs, h => by
    rw [Const.evalList]
    exact Fixes.bind (h c (List.mem_cons_self ..)) fun _ =>
      Fixes.bind (skeeps_evalList_of cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) fun _ =>
        Fixes.pure' _

theorem skeeps_zero {t : Ty} {c : Const} (h : ZeroConst t c) : Fixes (id : St → St) (Const.eval c : M Val) := by
  cases h <;> simp only [Const.eval_zero, Const.eval_int, Const.eval_null] <;> exact Fixes.pure' _

mutual
/-- **A `ConstRel` constant's evaluation keeps the whole state** (`Fixes id`). This is the base
lemma: `constEval_fixesMem` and `initFixes_of_globals` read it at the memory. -/
theorem constEval_fixesSt {m : Module} : {dt : Vellvm.Syntax.DynamicTypes.dtyp} → {e : VExp} →
    {c : Const} → ConstRel m dt e c → Fixes (id : St → St) (Const.eval c : M Val)
  | _, _, _, .int => by rw [Const.eval]; keeps
  | _, _, _, .bool => by rw [Const.eval]; keeps
  | _, _, _, .undef _ => by rw [Const.eval]; keeps
  | _, _, _, .poison _ => by rw [Const.eval]; keeps
  | _, _, _, .zero _ hz => skeeps_zero hz
  | _, _, _, .null => by rw [Const.eval]; keeps
  | _, _, _, .fp _ _ => by
    rw [Const.eval]; simp only [Const.eval_int, castVal, bitcastVal, provRes]
    keeps
  | _, _, _, .func _ _ => by rw [Const.eval]; keeps
  | _, _, _, .global _ _ => by rw [Const.eval]; keeps
  | _, _, _, .decl _ _ _ => by rw [Const.eval]; keeps
  | _, _, _, .struct _ hs => by rw [Const.eval]; keeps; exact constsEval_fixesSt hs
  | _, _, _, .packedStruct _ hs => by rw [Const.eval]; keeps; exact constsEval_fixesSt hs
  | _, _, _, .array _ _ _ _ hs => by rw [Const.eval]; keeps; exact constsEval_fixesSt hs
  | _, _, _, .cstring _ _ _ hs => by rw [Const.eval]; keeps; exact constsEval_fixesSt hs
  | _, _, _, .vector _ _ _ hs => by rw [Const.eval]; keeps; exact constsEval_fixesSt hs
  | _, _, _, .splat (cs := cs) _ _ _ h => by
    rw [Const.eval]; keeps
    exact skeeps_evalList_of cs fun c hc => constEval_fixesSt (h c hc)
theorem constsEval_fixesSt {m : Module} : {es : List (Vellvm.Syntax.DynamicTypes.dtyp × VExp)} →
    {cs : List Const} → ConstsRel m es cs → Fixes (id : St → St) (Const.evalList cs : M (List Val))
  | _, _, .nil => by rw [Const.evalList]; keeps
  | _, _, .cons hc hs => by
    rw [Const.evalList]
    exact Fixes.bind (constEval_fixesSt hc) fun _ =>
      Fixes.bind (constsEval_fixesSt hs) fun _ => Fixes.pure' _
end
end

/-- **A `ConstRel` constant's evaluation keeps the memory**: `constEval_fixesSt` read at `StG.mem`. -/
theorem constEval_fixesMem {w : Who} {m : Module} {dt : Vellvm.Syntax.DynamicTypes.dtyp} {e : VExp}
    {c : Const} (h : ConstRel m dt e c) : Fixes StG.mem (Const.eval c : M Val) :=
  (constEval_fixesSt h).comp StG.mem

/-- **`hfix` for a module related to a Vellvm one** (`GlobalRel`, as `CorrWith.globals` gives): each
initialiser is a `ConstRel` constant, which keeps the memory. -/
theorem initFixes_of_globals {qs : List (Vellvm.Syntax.LLVMAst.global Vellvm.Syntax.DynamicTypes.dtyp)}
    {m : Module} (h : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) qs m.globals.toList) :
    ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      (letI : Who := Who.main; Fixes StG.mem (Const.eval c : M Val)) := by
  intro g hg c hc
  obtain ⟨q, -, hq⟩ := Equiv.Corr.forall2_mem_right h g hg
  obtain ⟨e, c', -, hc', hr⟩ := hq.2.2.2.2.2.1
  rw [hc] at hc'
  cases hc'
  exact constEval_fixesMem hr

/-- **`mainSetupL` with file `"todo"`, inverted, with pointer initialisers**:
`mainSetupL_run_inv` without `heval`. -/
theorem mainSetupL_run_inv6 {m : Module} {f : FnId} {o : Orc} {sL : St} {pl : Ptr}
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      (letI : Who := Who.main; Fixes StG.mem (Const.eval c : M Val)))
    (hrun : (Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ ps mG mC mI, GChain Mem.empty m.globals.toList ps mG ∧ FChain mG mC ∧
      sL.addrs.globals.toList = ps ∧
      (letI : Who := Who.main; IChain6 sL.addrs mC (m.globals.toList.zip ps) mI) ∧
      ∃ c c2 str m1 mB, mI.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false c = .ok (str, m1) ∧
        (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).allocGlobal 16 8 false c2 =
          .ok (pl, mB) ∧
        sL.mem = mB.writeBytes pl.blk 0 (encode .ptr (.ptr (.val str)) ++
          List.replicate 8 (Byte.ofBits 0)) := by
  letI : Who := Who.main
  -- `initModule_run_inv6`, read as a triple from `St.init`
  have hI : KT (fun s => s = St.init) (IR.initModule m : M Unit) (fun _ s => ∃ ps mG mC,
      GChain Mem.empty m.globals.toList ps mG ∧ FChain mG mC ∧ s.addrs.globals.toList = ps ∧
      IChain6 s.addrs mC (m.globals.toList.zip ps) s.mem) :=
    KT.of_run fun o s hs => by
      subst hs
      split
      · rename_i l u s' e
        exact initModule_run_inv6 hfix (o := o) (s0 := St.init) (l := l) e
      · trivial
      · trivial
  have hk : KT (fun s => s = St.init) (Sim.L.mainSetupL m f "todo" : M CallTarget)
      (fun ct s => ∃ ps mG mC mI, GChain Mem.empty m.globals.toList ps mG ∧ FChain mG mC ∧
        s.addrs.globals.toList = ps ∧ IChain6 s.addrs mC (m.globals.toList.zip ps) mI ∧
        ∃ pl c c2 str m1 mB, ct = ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ ∧
          mI.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false c = .ok (str, m1) ∧
          (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).allocGlobal 16 8 false c2 =
            .ok (pl, mB) ∧
          s.mem = mB.writeBytes pl.blk 0 (encode .ptr (.ptr (.val str)) ++
            List.replicate 8 (Byte.ofBits 0))) := by
    unfold Sim.L.mainSetupL
    refine hI.bind fun _ => ?_
    refine KT.intro fun s1 ⟨ps, mG, mC, h1, h2, h3, h4⟩ => ?_
    rw [bind_assoc]
    refine (KT.conseq (P' := fun s => s = s1) (argvSetupL_inv s1.mem s1.addrs)
      (fun s hs => by subst hs; exact ⟨rfl, rfl⟩) fun _ _ h => h).bind fun v => ?_
    rw [pure_bind]
    exact KT.pure _ fun s ⟨hA, pl, c, c2, str, m1, mB, hv, e1, e2, e3⟩ =>
      ⟨ps, mG, mC, s1.mem, h1, h2, by rw [hA, h3], by rw [hA]; exact h4, pl, c, c2, str, m1, mB,
        by subst hv; rfl, e1, e2, e3⟩
  have := hk.run (o := o) (s := St.init) rfl
  rw [hrun] at this
  obtain ⟨ps, mG, mC, mI, h1, h2, h3, h4, pl', c, c2, str, m1, mB, hc, e1, e2, e3⟩ := this
  simp only [CallTarget.mk.injEq, List.cons.injEq, Val.ptr.injEq, PPtr.val.injEq, and_true,
    true_and] at hc
  subst hc
  exact ⟨ps, mG, mC, mI, h1, h2, h3, h4, c, c2, str, m1, mB, e1, e2, e3⟩

/-- **The side facts after `initModule`, F6**: `side_L` without `NoFrag`, hence without `ModF4`. -/
theorem side_L6 {m : Module} {ps : List Ptr} {mG mC mI : Mem} {A : Addrs}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain6 A mC (m.globals.toList.zip ps) mI)) :
    NoCopy mI ∧ NoStack mI := by
  obtain ⟨h1, h2, -⟩ := hF.side (hG.side ⟨noCopy_empty, noStack_empty, noFrag_empty⟩)
  letI : Who := Who.main
  exact ⟨fun b k hk => h1 b k (by rwa [hI.meta? b] at hk),
    fun b k hk => h2 b k (by rwa [hI.meta? b] at hk)⟩

end Equiv.Ops.MemInvInitF6L
