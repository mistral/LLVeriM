import LLVM2Lean.IR.Memory.Room
import LLVM2Lean.IR.Sound.Value
import LLVM2Lean.IR.Sound.Gaps
import LLVM2Lean.IR.Syntax.Sound
import LLVM2Lean.IR.Spec.Run
import LLVM2Lean.IR.Sem.Exec

/-!
# Initialisation of a module with globals (`IR.initModule`)

(docs: modules and global values, "Initialisation, constructors and destructors")

`TST.initModule_of_globals` (`IR/Spec/Run.lean`) requires `m.globals = #[]`. This module proves
`IR.initModule m` for any well-formed module (`m.wf = .ok ()`) that only a launch does not
initialise (`m.launchOnly = false`; every x86-64 module, by `Module.launchOnly_x86`) and that passes
the decidable check `globalsInitOK m = true`:

* **What `m.wf` already gives**:
  `g.ty.storeSize ≤ g.ty.allocSize` (`Ty.storeSize_le_allocSize`) and `g.ty.admits v`
  (`Global.wf_facts`, `evalInitConst_ok_of_wf`, `Sound.admits_of_hasTy`). `globalsInitOK` checks
  only the rest: room in the address space (`Mem.AliveWithin`, `IR/Memory/Room.lean`),
  `g.ty.storable`, and that each initialiser lies in the static fragment (`isStaticConst`), without
  evaluating or encoding a `Val`.
* **Static evaluation of initialisers** (`evalInitConst`): pure data constants (integers,
  `zeroinitializer`, `null`, `poison`, `undef`, arrays, structs, vectors) and direct symbol
  addresses (`.global`, `.func`, `.extern`), against the block numbers `IR.initModule` assigns
  (`globalPtr i = ⟨i + 1, 0, []⟩`, the functions after the globals, the declarations after the
  functions). Constant expressions (`getelementptr`, casts, binary operators, `blockaddress`) are
  outside it: `isStaticConst` answers `false` for them.
* **Totality and the state after** (`init_globals_of_wf`): from `St.init`, at every oracle,
  `IR.initModule m` does not fail (`TST`) and leaves `InitGlobals m s`: the start state's control
  fields, `s.mem.Wf`, `s.mem.AliveWithin m.globals.size (maxGlobalSize m)`, the address tables, each
  global's `GlobalMeta` and every initialised global's bytes (`encodeInit`).

The ownership and guard facts that follow from `InitGlobals` are in `IR/Own/Globals.lean`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR

open LLVM2Lean FVM

-- The thread that initialises the module: any (`IR.run` supplies `Who.main`).
variable {w : Who}

/-! ## Static constant check, evaluation, and lightweight module check -/

mutual
/-- Whether a constant lies in the statically evaluable fragment supported by `evalInitConst`
(pure data constants and direct symbol addresses, with no `bin`/`cast`/`gep`/`blockaddr`). -/
def isStaticConst : Const → Bool
  | .int .. | .poison .. | .undef .. | .null .. | .zero ..
  | .global .. | .func .. | .extern .. => true
  | .vec _ cs | .arr _ cs | .struct _ cs => isStaticConstList cs
  | .bin .. | .cast .. | .gep .. | .blockaddr .. => false

/-- Element-wise `isStaticConst` over a list of constant operands. -/
def isStaticConstList : List Const → Bool
  | [] => true
  | c :: cs => isStaticConst c && isStaticConstList cs
end

mutual
/-- Deterministic evaluation of a global initialiser constant given the counts of globals, defined
functions and external declarations. Handles pure data constants and direct symbol addresses
without inspecting block addresses or memory. -/
def evalInitConst (nG nF nD : Nat) : Const → Option Val
  | .int w k => some (.int w (.val k))
  | .poison t | .undef t => some (Val.poisonOf t)
  | .null _ => some (.ptr (.val Ptr.null))
  | .zero t => some (Val.zeroOf t)
  | .global g _ => if g < nG then some (.ptr (.val ⟨g + 1, 0, []⟩)) else none
  | .func f => if f < nF then some (.ptr (.val ⟨1 + nG + f, 0, []⟩)) else none
  | .extern d => if d < nD then some (.ptr (.val ⟨1 + nG + nF + d, 0, []⟩)) else none
  | .vec _ cs => (evalInitConstList nG nF nD cs).map .vec
  | .arr _ cs | .struct _ cs => (evalInitConstList nG nF nD cs).map .agg
  | .bin .. | .cast .. | .gep .. | .blockaddr .. => none

/-- Element-wise `evalInitConst` over a list of constant operands. -/
def evalInitConstList (nG nF nD : Nat) : List Const → Option (List Val)
  | [] => some []
  | c :: cs => do
    let v ← evalInitConst nG nF nD c
    let vs ← evalInitConstList nG nF nD cs
    some (v :: vs)
end

/-- Largest `allocSize` among a module's globals (`0` when there are no globals). -/
def maxGlobalSize (m : Module) : Nat :=
  m.globals.toList.foldl (fun acc g => max acc g.ty.allocSize) 0

/-- The bytes `IR.initModule` writes into global `g`, when `g` has a statically evaluable
initialiser (`evalInitConst`). -/
def globalInitBytes (m : Module) (g : Global) : Option (List Byte) :=
  match g.init with
  | none => none
  | some c =>
    (evalInitConst m.globals.size m.funcs.size m.decls.size c).map fun v =>
      encodeInit g.ty v g.ty.allocSize

/-- Lightweight decidable side check for `init_globals_of_wf`: every global has
address-space room under `Mem.AliveWithin`, and every global with an initialiser has a storable
type and a static constant (`isStaticConst`). Well-formedness (`m.wf = .ok ()`) supplies
`m.launchOnly = false`, `g.ty.admits v`, and `Ty.storeSize_le_allocSize` structurally without
evaluating values or running `admits` during the check. -/
def globalsInitOK (m : Module) : Bool :=
  let S := maxGlobalSize m
  let nG := m.globals.size
  m.globals.toList.all fun g =>
    decide (max g.blockAlign 1 * (g.ty.allocSize + S + 1) * (nG + 1) + g.ty.allocSize <
      Mem.layout.top) &&
    match g.init with
    | none => true
    | some c => g.ty.storable && isStaticConst c

/-! ## Post-initialisation state predicate -/

/-- Pointer `IR.initModule` assigns to global `i`: block `i + 1`, offset `0`, no roots. -/
abbrev globalPtr (i : Nat) : Ptr := ⟨i + 1, 0, []⟩

/-- What `IR.initModule` records in `BlockMeta` for global `g` (everything except the
oracle-chosen nonzero address). -/
structure GlobalMeta (g : Global) (k : BlockMeta) : Prop where
  size : k.size = g.ty.allocSize
  align : k.align = g.blockAlign
  kind : k.kind = if g.isConst then .const else .global
  live : k.live = .alive
  hidden : k.hidden = false
  unnamed : k.unnamed = (g.isConst && g.unnamedAddr)
  space : k.space = g.space
  region : k.region = .all
  addr_ne_zero : k.addr ≠ 0

/-- **What `IR.initModule m` establishes at every oracle when `m.wf = .ok ()` and
`globalsInitOK m = true`**: control fields at their initial values, well-formed memory, an
`AliveWithin` bound over all globals, deterministic global/function/declaration address tables,
every global's `BlockMeta`, and every initialised global's stored bytes. -/
structure InitGlobals (m : Module) (s : St) : Prop where
  active : s.active = []
  acts : s.acts = []
  atexit : s.atexit = St.init.atexit
  tagged : s.tagged = false
  accessFree : s.accessFree = true
  untaggedFree : s.untaggedFree = true
  alive : s.mem.AliveWithin m.globals.size (maxGlobalSize m)
  frames : s.mem.frames = []
  nonempty : 0 < s.mem.blocks.size
  wf : s.mem.Wf
  globals_addrs : ∀ i, i < m.globals.size → s.addrs.globals[i]? = some (globalPtr i)
  globals_addrs_size : s.addrs.globals.size = m.globals.size
  funcs_addrs : ∀ i, i < m.funcs.size →
    s.addrs.funcs[i]? = some ⟨1 + m.globals.size + i, 0, []⟩
  decls_addrs : ∀ i, i < m.decls.size →
    s.addrs.decls[i]? = some ⟨1 + m.globals.size + m.funcs.size + i, 0, []⟩
  /-- The table records whether every function is `optnone` (`Module.allOptnone`), which
  resolving an integer into a stack or heap block reads. -/
  allOptnone : s.addrs.allOptnone = m.allOptnone
  global_meta : ∀ i (hi : i < m.globals.size),
    ∃ k, s.mem.meta? (i + 1) = some k ∧ GlobalMeta m.globals[i] k
  global_bytes : ∀ i (hi : i < m.globals.size) (bs : List Byte),
    globalInitBytes m m.globals[i] = some bs →
    ∀ o (ho : o < bs.length), s.mem.contents[(i + 1, o)]? = some bs[o]

/-! ## Internal structural soundness lemmas -/

private theorem foldl_max_ge (l : List Global) (a : Nat) :
    a ≤ l.foldl (fun acc g => max acc g.ty.allocSize) a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl a
  | cons g gs ih =>
    exact Nat.le_trans (Nat.le_max_left a g.ty.allocSize) (ih _)

private theorem le_foldl_max {l : List Global} {g : Global} (hg : g ∈ l) (a : Nat) :
    g.ty.allocSize ≤ l.foldl (fun acc x => max acc x.ty.allocSize) a := by
  induction l generalizing a with
  | nil => cases hg
  | cons x xs ih =>
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hxs
    · exact Nat.le_trans (Nat.le_max_right a g.ty.allocSize) (foldl_max_ge xs _)
    · exact ih hxs _

private theorem allocSize_le_maxGlobalSize {m : Module} {g : Global} (hg : g ∈ m.globals.toList) :
    g.ty.allocSize ≤ maxGlobalSize m :=
  le_foldl_max hg 0

private theorem accessFree_of_init {s : St} (ha : s.acts = []) (ht : s.tagged = false) :
    s.accessFree = true := by
  simp [StG.accessFree, HeapReg.quiet_mem, ha, ht]

private theorem untaggedFree_of_init {s : St} (ha : s.acts = []) : s.untaggedFree = true := by
  simp [StG.untaggedFree, ha]

private theorem listRel_getElem?_rev {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys →
      ∀ {i : Nat} {y : β}, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ R x y
  | [], [], .nil, _, _, h => by simp at h
  | x :: _, y :: _, .cons hxy _, 0, _, h => by simp at h; exact ⟨x, rfl, h ▸ hxy⟩
  | _ :: _, _ :: _, .cons _ hrel, i + 1, _, h => listRel_getElem?_rev hrel h

private theorem const_tyList_eq (cs : List Const) : Const.tyList cs = cs.map Const.ty := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [Const.tyList, ih]

mutual
/-- Any well-formed static constant evaluates via `evalInitConst` to a value of its own type
(`Val.hasTy`), without running `Ty.admits` during reflection. -/
private theorem evalInitConst_ok_of_wf {m : Module} :
    ∀ (c : Const), c.wf m = true → isStaticConst c = true →
      ∃ v, evalInitConst m.globals.size m.funcs.size m.decls.size c = some v ∧
        v.hasTy c.ty = true
  | .int w k, _, _ => ⟨.int w (.val k), rfl, by simp [Const.ty, Val.hasTy]⟩
  | .poison t, _, _ => ⟨Val.poisonOf t, rfl, Val.poisonOf_hasTy t⟩
  | .undef t, _, _ => ⟨Val.poisonOf t, rfl, Val.poisonOf_hasTy t⟩
  | .null _, _, _ => ⟨.ptr (.val Ptr.null), rfl, rfl⟩
  | .zero t, _, _ => ⟨Val.zeroOf t, rfl, Val.zeroOf_hasTy t⟩
  | .global g _, hw, _ => by
    simp only [Const.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨.ptr (.val ⟨g + 1, 0, []⟩), by simp [evalInitConst, hw.1], rfl⟩
  | .func f, hw, _ => by
    simp only [Const.wf, decide_eq_true_eq] at hw
    exact ⟨.ptr (.val ⟨1 + m.globals.size + f, 0, []⟩), by simp [evalInitConst, hw], rfl⟩
  | .extern d, hw, _ => by
    simp only [Const.wf, decide_eq_true_eq] at hw
    exact ⟨.ptr (.val ⟨1 + m.globals.size + m.funcs.size + d, 0, []⟩),
      by simp [evalInitConst, hw], rfl⟩
  | .vec elt lanes, hw, hs => by
    simp only [Const.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨_, _⟩, hall⟩ := hw
    obtain ⟨vs, hev, hrel⟩ := evalInitConstList_ok_of_wf lanes
      (fun c hc => ((Sound.allOfTy_iff.mp hall) c hc).1) hs
    refine ⟨.vec vs, by simp [evalInitConst, hev], ?_⟩
    refine Sound.Typing.vec_iff.mpr ⟨vs, rfl, hrel.length_eq.symm, fun v hv => ?_⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
    obtain ⟨c, hc, hct⟩ := listRel_getElem?_rev hrel hi
    rw [← ((Sound.allOfTy_iff.mp hall) c (List.mem_of_getElem? hc)).2]
    exact hct
  | .arr elt elts, hw, hs => by
    simp only [Const.wf, Bool.and_eq_true] at hw
    obtain ⟨_, hall⟩ := hw
    obtain ⟨vs, hev, hrel⟩ := evalInitConstList_ok_of_wf elts
      (fun c hc => ((Sound.allOfTy_iff.mp hall) c hc).1) hs
    refine ⟨.agg vs, by simp [evalInitConst, hev], ?_⟩
    refine Sound.Typing.arr_iff.mpr ⟨vs, rfl, hrel.length_eq.symm, fun v hv => ?_⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
    obtain ⟨c, hc, hct⟩ := listRel_getElem?_rev hrel hi
    rw [← ((Sound.allOfTy_iff.mp hall) c (List.mem_of_getElem? hc)).2]
    exact hct
  | .struct p fs, hw, hs => by
    simp only [Const.wf] at hw
    obtain ⟨vs, hev, hrel⟩ := evalInitConstList_ok_of_wf fs (Sound.allWf_iff.mp hw) hs
    refine ⟨.agg vs, by simp [evalInitConst, hev], ?_⟩
    simp only [Const.ty, Val.hasTy, const_tyList_eq]
    rw [Sound.Typing.haveTys_iff]
    refine ⟨by simp [hrel.length_eq], fun i v t hv ht => ?_⟩
    obtain ⟨c, hc, hct⟩ := listRel_getElem?_rev hrel hv
    rw [List.getElem?_map, hc] at ht; cases ht
    exact hct
  | .bin .., _, hs | .cast .., _, hs | .gep .., _, hs | .blockaddr .., _, hs => by cases hs

private theorem evalInitConstList_ok_of_wf {m : Module} :
    ∀ (cs : List Const), (∀ c ∈ cs, c.wf m = true) → isStaticConstList cs = true →
      ∃ vs, evalInitConstList m.globals.size m.funcs.size m.decls.size cs = some vs ∧
        ListRel (fun c v => v.hasTy c.ty = true) cs vs
  | [], _, _ => ⟨[], rfl, .nil⟩
  | c :: cs, hw, hs => by
    simp only [isStaticConstList, Bool.and_eq_true] at hs
    obtain ⟨v, hv, hvt⟩ := evalInitConst_ok_of_wf c (hw c (by simp)) hs.1
    obtain ⟨vs, hvs, hrel⟩ := evalInitConstList_ok_of_wf cs (fun x hx => hw x (by simp [hx])) hs.2
    exact ⟨v :: vs, by simp [evalInitConstList, hv, hvs], .cons hvt hrel⟩
end

private theorem tst_forIn_prefix_of {γ β : Type} (all : List γ)
    {f : γ → β → M (ForInStep β)} (I : List γ → β → St → Prop)
    (hf : ∀ pre x b, pre ++ [x] <+: all →
      TST (I pre b) (f x b) (fun r s => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' s)) :
    ∀ (xs pre : List γ) (b : β), pre ++ xs = all →
      TST (I pre b) (forIn xs b f) (I all) := by
  intro xs
  induction xs with
  | nil =>
    intro pre b heq
    rw [List.append_nil] at heq; subst heq
    rw [List.forIn_nil]
    exact TST.pure b fun _ h => h
  | cons x xs ih =>
    intro pre b heq
    rw [List.forIn_cons]
    have hpref : pre ++ [x] <+: all := ⟨xs, by simpa [List.append_assoc] using heq⟩
    refine (hf pre x b hpref).bind fun r => ?_
    cases r with
    | done b' => exact TST.false fun _ ⟨_, h, _⟩ => by cases h
    | yield b' =>
      refine (ih (pre ++ [x]) b' (by simpa [List.append_assoc] using heq)).pre
        fun s ⟨b'', h, hs⟩ => ?_
      cases h; exact hs

private structure AddrTables (m : Module) (s : St) : Prop where
  globals : ∀ i, i < m.globals.size → s.addrs.globals[i]? = some (globalPtr i)
  globals_size : s.addrs.globals.size = m.globals.size
  funcs : ∀ i, i < m.funcs.size →
    s.addrs.funcs[i]? = some ⟨1 + m.globals.size + i, 0, []⟩
  decls : ∀ i, i < m.decls.size →
    s.addrs.decls[i]? = some ⟨1 + m.globals.size + m.funcs.size + i, 0, []⟩
  allOptnone : s.addrs.allOptnone = m.allOptnone

private theorem tst_getAddrs (P : St → Prop) :
    TST P (getAddrs : M Addrs) (fun a s => a = s.addrs ∧ P s) :=
  ⟨fun o s hi hs => by
    have hrun : (getAddrs : M Addrs).run o s = .ret [] (.ok s.addrs, s) := rfl
    rw [SemM.wp_eq, hrun]
    exact ⟨rfl, hs⟩⟩

mutual
/-- Static constant evaluation agrees with `Const.eval` on any state whose address tables match
`IR.initModule`'s deterministic layout, leaving the state unchanged. -/
private theorem tst_evalInitConst {m : Module} {P : St → Prop}
    (hP : ∀ s, P s → AddrTables m s) :
    ∀ (c : Const) (v : Val), evalInitConst m.globals.size m.funcs.size m.decls.size c = some v →
      TST P (c.eval : M Val) (fun v' s => v' = v ∧ P s)
  | .int w k, v, hv => by
    simp only [evalInitConst, Option.some.injEq] at hv; subst hv
    rw [Const.eval_int]; exact TST.pure _ fun _ h => ⟨rfl, h⟩
  | .poison t, v, hv => by
    simp only [evalInitConst, Option.some.injEq] at hv; subst hv
    rw [Const.eval_poison]; exact TST.pure _ fun _ h => ⟨rfl, h⟩
  | .undef t, v, hv => by
    simp only [evalInitConst, Option.some.injEq] at hv; subst hv
    rw [Const.eval_undef]; exact TST.pure _ fun _ h => ⟨rfl, h⟩
  | .null as, v, hv => by
    simp only [evalInitConst, Option.some.injEq] at hv; subst hv
    rw [Const.eval_null]; exact TST.pure _ fun _ h => ⟨rfl, h⟩
  | .zero t, v, hv => by
    simp only [evalInitConst, Option.some.injEq] at hv; subst hv
    rw [Const.eval_zero]; exact TST.pure _ fun _ h => ⟨rfl, h⟩
  | .global g as, v, hv => by
    simp only [evalInitConst] at hv
    split at hv
    · rename_i hg
      simp only [Option.some.injEq] at hv; subst hv
      show TST P (do addrOf "global" (← getAddrs).globals[g]?) _
      refine (tst_getAddrs P).bind fun a => ?_
      refine ⟨fun o s hi ⟨ha, hs⟩ => ?_⟩
      subst ha
      rw [(hP s hs).globals g hg]
      have hrun : (addrOf "global" (some (globalPtr g)) : M Val).run o s =
          .ret [] (.ok (.ptr (.val (globalPtr g))), s) := rfl
      rw [SemM.wp_eq, hrun]
      exact ⟨rfl, hs⟩
    · cases hv
  | .func f, v, hv => by
    simp only [evalInitConst] at hv
    split at hv
    · rename_i hf
      simp only [Option.some.injEq] at hv; subst hv
      show TST P (do addrOf "function" (← getAddrs).funcs[f]?) _
      refine (tst_getAddrs P).bind fun a => ?_
      refine ⟨fun o s hi ⟨ha, hs⟩ => ?_⟩
      subst ha
      rw [(hP s hs).funcs f hf]
      have hrun : (addrOf "function" (some ⟨1 + m.globals.size + f, 0, []⟩) : M Val).run o s =
          .ret [] (.ok (.ptr (.val ⟨1 + m.globals.size + f, 0, []⟩)), s) := rfl
      rw [SemM.wp_eq, hrun]
      exact ⟨rfl, hs⟩
    · cases hv
  | .extern d, v, hv => by
    simp only [evalInitConst] at hv
    split at hv
    · rename_i hd
      simp only [Option.some.injEq] at hv; subst hv
      show TST P (do addrOf "declaration" (← getAddrs).decls[d]?) _
      refine (tst_getAddrs P).bind fun a => ?_
      refine ⟨fun o s hi ⟨ha, hs⟩ => ?_⟩
      subst ha
      rw [(hP s hs).decls d hd]
      have hrun : (addrOf "declaration" (some ⟨1 + m.globals.size + m.funcs.size + d, 0, []⟩) :
          M Val).run o s =
          .ret [] (.ok (.ptr (.val ⟨1 + m.globals.size + m.funcs.size + d, 0, []⟩)), s) := rfl
      rw [SemM.wp_eq, hrun]
      exact ⟨rfl, hs⟩
    · cases hv
  | .vec elt cs, v, hv => by
    simp only [evalInitConst, Option.map_eq_some_iff] at hv
    obtain ⟨vs, hvs, rfl⟩ := hv
    show TST P (do return Val.vec (← Const.evalList cs)) _
    refine (tst_evalInitConstList hP cs vs hvs).bind fun vs' => ?_
    exact TST.pure _ fun _ ⟨h1, h2⟩ => ⟨by rw [h1], h2⟩
  | .arr elt cs, v, hv => by
    simp only [evalInitConst, Option.map_eq_some_iff] at hv
    obtain ⟨vs, hvs, rfl⟩ := hv
    show TST P (do return Val.agg (← Const.evalList cs)) _
    refine (tst_evalInitConstList hP cs vs hvs).bind fun vs' => ?_
    exact TST.pure _ fun _ ⟨h1, h2⟩ => ⟨by rw [h1], h2⟩
  | .struct ty cs, v, hv => by
    simp only [evalInitConst, Option.map_eq_some_iff] at hv
    obtain ⟨vs, hvs, rfl⟩ := hv
    show TST P (do return Val.agg (← Const.evalList cs)) _
    refine (tst_evalInitConstList hP cs vs hvs).bind fun vs' => ?_
    exact TST.pure _ fun _ ⟨h1, h2⟩ => ⟨by rw [h1], h2⟩
  | .bin .., _, hv | .cast .., _, hv | .gep .., _, hv | .blockaddr .., _, hv => by cases hv

private theorem tst_evalInitConstList {m : Module} {P : St → Prop}
    (hP : ∀ s, P s → AddrTables m s) :
    ∀ (l : List Const) (ws : List Val),
      evalInitConstList m.globals.size m.funcs.size m.decls.size l = some ws →
      TST P (Const.evalList l : M (List Val)) (fun ws' s => ws' = ws ∧ P s)
  | [], ws, hws => by
    simp only [evalInitConstList, Option.some.injEq] at hws; subst hws
    exact TST.pure [] fun _ h => ⟨rfl, h⟩
  | x :: xs, ws, hws => by
    simp only [evalInitConstList, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at hws
    obtain ⟨y, hy, ys, hys, rfl⟩ := hws
    show TST P (do return (← x.eval) :: (← Const.evalList xs)) _
    refine (tst_evalInitConst hP x y hy).bind fun y' => ?_
    refine TST.pure_pre fun hy' => ?_
    subst hy'
    refine (tst_evalInitConstList hP xs ys hys).bind fun ys' => ?_
    exact TST.pure _ fun _ ⟨h1, h2⟩ => ⟨by rw [h1], h2⟩
end

/-- Invariant during Loop 1 (`for g in m.globals`): `pre` globals have been allocated at blocks
`1 .. pre.length`, their pointers are recorded in `ps`, and `s.mem.blocks.size = 1 + pre.length`. -/
private structure AllocInv (m : Module) (pre : List Global) (ps : Array Ptr) (s : St) : Prop where
  active : s.active = []
  acts : s.acts = []
  atexit : s.atexit = St.init.atexit
  tagged : s.tagged = false
  frames : s.mem.frames = []
  wf : s.mem.Wf
  alive : s.mem.AliveWithin pre.length (maxGlobalSize m)
  blocks_size : s.mem.blocks.size = 1 + pre.length
  ps_size : ps.size = pre.length
  ps_get : ∀ i, i < pre.length → ps[i]? = some (globalPtr i)
  meta_at : ∀ i (hi : i < pre.length),
    ∃ k, s.mem.meta? (i + 1) = some k ∧ GlobalMeta pre[i] k

/-- Invariant across `allocCode` (functions, declarations) and block-address allocations: the global
blocks `1 .. m.globals.size` are untouched and `blocks.size` grows by `1` per `allocFunc`. -/
private structure CodeInv (m : Module) (s : St) : Prop where
  active : s.active = []
  acts : s.acts = []
  atexit : s.atexit = St.init.atexit
  tagged : s.tagged = false
  frames : s.mem.frames = []
  wf : s.mem.Wf
  alive : s.mem.AliveWithin m.globals.size (maxGlobalSize m)
  blocks_ge : 1 + m.globals.size ≤ s.mem.blocks.size
  meta_at : ∀ i (hi : i < m.globals.size),
    ∃ k, s.mem.meta? (i + 1) = some k ∧ GlobalMeta m.globals[i] k

private theorem CodeInv.bump {m : Module} {s : St} (k : ChoiceKind) (h : CodeInv m s) :
    CodeInv m (HasTicks.bump s k) :=
  ⟨h.active, h.acts, h.atexit, h.tagged, h.frames, h.wf, h.alive, h.blocks_ge, h.meta_at⟩

private theorem CodeInv.allocFunc {m : Module} {s : St} {c : Nat} {u l : Bool} {p : Ptr}
    {mm : Mem} (h : CodeInv m s) (ha : s.mem.allocFunc c u l = .ok (p, mm)) :
    p = ⟨s.mem.blocks.size, 0, []⟩ ∧ CodeInv m (s.setMem mm) ∧
      (s.setMem mm).mem.blocks.size = s.mem.blocks.size + 1 := by
  have hwf := h.wf.alloc ha
  have hal := h.alive.allocFunc ha
  have hge := h.blocks_ge
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok ha
  refine ⟨rfl, ⟨h.active, h.acts, h.atexit, h.tagged, h.frames, hwf, hal, by simp; omega, ?_⟩,
    by simp⟩
  intro i hi
  obtain ⟨k, hk, hgm⟩ := h.meta_at i hi
  have hne : i + 1 ≠ s.mem.blocks.size := by omega
  refine ⟨k, ?_, hgm⟩
  simp only [St.mem_setMem, Mem.meta?, Array.getElem?_push, hne, ↓reduceIte]
  exact hk

/-- `allocCode n u` from a `CodeInv m` state at `s.mem.blocks.size = base` produces consecutive
pointers `⟨base + i, 0, []⟩` and preserves `CodeInv m`. -/
private theorem tst_allocCode_idx {m : Module} (n base : Nat) (u : Nat → Bool) :
    TST (fun s => CodeInv m s ∧ s.mem.blocks.size = base) (IR.allocCode n u)
      (fun ps s => CodeInv m s ∧ s.mem.blocks.size = base + n ∧ ps.size = n ∧
        ∀ i, i < n → ps[i]? = some ⟨base + i, 0, []⟩) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  let J : List Nat → Array Ptr → St → Prop := fun pre ps s =>
    CodeInv m s ∧ s.mem.blocks.size = base + pre.length ∧ ps.size = pre.length ∧
      ∀ i, i < pre.length → ps[i]? = some ⟨base + i, 0, []⟩
  have hloop := TST.forIn_prefix J (f := fun i ps => do
      let c ← chooseInt
      return .yield (ps.push (← LHeap.access w (.allocFunc c (u i) false))))
    (fun pre x ps => by
      refine TST.chooseInt.bind fun c => ?_
      refine (TST.liftMem
        (P := fun s => ∃ s₀, J pre ps s₀ ∧ s = HasTicks.bump s₀ .int)
        (Q := fun p s => p = ⟨base + pre.length, 0, []⟩ ∧ CodeInv m s ∧
          s.mem.blocks.size = base + (pre.length + 1) ∧ ps.size = pre.length ∧
          ∀ i, i < pre.length → ps[i]? = some ⟨base + i, 0, []⟩)
        fun s hs => ?_).bind fun p =>
        TST.pure _ fun s ⟨hp, hc, hsz, hpsz, hpg⟩ => ⟨ps.push p, rfl, hc, by simpa using hsz,
          by simp [hpsz], fun i hi => by
            simp only [List.length_append, List.length_singleton] at hi
            rw [Array.getElem?_push]
            by_cases hlt : i < ps.size
            · have hne : i ≠ ps.size := Nat.ne_of_lt hlt
              simp only [hne, ↓reduceIte]
              exact hpg i (by omega)
            · have heq : i = ps.size := by omega
              subst heq
              simp only [↓reduceIte, hp, hpsz]⟩
      obtain ⟨s₀, ⟨hc, hsz, hpsz, hpg⟩, rfl⟩ := hs
      obtain ⟨p, mm, ha⟩ := Mem.allocFunc_ok (HasTicks.bump s₀ .int).mem c (u x) false
      rw [ha]
      obtain ⟨hp, hc', hsz'⟩ := (hc.bump .int).allocFunc ha
      have hmb : (HasTicks.bump s₀ ChoiceKind.int).mem.blocks.size = base + pre.length := hsz
      exact ⟨by rw [hp, hmb], hc', by rw [hsz', hmb]; omega, hpsz, hpg⟩)
    (List.range' [:n].start [:n].size [:n].step) [] #[]
  refine (hloop.pre fun s (h : CodeInv m s ∧ s.mem.blocks.size = base) =>
    ⟨h.1, by simpa using h.2, rfl, fun _ h' => by cases h'⟩).bind
    fun ps => TST.pure ps fun s ⟨hc, hsz, hpsz, hpg⟩ => ?_
  have hlen : ([] ++ List.range' [:n].start [:n].size [:n].step).length = n := by
    simp [Std.Legacy.Range.size]
  exact ⟨hc, by rwa [hlen] at hsz, by rwa [hlen] at hpsz, fun i hi => hpg i (by omega)⟩

/-- Invariant during Loop 5 (`for (g, p) in m.globals.toList.zip globals.toList`): the first
`pre.length` globals have had their initialisers written to `s.mem.contents`. -/
private structure WriteInv (m : Module) (pre : List (Global × Ptr)) (s : St) : Prop where
  code : CodeInv m s
  addrs : AddrTables m s
  written : ∀ i, i < pre.length → ∀ (hi' : i < m.globals.size) (bs : List Byte),
    globalInitBytes m m.globals[i] = some bs →
    ∀ o (ho : o < bs.length), s.mem.contents[(i + 1, o)]? = some bs[o]

private theorem addr_ne_zero_of_admissible {x size align : Nat}
    {occ : List Layout.Range} (hadm : Layout.Admissible Mem.layout occ size align x) :
    BitVec.ofNat 64 x ≠ 0 := by
  intro h0
  have h1 : (BitVec.ofNat 64 x).toNat = 0 := by rw [h0]; rfl
  have h2 := hadm.fits
  have h3 := hadm.nonnull
  have h4 := Mem.layout_top_le
  rw [BitVec.toNat_ofNat] at h1
  omega

/-- **Generic module initialisation from `m.wf = .ok ()`**: for any well-formed module `m` that only a
launch does not initialise, satisfying the lightweight check `globalsInitOK m = true`, `IR.initModule m` terminates at every
oracle with no error (`TST`) and leaves `InitGlobals m`. -/
theorem init_globals_of_wf {m : Module} (hm : m.wf = .ok ()) (hok : globalsInitOK m = true)
    (hl : m.launchOnly = false := by decide +kernel) :
    TST (· = St.init) (IR.initModule m) (fun _ s => InitGlobals m s) := by
  simp only [globalsInitOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  unfold IR.initModule
  rw [ite_eq_right (by simp [hl])]
  dsimp only
  -- Loop 1: allocate every global block at block `i + 1`
  have hloop1 : TST (· = St.init)
      (forIn m.globals #[] fun g globals => do
        let c ← chooseInt
        return .yield (globals.push (← LHeap.access w
          (.allocGlobal g.ty.allocSize g.blockAlign g.isConst c
            (g.isConst && g.unnamedAddr) g.space .all))))
      (fun gs s => AllocInv m m.globals.toList gs s) := by
    rw [← Array.forIn_toList]
    have hrun := tst_forIn_prefix_of m.globals.toList (AllocInv m)
      (f := fun g globals => do
        let c ← chooseInt
        return .yield (globals.push (← LHeap.access w
          (.allocGlobal g.ty.allocSize g.blockAlign g.isConst c
            (g.isConst && g.unnamedAddr) g.space .all))))
      (fun pre g ps hsub => by
        have hg_mem : g ∈ m.globals.toList := hsub.subset (by simp)
        have hpre_le : pre.length < m.globals.size := by
          have := hsub.length_le; simp at this; omega
        have ⟨hroom, _⟩ := hok g hg_mem
        have hsz_le : g.ty.allocSize ≤ maxGlobalSize m := allocSize_le_maxGlobalSize hg_mem
        refine TST.chooseInt.bind fun c => ?_
        refine (TST.liftMem
          (P := fun s => ∃ s₀, AllocInv m pre ps s₀ ∧ s = HasTicks.bump s₀ .int)
          (Q := fun p s => p = globalPtr pre.length ∧
            AllocInv m (pre ++ [g]) (ps.push p) s)
          fun s hs => ?_).bind fun p =>
          TST.pure _ fun s ⟨hp, ha⟩ => ⟨ps.push p, rfl, ha⟩
        obtain ⟨s₀, hinv, rfl⟩ := hs
        have hmem_bump : (HasTicks.bump s₀ ChoiceKind.int).mem = s₀.mem := rfl
        have hal_m : (HasTicks.bump s₀ .int).mem.AliveWithin m.globals.size (maxGlobalSize m) :=
          hinv.alive.mono (Nat.le_of_lt hpre_le) (Nat.le_refl _)
        cases ha : (HasTicks.bump s₀ .int).mem.allocGlobal g.ty.allocSize g.blockAlign
            g.isConst c (g.isConst && g.unnamedAddr) g.space .all with
        | error e =>
          exact absurd ha (Mem.alloc_ne_error_of_aliveWithin hal_m hroom)
        | ok pm =>
          obtain ⟨q, mm⟩ := pm
          have hwf' := hinv.wf.alloc ha
          have hal' := hinv.alive.alloc hsz_le ha
          obtain ⟨x, hx, rfl, rfl⟩ := Mem.alloc_eq_ok ha
          have hadm := Mem.place_spec hinv.wf.placed.marked hx
          have haddr : BitVec.ofNat 64 x ≠ 0 := addr_ne_zero_of_admissible hadm
          have hblk : (HasTicks.bump s₀ ChoiceKind.int).mem.blocks.size = pre.length + 1 := by
            rw [hmem_bump, hinv.blocks_size]; omega
          refine ⟨by show Ptr.mk (HasTicks.bump s₀ ChoiceKind.int).mem.blocks.size 0 [] =
              globalPtr pre.length; rw [hblk],
            ⟨hinv.active, hinv.acts, hinv.atexit, hinv.tagged, hinv.frames, hwf',
              by simpa using hal', by simp [hblk]; omega,
              by simp [hinv.ps_size], fun i hi => ?_, fun i hi => ?_⟩⟩
          · simp only [List.length_append, List.length_singleton] at hi
            rw [Array.getElem?_push]
            by_cases hlt : i < ps.size
            · have hne : i ≠ ps.size := Nat.ne_of_lt hlt
              simp only [hne, ↓reduceIte]; exact hinv.ps_get i (by have := hinv.ps_size; omega)
            · have heq : i = ps.size := by have := hinv.ps_size; omega
              subst heq
              simp only [↓reduceIte]
              show some (Ptr.mk (HasTicks.bump s₀ ChoiceKind.int).mem.blocks.size 0 []) =
                some (globalPtr ps.size)
              rw [hblk, hinv.ps_size]
          · simp only [List.length_append, List.length_singleton] at hi
            by_cases hlt : i < pre.length
            · obtain ⟨k, hk, hgm⟩ := hinv.meta_at i hlt
              have hne : i + 1 ≠ (HasTicks.bump s₀ ChoiceKind.int).mem.blocks.size := by omega
              refine ⟨k, ?_, ?_⟩
              · simp only [St.mem_setMem, Mem.meta?, Array.getElem?_push, hne, ↓reduceIte]
                exact hk
              · rwa [List.getElem_append_left hlt]
            · have heq : i = pre.length := by omega
              subst heq
              let k : BlockMeta :=
                { size := g.ty.allocSize, align := g.blockAlign, addr := BitVec.ofNat 64 x,
                  kind := (if g.isConst then .const else .global), space := g.space,
                  region := .all, unnamed := g.isConst && g.unnamedAddr, label := false,
                  copy := false, startsDead := Live.alive == Live.dead, live := .alive }
              refine ⟨k, ?_, ?_⟩
              · simp only [k, St.mem_setMem, Mem.meta?, Array.getElem?_push, hblk, ↓reduceIte]
              · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem_cons_zero]
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, haddr⟩)
      m.globals.toList [] #[] rfl
    refine hrun.pre fun s hs => ?_
    subst hs
    exact ⟨rfl, rfl, rfl, rfl, rfl, Mem.Wf.empty,
      Mem.aliveWithin_empty.mono (Nat.le_refl _) (Nat.zero_le _), rfl, rfl,
      fun _ h => by simp at h, fun _ h => by simp at h⟩
  refine hloop1.bind fun globals => ?_
  -- Lift `AllocInv` to `CodeInv` + global address array facts
  refine TST.pre (P := fun s =>
      (globals.size = m.globals.size ∧
        ∀ i, i < m.globals.size → globals[i]? = some (globalPtr i)) ∧
      CodeInv m s ∧ s.mem.blocks.size = 1 + m.globals.size) ?_
    (fun s ha => ⟨⟨by simpa using ha.ps_size, fun i hi => ha.ps_get i (by simpa using hi)⟩,
      ⟨ha.active, ha.acts, ha.atexit, ha.tagged, ha.frames, ha.wf,
        by simpa using ha.alive, by simp [ha.blocks_size],
        fun i hi => by
          obtain ⟨k, hk, hgm⟩ := ha.meta_at i (by simpa using hi)
          exact ⟨k, hk, by simpa using hgm⟩⟩,
      by simpa using ha.blocks_size⟩)
  refine TST.pure_pre fun ⟨hgs_sz, hgs_get⟩ => ?_
  -- Loop 2: allocate function code blocks
  refine (tst_allocCode_idx (m := m) m.funcs.size (1 + m.globals.size) m.unnamedFns.contains).bind
    fun funcs => ?_
  refine TST.pre (P := fun s =>
      (funcs.size = m.funcs.size ∧
        ∀ i, i < m.funcs.size → funcs[i]? = some ⟨1 + m.globals.size + i, 0, []⟩) ∧
      CodeInv m s ∧ s.mem.blocks.size = 1 + m.globals.size + m.funcs.size) ?_
    (fun _ ⟨hc, hsz, hfsz, hfg⟩ => ⟨⟨hfsz, hfg⟩, hc, hsz⟩)
  refine TST.pure_pre fun ⟨hfs_sz, hfs_get⟩ => ?_
  -- Loop 3: allocate declaration code blocks
  refine (tst_allocCode_idx (m := m) m.decls.size (1 + m.globals.size + m.funcs.size)
      (fun _ => false)).bind fun decls => ?_
  refine TST.pre (P := fun s =>
      (decls.size = m.decls.size ∧
        ∀ i, i < m.decls.size →
          decls[i]? = some ⟨1 + m.globals.size + m.funcs.size + i, 0, []⟩) ∧
      CodeInv m s) ?_
    (fun _ ⟨hc, _, hdsz, hdg⟩ => ⟨⟨hdsz, hdg⟩, hc⟩)
  refine TST.pure_pre fun ⟨hds_sz, hds_get⟩ => ?_
  -- Loop 4: blockaddress allocations
  refine TST.bind (R := fun _ s => CodeInv m s) ?_ fun blocks => ?_
  · refine TST.forIn_list (fun _ s => CodeInv m s) fun fnf _ b => ?_
    refine (TST.forIn_list (fun _ s => CodeInv m s) fun l _ b' => ?_).bind fun r =>
      TST.pure _ fun _ h => h
    refine TST.chooseInt.bind fun c => ?_
    refine (TST.liftMem (Q := fun _ s => CodeInv m s) fun s hs => ?_).bind fun p =>
      TST.pure _ fun _ h => h
    obtain ⟨s₀, hc, rfl⟩ := hs
    obtain ⟨p, mm, ha⟩ := Mem.allocFunc_ok (HasTicks.bump s₀ .int).mem c false true
    rw [ha]
    exact ((hc.bump .int).allocFunc ha).2.1
  -- Set address tables
  refine TST.bind (R := fun _ s => CodeInv m s ∧ AddrTables m s)
    (TST.modify fun s hc =>
      ⟨⟨hc.active, hc.acts, hc.atexit, hc.tagged, hc.frames, hc.wf, hc.alive, hc.blocks_ge,
        hc.meta_at⟩, ⟨hgs_get, hgs_sz, hfs_get, hds_get, rfl⟩⟩) fun _ => ?_
  -- Loop 5: write initialisers for every global
  let pairs := m.globals.toList.zip globals.toList
  have hpairs_len : pairs.length = m.globals.size := by
    simp [pairs, hgs_sz]
  have hpairs_get : ∀ i (hi : i < pairs.length),
      pairs[i] = (m.globals[i]'(by omega), globalPtr i) := by
    intro i hi
    have hi' : i < m.globals.size := by omega
    have hgi : globals[i]'(by omega) = globalPtr i := by
      have h1 := hgs_get i hi'
      rw [Array.getElem?_eq_getElem (by omega)] at h1
      exact Option.some.inj h1
    simp only [pairs, List.getElem_zip, Array.getElem_toList, hgi]
  have hloop5 : TST (fun s => CodeInv m s ∧ AddrTables m s)
      (forIn pairs () fun gp _ => do
        match gp.1.init with
        | some c =>
          let v ← c.eval
          LHeap.access w (.initGlobal gp.2.blk gp.1.ty v)
        | none =>
          let ks ← chooseEnvs gp.1.ty.allocSize
          LHeap.access w (.initGlobal gp.2.blk (.arr gp.1.ty.allocSize (.int 8))
            (Val.ofEnv gp.1.ty.allocSize ks))
        return .yield ())
      (fun _ s => WriteInv m pairs s) := by
    have hrun := tst_forIn_prefix_of pairs (fun pre _ s => WriteInv m pre s)
      (f := fun gp _ => do
        match gp.1.init with
        | some c =>
          let v ← c.eval
          LHeap.access w (.initGlobal gp.2.blk gp.1.ty v)
        | none =>
          let ks ← chooseEnvs gp.1.ty.allocSize
          LHeap.access w (.initGlobal gp.2.blk (.arr gp.1.ty.allocSize (.int 8))
            (Val.ofEnv gp.1.ty.allocSize ks))
        return .yield ())
      (fun pre gp _ hsub => by
        obtain ⟨g, p⟩ := gp
        have hidx : pre.length < pairs.length := by
          have := hsub.length_le; simp at this; omega
        have hidx_g : pre.length < m.globals.size := by omega
        have hgp_eq : (g, p) = pairs[pre.length] := by
          obtain ⟨rest, hrest⟩ := hsub
          have h1 : (pre ++ [(g, p)] ++ rest)[pre.length]? = some (g, p) := by simp
          have h2 : (pre ++ [(g, p)] ++ rest)[pre.length]? = some pairs[pre.length] := by
            rw [hrest, List.getElem?_eq_getElem hidx]
          rw [h1] at h2
          exact Option.some.inj h2
        rw [hpairs_get pre.length hidx] at hgp_eq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgp_eq
        dsimp only
        cases hinit : m.globals[pre.length].init with
        | none =>
          dsimp only
          -- a declaration: the environment's bytes, which always fit its block
          refine (TST.chooseEnvs (P := WriteInv m pre)
            (fun _ hw => ⟨hw.code.bump .env, ⟨hw.addrs.globals, hw.addrs.globals_size,
              hw.addrs.funcs, hw.addrs.decls, hw.addrs.allOptnone⟩, hw.written⟩) _).bind
            fun ks => ?_
          refine (TST.memWrite (Q := fun _ s => WriteInv m (pre ++ [(m.globals[pre.length],
              globalPtr pre.length)]) s) fun s hw => ?_).bind fun _ =>
            TST.pure _ fun _ hw' => ⟨(), rfl, hw'⟩
          obtain ⟨k, hk, hgm⟩ := hw.code.meta_at pre.length hidx_g
          have hig := Mem.initGlobal_ofEnv ks hk (Nat.le_of_eq hgm.size.symm)
          rw [hig]
          have hle : (Ty.arr m.globals[pre.length].ty.allocSize (.int 8)).storeSize ≤ k.size :=
            Nat.le_of_eq ((Ty.storeSize_arr_i8 _).trans hgm.size.symm)
          have hlen : (encodeInit (.arr m.globals[pre.length].ty.allocSize (.int 8))
              (Val.ofEnv m.globals[pre.length].ty.allocSize ks) k.size).length = k.size :=
            length_encodeInit _ hle
          have hwf' : (s.mem.writeBytes (pre.length + 1) 0
              (encodeInit (.arr m.globals[pre.length].ty.allocSize (.int 8))
                (Val.ofEnv m.globals[pre.length].ty.allocSize ks) k.size)).Wf :=
            hw.code.wf.writeBytes hk (by rw [hlen]; omega)
          refine ⟨⟨hw.code.active, hw.code.acts, hw.code.atexit, hw.code.tagged, hw.code.frames,
            hwf', hw.code.alive.of_blocks rfl, hw.code.blocks_ge, hw.code.meta_at⟩,
            ⟨hw.addrs.globals, hw.addrs.globals_size, hw.addrs.funcs, hw.addrs.decls,
              hw.addrs.allOptnone⟩,
            fun i hi hi' bs hbs o ho => ?_⟩
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < pre.length
          · simp only [St.mem_setMem, Mem.writeBytes]
            rw [Mem.getElem?_writeList]
            have hne : ¬ (i + 1 = pre.length + 1 ∧ 0 ≤ o ∧
                o < 0 + (encodeInit (Ty.arr m.globals[pre.length].ty.allocSize (.int 8))
                  (Val.ofEnv m.globals[pre.length].ty.allocSize ks) k.size).length) := by omega
            rw [ite_eq_right (by simpa using hne)]
            exact hw.written i hlt hi' bs hbs o ho
          · have heq : i = pre.length := by omega
            subst heq
            simp [globalInitBytes, hinit] at hbs
        | some c =>
          dsimp only
          have hmem : m.globals[pre.length] ∈ m.globals.toList := by simp
          have ⟨_, hgok⟩ := hok _ hmem
          simp only [hinit, Bool.and_eq_true] at hgok
          obtain ⟨hst, hstat⟩ := hgok
          obtain ⟨_, hwf_init⟩ := Global.wf_facts (Module.wf_global hm hmem)
          obtain ⟨hcw, hct⟩ := hwf_init c hinit
          obtain ⟨v, hev, hvt⟩ := evalInitConst_ok_of_wf c hcw hstat
          have hadm : m.globals[pre.length].ty.admits v = true :=
            Sound.admits_of_hasTy _ _ (hct ▸ hvt)
          have hle : m.globals[pre.length].ty.storeSize ≤ m.globals[pre.length].ty.allocSize :=
            Ty.storeSize_le_allocSize _
          refine (tst_evalInitConst (m := m) (P := WriteInv m pre) (fun _ hw => hw.addrs) c v
            hev).bind fun v' => ?_
          refine TST.pure_pre fun hv' => ?_
          subst hv'
          refine (TST.memWrite (Q := fun _ s => WriteInv m (pre ++ [(m.globals[pre.length],
              globalPtr pre.length)]) s) fun s hw => ?_).bind fun _ =>
            TST.pure _ fun _ hw' => ⟨(), rfl, hw'⟩
          obtain ⟨k, hk, hgm⟩ := hw.code.meta_at pre.length hidx_g
          have hig : s.mem.initGlobal (pre.length + 1) m.globals[pre.length].ty v' =
              .ok (s.mem.writeBytes (pre.length + 1) 0
                (encodeInit m.globals[pre.length].ty v' m.globals[pre.length].ty.allocSize)) := by
            unfold Mem.initGlobal
            simp only [hst, not_true_eq_false, ↓reduceIte, hk, hgm.size, hadm, hle, and_self]
          rw [hig]
          have hwf' : (s.mem.writeBytes (pre.length + 1) 0
              (encodeInit m.globals[pre.length].ty v' m.globals[pre.length].ty.allocSize)).Wf :=
            hw.code.wf.writeBytes hk (by simp [length_encodeInit v' hle, hgm.size])
          refine ⟨⟨hw.code.active, hw.code.acts, hw.code.atexit, hw.code.tagged, hw.code.frames,
            hwf', hw.code.alive.of_blocks rfl, hw.code.blocks_ge, hw.code.meta_at⟩,
            ⟨hw.addrs.globals, hw.addrs.globals_size, hw.addrs.funcs, hw.addrs.decls,
              hw.addrs.allOptnone⟩,
            fun i hi hi' bs hbs o ho => ?_⟩
          simp only [List.length_append, List.length_singleton] at hi
          simp only [St.mem_setMem, Mem.writeBytes]
          rw [Mem.getElem?_writeList]
          by_cases hlt : i < pre.length
          · have hne : ¬ (i + 1 = pre.length + 1 ∧ 0 ≤ o ∧
                o < 0 + (encodeInit m.globals[pre.length].ty v'
                  m.globals[pre.length].ty.allocSize).length) := by omega
            rw [ite_eq_right (by simpa using hne)]
            exact hw.written i hlt hi' bs hbs o ho
          · have heq : i = pre.length := by omega
            subst heq
            have hbs_eq : bs = encodeInit m.globals[pre.length].ty v'
                m.globals[pre.length].ty.allocSize := by
              simp only [globalInitBytes, hinit, hev, Option.map_some, Option.some.injEq] at hbs
              exact hbs.symm
            subst hbs_eq
            rw [ite_eq_left (by simpa using ho)]
            simp [List.getElem?_eq_getElem ho])
      pairs [] () rfl
    exact hrun.pre fun s ⟨hc, ha⟩ => ⟨hc, ha, fun _ h => by cases h⟩
  refine hloop5.bind fun _ => TST.pure () fun s hw => ?_
  refine ⟨hw.code.active, hw.code.acts, hw.code.atexit, hw.code.tagged,
    accessFree_of_init hw.code.acts hw.code.tagged, untaggedFree_of_init hw.code.acts,
    hw.code.alive, hw.code.frames, by have := hw.code.blocks_ge; omega, hw.code.wf,
    hw.addrs.globals, hw.addrs.globals_size, hw.addrs.funcs, hw.addrs.decls, hw.addrs.allOptnone,
    hw.code.meta_at, fun i hi bs hbs o ho => hw.written i (by omega) hi bs hbs o ho⟩

end LLVM2Lean.IR
