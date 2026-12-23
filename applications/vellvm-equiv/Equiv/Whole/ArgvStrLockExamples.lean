import Equiv.Whole.ArgvStrLock
import Equiv.Whole.ArgvStrSimExamples

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# Rule-6 examples for the argv string lock (`ArgvStrLock`) and `StepStrSim`

Two argc
`@main` programs in `docs/hypotheses/argc-drop-lockex/`, at `oracleOf6`-shaped oracles
(`ArgvStrSimExamples.oM`'s pattern: `initModule`'s answers, then `argvLow` and `argvLow + 2^33` at the
`argv` ticks). The string block is `sb := s1.mem.blocks.size` of `initModule`'s run.

**Stand-in oracles.** `oG` and `oW` are not `oracleOf6 p m "todo"`, and no `InF6`/`CorrP`/`RunHypF6`
is proved here, so these are instances of `StepStrSim` and `StrLockFacts` at a stand-in oracle of
`oracleOf6`'s shape (as `ArgvStrSimExamples.oM` is), not instances of `StepStrSimStmt`'s premises.
`argc_store.ll` is in F6 by its text (one global, a store and a load of `i32`, `ret`); its `InF6`
needs a Vellvm AST dump of the file, so it is not proved here.

**F4's positive side.** `argc_store.ll` places nothing, so `lockFacts_store`'s `StrPlace` holds
vacuously. A reached `alloca` configuration where `StrPlace.alloca` holds at a real answer is
`ArgvStrPlaceAllocaExamples.so_strPlace_alloca_entry` (`sir_store_ok.ll`, `oracleOf6`).

* `stepStr_store`: **StepStrSim's reached instance**. In `argc_store.ll` (F6 by its text, at `oG`), the configuration
  one step into the `"todo"` run (head `store i32 %argc, ptr @g`) and the `"x"` run's are
  `MCfgStrEq sb`; both steps continue with the same events, write memory, and give `MCfgStrEq sb`
  results.
* `lockFacts_store`: **the lock's facts** (`StrLockFacts`: `StrLockL`, `StrLockV`, `StrShape`) at
  every `ReachL` configuration of that run, from a closed list of its 7 configurations.
* `not_strAcc_argvstore`: **F3 matters**. In `argc_argvstore.ll` (outside F6: it stores through
  `argv[0]`), at the reached head `store i8 65, ptr %p` with `%p` at `(sb, 4)`, `StrAcc` fails, and
  `StepStrSim` fails at that configuration: the `"todo"` step continues, the `"x"` step ends (out
  of bounds).
* `not_placeAt_high`, `not_placeAt_argvLow`: **F4's bound matters**: an answer with
  `c + size ≥ argvLow` is no `PlaceAt`.

The concrete facts are Boolean checks (`stepPairB`, `onRunB`, `failPairB`) proved sound once and
evaluated by `decide +kernel`. Nothing here is assumed by a proof.
-/

namespace Equiv.Whole.ArgvStrEq.LockEx

open Equiv.Whole (ReachL mainSetupG FileOk)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (argvLow)

/-! ## Runs as data -/

/-- The start configuration of an argc run of `@main` (function 0) at `file`, if the set-up returns. -/
def start? (m : Module) (file : String) (o : Orc) : Option MCfg :=
  match (mainSetupG m 0 (argcArgsL file)).run o St.init with
  | .ret _ (.ok c, s) => some (.call c rootStack, s)
  | _ => none

theorem reach_start {m : Module} {file : String} {o : Orc} {x : MCfg}
    (h : start? m file o = some x) : ReachL m 0 (argcArgsL file) o x := by
  unfold start? at h
  split at h
  · rename_i l c s heq
    cases h
    exact .start heq
  · cases h

/-- One machine step that continues, with its events. -/
def step? (m : Module) (o : Orc) (x : MCfg) : Option (List Event × MCfg) :=
  match machineT {} m o x with
  | .ret l (.inl y) => some (l, y)
  | _ => none

theorem step?_eq {m : Module} {o : Orc} {x y : MCfg} {l : List Event}
    (h : step? m o x = some (l, y)) : machineT {} m o x = .ret l (.inl y) := by
  unfold step? at h
  split at h
  · rename_i l' y' heq
    cases h
    exact heq
  · cases h

theorem step?_of_eq {m : Module} {o : Orc} {x y : MCfg} {l : List Event}
    (h : machineT {} m o x = .ret l (.inl y)) : step? m o x = some (l, y) := by
  unfold step?
  rw [h]

/-- A run's configurations from `x`, at most `n` steps. -/
def trace (m : Module) (o : Orc) : Nat → MCfg → List MCfg
  | 0, x => [x]
  | n + 1, x => x :: match step? m o x with
    | some (_, y) => trace m o n y
    | none => []

/-- Every configuration of `xs` that steps on steps into `xs`. -/
def closedB (m : Module) (o : Orc) (xs : List MCfg) : Bool :=
  xs.all fun x => match step? m o x with
    | some (_, y) => decide (y ∈ xs)
    | none => true

/-- **A closed list holds every reached configuration**: the set-up's start is in it and it is
closed under steps. -/
theorem reach_mem {m : Module} {file : String} {o : Orc} {x0 : MCfg} {xs : List MCfg}
    (h0 : start? m file o = some x0) (hx0 : x0 ∈ xs) (hc : closedB m o xs = true) :
    ∀ x, ReachL m 0 (argcArgsL file) o x → x ∈ xs := by
  intro x hx
  induction hx with
  | start heq =>
    unfold start? at h0
    rw [heq] at h0
    cases h0
    exact hx0
  | step _ hs ih =>
    have := List.all_eq_true.mp hc _ ih
    rw [step?_of_eq hs] at this
    simpa using this

/-! ## Checkers for the lock's fields -/

def pptrOffB (A : List BlockId) : PPtr → Bool
  | .val r => decide (r.blk ∉ A)
  | .noprov _ (some q) _ _ => decide (q.blk ∉ A)
  | .noprov _ none _ _ => true
  | .poison => true

theorem pptrOff_of {A : List BlockId} {p : PPtr} (h : pptrOffB A p = true) : PPtrOff A p := by
  cases p with
  | val r => simpa [pptrOffB, PPtrOff] using h
  | noprov a res sole st =>
    cases res with
    | none => intro q hq; cases hq
    | some q => intro q' hq; cases hq; simpa [pptrOffB] using h
  | poison => trivial

def byteOffB (A : List BlockId) : Byte → Bool
  | .frag p _ _ => decide (p.blk ∉ A)
  | _ => true

theorem byteOff_of {A : List BlockId} {b : Byte} (h : byteOffB A b = true) : ByteOff A b := by
  cases b <;> simp_all [byteOffB, ByteOff]

/-- Conservative: vectors and aggregates are not checked (`false`). -/
def valOffB (A : List BlockId) : Val → Bool
  | .int .. => true
  | .ptr p => pptrOffB A p
  | .byte bs => bs.all (byteOffB A)
  | .unit => true
  | _ => false

theorem valOff_of {A : List BlockId} {v : Val} (h : valOffB A v = true) : ValOff A v := by
  cases v with
  | int w v => exact .int w v
  | ptr p => exact .ptr p (pptrOff_of h)
  | byte bs =>
    exact .byte bs fun b hb => byteOff_of (List.all_eq_true.mp h b hb)
  | unit => exact .unit
  | vec _ => cases h
  | agg _ => cases h

def retOffB (A : List BlockId) : Ret → Bool
  | .ret v => valOffB A v
  | .unwind e => valOffB A e

theorem retOff_of {A : List BlockId} {r : Ret} (h : retOffB A r = true) : RetOff A r := by
  cases r <;> exact valOff_of h

def argvLvlB (m : Module) (fn : FnId) (k : Nat) : Bool :=
  match m.funcs[fn]? with
  | some d => k == 1 && d.name == "main" && d.ty.params.length == 2
  | none => false

theorem argvLvl_of {m : Module} {fn : FnId} {k : Nat} (h : argvLvlB m fn k = true) : ArgvLvl m fn k := by
  unfold argvLvlB at h
  split at h
  · rename_i d hd
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨d, hd, h.1.1, h.1.2, h.2⟩
  · cases h

def argvArgB (m : Module) (c : CallTarget) (i : Nat) : Bool :=
  match c.code with
  | .fn f => argvLvlB m f i
  | _ => false

theorem argvArg_of {m : Module} {c : CallTarget} {i : Nat} (h : argvArgB m c i = true) : ArgvArg m c i := by
  unfold argvArgB at h
  split at h
  · rename_i f hf; exact ⟨f, hf, argvLvl_of h⟩
  · cases h

/-- The registers' check at one value. -/
def regB (m : Module) (sb : BlockId) (fn : FnId) (k : Nat) (v : Val) : Bool :=
  valOffB (argvBlks sb) v || (argvLvlB m fn k && valOffB [sb] v)

def frameB (m : Module) (sb : BlockId) : CallFrame → Bool
  | .fn fr => (List.range fr.env.size).all (fun k => match fr.env[k]? with
      | some v => regB m sb fr.fn k v
      | none => true) && fr.callArgs.all (valOffB (argvBlks sb))
  | .env e => e.args.all (valOffB (argvBlks sb)) && (match e.exit with
      | some (.ret v) => valOffB (argvBlks sb) v
      | _ => true)

def regsB (m : Module) (sb : BlockId) (x : MCfg) : Bool :=
  (cfgFrames x.1).all (frameB m sb) &&
  (match x.1 with
    | .call c _ => (List.range c.args.length).all fun i => match c.args[i]? with
      | some v => valOffB (argvBlks sb) v || (argvArgB m c i && valOffB [sb] v)
      | none => true
    | _ => true) &&
  (match x.1 with
    | .ret r _ => retOffB (argvBlks sb) r
    | _ => true)

theorem strRegs_of {m : Module} {sb : BlockId} {x : MCfg} (h : regsB m sb x = true) : StrRegs m sb x := by
  unfold regsB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hf, hc⟩, hr⟩ := h
  have hfr := List.all_eq_true.mp hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro fr hm k v hv
    have h1 := hfr _ hm
    simp only [frameB, Bool.and_eq_true] at h1
    have hk : k < fr.env.size := by
      rcases Array.getElem?_eq_some_iff.mp hv with ⟨hk, _⟩; exact hk
    have h2 := List.all_eq_true.mp h1.1 k (List.mem_range.mpr hk)
    rw [hv] at h2
    simp only [regB, Bool.or_eq_true, Bool.and_eq_true] at h2
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact .inl (valOff_of h2)
    · exact .inr ⟨argvLvl_of h2, valOff_of h3⟩
  · intro fr hm v hv
    have h1 := hfr _ hm
    simp only [frameB, Bool.and_eq_true] at h1
    exact valOff_of (List.all_eq_true.mp h1.2 v hv)
  · intro e hm
    have h1 := hfr _ hm
    simp only [frameB, Bool.and_eq_true] at h1
    refine ⟨fun v hv => valOff_of (List.all_eq_true.mp h1.1 v hv), fun v hv => ?_⟩
    have h2 := h1.2
    rw [hv] at h2
    exact valOff_of h2
  · intro c st hx i v hv
    rw [hx] at hc
    have hi : i < c.args.length := by
      rcases List.getElem?_eq_some_iff.mp hv with ⟨hi, _⟩; exact hi
    have h2 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
    simp only [hv, Bool.or_eq_true, Bool.and_eq_true] at h2
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact .inl (valOff_of h2)
    · exact .inr ⟨argvArg_of h2, valOff_of h3⟩
  · intro r st hx
    rw [hx] at hr
    exact retOff_of hr

def memB (sb : BlockId) (mem : Mem) : Bool :=
  mem.contents.toList.all (fun e => decide (e.1.1 = sb + 1) || byteOffB (argvBlks sb) e.2) &&
  (argvBlks sb).all fun b => match mem.meta? b with
    | some k => !k.escaped
    | none => true

theorem strMem_of {sb : BlockId} {mem : Mem} (h : memB sb mem = true) : StrMem sb mem := by
  unfold memB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨fun b o hb => ?_, fun b hb k hk => ?_⟩
  · unfold Mem.byteAt
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?]
    cases hv : mem.contents[(b, o)]? with
    | none => simp [Byte.poison, ByteOff]
    | some v =>
      simp only [Option.getD_some]
      have hm := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hv
      have := List.all_eq_true.mp h.1 _ hm
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with h1 | h1
      · exact absurd h1 hb
      · exact byteOff_of h1
  · have := List.all_eq_true.mp h.2 b hb
    rw [hk] at this
    simpa using this

def lowB (sb : BlockId) (mem : Mem) : Bool :=
  (match mem.meta? sb with
    | some k => k.addr.toNat == argvLow
    | none => false) &&
  (List.range mem.blocks.size).all fun b => decide (b ∈ argvBlks sb) || match mem.meta? b with
    | some k => decide (k.addr.toNat + k.size ≤ argvLow)
    | none => true

theorem strLow_of {sb : BlockId} {mem : Mem} (h : lowB sb mem = true) : StrLow sb mem := by
  unfold lowB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun b k hb hk _ => ?_⟩
  · split at h1
    · rename_i k hk; exact ⟨k, hk, by simpa using h1⟩
    · cases h1
  · have hlt : b < mem.blocks.size := by
      unfold Mem.meta? at hk
      rcases Array.getElem?_eq_some_iff.mp hk with ⟨hl, _⟩; exact hl
    have := List.all_eq_true.mp h2 b (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, decide_eq_true_eq, hk] at this
    rcases this with h3 | h3
    · exact absurd h3 hb
    · exact h3

instance (sb : BlockId) (a : Addrs) : Decidable (StrAddrs sb a) := by
  unfold StrAddrs; infer_instance
instance (sb : BlockId) (mem : Mem) : Decidable (StrStack sb mem) := by
  unfold StrStack; infer_instance

def lockLB (m : Module) (sb : BlockId) (x : MCfg) : Bool :=
  regsB m sb x && memB sb x.2.mem && lowB sb x.2.mem && decide (StrAddrs sb x.2.addrs) &&
    decide (StrStack sb x.2.mem)

theorem strLockL_of {m : Module} {sb : BlockId} {x : MCfg} (h : lockLB m sb x = true) :
    StrLockL m sb x := by
  unfold lockLB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨strRegs_of h1, strMem_of h2, strLow_of h3, h4, h5⟩

/-- An operand's value, if its evaluation returns. -/
def opdVal? (o : Orc) (s : St) (ρ : Env) (op : Opd) : Option Val :=
  match (letI : Who := Who.main; (Opd.eval ρ op : M Val)).run o s with
  | .ret _ (.ok v, _) => some v
  | _ => none

theorem opdVal?_of {o : Orc} {s : St} {ρ : Env} {op : Opd} {v : Val} (h : OpdVal o s ρ op v) :
    opdVal? o s ρ op = some v := by
  obtain ⟨l, s', hr⟩ := h
  unfold opdVal?
  rw [hr]

theorem opdVal_of {o : Orc} {s : St} {ρ : Env} {op : Opd} {v : Val} (h : opdVal? o s ρ op = some v) :
    OpdVal o s ρ op v := by
  unfold opdVal? at h
  split at h
  · rename_i l v' s' hr; cases h; exact ⟨l, s', hr⟩
  · cases h

def accOffB (sb : BlockId) : Val → Bool
  | .ptr (.val r) => decide (r.blk ∉ argvBlks sb)
  | _ => false

theorem accOff_of {sb : BlockId} {v : Val} (h : accOffB sb v = true) : AccOff sb v := by
  match v, h with
  | .ptr (.val r), h => exact ⟨r, rfl, by simpa [accOffB] using h⟩

theorem accOffB_of {sb : BlockId} {v : Val} (h : AccOff sb v) : accOffB sb v = true := by
  obtain ⟨r, rfl, hr⟩ := h
  simpa [accOffB] using hr

def accInstB (m : Module) (o : Orc) (sb : BlockId) (x : MCfg) : Bool :=
  match x.1 with
  | .exec (.fn fr) _ => match headInst m fr with
    | some i => (accOpds i).all fun op => match opdVal? o x.2 fr.env op with
      | some v => accOffB sb v
      | none => true
    | none => true
  | _ => true

def accEnvB (m : Module) (sb : BlockId) (x : MCfg) : Bool :=
  match x.1 with
  | .exec (.env e) _ => match e.exit, m.decls[e.decl]?, e.args.head? with
    | none, some dc, some v => !(dc.name == "free" || dc.name == "puts") || accOffB sb v ||
        decide (v = .ptr (.val Ptr.null))
    | _, _, _ => true
  | _ => true

theorem strAcc_of {m : Module} {o : Orc} {sb : BlockId} {x : MCfg}
    (h1 : accInstB m o sb x = true) (h2 : accEnvB m sb x = true) : StrAcc m o sb x := by
  obtain ⟨xm, s⟩ := x
  refine ⟨fun fr st i hx hi op hop v hv => ?_, fun e st dc hx he hd hn v hv => ?_⟩
  · simp only at hx; subst hx
    simp only [accInstB, hi] at h1
    have := List.all_eq_true.mp h1 op hop
    rw [opdVal?_of hv] at this
    exact .inl (accOff_of this)
  · simp only at hx; subst hx
    simp only [accEnvB, he, hd, hv] at h2
    have hn' : (dc.name == "free" || dc.name == "puts") = true := by
      rcases hn with hn | hn <;> simp [hn]
    rw [hn'] at h2
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h2
    rcases h2 with h2 | h2
    · exact Or.inl (Or.inl (accOff_of h2))
    · exact Or.inr (Or.inl h2)

/-- No placement is made at `x`: not at an `alloca`, not at a `malloc` environment frame that acts
(so `StrPlace` holds vacuously). -/
def noPlaceB (m : Module) (x : MCfg) : Bool :=
  match x.1 with
  | .exec (.fn fr) _ => match headInst m fr with
    | some (.alloca ..) => false
    | _ => true
  | .exec (.env e) _ => match e.exit, m.decls[e.decl]? with
    | none, some dc => dc.name != "malloc"
    | _, _ => true
  | _ => true

theorem strPlace_of {m : Module} {o : Orc} {x : MCfg} (h : noPlaceB m x = true) : StrPlace m o x := by
  obtain ⟨xm, s⟩ := x
  refine ⟨fun fr st t cw count al sd hx hi => ?_, fun e st dc k hx he _ hd hn => ?_⟩
  · simp only at hx; subst hx
    simp [noPlaceB, hi] at h
  · simp only at hx; subst hx
    simp [noPlaceB, he, hd, hn] at h

def shapeB (m : Module) (x : MCfg) : Bool :=
  (match x.1 with
    | .exec (.env e) _ => e.exit.isSome || match m.decls[e.decl]? with
      | some dc => decide (dc.name ∈ ["puts", "putchar", "malloc", "free"])
      | none => false
    | _ => true) &&
  (match x.1 with
    | .ret (.unwind _) (_ :: _) => false
    | _ => true) &&
  (match x.1 with
    | .ret (.ret _) (.env e :: _) => e.exit.isSome
    | _ => true)

theorem strShape_of {m : Module} {x : MCfg} (h : shapeB m x = true) : StrShape m x := by
  obtain ⟨xm, s⟩ := x
  unfold shapeB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun e st hx he => ?_, fun r fr st hx => ?_, fun v e st hx => ?_⟩
  · simp only at hx; subst hx
    simp only [he, Option.isSome_none, Bool.false_or] at h1
    split at h1
    · rename_i dc hd; exact ⟨dc, hd, by simpa using h1⟩
    · cases h1
  · simp only at hx; subst hx
    cases r with
    | ret v => exact ⟨v, rfl⟩
    | unwind e => simp at h2
  · simp only at hx; subst hx
    simp only at h3
    intro he; rw [he] at h3; cases h3

/-! ## Checkers for the relation -/

/-- `n` continuing steps from `x`. -/
def nth? (m : Module) (o : Orc) : Nat → MCfg → Option MCfg
  | 0, x => some x
  | n + 1, x => match step? m o x with
    | some (_, y) => nth? m o n y
    | none => none

theorem reach_nth {m : Module} {file : String} {o : Orc} {x y : MCfg} :
    ∀ n, ReachL m 0 (argcArgsL file) o x → nth? m o n x = some y → ReachL m 0 (argcArgsL file) o y
  | 0, hx, h => by cases h; exact hx
  | n + 1, hx, h => by
    unfold nth? at h
    split at h
    · rename_i l z hz
      exact reach_nth n (.step hx (step?_eq hz)) h
    · cases h

/-- The `n`-th reached configuration of the run at `file`. -/
def at? (m : Module) (file : String) (o : Orc) (n : Nat) : Option MCfg :=
  (start? m file o).bind (nth? m o n)

theorem reach_at {m : Module} {file : String} {o : Orc} {n : Nat} {x : MCfg}
    (h : at? m file o n = some x) : ReachL m 0 (argcArgsL file) o x := by
  unfold at? at h
  cases h0 : start? m file o with
  | none => rw [h0] at h; cases h
  | some x0 => rw [h0] at h; exact reach_nth n (reach_start h0) h

/-- `MemStrEq sb` as a check: the bytes off `sb` compared both ways through the contents' lists. -/
def memStrEqB (sb : BlockId) (m m' : Mem) : Bool :=
  decide (m' = { m with blocks := m'.blocks, contents := m'.contents, mark := m'.mark }) &&
  decide (m'.blocks.size = m.blocks.size) && decide (sb + 1 < m.blocks.size) &&
  (List.range m.blocks.size).all (fun b => decide (b = sb) || decide (m'.meta? b = m.meta? b)) &&
  (match m.meta? sb, m'.meta? sb with
    | some k, some k' => decide (k' = { k with size := k'.size })
    | _, _ => false) &&
  m.contents.toList.all (fun e => decide (e.1.1 = sb) || decide (m'.contents[e.1]? = some e.2)) &&
  m'.contents.toList.all (fun e => decide (e.1.1 = sb) || decide (m.contents[e.1]? = some e.2)) &&
  decide (m'.hwm = m.hwm) &&
  (match m.blocks.back? with
    | some k => decide (m.mark ≤ k.addr.toNat ↔ m'.mark ≤ k.addr.toNat)
    | none => true)

theorem memStrEq_of {sb : BlockId} {m m' : Mem} (h : memStrEqB sb m m' = true) : MemStrEq sb m m' := by
  unfold memStrEqB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, h2, h3, fun b hb => ?_, ?_, fun key hk => ?_, h8, fun k hk => ?_⟩
  · by_cases hlt : b < m.blocks.size
    · have := List.all_eq_true.mp h4 b (List.mem_range.mpr hlt)
      simpa [hb] using this
    · have h' : ¬ b < m'.blocks.size := by rw [h2]; exact hlt
      have e1 : m.blocks[b]? = none := Array.getElem?_eq_none (Nat.not_lt.mp hlt)
      have e2 : m'.blocks[b]? = none := Array.getElem?_eq_none (Nat.not_lt.mp h')
      simp only [Mem.meta?, e1, e2]
  · split at h5
    · rename_i k k' hk hk'
      exact ⟨k, k', hk, hk', by simpa using h5⟩
    · cases h5
  · cases hv : m.contents[key]? with
    | some v =>
      have hm := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hv
      have := List.all_eq_true.mp h6 _ hm
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with h | h
      · exact absurd h hk
      · exact h
    | none =>
      cases hv' : m'.contents[key]? with
      | none => rfl
      | some v' =>
        have hm := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hv'
        have := List.all_eq_true.mp h7 _ hm
        simp only [Bool.or_eq_true, decide_eq_true_eq] at this
        rcases this with h | h
        · exact absurd h hk
        · rw [hv] at h; cases h
  · rw [hk] at h9
    simpa using h9

/-- `MCfgStrEq sb` as a check. -/
def mcfgStrEqB (sb : BlockId) (x x' : MCfg) : Bool :=
  decide (x'.1 = x.1) && decide (x'.2 = x.2.setMem x'.2.mem) && memStrEqB sb x.2.mem x'.2.mem &&
  (match x'.2.mem.meta? sb with
    | some k => decide (k.size ≤ 2 ^ 32)
    | none => false)

theorem mcfgStrEq_of {sb : BlockId} {x x' : MCfg} (h : mcfgStrEqB sb x x' = true) : MCfgStrEq sb x x' := by
  unfold mcfgStrEqB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, ⟨h2, memStrEq_of h3⟩, ?_⟩
  split at h4
  · rename_i k hk; exact ⟨k, hk, by simpa using h4⟩
  · cases h4

/-- **A related step pair, as a check**: the `n`-th configurations of the runs at `file` and
`file'` are `MCfgStrEq sb`, both step on with the same events, the results are `MCfgStrEq sb`, and
`R` holds of the `file` side's configuration and its successor. -/
def stepPairB (m : Module) (o : Orc) (sb : BlockId) (file file' : String) (n : Nat)
    (R : MCfg → MCfg → Bool) : Bool :=
  match at? m file o n, at? m file' o n with
  | some x, some x' => match step? m o x, step? m o x' with
    | some (l, y), some (l', y') => decide (l' = l) && mcfgStrEqB sb x x' && mcfgStrEqB sb y y' && R x y
    | _, _ => false
  | _, _ => false

theorem stepPair_of {m : Module} {o : Orc} {sb : BlockId} {file file' : String} {n : Nat}
    {R : MCfg → MCfg → Bool} (h : stepPairB m o sb file file' n R = true) :
    ∃ x x' y y' l, ReachL m 0 (argcArgsL file) o x ∧ ReachL m 0 (argcArgsL file') o x' ∧
      MCfgStrEq sb x x' ∧ machineT {} m o x = .ret l (.inl y) ∧
      machineT {} m o x' = .ret l (.inl y') ∧ MCfgStrEq sb y y' ∧ R x y = true := by
  unfold stepPairB at h
  split at h
  · rename_i x x' hx hx'
    split at h
    · rename_i l y l' y' hy hy'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hl, h1⟩, h2⟩, h3⟩ := h
      subst hl
      exact ⟨x, x', y, y', l', reach_at hx, reach_at hx', mcfgStrEq_of h1, step?_eq hy, step?_eq hy',
        mcfgStrEq_of h2, h3⟩
    · cases h
  · cases h

/-! ## Every reached configuration, as a check -/

/-- The lock's facts at `x` as a check: `lockLB` (L), `accInstB`/`accEnvB` (F3), `noPlaceB` (F4,
vacuously: no placement), `shapeB` (F8). -/
def factsB (m : Module) (o : Orc) (sb : BlockId) (x : MCfg) : Bool :=
  lockLB m sb x && accInstB m o sb x && accEnvB m sb x && noPlaceB m x && shapeB m x

theorem facts_of {m : Module} {o : Orc} {sb : BlockId} {x : MCfg} (h : factsB m o sb x = true) :
    StrLockFacts m o sb x := by
  unfold factsB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨strLockL_of h1, ⟨strAcc_of h2 h3, strPlace_of h4⟩, strShape_of h5⟩

theorem mem_trace {m : Module} {o : Orc} (n : Nat) (x : MCfg) : x ∈ trace m o n x := by
  cases n <;> simp [trace]

/-- The run at `file` in at most `fuel` steps is closed under steps and has the facts everywhere. -/
def onRunB (m : Module) (o : Orc) (sb : BlockId) (file : String) (fuel : Nat) : Bool :=
  match start? m file o with
  | some x0 => closedB m o (trace m o fuel x0) && (trace m o fuel x0).all (factsB m o sb)
  | none => false

theorem onRun_of {m : Module} {o : Orc} {sb : BlockId} {file : String} {fuel : Nat}
    (h : onRunB m o sb file fuel = true) :
    ∀ x, ReachL m 0 (argcArgsL file) o x → StrLockFacts m o sb x := by
  unfold onRunB at h
  split at h
  · rename_i x0 h0
    simp only [Bool.and_eq_true] at h
    intro x hx
    exact facts_of (List.all_eq_true.mp h.2 x (reach_mem h0 (mem_trace fuel x0) h.1 x hx))
  · cases h

/-! ## Failing the access field, as a check -/

/-- Some access operand of `x`'s head evaluates to a value that is neither off the `argv` blocks
nor poison. -/
def accFailB (m : Module) (o : Orc) (sb : BlockId) (x : MCfg) : Bool :=
  match x.1 with
  | .exec (.fn fr) _ => match headInst m fr with
    | some i => (accOpds i).any fun op => match opdVal? o x.2 fr.env op with
      | some v => !accOffB sb v && decide (v ≠ .ptr .poison)
      | none => false
    | none => false
  | _ => false

theorem not_strAcc_of {m : Module} {o : Orc} {sb : BlockId} {x : MCfg}
    (h : accFailB m o sb x = true) : ¬ StrAcc m o sb x := by
  intro hA
  obtain ⟨xm, s⟩ := x
  unfold accFailB at h
  simp only at h
  split at h
  · rename_i _ fr st
    split at h
    · rename_i i hi
      obtain ⟨op, hop, hv⟩ := List.any_eq_true.mp h
      split at hv
      · rename_i v hv'
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
        rcases hA.inst fr st i rfl hi op hop v (opdVal_of hv') with ha | ha
        · rw [accOffB_of ha] at hv; exact Bool.noConfusion hv.1
        · exact hv.2 ha
      · cases hv
    · cases h
  · cases h

/-- **A failing step pair, as a check**: the `n`-th configurations at `file` and `file'` are
`MCfgStrEq sb`, the `file` side fails the access field, and its step continues while the `file'`
side's step ends. -/
def failPairB (m : Module) (o : Orc) (sb : BlockId) (file file' : String) (n : Nat) : Bool :=
  match at? m file o n, at? m file' o n with
  | some x, some x' => mcfgStrEqB sb x x' && accFailB m o sb x &&
      (match machineT {} m o x, machineT {} m o x' with
        | .ret _ (.inl _), .ret _ (.inr _) => true
        | _, _ => false)
  | _, _ => false

theorem failPair_of {m : Module} {o : Orc} {sb : BlockId} {file file' : String} {n : Nat}
    (h : failPairB m o sb file file' n = true) :
    ∃ x x', ReachL m 0 (argcArgsL file) o x ∧ ReachL m 0 (argcArgsL file') o x' ∧
      MCfgStrEq sb x x' ∧ ¬ StrAcc m o sb x ∧ ¬ StepStrSim m o sb (· = x) := by
  unfold failPairB at h
  split at h
  · rename_i x x' hx hx'
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨x, x', reach_at hx, reach_at hx', mcfgStrEq_of h1, not_strAcc_of h2, fun hS => ?_⟩
    split at h3
    · rename_i l y l' r hy hr
      obtain ⟨y', hy', hrel⟩ := (hS x x' rfl (mcfgStrEq_of h1)).1 l (.inl y) hy
      rw [hr] at hy'
      cases hy'
      exact hrel
    · cases h3
  · cases h

/-! ## The program `argc_store.ll` -/

/-- `argc_store.ll`: `store i32 %argc, ptr @g; %v = load i32, ptr @g; ret i32 %v`. -/
def gM : Module := ll_file% "docs/hypotheses/argc-drop-lockex/argc_store.ll"

/-- `oracleOf6`'s shape at `argc_store.ll` (`ArgvStrSimExamples.oM`'s pattern): `initModule`'s three
answers `0` (`initTicks gM = 3`), then `argv`'s two, `argvLow` and `argvLow + 2^33`, at ticks 3 and 4. -/
def oG : Orc := ⟨fun n => if n = 3 then argvLow else if n = 4 then argvLow + 2^33 else 0, fun _ => 0⟩

/-- `initModule gM`'s state at `oG`. -/
abbrev s1G : St := Equiv.Whole.ArgvStrSimExamples.stOf
  ((letI : Who := Who.main; (IR.initModule gM : M Unit)).run oG St.init)

theorem init_gM : (letI : Who := Who.main; (IR.initModule gM : M Unit)).run oG St.init = .ret [] (.ok (), s1G) :=
  Equiv.Whole.ArgvStrSimExamples.eq_of_retOk (by decide +kernel)

/-- The string block: `sb = s1.mem.blocks.size = 4`. -/
theorem sb_gM : s1G.mem.blocks.size = 4 := by decide +kernel

/-- `x`'s head is a store to a global (here `store i32 %argc, ptr @g`). -/
def storeGlobB (m : Module) (x : MCfg) : Bool :=
  match x.1 with
  | .exec (.fn fr) _ => match headInst m fr with
    | some (.store _ _ (.const (.global _ _)) ..) => true
    | _ => false
  | _ => false

/-- **StepStrSim's reached instance**: the configuration one step into the
`"todo"` run of `argc_store.ll`, whose head is `store i32 %argc, ptr @g`, and the same machine
part on the name `"x"` (a different length) are `MCfgStrEq 4`; both steps continue with the same
events, the step writes memory, and the results are `MCfgStrEq 4`. -/
theorem stepStr_store :
    ∃ x x' y y' l, ReachL gM 0 (argcArgsL "todo") oG x ∧ ReachL gM 0 (argcArgsL "x") oG x' ∧
      MCfgStrEq s1G.mem.blocks.size x x' ∧ machineT {} gM oG x = .ret l (.inl y) ∧
      machineT {} gM oG x' = .ret l (.inl y') ∧ MCfgStrEq s1G.mem.blocks.size y y' ∧
      storeGlobB gM x = true ∧ y.2.mem ≠ x.2.mem := by
  rw [sb_gM]
  obtain ⟨x, x', y, y', l, h1, h2, h3, h4, h5, h6, h7⟩ :=
    stepPair_of (m := gM) (o := oG) (sb := 4) (file := "todo") (file' := "x") (n := 1)
      (R := fun x y => storeGlobB gM x && decide (y.2.mem ≠ x.2.mem)) (by decide +kernel)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h7
  exact ⟨x, x', y, y', l, h1, h2, h3, h4, h5, h6, h7.1, h7.2⟩

/-- **The lock's facts on the whole `"todo"` run** of `argc_store.ll` (7 configurations, a closed
list): `StrLockL`, `StrLockV` (`StrAcc`, `StrPlace`) and `StrShape` at every `ReachL` one, so at
`stepStr_store`'s `x` in particular. -/
theorem lockFacts_store :
    ∀ x, ReachL gM 0 (argcArgsL "todo") oG x → StrLockFacts gM oG s1G.mem.blocks.size x := by
  rw [sb_gM]
  exact onRun_of (fuel := 20) (by decide +kernel)

/-! ## The mutation `argc_argvstore.ll` (F3 matters) -/

/-- `argc_argvstore.ll`: `%s = load ptr, ptr %argv; %p = getelementptr i8, ptr %s, i64 4;
store i8 65, ptr %p; ret i32 0`. Outside F6 (it reads `argv`). -/
def wM : Module := ll_file% "docs/hypotheses/argc-drop-lockex/argc_argvstore.ll"

/-- `oracleOf6`'s shape at `argc_argvstore.ll`: `initTicks wM = 2`, then `argv`'s two answers. -/
def oW : Orc := ⟨fun n => if n = 2 then argvLow else if n = 3 then argvLow + 2^33 else 0, fun _ => 0⟩

/-- `initModule wM`'s state at `oW`. -/
abbrev s1W : St := Equiv.Whole.ArgvStrSimExamples.stOf
  ((letI : Who := Who.main; (IR.initModule wM : M Unit)).run oW St.init)

theorem init_wM : (letI : Who := Who.main; (IR.initModule wM : M Unit)).run oW St.init = .ret [] (.ok (), s1W) :=
  Equiv.Whole.ArgvStrSimExamples.eq_of_retOk (by decide +kernel)

/-- The string block: `sb = s1.mem.blocks.size = 3`. -/
theorem sb_wM : s1W.mem.blocks.size = 3 := by decide +kernel

/-- **F3 matters** (rule 6 for `StrAcc`): three steps into the `"todo"` run of `argc_argvstore.ll`
the head is `store i8 65, ptr %p` with `%p` at `(sb, 4)`. There `StrAcc` fails (the address is
`.val` at the string block, not poison), and so does the step's conclusion: on `"todo"` (5 bytes)
the store continues, on `"x"` (2 bytes) it ends (out of bounds), so no `StepStrSim` holds at `x`. -/
theorem not_strAcc_argvstore :
    ∃ x x', ReachL wM 0 (argcArgsL "todo") oW x ∧ ReachL wM 0 (argcArgsL "x") oW x' ∧
      MCfgStrEq s1W.mem.blocks.size x x' ∧ ¬ StrAcc wM oW s1W.mem.blocks.size x ∧
      ¬ StepStrSim wM oW s1W.mem.blocks.size (· = x) := by
  rw [sb_wM]
  exact failPair_of (n := 3) (by decide +kernel)

/-! ## F4 matters -/

/-- **F4's bound matters**: an answer `c` with `c + size ≥ argvLow` is no `PlaceAt`, whatever the
memory. -/
theorem not_placeAt_high (mem : Mem) {size align c : Nat} (h : argvLow ≤ c + size) :
    ¬ PlaceAt mem size align c :=
  fun hP => absurd hP.2 (Nat.not_lt.mpr h)

/-- An instance: `argc_store.ll`'s memory after `initModule`, a 4-byte answer at `argvLow`. -/
theorem not_placeAt_argvLow : ¬ PlaceAt s1G.mem 4 4 argvLow :=
  not_placeAt_high _ (Nat.le_add_right _ _)

end Equiv.Whole.ArgvStrEq.LockEx
