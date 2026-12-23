import LLVM2Lean.IR.Progress.Detect
import LLVM2Lean.IR.Progress.Modular

/-!
# Small LLVM programs for the `mustprogress` tests

Modules written as `IR` syntax (what the elaborator produces for the corresponding `.ll`), so that
the kernel can compute their machine steps on a symbolic state: a step that touches neither the
byte map nor a symbolic address reduces by `rfl` for every state and oracle. Every function has
type `void ()`, no parameter and blocks that inherit nothing; the machine runs with the default
stack configuration (no budget, so pushing a frame never fails).
-/

namespace LLVM2Lean.Tests.IR.Progress

open LLVM2Lean FVM LLVM2Lean.IR
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- A block with no parameters that inherits nothing. -/
def blk (idom : Option Label) (insts : List Inst) (t : Term) : Block :=
  { idom, inherit := 0, params := [], insts, term := t }

/-- `br label %l`. -/
def br (l : Label) : Term := .br ⟨l, []⟩

/-- `void ()`. -/
def voidTy : FnTy := ⟨[], .void, false⟩

/-- `call void @f()` of a defined function. -/
def callSite (f : FnId) : Call := { callee := .defined f, fty := voidTy, args := [] }

/-- A `void ()` function with function attributes `attrs`. -/
def fnA (name : String) (attrs : FnAttrs) (blocks : Array Block) : Func :=
  { name, ty := voidTy, attrs, blocks }

/-- A `void ()` function, `mustprogress` or not. -/
def fn (name : String) (mp : Bool) (blocks : Array Block) : Func := fnA name { mustprogress := mp } blocks

/-- `ret void`. -/
def retBody : Array Block := #[blk none [] (.ret none)]

/-- `b` cannot be both. -/
theorem bool_ne {b : Bool} (h : b = false) (h' : b = true) : False := by simp_all

/-- `entry: br %h; h: br %h` — `while (1);`. -/
def spinBody : Array Block := #[blk none [] (br 1), blk (some 0) [] (br 1)]

/-- `call void @f(); ret void`. -/
def callBody (f : FnId) : Array Block := #[blk none [.call (callSite f)] (.ret none)]

/-- A call of defined function `f` with no arguments and no call-site attributes. -/
def callOf (f : FnId) : CallTarget := { code := .fn f, args := [] }

/-- A running frame of function `f` at block `b`, instruction `pc`, empty scope, waiting on call
`site` (the default when not suspended). -/
def frame (f : FnId) (b : Label) (pc : Nat) (site : Call := default) : FnFrame :=
  { fn := f, blk := b, pc, env := #[], site }

/-- The defined functions with a live activation in a configuration, innermost first: what
`St.active` holds along the runs of these tests (`initFn` pushes the callee, `popFrame` pops it; a
pending call's callee is not active yet). Entering a function iterates over `St.active`
(`enterActive`, for `norecurse`), so a call step reduces only when that list is known: the tests
start from states whose active list is the expected one. -/
def activeFns : MState CallTarget CallFrame Ret → List FnId
  | .exec (.fn fr) st => fr.fn :: stackFns st
  | .exec (.env _) st | .call _ st | .ret _ st => stackFns st
where
  stackFns (st : List CallFrame) : List FnId := st.filterMap fun
    | .fn fr => some fr.fn
    | .env _ => none

/-- The machine's step sequence for module `m` at oracles `o`. -/
abbrev stepOf (m : Module) (o : Orc) : TStep Event MCfg MEnd := SemM.machineStep (sem {} m) o

/-- Reading the state. -/
theorem run_get (o : Orc) (s : St) : (get : M St).run o s = .ret [] (.ok s, s) := rfl

/-- `discard` is a map. -/
theorem mapConst_eq {α β : Type} (b : β) (x : M α) : Functor.mapConst b x = (fun _ => b) <$> x :=
  rfl

/-- One step from `x` that emits nothing, to a state that cannot diverge silently: `x` cannot. -/
theorem not_silentDiv_of_step {m : Module} {o : Orc} {x x' : MCfg} {es : List Event}
    (h : stepOf m o x = (es, .inl x')) (h' : es = [] → ¬ (stepOf m o).SilentForever x') :
    ¬ (stepOf m o).SilentForever x := fun hs => by
  cases hs with
  | next _ x'' hs' hd =>
    rw [h] at hs'; cases hs'; exact h' rfl hd

end LLVM2Lean.Tests.IR.Progress
