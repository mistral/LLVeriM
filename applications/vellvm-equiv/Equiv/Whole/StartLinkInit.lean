import Equiv.Whole.StartLink
import Equiv.Ops.InitModuleNoOomF4
import Equiv.Whole.WalkLibLocalsF6

/-!
# (b) The linked module's `initModule` returns `linkedInit_noOom_stmt`

The start link (`Start.link`, ../../llvm2lean/LLVM2Lean/IR/Sem/Libc/Start.lean:399-411)
returns `linkWith m main start` (Start.lean:388-393), whose globals are `linkGlobals m`
(Start.lean:295-314). On an F4 counterpart `m` (`InF4 p`, `CorrP p m`):

* every global of `m` has an initialiser (`GlobalRel`), so none is `Global.declared` (Start.lean:186):
  `linkGlobals`' map keeps each, and there is no added `FILE` object (`addedFiles`, `declaredAs`);
* the declarations are F4's built-ins (`DeclsBuiltin`: `malloc`/`free`/`puts`/`putchar`), so the
  link adds no ctype object (`Libc.ctypeTabs`, Ctype.lean:168), no `environ` (`needsEnviron`,
  `readsEnv`) and no library-state object (`Libc.libStateObjects`, LibState.lean:165);

so `lm.globals = m.globals ++ [errnoGlobal]` at most (`linkGlobals_F4`): one `i32`, 4 bytes aligned
to 4 (`errnoGlobal`, Start.lean:252-254), initialised to zero. `InitModuleNoOomF4.premises` leaves
44 bytes of slack in `PlaceOk.B` beyond `m`'s globals, so `InitModuleNoOom.initModule_ret` applies
to `lm` (`linkedInit_noOom`). The start function and the start built-ins' declarations add only
zero-size code blocks (`allocCode`, `allocFunc`), which `initModule_QT` already covers.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkInit
set_option autoImplicit false

/-- **The shape of a successful link** (Start.lean:399-411): `lm` is `linkWith m main start`. -/
theorem link_eq {m lm : Module} {sc : Bool} (h : Start.link m sc = .ok lm) :
    ∃ main start, lm = Start.linkWith m main start sc := by
  unfold Start.link at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; exact ⟨_, _, rfl⟩
        · cases h

section F4Shape
variable {m : Module}

/-- No global of `m` is `Global.declared` when each has an initialiser. -/
theorem declared_false (hI : ∀ g ∈ m.globals.toList, g.init.isSome = true) :
    ∀ g ∈ m.globals.toList, Start.Global.declared g = false := by
  intro g hg
  have h := hI g hg
  cases hc : g.init <;> simp_all [Start.Global.declared]

theorem declaredAs_nil (hI : ∀ g ∈ m.globals.toList, g.init.isSome = true)
    (p : Start.DataSym → Bool) : Start.declaredAs m p = [] := by
  unfold Start.declaredAs
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  have hg : x.1 ∈ m.globals.toList := (List.mem_zipIdx hx).2.2 ▸ List.getElem_mem _
  simp [declared_false hI _ hg]

theorem addedFiles_nil (hI : ∀ g ∈ m.globals.toList, g.init.isSome = true) :
    Start.addedFiles m = [] := by
  unfold Start.addedFiles
  rw [declaredAs_nil hI]; rfl

/-- A declaration of an F4 module is no ctype, environment or library-state built-in. -/
theorem decl_builtin (hdb : Equiv.Corr.DeclsBuiltin m) (i : Nat) (hi : i < m.decls.size) :
    ∃ f, m.decls[i].builtin? = some f ∧ (f = .malloc ∨ f = .free ∨ f = .puts ∨ f = .putchar) :=
  hdb i _ (Array.getElem?_eq_getElem hi)

theorem ctypeTabs_nil (hdb : Equiv.Corr.DeclsBuiltin m) : Libc.ctypeTabs m = [] := by
  unfold Libc.ctypeTabs
  rw [List.filter_eq_nil_iff]
  intro t _
  rw [Array.any_eq_true]
  rintro ⟨i, hi, h⟩
  obtain ⟨f, hf, hf4⟩ := decl_builtin hdb i hi
  rw [hf] at h
  rcases hf4 with rfl | rfl | rfl | rfl <;> simp at h

theorem readsEnv_false (hdb : Equiv.Corr.DeclsBuiltin m) : Start.readsEnv m = false := by
  unfold Start.readsEnv
  rw [Array.any_eq_false]
  intro i hi
  obtain ⟨f, hf, hf4⟩ := decl_builtin hdb i hi
  rw [hf]
  rcases hf4 with rfl | rfl | rfl | rfl <;> simp

theorem libStateObjects_nil (hdb : Equiv.Corr.DeclsBuiltin m) : Libc.libStateObjects m = [] := by
  have hd : ∀ op, Libc.declaresLibState m op = false := fun op => by
    unfold Libc.declaresLibState
    rw [Array.any_eq_false]
    intro i hi
    obtain ⟨f, hf, hf4⟩ := decl_builtin hdb i hi
    rw [hf]
    rcases hf4 with rfl | rfl | rfl | rfl <;> simp
  simp [Libc.libStateObjects, hd]

/-- **The linked module's globals on F4** (Start.lean:295-314): `m`'s, then the `errno` object
when the module may reach it. -/
theorem linkGlobals_F4 (hdb : Equiv.Corr.DeclsBuiltin m)
    (hI : ∀ g ∈ m.globals.toList, g.init.isSome = true) :
    Start.linkGlobals m false =
      m.globals ++ (if Start.needsErrno m then #[Start.errnoGlobal] else #[]) := by
  have hmap : ∀ F : Global → Global, (∀ g ∈ m.globals.toList, F g = g) →
      m.globals.map F = m.globals := fun F hF => by
    apply Array.ext'
    rw [Array.toList_map]
    conv => rhs; rw [← List.map_id m.globals.toList]
    exact List.map_congr_left hF
  unfold Start.linkGlobals
  simp only []
  rw [hmap _ (fun g hg => by simp [declared_false hI g hg]), addedFiles_nil hI]
  simp [ctypeTabs_nil' hdb, Start.needsEnviron, readsEnv_false hdb, libStateObjects_nil hdb]
where
  ctypeTabs_nil' (hdb : Equiv.Corr.DeclsBuiltin m) (sc : Bool) (b : Nat) :
      Libc.ctypeObjects sc m b = [] := by
    simp [Libc.ctypeObjects, ctypeTabs_nil hdb]

end F4Shape

/-- The `errno` object's initialiser evaluates, is storable and admits its value. -/
theorem errno_init : ∀ c, Start.errnoGlobal.init = some c →
    ∃ v, (haveI : Who := Who.main; (Const.eval c : M Val)) = pure v ∧
      Start.errnoGlobal.ty.storable = true ∧ Start.errnoGlobal.ty.admits v = true := by
  intro c hc
  simp only [Start.errnoGlobal, Option.some.injEq] at hc
  subst hc
  exact ⟨Val.zeroOf (.int 32), rfl, rfl, rfl⟩

theorem errno_blockAlign : Start.errnoGlobal.blockAlign = 4 := rfl

theorem errno_allocSize : Start.errnoGlobal.ty.allocSize = 4 := rfl

/-- **(b)**: the linked module's `initModule` returns at every oracle (`linkedInit_noOom_stmt`). -/
theorem linkedInit_noOom : StartLink.linkedInit_noOom_stmt := by
  intro p m lm o hp hc hl
  obtain ⟨main, start, rfl⟩ := link_eq hl
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hp
  obtain ⟨hpl, hI, hal, hB⟩ := Equiv.Ops.InitModuleNoOomF4.premises hM
    (Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 hp) (Equiv.Corr.globalsSmallD_of_inF4D hD)
  have hdb : Equiv.Corr.DeclsBuiltin m := Equiv.Corr.declsBuiltin_of_corr5 hc.1 (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp.inF5.inF6)
  -- every global of `m` has an initialiser (`GlobalRel`)
  have hsome : ∀ g ∈ m.globals.toList, g.init.isSome = true := by
    intro gl hgl
    obtain ⟨g, -, hr⟩ := Equiv.Corr.forall2_mem_right hM.globals gl hgl
    obtain ⟨-, -, -, -, -, ⟨e, c, -, hci, -⟩, -⟩ := hr
    simp [hci]
  have hg : (Start.linkWith m main start false).globals =
      m.globals ++ (if Start.needsErrno m then #[Start.errnoGlobal] else #[]) :=
    linkGlobals_F4 hdb hsome
  have hk : (Start.linkWith m main start false).kernels = [] := hM.noKernel
  have hmem : ∀ g ∈ (Start.linkWith m main start false).globals.toList,
      g ∈ m.globals.toList ∨ g = Start.errnoGlobal := by
    intro g h
    rw [hg] at h
    split at h <;> simp_all
  have hsum : Equiv.Ops.InitModuleNoOom.gsum (Start.linkWith m main start false).globals.toList ≤
      Equiv.Ops.InitModuleNoOom.gsum m.globals.toList + 4 := by
    rw [hg]
    split <;> simp [Equiv.Ops.InitModuleNoOom.gsum,
      errno_allocSize]
  refine Equiv.Ops.InitModuleNoOom.initModule_ret hk ?_ ?_ ?_ (by omega) o
  · intro g h
    rcases hmem g h with h | rfl
    · exact hpl g h
    · rfl
  · intro g h
    rcases hmem g h with h | rfl
    · exact hI g h
    · exact errno_init
  · intro g h
    rcases hmem g h with h | rfl
    · exact hal g h
    · rw [errno_blockAlign]; unfold Equiv.Ops.PlaceOk.B; omega

end Equiv.Whole.StartLinkInit
