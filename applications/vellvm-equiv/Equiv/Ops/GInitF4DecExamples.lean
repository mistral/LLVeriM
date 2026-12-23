import Equiv.Ops.GInitF4Dec
import Equiv.Corr.Sound
import Equiv.Corr.Literal

/-!
Instances of `GInitF4Dec`.

* **Instance:** `global_struct.ll` (`@s = global {i32, i32} {i32 4, i32 8}`) and `global_vec.ll`
  (`@v = global <4 x i32> <…>`) from `data/p3d-programs/F4/`: their lowered programs are in
  F4 on `mcfg dtyp` (`InF4D`) and related by `Corr`, so `hgi_of_InF4D` gives `hgi` for them with
  no premise left.
* **Mutation:** a `ptr`-typed global initialised by `@g` (an F4 atom, `atomD4`) is rejected by
  `globalOkD` through `memTyD` alone; `ConstRel` relates `@g` only at `ptr`, which is why
  `atomD2_of_atomD4` needs the memory-type clause.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Equiv.Corr Equiv.Ops.MainEntryF4

namespace Equiv.Ops.GInitF4Examples

def structV : VProg := vellvm_prog% "data/p3d-programs/F4/global_struct.ll.v.ast"
def structM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_struct.ll"

theorem inF4D_struct : InF4D structV := by decide +kernel
theorem corr_struct : Corr structV structM := corr?_sound' (by decide +kernel)

/-- `hgi` for `global_struct.ll`, from the decider and `Corr` only. -/
theorem hgi_struct : ∀ g ∈ structV.m_globals, GInit g (GInitF4.iniOf g).1 (GInitF4.iniOf g).2 :=
  GInitF4.hgi_of_InF4D corr_struct inF4D_struct

/-- The instance is not vacuous: `global_struct.ll` has one global. -/
example : structV.m_globals.length = 1 := by decide +kernel

def vecV : VProg := vellvm_prog% "data/p3d-programs/F4/global_vec.ll.v.ast"
def vecM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_vec.ll"

theorem hgi_vec : ∀ g ∈ vecV.m_globals, GInit g (GInitF4.iniOf g).1 (GInitF4.iniOf g).2 :=
  GInitF4.hgi_of_InF4D (corr?_sound' (by decide +kernel) : Corr vecV vecM) (by decide +kernel)

example : vecV.m_globals.length = 1 := by decide +kernel

/-! ## Mutation -/

/-- `@p = global ptr @g`: an F4 atom (`atomD4 [@g]`), at type `ptr`. -/
def gPtr : global dtyp :=
  { g_ident := Name (string.ofString "p"), g_typ := DTYPE_Base DTYPE_Pointer, g_constant := false,
    g_exp := some (EXP_Ident (ID_Global (Name (string.ofString "g")))),
    g_externally_initialized := false, g_alias := false, g_annotations := [] }

example : atomD4 [Name (string.ofString "g")] (EXP_Ident (ID_Global (Name (string.ofString "g")))) = true := by
  decide +kernel

/-- F4's global clause rejects it, through `memTyD` (no `ptr` in memory before F6). -/
example : globalOkD [Name (string.ofString "g")] gPtr = false := by decide +kernel
example : memTyD gPtr.g_typ = false := rfl

/-- `@g`'s address is not an F2 atom, so `ginit_iniOf`'s side condition fails for `gPtr`: the
memory-type clause is what `atomD2_of_atomD4` uses. -/
example : atomD2 (EXP_Ident (ID_Global (Name (string.ofString "g")))) = false := rfl

/-! ## Mutation: an empty vector (`<0 x iN>` check)

`@z = global <0 x i32> zeroinitializer` is invalid IR (LangRef c46feed:5022-5023), and
`LayoutMemTy.good` needs a non-empty vector. F4's decider already excludes it: `memTyD`'s vector
clause asks for `n ≠ 0`, so `byteTy_of_memTyD` gets `0 < n` from the decider and no `TyRel` lemma
or extra premise is needed. -/

def gVec0 : global dtyp :=
  { g_ident := Name (string.ofString "z"), g_typ := DTYPE_Array true 0 (DTYPE_Base (DTYPE_I 32)),
    g_constant := false, g_exp := some EXP_Zero_initializer,
    g_externally_initialized := false, g_alias := false, g_annotations := [] }

-- `memTyD` rejects `<0 x i32>`, so `globalOkD` (and with it `InF4D`/`InF4frD`) does too.
example : memTyD gVec0.g_typ = false := by decide +kernel
example : globalOkD [] gVec0 = false := by decide +kernel
-- The non-empty `<1 x i32>` is accepted: the clause is the length, not the vector shape.
example : memTyD (DTYPE_Array true 1 (DTYPE_Base (DTYPE_I 32))) = true := by decide +kernel

end Equiv.Ops.GInitF4Examples
