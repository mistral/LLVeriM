import LLVM2Lean.IR.Spec
import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own.BuiltinConv
import LLVM2Lean.IR.Own.Concrete
import LLVM2Lean.IR.Own.WriterPair

/-!
# `__errno_location`, `strtol` and `atoi` at concrete states

The contracts of `IR/Own/BuiltinErrno.lean` and `IR/Own/BuiltinConv.lean` applied at a state of
three globals: the strings `"42"` and twenty nines, then the `errno` object holding 7, which the
state's address table names (`Addrs.errno`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
  MProp

namespace LLVM2Lean.Tests.IR.Own.BuiltinConv

/-- The tests run in the initial thread. -/
local instance : Who := Who.main

ll_def convMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

declare ptr @__errno_location() local_unnamed_addr

declare i64 @strtol(ptr noundef, ptr noundef, i32 noundef) local_unnamed_addr

declare i64 @strtoul(ptr noundef, ptr noundef, i32 noundef) local_unnamed_addr

declare i32 @atoi(ptr noundef) local_unnamed_addr
"

/-- The declarations. -/
def errnoDecl : Decl := convMod.decls[0]!
def strtolDecl : Decl := convMod.decls[1]!
def strtoulDecl : Decl := convMod.decls[2]!
def atoiDecl : Decl := convMod.decls[3]!

/-- Each is its built-in. -/
example : errnoDecl.builtin? = some .errnoLocation ∧
    strtolDecl.builtin? = some (.conv (.strtol false false .c17)) ∧
    strtoulDecl.builtin? = some (.conv (.strtol true false .c17)) ∧
    atoiDecl.builtin? = some (.conv .atoi) := by
  decide +kernel

/-- `"42"`. -/
def n42 : List (BitVec 8) := [0x34#8, 0x32#8]

/-- Twenty nines: above `ULONG_MAX`, out of range for `strtol` and `strtoul` alike. -/
def big : List (BitVec 8) := List.replicate 20 0x39#8

/-- The caller's state: `"42"`, twenty nines, then the `errno` object holding 7; no activation. -/
def sC : St :=
  { mem := globalsMem [.ints 8 (n42 ++ [0#8]), .ints 8 (big ++ [0#8]), .ints 32 [7#32]],
    addrs := { errno := some (gptr 2) } }

theorem sC_errno : ErrnoAt sC 3 := by
  have h : ((globOf sC.mem).blocks[3]?).map (·.size) = some 4 := by decide +kernel
  obtain ⟨k, hk, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, k, hk, hs⟩

/-- `__errno_location`'s contract from `sC`: the object's address. -/
example : Applies (ltripleL_call_errnoLocation (w := Who.main) (cfg := {}) (m := convMod) (d := 0)
    rfl (by decide +kernel) (site := {}) (by decide +kernel) 3 [] sC) sC := by
  concrete_applies using sC_errno

theorem sC_strtolOK : StrtolArgsOK strtolDecl (gptr 0) n42.length 3 sC :=
  ⟨⟨by decide +kernel, by decide +kernel⟩,
    DeclPtrOK.of_ptrParamOK (by decide +kernel) (by decide +kernel),
    DeclPtrOK.of_ptrParamOK (by decide +kernel) (by decide +kernel), sC_errno, rfl, rfl⟩

/-- `"42"` and the `errno` object, owned at `sC`. -/
theorem sC_own42 : own (ownBytes (gptr 0) Perm.full (n42 ++ [0#8]) ∗ ownErrno 3 7#32) sC.mem :=
  own_sep_blockPt (by decide) (fun _ h₁ h₂ => by
      have := h₁.1.symm.trans h₂.1; simp [gptr, errnoPtr] at this)
    (own_ownArr_of_holds (by decide +kernel)) (own_ownArr_of_holds (by decide +kernel))

/-- `strtol("42", NULL, 10)`'s contract from `sC`. -/
example : Applies (ltripleL_call_strtol (w := Who.main) (cfg := {}) (m := convMod) (d := 1)
    (u := false) (ll := false) (nm := .c17)
    (by decide) rfl (by decide +kernel) (site := {}) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 10#32
    (by decide) (gptr 0) Perm.full n42 (by decide) 3 7#32 [.ptr 0, .ptr 0, .int 32] sC) sC := by
  concrete_applies using sC_strtolOK, sC_own42

/-- The subjects: all of `"42"`, all twenty nines. -/
theorem scan42 : Libc.scanInt false 10 (cBytes n42) = some (false, 42, 2) := by decide
theorem scanBig : Libc.scanInt false 10 (cBytes big) = some (false, 99999999999999999999, 20) := by
  decide

/-- `strtol("42", NULL, 10)` returns 42 and leaves `errno` alone. -/
example : strtolRet false false 10 (cBytes n42) = 42#64 := by decide
example (v' : BitVec 32) : StrtolErrno false false 10 (cBytes n42) 7#32 v' ↔ v' = 7#32 := by
  simp [StrtolErrno, scan42, Libc.strtolVal]

/-- Twenty nines: `LONG_MAX` and `ERANGE` from `strtol`, `ULONG_MAX` and `ERANGE` from
`strtoul`. -/
example : strtolRet false false 10 (cBytes big) = 0x7fffffffffffffff#64 := by decide
example (v' : BitVec 32) : StrtolErrno false false 10 (cBytes big) 7#32 v' ↔ v' = 34#32 := by
  simp [StrtolErrno, scanBig, Libc.strtolVal, Libc.erange]
example : strtolRet true false 10 (cBytes big) = 0xffffffffffffffff#64 := by decide

/-- After `errno = 0`, `ERANGE` is set exactly on a range error (`StrtolErrno.erange_iff`). -/
example {v' : BitVec 32} (h : StrtolErrno false false 10 (cBytes big) 0#32 v') :
    v' = BitVec.ofNat 32 Libc.erange :=
  (h.erange_iff (by decide)).2 ⟨false, _, _, scanBig, by decide⟩

theorem sC_atoiOK : AtoiArgsOK atoiDecl (gptr 0) n42.length sC :=
  ⟨⟨by decide +kernel, by decide +kernel⟩,
    DeclPtrOK.of_ptrParamOK (by decide +kernel) (by decide +kernel)⟩

theorem sC_own42' : own (ownBytes (gptr 0) Perm.full (n42 ++ [0#8])) sC.mem :=
  own_ownArr_of_holds (by decide +kernel)

/-- `atoi("42")`'s contract from `sC`. -/
example : Applies (ltripleL_call_atoi (w := Who.main) (cfg := {}) (m := convMod) (d := 3) rfl
    (by decide +kernel) (site := {}) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (gptr 0) Perm.full n42 (by decide) (by unfold AtoiFits atoiInt; rw [scan42]; decide) [.ptr 0]
    sC) sC := by
  concrete_applies using sC_atoiOK, sC_own42'

/-- It returns 42. -/
example : atoiInt (cBytes n42) = 42 := by decide

/-- Twenty nines do not fit an `int`: `atoi` on them is UB, outside the contract. -/
example : ¬ AtoiFits (cBytes big) := by unfold AtoiFits atoiInt; rw [scanBig]; decide

end LLVM2Lean.Tests.IR.Own.BuiltinConv
