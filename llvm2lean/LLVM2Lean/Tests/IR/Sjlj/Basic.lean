import LLVM2Lean.IR.Sjlj
import LLVM2Lean.Frontend.LLDef

/-!
# Non-local jumps: the primitives, the module the wrapper runs, transparency

The table of primitives by name; `Module.usesJumps` and `Module.forJumps` on a module that calls
`_setjmp` and `longjmp` and on one that declares only another `returns_twice` function; `classify`
on calls with and without a buffer of known location; `siteOK` on the call forms and types; and the
transparency theorems on a module that declares no primitive.
-/

namespace LLVM2Lean.Tests.IR.Sjlj

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Sjlj

/-! ## The table -/

#guard primOf "setjmp" == some (.set 0 true 96)
#guard primOf "_setjmp" == some (.set 0 true 96)
#guard primOf "__sigsetjmp" == some (.set 0 true 96)
#guard primOf "sigsetjmp" == some (.set 0 true 96)
#guard primOf "longjmp" == some (.jump 0 true 96)
#guard primOf "__longjmp_chk" == some (.jump 0 true 96)
-- TinyGo's two `setjmp` templates: an 8-byte area at offset 8 (the resume address), and v0.45.0's,
-- 16 bytes (the resume address and `rbp`). Its one jump reads the first's 8 bytes and, where its
-- block holds them, 8 bytes more.
#guard primOf tinygoSetjmp == some (.set 8 false 8)
#guard primOf tinygoSetjmpRbp == some (.set 8 false 16)
#guard primOf "tinygo_longjmp" == some (.jump 8 false 8)
#guard primOf "tinygo_longjmp" == some tinygoJump
-- The extent of the buffer a record keeps and a jump reads, from offset 0, and the words written.
#guard (primOf "setjmp").map Prim.extent == some 96
#guard (primOf tinygoSetjmp).map Prim.extent == some 16
#guard (primOf tinygoSetjmpRbp).map Prim.extent == some 24
#guard (primOf "tinygo_longjmp").map Prim.extent == some 16
#guard (primOf tinygoSetjmp).map Prim.words == some [8]
#guard (primOf tinygoSetjmpRbp).map Prim.words == some [8, 16]
#guard (primOf "setjmp").map (·.words.length) == some 12
#guard tinygoSetjmpRbp != tinygoSetjmp
-- The bytes a jump reads past its 16: none for C's, 8 for TinyGo's, where its block holds them.
#guard (primOf "longjmp").map Prim.more == some 0
#guard (primOf "tinygo_longjmp").map Prim.more == some 8
-- A record's bytes against the jump's: C's must be equal; TinyGo's are compared over the record's
-- length, so a jump of 24 bytes matches a record of the first template's 16 (bytes past its area
-- are not compared) and one of 24, never a record longer than the jump's bytes, nor a jump of C's.
private def zs (n : Nat) (b : BitVec 8 := 0) : List Byte := List.replicate n (Byte.ofBits b)
#guard readMatches true (zs 96) (zs 96)
#guard !readMatches true (zs 96) (zs 16)
#guard readMatches false (zs 16) (zs 16)
#guard readMatches false (zs 16) (zs 16 ++ zs 8 1)
#guard readMatches false (zs 24) (zs 24)
#guard !readMatches false (zs 24) (zs 16)
#guard !readMatches false (zs 16) (zs 15)
#guard !readMatches false (zs 16) (zs 16 ++ zs 8 1 ++ zs 8)
#guard !readMatches false (zs 24) (zs 16 ++ zs 8 1)
#guard !readMatches false (zs 16) (zs 96)
-- Other functions that may return twice are not primitives: they stay refused.
#guard primOf "vfork" == none
#guard primOf "getcontext" == none

/-! ## The module the wrapper runs -/

ll_def jmpLL "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare i32 @_setjmp(ptr) returns_twice
declare void @longjmp(ptr, i32) noreturn
declare i32 @save_ctx(ptr) returns_twice
define i32 @main() {
  %buf = alloca [200 x i8]
  %r = call i32 @_setjmp(ptr %buf) returns_twice
  %s = call i32 @save_ctx(ptr %buf) returns_twice
  ret i32 %r
}
"

ll_def plainLL "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare i32 @save_ctx(ptr) returns_twice
define i32 @main() {
  ret i32 0
}
"

/-- `returns_twice` at each call instruction of a module, in order. -/
def callRT (m : Module) : List Bool :=
  m.funcs.toList.flatMap fun f => f.blocks.toList.flatMap fun b =>
    b.insts.filterMap fun | .call c => some c.attrs.returnsTwice | _ => none

#guard jmpLL.usesJumps
#guard !plainLL.usesJumps
-- The attribute is dropped from the primitive's declaration and its direct call only.
#guard jmpLL.decls.toList.map (·.attrs.returnsTwice) == [true, false, true]
#guard jmpLL.forJumps.decls.toList.map (·.attrs.returnsTwice) == [false, false, true]
#guard callRT jmpLL == [true, true]
#guard callRT jmpLL.forJumps == [false, true]
-- A module that declares no primitive is its own `forJumps`.
#guard plainLL.forJumps.decls.toList.map (·.attrs.returnsTwice) == [true]

/-! ## The call's operation -/

/-- A pointer to block 7 at offset 16, with a root. -/
def bufPtr : Ptr := ⟨7, 16, [.env]⟩

#guard (classify jmpLL ⟨.decl 0, [.ptr (.val bufPtr)], [], {}⟩).isSome
#guard match classify jmpLL ⟨.decl 0, [.ptr (.val bufPtr)], [], {}⟩ with
  | some (.set l p) => l == (7, 16) && p == .set 0 true 96
  | _ => false
#guard match classify jmpLL ⟨.decl 1, [.ptr (.val bufPtr), .int 32 (.val 3)], [], {}⟩ with
  | some (.jump l v p) => l == (7, 16) && v.isSome && p == .jump 0 true 96
  | _ => false
-- A buffer without provenance has no location: the call is ordinary, and the plain semantics
-- refuses the primitive by name.
#guard (classify jmpLL ⟨.decl 0, [.ptr (.noprov 4096)], [], {}⟩).isNone
#guard (classify jmpLL ⟨.decl 0, [.ptr .poison], [], {}⟩).isNone
-- A declaration that is not a primitive, and a defined function, are ordinary.
#guard (classify jmpLL ⟨.decl 2, [.ptr (.val bufPtr)], [], {}⟩).isNone
#guard (classify jmpLL ⟨.fn 0, [.ptr (.val bufPtr)], [], {}⟩).isNone

/-! ## Where a primitive takes effect -/

/-- The caller suspended at a call of the declaration `d` at type `fty`, by `k`, `tail` or not. -/
def caller (d : DeclId) (k : RetK := .inst) (tail : Bool := false)
    (fty : FnTy := ⟨[.ptr, .int 32], .int 32, false⟩) : CallFrame :=
  .fn { fn := 0, blk := 0, pc := 1, env := {}, k, tail,
        site := { (default : Call) with callee := .external d, fty } }

#guard siteOK jmpLL (.set 0 true 96) (caller 0)
-- A `tail` call, an indirect call and a declaration without `returns_twice` give no second return.
#guard !siteOK jmpLL (.set 0 true 96) (caller 0 (tail := true))
#guard !siteOK jmpLL (.set 0 true 96) (caller 1)
#guard !siteOK jmpLL (.set 0 true 96)
  (.fn { fn := 0, blk := 0, pc := 1, env := {}, site := { (default : Call) with callee := .indirect (.const .null) } })
-- A jump takes effect at any call, but not from the environment.
#guard siteOK jmpLL (.jump 0 true 96) (caller 1)
#guard !siteOK jmpLL (.jump 0 true 96) (.env default)
-- Both returns bind the primitive's width: a `setjmp` call returning another type, and a C jump
-- whose value is not an `int`, are refused; TinyGo's `setjmp` returns `i64`.
#guard !siteOK jmpLL (.set 0 true 96) (caller 0 (fty := ⟨[.ptr], .int 64, false⟩))
#guard siteOK jmpLL (.set 8 false 8) (caller 0 (fty := ⟨[.ptr], .int 64, false⟩))
#guard !siteOK jmpLL (.set 8 false 8) (caller 0 (fty := ⟨[.ptr], .int 32, false⟩))
#guard !siteOK jmpLL (.jump 0 true 96) (caller 1 (fty := ⟨[.ptr, .int 64], .void, false⟩))
#guard siteOK jmpLL (.jump 8 false 8) (caller 1 (fty := ⟨[.ptr], .void, false⟩))

/-! ## Transparency on a module that declares no primitive -/

theorem plainLL_usesJumps : plainLL.usesJumps = false := by
  simp [Module.usesJumps, plainLL, primOf, tinygoSetjmp, tinygoSetjmpRbp, tinygoJump]

example {H : Type} [LHeap H] [Who] {W : Type} (b : Bodies H W) (c : CallTarget) :
    callBig (semJ {} plainLL b) c = Sum.inl <$> Module.call {} plainLL c :=
  callJ_eq {} plainLL_usesJumps b c

example [Who] {W : Type} (b : Bodies Mem W) (T : AATable) (c : CallTarget) (s₀ : St) :
    SafeCallJ plainLL b T c s₀ ↔ SafeCall plainLL T c s₀ :=
  safeCallJ_iff b plainLL_usesJumps c s₀ {}

-- The published claim at LLVM's bodies.
example [Who] (T : AATable) (c : CallTarget) (s₀ : St) :
    SafeCallJL plainLL T c s₀ ↔ SafeCall plainLL T c s₀ :=
  safeCallJL_iff plainLL_usesJumps c s₀ {}

end LLVM2Lean.Tests.IR.Sjlj
