; `cmpxchg` comparing with poison: in `@main` the compared operand is poison and the location holds
; 5; in `@dead` (the manual's `exchangeDead`) the location is a dead `alloca`, its value poison. The
; exit code is the success bit plus twice the value left in `@main`'s location being 9. llubi
; does not run `cmpxchg` ("Unrecognized instruction", `Interpreter.cpp:2714`). `-O2` and InstCombine
; keep both exchanges; LowerAtomic (`lower-atomic`, `Utils/LowerAtomic.cpp:44-47`) turns each into
; a load, `icmp eq`, `select` and an unconditional store, so the success bit and the value stored
; are poison, and `@dead` stores to a dead `alloca` (`c89-cmpxchg-poison.lower-atomic.ll`).
; CLANG: no
; LangRef c46feed ("'cmpxchg' Instruction"): whether a comparison with poison succeeds is not
; stated. Ours (0.2.0): `unsupported`; the reading this case supports: LowerAtomic's (success bit
; and stored value poison; a store to a dead location UB), if that pass counts.
; PASSES: instcombine lower-atomic
declare void @llvm.lifetime.end.p0(ptr)
define i32 @dead() noinline {
  %a = alloca i32, align 4
  store i32 5, ptr %a, align 4
  call void @llvm.lifetime.end.p0(ptr %a)
  %r = cmpxchg ptr %a, i32 6, i32 9 seq_cst seq_cst, align 4
  %v = extractvalue { i32, i1 } %r, 0
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32, align 4
  store i32 5, ptr %a, align 4
  %r = cmpxchg ptr %a, i32 poison, i32 9 seq_cst seq_cst, align 4
  %ok = extractvalue { i32, i1 } %r, 1
  %okz = zext i1 %ok to i32
  %m = load i32, ptr %a, align 4
  %is9 = icmp eq i32 %m, 9
  %is9z = zext i1 %is9 to i32
  %two = shl i32 %is9z, 1
  %s = add i32 %okz, %two
  %d = call i32 @dead()
  %d0 = and i32 %d, 0
  %t = add i32 %s, %d0
  ret i32 %t
}
