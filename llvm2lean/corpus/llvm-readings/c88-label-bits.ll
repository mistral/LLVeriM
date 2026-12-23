; A label address's bits inspected: `ptrtoint` of `blockaddress(@main, %bb)` stored to memory and
; loaded back, its low three bits added to the exit code, its `ptrtoaddr` compared with a global's,
; and the integer turned back into a pointer for `indirectbr`. llubi gives a label address a block
; of size 0 with an address of its own (`Context.cpp:42-50`), exposes and casts it as any pointer
; (`Interpreter.cpp:2665-2696`) and resolves `indirectbr` by address (`Context.cpp:1142-1150`);
; the comparison folds to false (`c88-label-bits.instcombine.ll`).
; CLANG: no
; LangRef c46feed ("Addresses of Basic Blocks"): the value "may be passed around as an opaque
; pointer sized value as long as the bits are not inspected". Ours: `unsupported` at the
; `ptrtoint` (R38): LangRef reads one way, so llubi's run documents llubi, not the verdict.
; PASSES: instcombine
@g = global i32 0
@sink = global i64 0
define i32 @main() {
entry:
  %i = ptrtoint ptr blockaddress(@main, %bb) to i64
  store i64 %i, ptr @sink, align 8
  %j = load i64, ptr @sink, align 8
  %lo = and i64 %j, 7
  %ba = ptrtoaddr ptr blockaddress(@main, %bb) to i64
  %ga = ptrtoaddr ptr @g to i64
  %e = icmp eq i64 %ba, %ga
  %ez = zext i1 %e to i64
  %x = add i64 %lo, %ez
  %t = inttoptr i64 %j to ptr
  indirectbr ptr %t, [label %bb]
bb:
  %r = trunc i64 %x to i32
  %r10 = add i32 %r, 10
  ret i32 %r10
}
