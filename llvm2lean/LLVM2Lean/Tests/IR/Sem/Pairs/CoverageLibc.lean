import LLVM2Lean.Tests.IR.Sem.Pairs.Run

/-!
# UB/control pairs for the C library rules no corpus file reached

A coverage measurement of the interpreter on the differential corpus, over `Sem/Libc.lean` and
the built-ins' result check (`Sem/Env.lean`, `builtinResult`), found the UB rules below unreached:
rules llubi does not check. llubi passes a `printf` conversion specification to the host's `printf`
after checking only its characters (flags `-= #0123456789`, length modifiers `hljzt`), so it
prints what C leaves undefined, and rejects a precision or `L` (`oracle.py`: `unsupported`); it
ignores the attributes of a library declaration; and it does not implement `realloc`, `putchar`,
or the C functions `memcpy`/`memmove`/`memset`. Each pair: the UB side with the message of the
check that fires, and a control that changes only the conversion or the attribute. The rules llubi
does check are corpus files (`corpus/stage0/coverage/`: `printf_incomplete.ll`, `puts_dead.ll`,
`free_noprov.ll`).
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.CoverageLibc

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-! ## `printf` conversion specifications (C11 §7.21.6.1, `Libc.conv`, `Libc.storeCount`) -/

/-- `#` with `%d` (p6: the alternative form of other conversions is undefined); control `%-d`. -/
def altD : Pair := ⟨include_str "printf_alt_d.ub.ll", include_str "printf_alt_d.ok.ll"⟩
#guard ubWith "printf: `#` flag with %d" altD.ub
#guard verdict altD.ok == .ret 0
#guard stdout altD.ok == "5\n"

/-- `0` with `%s` (p6: zero padding is defined for the numeric conversions only); control `%-5s`. -/
def zeroS : Pair := ⟨include_str "printf_zero_s.ub.ll", include_str "printf_zero_s.ok.ll"⟩
#guard ubWith "printf: `0` flag with %s" zeroS.ub
#guard verdict zeroS.ok == .ret 0
#guard stdout zeroS.ok == "ab   \n"

/-- A precision with `%c` (p4: a precision with another conversion is undefined); control `%2c`. -/
def precC : Pair := ⟨include_str "printf_prec_c.ub.ll", include_str "printf_prec_c.ok.ll"⟩
#guard ubWith "printf: a precision with %c" precC.ub
#guard verdict precC.ok == .ret 0
#guard stdout precC.ok == " A\n"

/-- `L` with `%d` (p7: `L` applies to the floating-point conversions); control `%d`. -/
def lD : Pair := ⟨include_str "printf_L_d.ub.ll", include_str "printf_L_d.ok.ll"⟩
#guard ubWith "printf: `L` with an integer conversion" lD.ub
#guard verdict lD.ok == .ret 0

/-- `h` with `%c` (p7: only `l` applies to `%c`); control `%c`. -/
def hC : Pair := ⟨include_str "printf_h_c.ub.ll", include_str "printf_h_c.ok.ll"⟩
#guard ubWith "printf: a length modifier with %c" hC.ub
#guard verdict hC.ok == .ret 0

/-- `h` with `%s` (p7); control `%s`. -/
def hS : Pair := ⟨include_str "printf_h_s.ub.ll", include_str "printf_h_s.ok.ll"⟩
#guard ubWith "printf: a length modifier with %s" hS.ub
#guard verdict hS.ok == .ret 0

/-- `l` with `%p` of null (p7: no length modifier applies to `%p`; UB before the null pointer's
`unsupported`); control `%p` of a pointer without provenance, its address. -/
def lP : Pair := ⟨include_str "printf_l_p.ub.ll", include_str "printf_l_p.ok.ll"⟩
#guard ubWith "printf: a length modifier with %p" lP.ub
#guard verdict lP.ok == .ret 0
#guard stdout lP.ok == "0x1000\n"

/-- `h` with `%f` (p7: only `l` and `L` apply to the floating-point conversions); control `%lf`. -/
def hF : Pair := ⟨include_str "printf_h_f.ub.ll", include_str "printf_h_f.ok.ll"⟩
#guard ubWith "printf: a length modifier with a float conversion" hF.ub
#guard verdict hF.ok == .ret 0
#guard stdout hF.ok == "1.500000\n"

/-- A field width with `%n` (p8, `n`: flags, a width or a precision are undefined); control `%n`,
which stores the 2 bytes written before it. -/
def widthN : Pair := ⟨include_str "printf_width_n.ub.ll", include_str "printf_width_n.ok.ll"⟩
#guard ubWith "printf: flags, width or precision with %n" widthN.ub
#guard verdict widthN.ok == .ret 2

/-- `L` with `%n` (p7: `%n` takes `hh h l ll j z t`); control `%n`. -/
def lN : Pair := ⟨include_str "printf_L_n.ub.ll", include_str "printf_L_n.ok.ll"⟩
#guard ubWith "printf: `L` with %n" lN.ub
#guard verdict lN.ok == .ret 2

/-- An `i64` argument for `%d`, which takes an `int` (p9; allowlist rule 7 covers it in corpus
stages 3 and 4, where llubi prints the low bits); control `%ld`. -/
def wrongTy : Pair := ⟨include_str "printf_wrong_ty.ub.ll", include_str "printf_wrong_ty.ok.ll"⟩
#guard ubWith "printf: an argument does not have the type its conversion requires" wrongTy.ub
#guard verdict wrongTy.ok == .ret 0

/-! ## Claims about a built-in (`Libc.prelude`, `Libc.freeGuard`, `builtinResult`)

A built-in's behaviour is fixed, so an attribute of its declaration that the behaviour breaks is
a false claim, UB as for any callee (docs: library functions, "Attributes on built-in library
functions"). -/

/-- `malloc` declared `memory(none)`: it accesses the allocation state (`inaccessiblemem`); control
`memory(inaccessiblemem: readwrite)`. -/
def memory : Pair := ⟨include_str "libc_memory.ub.ll", include_str "libc_memory.ok.ll"⟩
#guard ubWith "@malloc: its memory(...) excludes what the library function accesses" memory.ub
#guard verdict memory.ok == .ret 0

/-- `exit` declared `willreturn`: it ends the program; control without the attribute. -/
def willreturn : Pair := ⟨include_str "libc_willreturn.ub.ll", include_str "libc_willreturn.ok.ll"⟩
#guard ubWith "@exit: willreturn, but it ends the program" willreturn.ub
#guard verdict willreturn.ok == .exit 3

/-- `puts` with a `readnone` parameter: it reads the string; control `readonly`. -/
def readnoneArg : Pair :=
  ⟨include_str "libc_readnone_arg.ub.ll", include_str "libc_readnone_arg.ok.ll"⟩
#guard ubWith "@puts: argument 0 is writeonly or readnone, which the library function breaks"
  readnoneArg.ub
#guard verdict readnoneArg.ok == .ret 0
#guard stdout readnoneArg.ok == "ab\n"

/-- `free` with a `nofree` parameter: it frees its argument; control without the attribute. -/
def nofreeArg : Pair := ⟨include_str "libc_nofree_arg.ub.ll", include_str "libc_nofree_arg.ok.ll"⟩
#guard ubWith "@free: frees its argument, but it is nofree" nofreeArg.ub
#guard verdict nofreeArg.ok == .ret 0

/-- `puts` declared `noreturn`: it returns (LangRef `noreturn`); control without the attribute. -/
def noreturn : Pair := ⟨include_str "builtin_noreturn.ub.ll", include_str "builtin_noreturn.ok.ll"⟩
#guard ubWith "@puts returned, but is noreturn" noreturn.ub
#guard verdict noreturn.ok == .ret 0

/-- `putchar` with a `returned` parameter: `putchar(321)` returns `(unsigned char)321 = 65`, not
its argument; the control's `putchar(65)` returns its argument. LangRef gives a broken `returned`
no consequence ("it is not checked or enforced when generating the callee", `LangRef
c46feed:1629-1630`), but LLVM 23.1.6 replaces the call's result by the argument, reading the
declaration's attributes too (InstCombine through `getReturnedArgOperand`): UB (it
was `unsupported`; docs: readings of LangRef, "A result other than the returned argument"), judged
in the caller after its checks of the result (`CalleeLate.retdBad`). -/
def returned : Pair := ⟨include_str "builtin_returned.ub.ll", include_str "builtin_returned.ok.ll"⟩
#guard ubWith "returned: the result is not the argument" returned.ub
#guard verdict returned.ok == .ret 65

/-! ## Objects a library function reads (`Libc.cArea`) -/

/-- The C function `memcpy` reading an `alloca` after `lifetime.end`: a library function's argument
must designate an object in its lifetime (C17 6.2.4p2, 7.1.4), although the `llvm.memcpy`
intrinsic would read poison bytes (`Mem.check` lets a read of a dead object through); the control
copies before `lifetime.end`. -/
def dead : Pair := ⟨include_str "libc_dead.ub.ll", include_str "libc_dead.ok.ll"⟩
#guard ubWith "library call: the object's lifetime has ended (C17 6.2.4p2)" dead.ub
#guard verdict dead.ok == .ret 7

/-- The C function `memcpy` with ranges one byte apart: overlapping copies are UB (C17 7.24.2.1p2;
`memmove` allows them); the control's ranges are disjoint. -/
def memcpyOverlap : Pair :=
  ⟨include_str "libc_memcpy_overlap.ub.ll", include_str "libc_memcpy_overlap.ok.ll"⟩
#guard ubWith "memcpy: the source and destination overlap (C17 7.24.2.1p2)" memcpyOverlap.ub
#guard verdict memcpyOverlap.ok == .ret 7

end LLVM2Lean.Tests.IR.Sem.Pairs.CoverageLibc
