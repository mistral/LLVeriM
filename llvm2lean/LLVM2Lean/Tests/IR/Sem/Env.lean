import LLVM2Lean.Tests.IR.Sem.EndToEnd
import LLVM2Lean.IR.Sem.Exec
import LLVM2Lean.IR.Sem.EnvMarkLaws

/-!
# Tests: external calls as environment frames (`Sem/Havoc.lean`, `Sem/Callback.lean`)

Each program runs end to end (`.ll` text → elaborate → `Module.wf` → run) at a chosen
environment oracle: `envOrc l` answers the list `l` in order, then `0`. The zero oracle is the
environment that writes nothing and returns `0`.

Reading an oracle list: an environment step reads one answer per byte of each candidate block
(escaped, or a pointer argument's; live and writable-kind), whatever the attributes, in block order
(globals first, then allocas in allocation order); `0` keeps the byte, `2 * v + 1` writes the data
byte `v`, and the callee's `memory(...)` decides which answers take effect. Then one answer per
candidate heap block (none here), then one per byte of the thrown value of each caught C++
exception (none here), then the action
(`0` return, `2` exit, `3` abort, `4` silent step, `5` callback), then the action's data (the exit
status; the callback's target, an index into the exported functions in definition order). A
returned or passed integer or floating-point value reads two answers, its bits then its poison
answer (odd: poison, unless `noundef`); a pointer five (`envPtr`'s four, then the poison answer).
-/

namespace LLVM2Lean.Tests.IR.Sem.Env

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend LLVM2Lean.Tests.IR.Sem.EndToEnd

/-- The oracle whose environment answers are `l`, then `0`; internal choices are `0`. -/
def envOrc (l : List Nat) : Orc := { Orc.zero with env := fun i => l.getD i 0 }

/-- `runText` at oracle `o`. -/
def runTextAt (o : Orc) (src fname : String) (args : List Val := []) :
    Except String (Except Outcome Ret) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == fname) | throw s!"no function {fname}"
  match runAt {} m f args o with
  | .ret _ (r, _) => return r
  | .div _ => throw "diverges"

/-- The run is UB, with a message containing `needle` (the rule that fired). -/
def ubWith (needle : String) : Except String (Except Outcome Ret) → Bool
  | .ok (.error (.ub why)) => (why.splitOn needle).length > 1
  | _ => false

/-- The answer that writes the data byte `v`. -/
def wr (v : Nat) : Nat := 2 * v + 1

/-! ## Havoc reaches what the callee is given, and nothing else -/

/-- `%a` is passed to `@f`, `%b` is not: the environment may change `%a` only. -/
def argVsPrivate : String := "
declare void @f(ptr)
define i32 @main() {
  %a = alloca i32
  %b = alloca i32
  store i32 1, ptr %a
  store i32 2, ptr %b
  call void @f(ptr %a)
  %x = load i32, ptr %a
  %y = load i32, ptr %b
  %s = mul i32 %x, 100
  %r = add i32 %s, %y
  ret i32 %r
}"

-- The zero oracle: the environment writes nothing.
#guard result (runText argVsPrivate "main") == "102"
-- The four answers before the action are `%a`'s bytes: `%a` becomes 7, `%b` keeps 2.
#guard result (runTextAt (envOrc [wr 7, 0, 0, 0, 0]) argVsPrivate "main") == "702"
#guard result (runTextAt (envOrc [wr 0x34, wr 0x12, 0, 0, 0]) argVsPrivate "main") == "466002"
-- A poison byte (data 0, mask 0xFF: answer `2 * (0 + 256 * 0xFF) + 1`) makes the load poison.
#guard result (runTextAt (envOrc [2 * (256 * 0xFF) + 1, 0, 0, 0, 0]) argVsPrivate "main")
  == "other value"

/-- Globals belong to the module's symbols, so `@f` may write `@g` unless its `memory(...)`
restricts it to its arguments. -/
def globalsSrc (attrs : String) : String := s!"
@g = global i32 5
declare void @f(ptr) {attrs}
define i32 @main() \{
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  %v = load i32, ptr @g
  %w = load i32, ptr %a
  %s = mul i32 %v, 100
  %r = add i32 %s, %w
  ret i32 %r
}"

-- The candidates are `@g` (4 bytes), then `%a` (4 bytes), whatever `memory(...)` says.
-- `memory(readwrite)`: an answer for `@g` takes effect.
#guard result (runTextAt (envOrc [wr 7, 0, 0, 0, 0, 0, 0, 0, 0])
  (globalsSrc "memory(readwrite)") "main") == "701"
-- `memory(argmem: readwrite)`: the same answers; the one for `@g` has no effect.
#guard result (runTextAt (envOrc [wr 7, 0, 0, 0, 0, 0, 0, 0, 0])
  (globalsSrc "memory(argmem: readwrite)") "main") == "501"
-- An answer for `%a` takes effect under both.
#guard result (runTextAt (envOrc [0, 0, 0, 0, wr 7, 0, 0, 0, 0])
  (globalsSrc "memory(argmem: readwrite)") "main") == "507"
#guard result (runTextAt (envOrc [0, 0, 0, 0, wr 7, 0, 0, 0, 0])
  (globalsSrc "memory(readwrite)") "main") == "507"
-- `memory(read)` and `memory(none)`: no answer takes effect.
#guard result (runTextAt (envOrc [wr 7, 0, 0, 0, wr 7, 0, 0, 0, 0]) (globalsSrc "memory(read)")
  "main") == "501"
#guard result (runTextAt (envOrc [wr 7, 0, 0, 0, wr 7, 0, 0, 0, 0]) (globalsSrc "memory(none)")
  "main") == "501"

/-! ## Escape: `captures(none)`, and reachability through memory -/

/-- `%a` is passed to `@f` first; then `@g` is called without it. -/
def capturesSrc (attr : String) : String := s!"
declare void @f(ptr {attr})
declare void @g()
define i32 @main() \{
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  store i32 3, ptr %a
  call void @g()
  %v = load i32, ptr %a
  ret i32 %v
}"

-- With `captures(none)`, `@f` may write `%a` during the call (4 answers, then the action), but
-- `%a` does not escape: `@g` writes nothing (its first answer is its action).
#guard result (runTextAt (envOrc [wr 9, 0, 0, 0, 0, 0]) (capturesSrc "captures(none)") "main")
  == "3"
-- Captured, `%a` stays escaped after `@f` returns: `@g` may write it.
#guard result (runTextAt (envOrc [0, 0, 0, 0, 0, wr 7, 0, 0, 0, 0]) (capturesSrc "") "main")
  == "7"
-- `nocapture` is `captures(none)`.
#guard result (runTextAt (envOrc [wr 9, 0, 0, 0, 0, 0]) (capturesSrc "nocapture") "main") == "3"

/-- Escape is transitive: storing `%b` in the global `@p` hands it to every later external call. -/
def reachSrc (store : Bool) : String := s!"
@p = global ptr null
declare void @f()
define i32 @main() \{
  %b = alloca i32
  store i32 1, ptr %b
  {if store then "store ptr %b, ptr @p" else ""}
  call void @f()
  %v = load i32, ptr %b
  ret i32 %v
}"

-- Stored: the writable set is `@p` (8 bytes), then `%b`.
#guard result (runTextAt (envOrc ([0, 0, 0, 0, 0, 0, 0, 0] ++ [wr 7, 0, 0, 0, 0])) (reachSrc true)
  "main") == "7"
-- Not stored: only `@p`; the ninth answer is past the action.
#guard result (runTextAt (envOrc ([0, 0, 0, 0, 0, 0, 0, 0] ++ [0, wr 7])) (reachSrc false)
  "main") == "1"

/-- A pointer stored in a `captures(none)` argument's block escapes: `captures` restricts only the
argument itself. `@f` is `memory(read)`, so its answers take no effect; `@g` may then write
`%b`. -/
def storedInArg : String := "
declare void @f(ptr captures(none)) memory(read)
declare void @g()
define i32 @main() {
  %b = alloca i32
  %pp = alloca ptr
  store i32 1, ptr %b
  store ptr %b, ptr %pp
  call void @f(ptr %pp)
  call void @g()
  %v = load i32, ptr %b
  ret i32 %v
}"

-- `@f`: candidates `%b` (escaped through `%pp`) and `%pp` (an argument), 12 answers, no effect;
-- its action. `@g`: `%b` only (`%pp` has not escaped), then its action.
#guard result (runTextAt (envOrc (List.replicate 12 (wr 1) ++ [0, wr 7, 0, 0, 0, 0])) storedInArg
  "main") == "7"
-- Without the store `%b` stays private: `@f`'s candidates are `%pp` only (8 answers), `@g` has
-- none, and its first answer is its action.
#guard result (runTextAt (envOrc (List.replicate 8 (wr 1) ++ [0, 0, wr 7]))
  (storedInArg.replace "store ptr %b, ptr %pp" "") "main") == "1"

/-- The environment writes only fragments of escaped blocks and of blocks a live environment frame
holds (`Mem.envFrag`): it can hand back a pointer to the global `@g` (a module symbol), but not forge
one to the private `%b`, which no frame holds. -/
def forgeSrc : String := "
@g = global i32 9
declare void @f(ptr)
define i32 @main() {
  %b = alloca i32
  %pp = alloca ptr
  store i32 5, ptr %b
  call void @f(ptr %pp)
  %q = load ptr, ptr %pp
  %v = load i32, ptr %q
  ret i32 %v
}"

/-- The answer that writes fragment `i` of the pointer to offset `0` of block `blk`
(`Byte.ofEnv` of `2 r + 1`, `r = 8 (blk · 2⁶⁴) + i`, shifted by one). -/
def frag (blk i : Nat) : Nat := 2 * (8 * (blk * 2 ^ 64) + i) + 2

#guard Byte.ofEnv (· == 3) (frag 3 2 - 1) == .frag ⟨3, 0, []⟩ 2 0
#guard Byte.ofEnv (· == 3) (2 * (8 * (3 * 2 ^ 64 + 5) + 2) + 1) == .frag ⟨3, 5, []⟩ 2 0
#guard Byte.ofEnv (fun _ => false) (frag 3 2 - 1) == Byte.poison
#guard Byte.ofEnv (fun _ => false) (2 * (7 + 256 * 0x0F)) == .bits 7 0x0F

-- Blocks: 0 null, 1 `@g`, 2 `@main`, 3 `@f`, 4 `@main`'s block address, 5 `%b`, 6 `%pp`. The
-- writable set is `@g` (4 bytes), then `%pp` (8 bytes, captured). A pointer to `@g` written
-- into `%pp` is loaded back and dereferenced.
#guard result (runTextAt (envOrc ([0, 0, 0, 0] ++ (List.range 8).map (frag 1 ·) ++ [0])) forgeSrc
  "main") == "9"
-- The same bytes naming `%b`, which has not escaped, decode to poison: the load through the
-- result is UB.
#guard ubWith "memory access through a poison pointer"
  (runTextAt (envOrc ([0, 0, 0, 0] ++ (List.range 8).map (frag 5 ·) ++ [0])) forgeSrc "main")
-- The zero oracle leaves `%pp` uninitialised: the load through it is UB as well.
#guard ubWith "memory access through a poison pointer" (runText forgeSrc "main")

/-- `ptrtoint` captures the provenance (`LangRef c46feed:13518`): handing the integer to unknown code
lets it access the block, so the block escapes. `ptrtoaddr` captures only the address. -/
def exposeSrc (cast : String) : String := s!"
declare void @f(i64)
define i32 @main() \{
  %x = alloca i32
  store i32 1, ptr %x
  %a = {cast} ptr %x to i64
  call void @f(i64 %a)
  %v = load i32, ptr %x
  ret i32 %v
}"

-- `ptrtoint`: `%x` is a candidate (4 answers), then the action.
#guard result (runTextAt (envOrc [wr 7, 0, 0, 0, 0]) (exposeSrc "ptrtoint") "main") == "7"
-- `ptrtoaddr`: `%x` stays private, `@f` has no candidate: its first answer is its action.
#guard result (runTextAt (envOrc [0, wr 7]) (exposeSrc "ptrtoaddr") "main") == "1"

/-- `%p` is moved into a value of a byte type, which is passed to `@ext`. On byte boundaries its
fragments stay whole, so `%p` escapes as through a pointer argument. Off a byte boundary LangRef
keeps them as pointer bits, which a byte of the semantics cannot hold beside data bits:
`unsupported` (`bitinsertVal`, `bitextractVal`). An integer result keeps no pointer bits
(`bitcast`'s rule), so nothing escapes. -/
def bitsSrc (ty e : String) : String := s!"
declare void @ext({ty}) nounwind
define i32 @main() \{
  %p = alloca i32
  store i32 2, ptr %p
  %pb = bitcast ptr %p to b64
  %e = {e}
  call void @ext({ty} %e)
  %v = load i32, ptr %p
  %r = udiv i32 1, %v
  ret i32 %r
}"

-- Off a byte boundary: `unsupported`, before `@ext` runs.
#guard (result (runTextAt (envOrc [wr 0, 0, 0, 0, 0])
  (bitsSrc "b128" "bitinsert b128 poison, ptr %p, i32 4") "main")).startsWith
  "outcome LLVM2Lean.IR.Outcome.unsupported"
#guard (result (runTextAt (envOrc [wr 0, 0, 0, 0, 0])
  (bitsSrc "b32" "bitextract b32, b64 %pb, i32 4") "main")).startsWith
  "outcome LLVM2Lean.IR.Outcome.unsupported"
-- On byte boundaries the fragments are passed whole: `%p` is a candidate (4 answers, the first
-- writes 0 into its low byte), then the action: the `udiv` divides by zero.
#guard result (runTextAt (envOrc [wr 0, 0, 0, 0, 0])
  (bitsSrc "b128" "bitinsert b128 poison, ptr %p, i32 64") "main") == "ub"
-- The zero oracle writes nothing: `%p` keeps 2.
#guard result (runText (bitsSrc "b128" "bitinsert b128 poison, ptr %p, i32 64") "main") == "0"
-- An integer result: `%p` stays private, so the first answer is the action (`1`, an unwinding,
-- which `nounwind` turns into a return), and `%p` keeps 2.
#guard result (runTextAt (envOrc [wr 0, 0, 0, 0, 0])
  (bitsSrc "i32" "bitextract i32, b64 %pb, i32 4") "main") == "0"

/-! ## Actions: exit, abort, silent steps, `willreturn`, `noreturn` -/

def actSrc (attrs : String) : String := s!"
declare i32 @f() {attrs}
define i32 @main() \{
  %r = call i32 @f()
  ret i32 %r
}"

#guard result (runTextAt (envOrc [0, 42]) (actSrc "") "main") == "42"
#guard result (runTextAt (envOrc [2, 3]) (actSrc "") "main") == s!"outcome {repr (Outcome.exit 3)}"
#guard result (runTextAt (envOrc [3]) (actSrc "") "main") == s!"outcome {repr Outcome.trap}"
-- A silent step, then a return.
#guard result (runTextAt (envOrc [4, 4, 0, 42]) (actSrc "") "main") == "42"
-- `willreturn` removes exit, abort and silent steps: they become a return.
#guard result (runTextAt (envOrc [2, 3]) (actSrc "willreturn") "main") == "3"
#guard result (runTextAt (envOrc [4, 42]) (actSrc "willreturn") "main") == "42"
-- `noreturn` removes the return: it becomes an abort.
#guard result (runTextAt (envOrc [0]) (actSrc "noreturn") "main") == s!"outcome {repr Outcome.trap}"
-- `nounwind` removes unwinding; without it, an unwinding environment is not modelled.
#guard result (runTextAt (envOrc [1]) (actSrc "nounwind") "main") == "0"
#guard (match runTextAt (envOrc [1]) (actSrc "") "main" with
  | .ok (.error (.unsupported _)) => true | _ => false)

/-! ## Callbacks -/

/-- The environment may call `@inc` back (its address is passed, and every function is a module
symbol); `nocallback` forbids it. -/
def callbackSrc (attrs : String) : String := s!"
@counter = global i32 0
declare void @run(ptr) {attrs}
define void @inc() \{
  %v = load i32, ptr @counter
  %w = add i32 %v, 1
  store i32 %w, ptr @counter
  ret void
}
define i32 @main() \{
  call void @run(ptr @inc)
  %v = load i32, ptr @counter
  ret i32 %v
}"

-- Each environment step reads `@counter`'s 4 bytes first. Callback (5) to function 0 (`@inc`),
-- then the frame resumes and returns.
#guard result (runTextAt (envOrc [0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0]) (callbackSrc "") "main")
  == "1"
-- Two callbacks.
#guard result (runTextAt (envOrc [0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0])
  (callbackSrc "") "main") == "2"
-- The environment's havoc after the callback sees `@inc`'s write: it may overwrite it.
#guard result (runTextAt (envOrc [0, 0, 0, 0, 5, 0, wr 40, 0, 0, 0, 0]) (callbackSrc "") "main")
  == "40"
-- `nocallback`: the callback answer becomes a return.
#guard result (runTextAt (envOrc [0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0]) (callbackSrc "nocallback")
  "main") == "0"

/-- A callback with a pointer argument: the environment passes a pointer into an escaped block
(`c % 3 = 1`) or into fresh environment memory (`c % 3 = 2`). -/
def cbPtrSrc : String := "
@g = global i32 7
declare void @run(ptr)
define void @put(ptr %p) {
  store i32 11, ptr %p
  ret void
}
define i32 @main() {
  call void @run(ptr @put)
  %v = load i32, ptr @g
  ret i32 %v
}"

-- Blocks: 0 null, 1 `@g`, 2 `@put`, 3 `@main`, 4 `@run`, then block addresses. Step 1: `@g`'s 4
-- bytes, callback (5) to function 0 (`@put`) with the pointer `⟨1, 0⟩` (answers `1, 1, 0, 0`:
-- kind, block, offset, unused address): `@put` stores 11 into `@g`. Step 2: 4 bytes, return.
#guard result (runTextAt (envOrc [0, 0, 0, 0, 5, 0, 1, 1, 0, 0, 0, 0, 0, 0]) cbPtrSrc "main")
  == "11"
-- A fresh environment block of 4 bytes (answers `2, 4, 0, 0`: kind, size, offset, address):
-- `@put` writes it, `@g` keeps 7; step 2 then has 8 candidate bytes (`@g`, the fresh block).
#guard result (runTextAt (envOrc [0, 0, 0, 0, 5, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  cbPtrSrc "main") == "7"
-- Null (answer `0`): the store in the callback is UB, the module's.
#guard ubWith "null pointer dereference"
  (runTextAt (envOrc [0, 0, 0, 0, 5, 0, 0, 0, 0]) cbPtrSrc "main")

/-! ## Standard-library names are not environment frames

(docs: library functions, "Standard-library functions without a built-in") -/

private def decl (n : String) (ty : FnTy := ⟨[.ptr], .void, false⟩) : Decl := { name := n, ty }

#guard (decl "strcpy").isStdLib && (decl "sqrtf").isStdLib && (decl "__memcpy_chk").isStdLib
#guard (decl "pthread_create").isStdLib && (decl "__isoc99_scanf").isStdLib
#guard (decl "_ZNSt6vectorIiSaIiEE9push_backERKi").isStdLib && (decl "_ZNSolsEi").isStdLib
#guard (decl "_ZdlPvm").isStdLib && (decl "_ZnwmSt11align_val_t").isStdLib
#guard !(decl "my_callback_runner").isStdLib && !(decl "f").isStdLib
-- A word of the guard's own documentation is no library name: `@message` is the user's.
#guard !(decl "message").isStdLib && !(decl "and").isStdLib && !(decl "context").isStdLib
-- `__cxa_atexit` is exported by both C libraries: at its prototype the C++ runtime function runs
-- (`Eh.Fn.ofDecl?` comes first), at another type it is `unsupported`.
#guard (decl "__cxa_atexit").isStdLib

/-! ## The guard holds every exported name (the generated list, `IR/Syntax/StdLib/Names.lean`)

Most names below ran as environment frames when the guard was a hand-written list, each to a
`ret` where its C, POSIX, C++ or Rust precondition was violated; a few (`lgamma_r`, `atexit`) it
already held, beside the variants it missed. -/

-- glibc's large-file names (`-D_FILE_OFFSET_BITS=64`), the long tail, `*_l` and `*_r` names.
#guard (decl "fstatat64").isStdLib && (decl "readdir64").isStdLib && (decl "fcntl64").isStdLib
#guard (decl "readlinkat").isStdLib && (decl "fchown").isStdLib && (decl "gettext").isStdLib
#guard (decl "isalpha_l").isStdLib && (decl "strtod_l").isStdLib && (decl "wcwidth").isStdLib
#guard (decl "lgamma_r").isStdLib && (decl "lgammaf_r").isStdLib && (decl "lgammal_r").isStdLib
-- Calls the compiler emits: libatomic, libgcc_s, libstdc++'s ABI part, glibc's `libc_nonshared.a`.
#guard (decl "__atomic_load").isStdLib && (decl "__atomic_compare_exchange_16").isStdLib
#guard (decl "__dynamic_cast").isStdLib && (decl "__cxa_guard_acquire").isStdLib &&
  (decl "__cxa_pure_virtual").isStdLib && (decl "__divti3").isStdLib
#guard (decl "atexit").isStdLib && (decl "__stack_chk_fail_local").isStdLib
-- Mangled libraries by prefix: libmvec, libstdc++'s `__gnu_cxx`, Rust's runtime and crates.
#guard (decl "_ZGVbN2v_sin").isStdLib && (decl "_ZN9__gnu_cxx18__exchange_and_addEPVii").isStdLib
#guard (decl "__rust_dealloc").isStdLib && (decl "__rdl_alloc").isStdLib &&
  (decl "__rg_alloc").isStdLib
#guard (decl "_ZN3std2io5stdio6_print17h0123456789abcdefE").isStdLib &&
  (decl "_ZN4core9panicking5panic17h0123456789abcdefE").isStdLib
-- Rust's v0 mangling: the crate root of `std::io::stdio::_print`, of a generic and of an
-- implementation's method, against a user crate's function.
#guard StdLib.rustCrate? "_RNvNtNtCs1234_3std2io5stdio6_print" == some "std"
#guard StdLib.rustCrate? "_RINvNtCs1234_5alloc5alloc5allocpEB4_" == some "alloc"
#guard StdLib.rustCrate? "_RNvXs_NtCs4Kq_4core3fmtNtB4_9ArgumentsNtB4_7Display3fmt" == some "core"
#guard StdLib.rustCrate? "_RNvCs1234_7mycrate3foo" == some "mycrate"
#guard (decl "_RNvNtNtCs1234_3std2io5stdio6_print").isStdLib &&
  !(decl "_RNvCs1234_7mycrate3foo").isStdLib
-- The allocator shims as recent compilers mangle them: `__rustc::__rust_dealloc`.
#guard StdLib.rustCrate? "_RNvCs5WqGp7zLRnA_7___rustc14___rust_dealloc" == some "__rustc"
#guard (decl "_RNvCs5WqGp7zLRnA_7___rustc14___rust_dealloc").isStdLib
-- A trait's provided method, as v0 mangles its instances (`Y`: `<File as Read>::read_exact`), when
-- a standard crate occurs in it, the user type's own instance of one included; not a user trait's.
#guard (decl "_RNvYNtNtCs1234_3std2fs4FileNtNtCs1234_3std2io4Read10read_exact").isStdLib
#guard (decl "_RNvYNtCs1_7mycrate7MyAllocNtNtNtCs2_4core5alloc6global11GlobalAlloc7realloc").isStdLib
#guard !(decl "_RNvYNtCs1_7mycrate3FooNtCs1_7mycrate5Trait3bar").isStdLib
-- Legacy mangling: an implementation in the module of its type or trait is one qualified part.
#guard (decl "_ZN47_$LT$std..fs..File$u20$as$u20$std..io..Read$GT$4read17h0123456789abcdefE").isStdLib
#guard (decl
  "_ZN61_$LT$std..io..stdio..StdoutLock$u20$as$u20$std..io..Write$GT$9write_all17h0123456789abcdefE").isStdLib
#guard !(decl "_ZN7mycrate3foo17h0123456789abcdefE").isStdLib &&
  !(decl "_ZN45_$LT$mycrate..Foo$u20$as$u20$mycrate..Bar$GT$3baz17h0123456789abcdefE").isStdLib
-- Members of `std` with cv- or ref-qualifiers, which no prefix covers; a user class's are not.
#guard (decl "_ZNVKSt6atomicIiE4loadESt12memory_order").isStdLib &&
  (decl "_ZNKRSt7__cxx1115basic_stringbufIcSt11char_traitsIcESaIcEE3strEv").isStdLib &&
  (decl "_ZNOSt7__cxx1115basic_stringbufIcSt11char_traitsIcESaIcEE3strEv").isStdLib &&
  !(decl "_ZNK7myclass3getEv").isStdLib
-- A name with a symbol version (an `asm` label binding an older one) is read without it.
#guard (decl "memcpy@GLIBC_2.2.5").isStdLib && (decl "fstatat@GLIBC_2.4").isStdLib &&
  (decl "memcpy@@GLIBC_2.14").isStdLib && !(decl "my_function@V1").isStdLib
-- The families POSIX, C23 and glibc reserve, also for names the pinned libraries lack: POSIX.1-2024
-- and newer glibc functions.
#guard (decl "posix_spawn_file_actions_addchdir").isStdLib && (decl "sched_getattr").isStdLib &&
  (decl "pthread_gettid_np").isStdLib && (decl "stdc_leading_zeros").isStdLib &&
  (decl "__isoc23_strtol").isStdLib && (decl "lio_listio").isStdLib
-- Runtime families no dump holds: the legacy atomics, OpenMP, a sanitizer; and the fortify rule on
-- a name no library exports.
#guard (decl "__sync_fetch_and_add_16").isStdLib && (decl "__sync_val_compare_and_swap_16").isStdLib
#guard (decl "__kmpc_fork_call").isStdLib && (decl "GOMP_parallel").isStdLib &&
  (decl "omp_get_thread_num").isStdLib && (decl "__asan_report_load4").isStdLib
#guard (decl "__foo_chk").isStdLib && !StdLib.names.contains "__foo_chk"
-- C23's and BSD's names that neither library exports stay guarded (the hand list).
#guard (decl "free_aligned_sized").isStdLib && (decl "memalignment").isStdLib &&
  (decl "reallocf").isStdLib
-- The data symbols are a list of their own, not functions; a function declared under one of their
-- names is the library's object, so it is guarded too.
#guard StdLib.dataNames.contains "stdout" && StdLib.dataNames.contains "optind" &&
  StdLib.dataNames.contains "signgam" && !StdLib.names.contains "stdout"
#guard (decl "optarg").isStdLib && (decl "environ").isStdLib && (decl "stdout").isStdLib &&
  (decl "signgam").isStdLib

/-- The names the built-ins answer to (`Libc.Fn.ofName?`). -/
def builtinNames : List String :=
  ["malloc", "calloc", "realloc", "free", "_Znwm", "_Znam", "_ZdlPv", "_ZdaPv", "_ZdlPvm",
   "_ZdaPvm", "exit", "abort", "_ZSt9terminatev", "__assert_fail", "puts", "putchar", "printf",
   "memcpy", "memmove", "memset", "strlen"] ++
  LibmFn.names.flatMap (fun (n, _) => [n, n ++ "f"])

/-- The names the C++ runtime answers to or refuses (`Eh.Fn.ofName?`, `Eh.unmodelled?`). -/
def ehNames : List String :=
  ["__cxa_allocate_exception", "__cxa_free_exception", "__cxa_throw", "__cxa_rethrow",
   "__cxa_begin_catch", "__cxa_end_catch", "__cxa_get_exception_ptr", "__cxa_atexit",
   "__cxa_thread_atexit", "__cxa_thread_atexit_impl", "__cxa_finalize"]

-- Every table entry is a library name the guard holds. A misspelt entry fails here only where no
-- prefix covers it: the generator checks every table name against the dumps themselves
-- (`scripts/gen-libc-names.py`, `TABLES`). The thread library's names are checked with the
-- interpreter's tests (`LLVM2Lean/Tests/InterpCli/Proof.lean`).
#guard builtinNames.all (Libc.Fn.ofName? · |>.isSome)
#guard ehNames.all fun n => (Eh.Fn.ofName? n).isSome || (Eh.unmodelled? n).isSome
#guard (builtinNames ++ ehNames).all StdLib.isName

/-! ## `__assert_fail`: glibc's message on standard error, then `abort` (C17 7.2.1.1, the LSB) -/

/-- The reference run of `main` at oracle `o`: its outcome and the bytes of its trace's `out 2`
events. -/
def errRun (src : String) (o : Orc := Orc.zero) : Option (Except Outcome Ret × List UInt8) := do
  let m ← (elaborateText src).toOption
  let f ← m.funcs.findIdx? (·.name == "main")
  match runAt {} m f [] o with
  | .ret l (r, _) => some (r, l.flatMap fun | .out 2 bs => bs | _ => [])
  | .div _ => none

/-- `assert(x > 0)` failing in `int main(void)` at line 5 of `t.c`, as Clang lowers it on glibc:
`fn` is the function-name argument, `proto` and `attrs` the declaration's parameters and
attributes, `file` the file name's global, `line` the line argument. -/
def assertSrc (fn : String := "ptr @.fn") (proto : String := "ptr, ptr, i32, ptr")
    (attrs : String := "noreturn nounwind") (file : String := "[4 x i8] c\"t.c\\00\"")
    (line : String := "5") : String := s!"
@.str = private constant [6 x i8] c\"x > 0\\00\"
@.file = private constant {file}
@.fn = private constant [15 x i8] c\"int main(void)\\00\"
declare void @__assert_fail({proto}) {attrs}
define i32 @main() \{
  call void @__assert_fail(ptr @.str, ptr @.file, i32 {line}, {fn})
  unreachable
}"

/-- The bytes of `s`. -/
def bytesOf (s : String) : List UInt8 := s.toList.map (·.toNat.toUInt8)

/-- Whether the run of `src` at `o` traps after writing `msg` on standard error. -/
def trapsWith (src msg : String) (o : Orc := Orc.zero) : Bool :=
  match errRun src o with
  | some (.error .trap, bs) => bs == bytesOf msg
  | _ => false

/-- Whether the run of `src` is UB. -/
def assertUb (src : String) : Bool :=
  match errRun src with
  | some (.error (.ub _), _) => true
  | _ => false

#guard trapsWith (assertSrc) "t.c:5: int main(void): Assertion `x > 0' failed.\n"
-- A null function name is left out, as glibc does.
#guard trapsWith (assertSrc "ptr null") "t.c:5: Assertion `x > 0' failed.\n"
-- So is one without provenance (a run-time `inttoptr i64 0`): null too.
#guard trapsWith ((assertSrc "ptr %z").replace "define i32 @main() {\n"
  "define i32 @main() {\n  %z = inttoptr i64 0 to ptr\n") "t.c:5: Assertion `x > 0' failed.\n"
-- The line is unsigned (`%u`).
#guard trapsWith (assertSrc (line := "-1"))
  "t.c:4294967295: int main(void): Assertion `x > 0' failed.\n"
-- The write may fail like any output: an odd answer writes a prefix, here `3 / 2 = 1` byte; the
-- program aborts all the same.
#guard trapsWith (assertSrc) "t" (envOrc [3])
-- Each string is read whole: a file name without its NUL is UB.
#guard assertUb (assertSrc (file := "[3 x i8] c\"t.c\""))
-- Attributes the built-in breaks: it ends the program (`willreturn`), reads its strings
-- (`writeonly`), accesses memory and I/O (`memory(none)`).
#guard assertUb (assertSrc (attrs := "nounwind willreturn"))
#guard assertUb (assertSrc (proto := "ptr writeonly, ptr, i32, ptr"))
#guard assertUb (assertSrc (attrs := "noreturn nounwind memory(none)"))
-- At another prototype the declaration is not the built-in: a library name, `unsupported`.
#guard match runText (assertSrc "ptr @.fn, i32 0" "ptr, ptr, i32, ptr, i32") "main" with
  | .ok (.error (.unsupported _)) => true
  | _ => false

/-- `strlcpy` has no built-in semantics: `unsupported`, not an environment frame (which would
define an overflow of `%d` away). A user function of the same type is an environment frame. -/
def strcpySrc (name : String) : String := s!"
@s = private constant [8 x i8] c\"toolong\\00\"
declare ptr @{name}(ptr, ptr)
define i32 @main() \{
  %d = alloca [4 x i8]
  %r = call ptr @{name}(ptr %d, ptr @s)
  ret i32 0
}"

#guard (match runText (strcpySrc "strlcpy") "main" with
  | .ok (.error (.unsupported _)) => true | _ => false)
-- A user function returning a pointer is an environment frame: at the zero oracle it returns
-- null.
#guard result (runText (strcpySrc "my_copy") "main") == "0"
-- A built-in keeps precedence over the list: `puts` with its C prototype runs.
#guard result (runText "
@s = private constant [3 x i8] c\"hi\\00\"
declare i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr @s)
  ret i32 7
}" "main") == "7"

/-! ## The laws, on instances -/

/-- A memory with a global (block 1) and a frame owning one alloca (block 2), at the addresses the
answer `0` decodes to. -/
private def mA : Mem :=
  match Mem.empty.allocGlobal 4 4 false 0 with
  | .ok (_, m) =>
    let m : Mem := { m with frames := [{ usedAt := 0 }] }
    match m.alloca 4 4 false 0 with
    | .ok (_, m) => m
    | .error _ => m
  | .error _ => Mem.empty

/-- The alloca holds `5`. -/
private def m₀ : Mem := mA.writeBytes 2 0 [.ofBits 5, .ofBits 0, .ofBits 0, .ofBits 0]

private theorem mA_contents : mA.contents = ∅ := rfl

/-- No live activation of the module (`StG.liveModAct`): every copy that carries a root
`arg fa _ none` is one the environment may not use for good (`Ptr.revokedFor`). -/
private def noLive : Nat → Bool := fun _ => false

/-- Activation `5` is a live activation of the module (a function running with a `captures(none)`
parameter). -/
private def live5 : Nat → Bool := (· == 5)

-- The escape step escapes the global, a block the environment can name (a root), not the alloca.
#guard match m₀.envEscape noLive none [1] [] with
  | .ok m => m.isEscaped 1 && !m.isEscaped 2
  | .error _ => false
-- With every byte answer `wr 9`, an unrestricted call writes the global only.
#guard match m₀.envCall {} [] [] [] [1] [] noLive none [[wr 9, wr 9, wr 9, wr 9]] [] with
  | .ok m => m.byteAt 1 0 == .ofBits 9 && m.byteAt 2 0 == .ofBits 5
  | .error _ => false
-- Passed with `captures(none)` (an argument, not a root, which its frame `5` holds: `frags`), the
-- alloca may be written.
#guard match m₀.envCall {} [2] [] [2] [1] [2] noLive none [[0, 0, 0, 0], [wr 9, 0, 0, 0]] [] with
  | .ok m => m.byteAt 2 0 == .ofBits 9 && !m.isEscaped 2
  | .error _ => false

/-- The answer that writes fragment `0` of a pointer to offset `0` of block `b` (`Byte.ofEnv`). -/
private def fr (b : Nat) : Nat := 2 * (8 * b * 2 ^ 64) + 2

-- A live environment frame holds the alloca (`frags`, `StG.envFrags`): the havoc may store a
-- pointer to it in the global (`LangRef c46feed:3914-3932`), and the alloca does not escape.
#guard match m₀.envCall {} [] [] [2] [1] [2] noLive none [[fr 2, 0, 0, 0], [0, 0, 0, 0]] [] with
  | .ok m => (m.byteAt 1 0).fragBlk? == some 2 && !m.isEscaped 2
  | .error _ => false
-- The step's `checkEnvStep` gives that copy the frame's root (`Mem.markEnvFrags`), so the escape
-- no longer follows it: for every answer, `Mem.envCall_held_marked` below.
-- No frame holds it: the same answer writes poison, as for every block that has not escaped.
#guard match m₀.envCall {} [] [] [] [1] [2] noLive none [[fr 2, 0, 0, 0], [0, 0, 0, 0]] [] with
  | .ok m => (m.byteAt 1 0).fragBlk? == none && !m.isEscaped 2
  | .error _ => false

/-- The global holds a fragment of a pointer to the alloca that carries the root of activation
`5`'s argument `0`, which does not capture provenance. -/
private def mF : Mem := m₀.writeBytes 1 0 [.frag ⟨2, 0, [.arg 5 0 .none]⟩ 0 0]

-- The escape closure does not follow it when `5` is no live activation of the module: an
-- environment frame, live or ended, or a module function with a `captures(none)` parameter that
-- has returned. The environment may not use that copy for good (`LangRef c46feed:3914-3917`).
#guard match mF.envEscape noLive none [1] [] with
  | .ok m => m.isEscaped 1 && !m.isEscaped 2
  | .error _ => false
-- It follows it while `5` is a live activation of the module: the environment may use the copy
-- until `5` returns, and the escape over-approximates that as for good.
#guard match mF.envEscape live5 none [1] [] with
  | .ok m => m.isEscaped 2
  | .error _ => false

-- The next step, after `5` ended (UB to defined): the alloca did not escape, so it is no havoc
-- candidate and keeps its `5` whatever the answers. Had the closure followed the fragment, the
-- alloca would have escaped for good, and the same answers would write `9` into it.
#guard match mF.envCall {} [] [] [] [1] [] noLive none [[0, 0, 0, 0], [wr 9, 0, 0, 0]] [] with
  | .ok m => m.byteAt 2 0 == .ofBits 5 && !m.isEscaped 2
  | .error _ => false
#guard match mF.envCall {} [] [] [] [1] [] live5 none [[0, 0, 0, 0], [wr 9, 0, 0, 0]] [] with
  | .ok m => m.byteAt 2 0 == .ofBits 9 && m.isEscaped 2
  | .error _ => false

-- Which roots stop the escape (`Ptr.revokedFor`). A `captures(read_provenance)` root does not: the
-- environment may still read through the copy after the return (`LangRef c46feed:3910-3911`).
-- Nor does a root whose parameter captures provenance (`all`), nor an unrooted copy.
#guard (Byte.frag ⟨2, 0, [.arg 5 0 .read]⟩ 0 0).reachBlk? noLive == some 2
#guard (Byte.frag ⟨2, 0, [.arg 5 0 .all]⟩ 0 0).reachBlk? noLive == some 2
#guard (Byte.frag ⟨2, 0, []⟩ 0 0).reachBlk? noLive == some 2
-- One revoking root among others suffices.
#guard (Byte.frag ⟨2, 0, [.arg 4 0 .none, .arg 5 1 .none]⟩ 0 0).reachBlk? live5 == none
-- A fragment into the null block reaches no block, with or without a root (a null argument under
-- `captures(none)` or `captures(address_is_null)` that has a root), live or not.
#guard (Byte.frag ⟨0, 0, []⟩ 0 0).reachBlk? (fun _ => true) == none
#guard (Byte.frag ⟨0, 0, [.arg 5 0 .none]⟩ 0 0).reachBlk? live5 == none
#guard match (m₀.writeBytes 1 0 [.frag ⟨0, 0, [.arg 5 0 .none]⟩ 0 0]).envEscape live5 none [1] []
    with
  | .ok m => !m.isEscaped 0
  | .error _ => false

/-- The law behind it: a copy of a `captures(none)` parameter's pointer is not followed once its
activation is no live activation of the module. -/
example (j : Fin 8) (as : AddrSpace) :
    (Byte.frag ⟨2, 0, [.arg 5 0 .none]⟩ j as).reachBlk? noLive = none :=
  Byte.reachBlk?_frag_revoked (Ptr.revokedFor_of_mem (List.mem_singleton_self _) rfl)

private theorem m₀_module : ∀ k, m₀.meta? 2 = some k → k.moduleLevel = false := by
  intro k hk
  have h : (m₀.meta? 2).map BlockMeta.moduleLevel = some false := rfl
  rw [hk] at h
  exact Option.some.inj h

private theorem m₀_unreferenced : ∀ c o, (m₀.byteAt c o).fragBlk? ≠ some 2 := by
  intro c o hd
  rcases Mem.fragBlk?_writeBytes hd with ⟨x, hx, hxd⟩ | hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [Byte.fragBlk?] at hxd
  · simp [Mem.byteAt, mA_contents, Byte.poison, Byte.fragBlk?] at hd

/-- On the real `Mem`: the alloca is not given to an unrestricted external call, and keeps `5` for
every environment answer. -/
example (ans : List (List Nat)) (fs : List Nat) (m' : Mem)
    (h : m₀.envCall {} [] [] [] [1] [] noLive none ans fs = .ok m') :
    ∀ o, m'.byteAt 2 o = m₀.byteAt 2 o :=
  ((Mem.envCall_unreferenced rfl m₀_module m₀_unreferenced (by simp) (by simp) h).2.2.2 (by simp)
    (by simp)).1

/-- Passed with `captures(none)` to a call whose frame `5` holds it (`frags`, `StG.envFrags`), the
alloca stays unescaped for every answer, and each copy of its address the escape would follow is
one the step wrote (`Mem.envCall_held`): the copies `Mem.markEnvFrags` gives the frame's root. -/
example (ans : List (List Nat)) (fs : List Nat) (m₁ : Mem)
    (h : m₀.envCall {} [2] [] [2] [1] [2] noLive none ans fs = .ok m₁) :
    m₁.isEscaped 2 = false ∧
      ∀ c o, (m₁.byteAt c o).reachBlk? noLive = some 2 → m₁.byteAt c o ≠ m₀.byteAt c o := by
  obtain ⟨he, -, hc⟩ := Mem.envCall_held rfl m₀_module
    (fun c o hd => m₀_unreferenced c o (Byte.fragBlk?_of_reachBlk? hd)) (by simp) h
  exact ⟨he, fun c o hd => (hc c o hd).1⟩

/-- A live environment frame holds the alloca (`frags`): for every answer, each copy of its address
the escape would follow after the step gets, from `checkEnvStep`'s marks (`Mem.markEnvFrags`, here
frame `5` holding the alloca as its argument `0`), the frame's root, so the escape no longer follows
it (`Byte.reachBlk?`): a frame is never a live activation of the module (`StG.liveModAct`).
`Mem.envCall_held_marked`. -/
example (ans : List (List Nat)) (fs : List Nat) (m₁ : Mem)
    (h : m₀.envCall {} [] [] [2] [1] [2] noLive none ans fs = .ok m₁) {c : BlockId} {k : BlockMeta}
    {o : Nat} (hk : m₀.meta? c = some k) (ho : o < k.size)
    (hcb : (m₁.byteAt c o).reachBlk? noLive = some 2) :
    ((Mem.markEnvFrags m₀ m₁ fun c => if c == 2 then [.arg 5 0 .none] else []).byteAt c o).reachBlk?
      noLive = none := by
  obtain ⟨x, j, hx⟩ := Mem.envCall_held_marked rfl m₀_module
    (fun c o hd => m₀_unreferenced c o (Byte.fragBlk?_of_reachBlk? hd)) (by simp) h
    (tagsOf := fun c => if c == 2 then [.arg 5 0 .none] else []) (by simp) hk ho hcb
  rw [hx]
  exact Byte.reachBlk?_frag_revoked (Ptr.revokedFor_of_mem (fa := 5) (i := 0) (by simp) rfl)

private theorem mF_module : ∀ k, mF.meta? 2 = some k → k.moduleLevel = false := by
  intro k hk
  have h : (mF.meta? 2).map BlockMeta.moduleLevel = some false := rfl
  rw [hk] at h
  exact Option.some.inj h

private theorem mF_rooted : ∀ c o, (mF.byteAt c o).reachBlk? noLive ≠ some 2 := by
  intro c o hd
  simp only [mF, Mem.byteAt_writeBytes] at hd
  split at hd
  · rename_i h
    have h0 : o - 0 = 0 := by simp at h; omega
    simp [h0, Byte.reachBlk?, Ptr.revokedFor, noLive] at hd
  · exact m₀_unreferenced c o (Byte.fragBlk?_of_reachBlk? hd)

/-- After `5` returned, the global holds a copy of the alloca's address with `5`'s root (`mF`),
whether `5` was an environment frame that held the alloca or a module function that stored its
`captures(none)` parameter there: a second call not given the alloca keeps its bytes for every
answer (`Mem.envCall_unreachable`). While `5` runs the escape follows the copy (`mF`'s guards
above). -/
example (ans : List (List Nat)) (fs : List Nat) (m₂ : Mem)
    (h : mF.envCall {} [] [] [] [1] [] noLive none ans fs = .ok m₂) :
    ∀ o, m₂.byteAt 2 o = mF.byteAt 2 o :=
  ((Mem.envCall_unreachable rfl mF_module mF_rooted (by simp) (by simp) h).2.2.2 (by simp)
    (by simp)).1

/-- `memory(argmem: readwrite)`. -/
private def argmemOnly : FnAttrs :=
  { mem := { argmem := Access.readwrite, other := Access.none, inaccessiblemem := Access.none,
             errnomem := Access.none } }

/-- Under `memory(argmem: readwrite)`, a block that is not an argument keeps its bytes, escaped or
not (here the global). -/
example (ans : List (List Nat)) (fs : List Nat) (m' : Mem)
    (h : m₀.envCall argmemOnly [2] [] [] [2] [2] noLive none ans fs = .ok m') :
    ∀ o, m'.byteAt 1 o = m₀.byteAt 1 o :=
  Mem.envCall_argmem rfl (by simp) h

-- The action decoder on instances.
#guard FnAttrs.envDecode {} true 5 == .callback
#guard FnAttrs.envDecode { nocallback := true } true 5 == .ret
#guard FnAttrs.envDecode {} false 5 == .ret
#guard FnAttrs.envDecode { noreturn := true } true 0 == .abort
#guard FnAttrs.envDecode { noreturn := true, willreturn := true, nounwind := true } true 0 == .none
example : FnAttrs.envDecode { willreturn := true } true 4 ≠ .spin :=
  (FnAttrs.envDecode_willreturn rfl _ _).2.2

/-! ## Results and callback arguments may be poison, unless `noundef` (environment-1) -/

/-- An external result that decides a branch; `decl` and `call` are return attributes. -/
def poisonRetSrc (decl call : String) : String := s!"
declare {decl} i32 @get() nounwind
define i32 @main() \{
  %r = call {call} i32 @get()
  %c = icmp ne i32 %r, 0
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}"

-- Answers: the action, the value, the poison answer.
#guard result (runTextAt (envOrc [0, 5, 0]) (poisonRetSrc "" "") "main") == "1"
#guard result (runTextAt (envOrc [0, 0, 0]) (poisonRetSrc "" "") "main") == "2"
-- A poison result reaches the branch: UB.
#guard ubWith "br on poison" (runTextAt (envOrc [0, 5, 1]) (poisonRetSrc "" "") "main")
-- A `noundef` declaration never returns poison: the same answers give a value.
#guard result (runTextAt (envOrc [0, 5, 1]) (poisonRetSrc "noundef" "") "main") == "1"
-- A `noundef` call site is the module's claim: a poison result is UB at the call.
#guard ubWith "call result violates noundef"
  (runTextAt (envOrc [0, 5, 1]) (poisonRetSrc "" "noundef") "main")
-- A declared `range ... noundef` result stays in range (`15` decodes to the lower bound `0`);
-- without `noundef`, out of range is poison.
#guard result (runTextAt (envOrc [0, 15, 0]) (poisonRetSrc "noundef range(i32 0, 10)" "") "main")
  == "2"
#guard ubWith "br on poison"
  (runTextAt (envOrc [0, 15, 0]) (poisonRetSrc "range(i32 0, 10)" "") "main")
#guard result (runTextAt (envOrc [0, 5, 0]) (poisonRetSrc "range(i32 0, 10)" "") "main") == "1"

/-- A callback whose integer argument decides a branch. -/
def cbIntSrc (attr : String) : String := s!"
declare void @run()
define void @cb(i32 {attr} %x) \{
  %c = icmp ne i32 %x, 0
  br i1 %c, label %a, label %b
a:
  ret void
b:
  ret void
}
define i32 @main() \{
  call void @run()
  ret i32 0
}"

-- Callback (5) to `@cb` (0) with `7`, poison answer odd: poison without `noundef`.
#guard ubWith "br on poison" (runTextAt (envOrc [5, 0, 7, 1]) (cbIntSrc "") "main")
#guard result (runTextAt (envOrc [5, 0, 7, 1]) (cbIntSrc "noundef") "main") == "0"
#guard result (runTextAt (envOrc [5, 0, 7, 0]) (cbIntSrc "") "main") == "0"

/-! ## Callback arguments respect the callee's contract (environment-6) -/

/-- A C++ method: `this` is `noundef nonnull align 4 dereferenceable(4)`. -/
def methSrc : String := "
declare void @run()
define void @m(ptr noundef nonnull align 4 dereferenceable(4) %this) {
  store i32 3, ptr %this
  ret void
}
define i32 @main() {
  call void @run()
  ret i32 0
}"

-- A null pointer answer would be the environment's own UB: it passes a fresh block instead.
#guard result (runTextAt (envOrc [5, 0, 0, 0, 0, 0, 0]) methSrc "main") == "0"
-- The same without the attributes: the store through null is the module's UB.
#guard ubWith "null pointer dereference" (runTextAt (envOrc [5, 0, 0, 0, 0, 0, 0])
  (methSrc.replace "noundef nonnull align 4 dereferenceable(4) " "") "main")
-- An active `norecurse` `main` (a C++ `main`) is not a callback target (`cxxMainCut`, the named
-- assumption `cxx-main-not-called`): answer `1`, which without the cut would pick `@main` and
-- close a `norecurse` cycle (UB, `callbackNorecWhy`), picks among the other targets, `@m` alone.
#guard result (runTextAt (envOrc [5, 1, 0, 0, 0, 0, 0])
    (methSrc.replace "define i32 @main() {" "define i32 @main() norecurse {") "main") == "0"

/-! ## `nocallback` (LangRef gives it no effect on definitions) -/

-- `main` is `nocallback`: on a defined function the attribute has no effect, the callback runs.
#guard result (runTextAt (envOrc [5, 0, 0, 0, 0, 0, 0])
  (methSrc.replace "define i32 @main() {" "define i32 @main() nocallback {") "main") == "0"
-- The declaration's `nocallback` removes the choice instead: a return.
#guard result (runTextAt (envOrc [5, 0, 0, 0, 0, 0, 0])
  (methSrc.replace "declare void @run()" "declare void @run() nocallback") "main") == "0"

/-! ## Environment frees (environment-9) -/

def freeSrc (attrs : String) : String := s!"
declare ptr @malloc(i64)
declare void @f(ptr) {attrs}
define i32 @main() \{
  %p = call ptr @malloc(i64 1)
  store i8 7, ptr %p
  call void @f(ptr %p)
  %v = load i8, ptr %p
  %r = zext i8 %v to i32
  ret i32 %r
}"

-- One byte answer, one free answer, the action: the environment frees `%p`.
#guard ubWith "use after free" (runTextAt (envOrc [0, 1, 0]) (freeSrc "") "main")
#guard result (runTextAt (envOrc [0, 0, 0]) (freeSrc "") "main") == "7"
-- `nofree` and a read-only `memory(...)` remove the free.
#guard result (runTextAt (envOrc [0, 1, 0]) (freeSrc "nofree") "main") == "7"
#guard result (runTextAt (envOrc [0, 1, 0]) (freeSrc "memory(argmem: read)") "main") == "7"
-- `noreturn willreturn nounwind` leaves no action: every run is UB.
#guard ubWith "noreturn, willreturn and nounwind"
  (runText (actSrc "noreturn willreturn nounwind") "main")

/-! ## Caught C++ exceptions are reachable by the environment (environment-7) -/

/-- `int f() { try { throw 5; } catch (int& x) { handle(ARG); return 10 / x; } }` -/
def caughtSrc (arg : String) : String := s!"
@_ZTIi = external constant ptr
declare void @handle({if arg.isEmpty then "" else "ptr"}) nounwind
define i32 @f() personality ptr @__gxx_personality_v0 \{
  %1 = call ptr @__cxa_allocate_exception(i64 4)
  store i32 5, ptr %1, align 16
  invoke void @__cxa_throw(ptr %1, ptr @_ZTIi, ptr null)
          to label %u unwind label %lp
lp:
  %3 = landingpad \{ ptr, i32 }
          catch ptr @_ZTIi
  %4 = extractvalue \{ ptr, i32 } %3, 0
  %10 = call ptr @__cxa_begin_catch(ptr %4)
  call void @handle({arg})
  %11 = load i32, ptr %10, align 4
  %d = sdiv i32 10, %11
  call void @__cxa_end_catch()
  ret i32 %d
u:
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
"

/-- The answers of `caughtSrc`: the declared `@_ZTIi`'s 8 bytes, read at initialisation, then
`as`. -/
def caughtOrc (as : List Nat) : Orc := envOrc (List.replicate 8 0 ++ as)

-- The thrown value's 4 bytes (never the header) are answers of `@handle`'s step: zeroing them
-- makes the division UB, whether or not the exception's address is passed.
#guard ubWith "sdiv: divisor may be zero"
  (runTextAt (caughtOrc [wr 0, wr 0, wr 0, wr 0, 0]) (caughtSrc "") "f")
#guard result (runTextAt (caughtOrc [0, 0, 0, 0, 0]) (caughtSrc "") "f") == "2"
#guard ubWith "sdiv: divisor may be zero"
  (runTextAt (caughtOrc [wr 0, wr 0, wr 0, wr 0, 0]) (caughtSrc "ptr %10") "f")
#guard result (runTextAt (caughtOrc [wr 1, 0, 0, 0, 0]) (caughtSrc "ptr %10") "f") == "10"
-- Under `memory(none)` the answers take no effect.
#guard result (runTextAt (caughtOrc [wr 0, wr 0, wr 0, wr 0, 0])
  ((caughtSrc "").replace ") nounwind" ") nounwind memory(none)") "f") == "2"

/-! ## Effect-free external calls emit no event (progress-3) -/

/-- `while (!check(0)) {}` in a `mustprogress` function, `check` declared with `attrs`. -/
def pureLoop (attrs : String) : String := s!"
declare i32 @check(i32) nounwind willreturn {attrs}
define i32 @main() mustprogress \{
entry:
  br label %h
h:
  %r = call i32 @check(i32 0)
  %c = icmp ne i32 %r, 0
  br i1 %c, label %done, label %h
done:
  ret i32 0
}"

/-- The events of a fuelled run of `main` at the zero oracle, and whether it ran out of fuel. -/
def loopEvents (src : String) (fuel : Nat := 200) : Option (Bool × List Event) := do
  let m ← (elaborateText src).toOption
  let f ← m.funcs.findIdx? (·.name == "main")
  match (Exec.run {} m (Exec.callSetup m f []) Orc.zero (fun () _ _ => ()) fuel ()).1 with
  | .outOfFuel evs _ => some (true, evs.toList)
  | .done evs _ => some (false, evs.toList)
  | .stuck _ => none

-- `memory(none)` and `memory(read)`: the loop is silent, so it owes progress it never makes
-- (`mustprogress` UB, the reference semantics' `MPViol`); with writes, every call is an event.
#guard loopEvents (pureLoop "memory(none)") == some (true, [])
#guard loopEvents (pureLoop "memory(read)") == some (true, [])
#guard (loopEvents (pureLoop "")).map (fun (t, l) => t && !l.isEmpty) == some true
#guard (loopEvents (pureLoop "memory(inaccessiblemem: readwrite)")).map
  (fun (t, l) => t && !l.isEmpty) == some true

/-! ## More standard-library families are not environment frames (environment-3) -/

#guard (decl "strlcpy").isStdLib && (decl "strlcat").isStdLib && (decl "wcsnlen").isStdLib
#guard (decl "swab").isStdLib && (decl "getentropy").isStdLib && (decl "arc4random_buf").isStdLib
#guard (decl "free_sized").isStdLib && (decl "memset_explicit").isStdLib &&
  (decl "strfromd").isStdLib && (decl "stdc_leading_zeros").isStdLib
#guard (decl "regcomp").isStdLib && (decl "iconv").isStdLib && (decl "wordexp").isStdLib
#guard (decl "makecontext").isStdLib && (decl "swapcontext").isStdLib && (decl "syscall").isStdLib
#guard (decl "on_exit").isStdLib && (decl "getpwnam_r").isStdLib && (decl "mkstemp").isStdLib
#guard (match runText (strcpySrc "strlcpy") "main" with
  | .ok (.error (.unsupported _)) => true | _ => false)

/-! ## `sret` is checked at the call (environment-4): a 4-byte slot for a 64-byte struct is UB -/

#guard (match runText "
%struct.Big = type { [8 x i64] }
declare void @make_big(ptr sret(%struct.Big) align 8)
define i32 @main() {
  %p = alloca i32
  call void @make_big(ptr sret(%struct.Big) align 8 %p)
  ret i32 0
}" "main" with
  | .ok (.error (.ub _)) => true | _ => false)

/-! ## More coverage (environment-9) -/

-- `errnomem: write` alone: `errno` has no block of its own, and which escaped block holds it is not
-- modelled, so a write of one is `unsupported` (`errnoOnlyBlocks`; it was a write of `@G`).
#guard (match runTextAt (envOrc [wr 7, 0, 0, 0, 0, 0, 0, 0, 0])
    (globalsSrc "memory(errnomem: write)") "main" with
  | .ok (.error (.unsupported what)) => (what.splitOn "may write only errno").length > 1
  | _ => false)
-- A `readonly` argument is not an argument block for `argmem`: the answer for `%a` has no effect.
#guard result (runTextAt (envOrc [wr 7, 0, 0, 0, 0])
  ((argVsPrivate.replace "declare void @f(ptr)" "declare void @f(ptr readonly) memory(argmem: readwrite)")) "main") == "102"

/-- A callback that frees its pointer argument with `free`. -/
def cbFreeSrc : String := "
declare void @run()
declare void @free(ptr)
define void @cb(ptr %p) {
  call void @free(ptr %p)
  ret void
}
define i32 @main() {
  call void @run()
  ret i32 0
}"

-- A fresh environment `malloc` block (kind 2: `c = 2 + 3 · 2`) may be freed by the module; a
-- fresh static block (kind 0: `c = 2`) may not.
#guard result (runTextAt (envOrc [5, 0, 8, 4, 0, 0, 0]) cbFreeSrc "main") == "0"
#guard ubWith "free of memory not allocated by this allocator family"
  (runTextAt (envOrc [5, 0, 2, 4, 0, 0, 0]) cbFreeSrc "main")

/-! ## The active functions' limits bind the environment -/

/-- `main` allocates, then `@g` (attributes `attrs`) hands the block to the environment. -/
def limitSrc (attrs : String) : String := s!"
declare ptr @malloc(i64)
declare void @f(ptr)
define void @g(ptr %p) {attrs} \{
  call void @f(ptr %p)
  ret void
}
define i32 @main() \{
  %p = call ptr @malloc(i64 1)
  call void @g(ptr %p)
  ret i32 0
}"

/-- The run is `unsupported`, with a message containing `needle`. -/
def unsupWith (needle : String) : Except String (Except Outcome Ret) → Bool
  | .ok (.error (.unsupported why)) => (why.splitOn needle).length > 1
  | _ => false

-- One byte answer, one free answer, the action. Under `nofree` the environment's free of a block
-- that existed before `@g` began is UB: LangRef gives breaking a function's `nofree` no
-- consequence, but LLVM 23.1.6 exploits it (`envStepForbids`, docs: readings of LangRef, "Frees
-- only a function's nofree forbids"), as for the module's own free; its write under `memory(read)`
-- is UB.
#guard result (runTextAt (envOrc [0, 1, 0]) (limitSrc "") "main") == "0"
#guard ubWith "nofree: an external call frees block 7, which existed when a \
  nofree function was called"
  (runTextAt (envOrc [0, 1, 0]) (limitSrc "nofree") "main")
-- A parameter's `nofree` makes the same free UB, through a pointer based on it, before the
-- function's: LangRef makes breaking it UB (`StG.envFreeRuleForbids`).
#guard ubWith "nofree: an external call frees block 7 through a pointer based on a nofree parameter"
  (runTextAt (envOrc [0, 1, 0]) ((limitSrc "nofree").replace "define void @g(ptr %p)"
    "define void @g(ptr nofree %p)")
    "main")

/-- `@g` (attributes `attrs`) hands two blocks to the environment, the second through a `readonly`
parameter. -/
def limitTwoSrc (attrs : String) : String := s!"
declare ptr @malloc(i64)
declare void @f(ptr, ptr) memory(argmem: readwrite)
define void @g(ptr %p, ptr readonly %q) {attrs} \{
  call void @f(ptr %p, ptr %q)
  ret void
}
define i32 @main() \{
  %p = call ptr @malloc(i64 1)
  %q = call ptr @malloc(i64 1)
  call void @g(ptr %p, ptr %q)
  ret i32 0
}"

-- Answers: the bytes of blocks 7 and 8, the free answers of 7 and 8, the action. The step frees
-- block 7, which only the function's `nofree` forbids, and writes block 8 through the `readonly`
-- parameter: both are UB; the free, judged with the step's frees (`envStepForbids`), names it.
-- Without the write, the free's UB; without `nofree`, the write's UB alone.
#guard ubWith "nofree: an external call frees block 7"
  (runTextAt (envOrc [0, wr 3, 1, 0, 0]) (limitTwoSrc "nofree") "main")
#guard ubWith "nofree: an external call frees block 7"
  (runTextAt (envOrc [0, 0, 1, 0, 0]) (limitTwoSrc "nofree") "main")
#guard ubWith "readonly: a store through the parameter"
  (runTextAt (envOrc [0, wr 3, 1, 0, 0]) (limitTwoSrc "") "main")
#guard result (runTextAt (envOrc [0, 0, 1, 0, 0]) (limitTwoSrc "") "main") == "0"
#guard result (runTextAt (envOrc [wr 3, 0, 0]) (limitSrc "") "main") == "0"
-- (`@f` limited to its argument, so that the write, not `@f`'s inaccessible memory, is judged.)
#guard ubWith "memory(...): the function writes memory it may not access"
  (runTextAt (envOrc [wr 3, 0, 0]) ((limitSrc "memory(read)").replace "declare void @f(ptr)"
    "declare void @f(ptr) memory(argmem: readwrite)") "main")
-- `@f` may write inaccessible memory (its `memory(...)` is the default), which `memory(read)` on
-- `@g` forbids, whatever the answers (`kindExcluded?`); with `@f` limited to its argument, the
-- zero answers write nothing and the run is defined.
#guard ubWith "memory(...): an external call may access inaccessible memory"
  (runTextAt (envOrc [0, 0, 0]) (limitSrc "memory(read) nofree") "main")
#guard result (runTextAt (envOrc [0, 0, 0]) ((limitSrc "memory(read) nofree").replace
  "declare void @f(ptr)" "declare void @f(ptr) memory(argmem: readwrite)") "main") == "0"

/-! ## Floating-point results and callback arguments respect `nofpclass` -/

/-- An external `double` result, its bits folded into an `i32` (the low word `or` the high word);
`decl` is the declaration's return attributes. -/
def fpRetSrc (decl : String) : String := s!"
declare {decl} double @get() nounwind
define i32 @main() \{
  %r = call double @get()
  %b = bitcast double %r to i64
  %h = lshr i64 %b, 32
  %o = or i64 %b, %h
  %t = trunc i64 %o to i32
  ret i32 %t
}"

/-- The answer that is a quiet NaN's bits. -/
def qnan : Nat := 0x7FF8000000000000

-- Answers: the action, the bits, the poison answer. A declared `noundef nofpclass(...)` result is
-- outside the excluded classes (`noFPClassAllowed`): `+0` under `nofpclass(zero)` becomes the
-- smallest subnormal, a NaN under `nofpclass(nan inf)` becomes `+0`; an allowed value is kept.
#guard result (runTextAt (envOrc [0, 0, 0]) (fpRetSrc "noundef nofpclass(zero)") "main") == "1"
#guard result (runTextAt (envOrc [0, qnan, 0]) (fpRetSrc "noundef nofpclass(nan inf)") "main")
  == "0"
#guard result (runTextAt (envOrc [0, 0x3FF0000000000000, 0])
  (fpRetSrc "noundef nofpclass(nan inf)") "main") == toString 0x3FF00000
#guard result (runTextAt (envOrc [0, qnan, 0]) (fpRetSrc "noundef") "main") ==
  toString 0x7FF80000
-- Without `noundef`, a value in an excluded class is poison, as out of `range`.
#guard result (runTextAt (envOrc [0, qnan, 0]) (fpRetSrc "nofpclass(nan inf)") "main") ==
  "other value"
-- `nofpclass(all) noundef` allows no value: the boundary raises the UB, as under
-- `range(iN 0, 0) noundef`.
#guard ubWith "external call result violates noundef"
  (runTextAt (envOrc [0, 0, 0]) (fpRetSrc "noundef nofpclass(all)") "main")

/-- A callback whose `double` argument (attributes `attr`) reaches `unreachable` when it is a
NaN. -/
def cbFpSrc (attr : String) : String := s!"
declare void @run()
define void @cb(double {attr} %x) \{
  %c = fcmp uno double %x, 0.000000e+00
  br i1 %c, label %a, label %b
a:
  unreachable
b:
  ret void
}
define i32 @main() \{
  call void @run()
  ret i32 0
}"

-- Callback (5) to `@cb` (0) with a NaN: under `noundef nofpclass(nan)` the environment passes `+0`
-- instead; under `noundef` alone it passes the NaN; under `nofpclass(nan)` alone the parameter is
-- poison.
#guard result (runTextAt (envOrc [5, 0, qnan, 0]) (cbFpSrc "noundef nofpclass(nan)") "main")
  == "0"
#guard ubWith "unreachable" (runTextAt (envOrc [5, 0, qnan, 0]) (cbFpSrc "noundef") "main")
#guard ubWith "br on poison"
  (runTextAt (envOrc [5, 0, qnan, 0]) (cbFpSrc "nofpclass(nan)") "main")

/-! ## Pointer results (`envResult`)

A pointer result reads five answers after the action: `envPtr`'s `c x y a`, then the poison
answer. Without `noalias`: null (`c % 3 = 0`), offset `y` into the escaped block `x` (`c % 3 = 1`),
or offset `y` into a fresh block of `x` bytes (`c % 3 = 2`, kind `c / 3`: writable static
memory, read-only memory, a `malloc` block). Under `noalias`, an allocator's: null, or a fresh
block. -/

/-- The run ended in UB. -/
def isUB : Except String (Except Outcome Ret) → Bool
  | .ok (.error (.ub _)) => true
  | _ => false

/-- `@f` returns a pointer; `main` writes a byte through it and returns `@g`. The environment step
first reads one answer per byte of `@g` (escaped), then the action. -/
def resultIntoG (attrs : String) : String := s!"
@g = global i32 5
declare {attrs} ptr @f()
define i32 @main() \{
  %p = call ptr @f()
  store i8 7, ptr %p
  %v = load i32, ptr @g
  ret i32 %v
}"

-- A result pointing into an escaped block: `@g` (block 1), at offset 0.
#guard result (runTextAt (envOrc [0, 0, 0, 0, 0, 1, 1, 0, 0, 0]) (resultIntoG "") "main") == "7"
-- The zero oracle returns null: the store is UB.
#guard isUB (runText (resultIntoG "") "main")
-- Under `noalias` the same answers give a fresh block of one byte, distinct from `@g`.
#guard result (runTextAt (envOrc [0, 0, 0, 0, 0, 1, 1, 0, 0, 0]) (resultIntoG "noalias") "main")
  == "5"
-- An odd poison answer makes the pointer poison, and the store UB, unless the return is
-- `noundef`.
#guard isUB (runTextAt (envOrc [0, 0, 0, 0, 0, 1, 1, 0, 0, 1]) (resultIntoG "") "main")
#guard result (runTextAt (envOrc [0, 0, 0, 0, 0, 1, 1, 0, 0, 1]) (resultIntoG "noundef") "main")
  == "7"
-- Under `nonnull noundef dereferenceable(1)` the null of the zero oracle is replaced by a fresh
-- block of one byte.
#guard result (runText (resultIntoG "nonnull noundef dereferenceable(1)") "main") == "5"

/-- `resultIntoG` with `noalias` and the return attributes `site` written at the call site, on a
declaration without them. -/
def resultIntoGSite (site : String) : String :=
  (resultIntoG "").replace "call ptr @f()" s!"call noalias {site} ptr @f()"

-- A call site's `noalias` on a declaration the environment runs (`Code.siteAttrs`,
-- `EnvFrame.retAttrs`): null or a fresh block of the call site's `dereferenceable` bytes. The
-- answers that point into `@g` without it give a fresh block of four bytes, and the store through
-- it leaves `@g` alone.
#guard result (runTextAt (envOrc [0, 0, 0, 0, 0, 1, 1, 0, 0, 0])
  (resultIntoGSite "dereferenceable(4)") "main") == "5"
-- Null is an answer under `dereferenceable_or_null`: the zero oracle's makes the store UB.
#guard isUB (runText (resultIntoGSite "dereferenceable_or_null(4)") "main")
-- Under `dereferenceable(4)` the zero oracle's null is replaced by a fresh block of four bytes.
#guard result (runText (resultIntoGSite "dereferenceable(4)") "main") == "5"
-- Without a size on either side a non-null result is `unsupported` (`siteSizeRefused?`): the
-- block's size would be the environment's choice; null stays an answer.
#guard unsupWith "noalias at the call site without dereferenceable or allocsize"
  (runTextAt (envOrc [0, 0, 0, 0, 0, 1, 1, 0, 0, 0]) (resultIntoGSite "") "main")
#guard isUB (runText (resultIntoGSite "") "main")

/-- A byte read from a call-site `noalias` result of four bytes decides a branch. -/
def siteByteBranch : String := "
declare ptr @f()
define i32 @main() {
  %p = call noalias dereferenceable(4) ptr @f()
  %v = load i8, ptr %p
  %c = icmp eq i8 %v, 0
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}"

-- The block's bytes are data the environment chooses (`envFillBytes`, from the answer `y`), never
-- poison: the branch is defined, zero bytes under the zero oracle, byte 5 under `y = 5`.
#guard result (runText siteByteBranch "main") == "1"
#guard result (runTextAt (envOrc [0, 1, 0, 5, 0, 0]) siteByteBranch "main") == "2"
-- Reading its four bytes is defined.
#guard result (runText ((siteByteBranch.replace "load i8, ptr %p" "load i32, ptr %p, align 1")
  |>.replace "icmp eq i8" "icmp eq i32") "main") == "1"

/-- A `noalias allocsize(0)` allocator: the result is a fresh block of at least the argument's
bytes (here `24` plus the size answer); `main` writes its byte `off`. -/
def allocSrc (family : String) (off : Nat) : String := s!"
declare noalias ptr @my_alloc(i64) allocsize(0) {family}
declare void @free(ptr)
define i32 @main() \{
  %p = call ptr @my_alloc(i64 24)
  %q = getelementptr i8, ptr %p, i64 {off}
  store i8 1, ptr %q
  call void @free(ptr %p)
  ret i32 0
}"

-- A fresh block of 24 bytes (size answer 0): byte 23 is in bounds, byte 24 is not.
#guard isUB (runTextAt (envOrc [0, 1, 0, 0, 0, 0]) (allocSrc "\"alloc-family\"=\"malloc\"" 24) "main")
#guard result (runTextAt (envOrc [0, 1, 0, 0, 0, 0]) (allocSrc "\"alloc-family\"=\"malloc\"" 23)
  "main") == "0"
-- A size answer of 1 gives 25 bytes ("at least" the `allocsize` bytes).
#guard result (runTextAt (envOrc [0, 1, 1, 0, 0, 0]) (allocSrc "\"alloc-family\"=\"malloc\"" 24)
  "main") == "0"
-- Without the `malloc` family, the answer `c = 1` gives static memory: the module's `free` of
-- it is UB.
#guard isUB (runTextAt (envOrc [0, 1, 0, 0, 0, 0]) (allocSrc "" 23) "main")
#guard result (runTextAt (envOrc [0, 7, 0, 0, 0, 0]) (allocSrc "" 23) "main") == "0"

/-- Lean's small-object allocator, as the C output of Lean code calls it: `lean_alloc_small` is
the runtime's, outside the module. -/
def leanAllocSrc : String := "
declare ptr @lean_alloc_small(i32 noundef, i32 noundef)
define ptr @lean_alloc_small_object(i32 noundef %sz) {
  %a = add i32 %sz, 7
  %b = and i32 %a, -8
  %slot = lshr i32 %b, 3
  %idx = sub i32 %slot, 1
  %o = call ptr @lean_alloc_small(i32 %b, i32 %idx)
  ret ptr %o
}
define i32 @main() {
  %o = call ptr @lean_alloc_small_object(i32 16)
  %n = icmp eq ptr %o, null
  br i1 %n, label %oom, label %ok
ok:
  store i32 1, ptr %o
  %t = getelementptr i8, ptr %o, i64 4
  store i16 0, ptr %t
  %v = load i32, ptr %o
  ret i32 %v
oom:
  ret i32 0
}"

-- The zero oracle's allocator returns null; with a fresh block of 16 bytes, the object's header
-- is written and read back.
#guard result (runText leanAllocSrc "main") == "0"
#guard result (runTextAt (envOrc [0, 2, 16, 0, 0, 0]) leanAllocSrc "main") == "1"

/-- An external that writes nothing may still return its argument (an identity function): its
pointer result keeps the roots of what it got in the step (envstep-0). `@find` returns a pointer
into `%a`'s block, which `@g` got as its `captures(none)` parameter; `main` loads through it after
`@g` returned. The step reads `@G`'s 8 bytes and `%a`'s byte, the action, then `c x y a p`: a
pointer into the escaped block 7 (`%a`; blocks 2 to 6 are `@g`, `@main`, `@find` and the two
functions' block addresses). -/
def findSrc (mem : String) : String := s!"
@G = global ptr null
declare nonnull noundef dereferenceable(1) ptr @find(ptr) {mem} nounwind willreturn nocallback
define void @g(ptr captures(none) %p) \{
  %q = call ptr @find(ptr %p)
  store ptr %q, ptr @G
  ret void
}
define i32 @main() \{
  %a = alloca i8
  call void @g(ptr %a)
  %r = load ptr, ptr @G
  %x = load i8, ptr %r
  ret i32 0
}"

/-- The answers that make `@find` return `%a`'s block. -/
def findOrc : Orc := envOrc (List.replicate 10 0 ++ [1, 7, 0, 0, 0])

-- UB as with an external that may write (and keep) what it gets.
#guard ubWith "captures: an access through the argument after the call ended"
  (runTextAt findOrc (findSrc "memory(none)") "main")
#guard ubWith "captures: an access through the argument after the call ended"
  (runTextAt findOrc (findSrc "memory(read)") "main")
#guard ubWith "captures: an access through the argument after the call ended"
  (runTextAt findOrc (findSrc "memory(readwrite)") "main")
-- The zero oracle's null is replaced by a fresh block: defined.
#guard result (runText (findSrc "memory(none)") "main") == "0"

/-- The same through a `readnone` parameter, loaded through the result while `@g` runs. The step
reads `%a`'s byte, the action, then the result: block 6 (`%a`). -/
def findReadnone (mem : String) : String := s!"
declare nonnull noundef dereferenceable(1) ptr @find(ptr) {mem} nounwind willreturn nocallback
define i8 @g(ptr readnone %p) \{
  %q = call ptr @find(ptr %p)
  %x = load i8, ptr %q
  ret i8 %x
}
define i32 @main() \{
  %a = alloca i8
  store i8 3, ptr %a
  %x = call i8 @g(ptr %a)
  %r = zext i8 %x to i32
  ret i32 %r
}"

#guard ubWith "readnone: an access through the parameter"
  (runTextAt (envOrc [0, 0, 1, 6, 0, 0, 0]) (findReadnone "memory(none)") "main")
-- An external that may read `%a` through it reads it already (judged demonically).
#guard ubWith "readnone: an access through the parameter"
  (runTextAt (envOrc [0, 0, 1, 6, 0, 0, 0]) (findReadnone "memory(readwrite)") "main")

/-- The same through a `readonly` parameter and an external that may only read its argument
memory (docs-0): the store through the result is a write based on `%p`. The step reads `%a`'s byte,
the action, then the result: block 6 (`%a`). -/
def findReadonly : String := "
declare nonnull noundef dereferenceable(1) ptr @find(ptr) memory(argmem: read) nounwind willreturn nocallback
define void @g(ptr readonly %p) {
  %q = call ptr @find(ptr %p)
  store i8 1, ptr %q
  ret void
}
define i32 @main() {
  %a = alloca i8
  call void @g(ptr %a)
  ret i32 0
}"

#guard ubWith "readonly: a store through the parameter"
  (runTextAt (envOrc [0, 0, 1, 6, 0, 0, 0]) findReadonly "main")

/-- What an external that writes nothing got is not kept beyond the blocks its result points into:
`@w`, a later external that may write `%a` (escaped by `@find`), writes it while `@g`'s `readonly`
parameter is live, through a pointer the environment holds otherwise. `@find` returns a fresh
block (`c = 2`); `@w` writes `%a`'s byte (its answers: `@G`'s 8 bytes, `%a`'s byte). -/
def findKeepsNothing : String := "
@G = global ptr null
declare ptr @find(ptr) memory(none) nounwind willreturn nocallback
declare void @w()
define i8 @g(ptr readonly %p) {
  %q = call ptr @find(ptr %p)
  call void @w()
  %x = load i8, ptr %p
  ret i8 %x
}
define i32 @main() {
  %a = alloca i8
  store i8 3, ptr %a
  %x = call i8 @g(ptr %a)
  %r = zext i8 %x to i32
  ret i32 %r
}"

#guard result (runTextAt (envOrc (List.replicate 10 0 ++ [2, 1, 0, 0, 0] ++ List.replicate 8 0 ++
  [wr 7])) findKeepsNothing "main") == "7"

/-- An allocator's block is aligned only as the declaration asks (envstep-1), and the alignment rule
holds for every address the block may have (`BlockMeta.alignsAt`): an `align 8` load from a block of
`@arena_alloc` is UB, unless the return is declared `align 8`. The step reads the action, then
`c x y a p`. -/
def arenaSrc (ret : String) : String := s!"
declare noalias noundef {ret} ptr @arena_alloc(i64) allocsize(0)
define i32 @main() \{
  %p = call ptr @arena_alloc(i64 8)
  %n = icmp eq ptr %p, null
  br i1 %n, label %z, label %u
u:
  %v = load i64, ptr %p, align 8
  br label %z
z:
  ret i32 0
}"

#guard ubWith "misaligned access" (runTextAt (envOrc [0, 1, 0, 0, 0, 0]) (arenaSrc "") "main")
#guard result (runTextAt (envOrc [0, 1, 0, 0, 0, 0]) (arenaSrc "align 8") "main") == "0"
-- At an address answer of `2³² + 4` too, the `align 8` block lands on an 8-byte boundary.
#guard result (runTextAt (envOrc [0, 1, 0, 0, 2 ^ 32 + 4, 0]) (arenaSrc "align 8") "main") == "0"

/-- An allocator's block is the caller's until the module passes it on, and writable (envstep-2):
`@log_msg`, an unrelated external, neither writes nor frees it, so the store and the reload agree.
`@xmalloc`'s step reads the action, then `c x y a p`; `@log_msg`'s first answer is its action
(`%p`'s block has not escaped, so it has no byte answers). -/
def xmallocSrc (family : String) : String := s!"
declare noalias noundef align 16 ptr @xmalloc(i64) allocsize(0) {family}
declare void @log_msg()
define i32 @main() \{
  %p = call ptr @xmalloc(i64 4)
  %n = icmp eq ptr %p, null
  br i1 %n, label %z, label %u
u:
  store i32 1, ptr %p
  call void @log_msg()
  %v = load i32, ptr %p
  %c = icmp eq i32 %v, 1
  br i1 %c, label %y, label %z
y:
  ret i32 1
z:
  ret i32 0
}"

#guard result (runTextAt (envOrc [0, 1, 0, 0, 0, 0, 0, wr 9, 1, 1, 1]) (xmallocSrc
  "\"alloc-family\"=\"malloc\"") "main") == "1"
-- Without a family, the kind answer `c = 4` (read-only memory for `envVal`) gives writable memory.
#guard result (runTextAt (envOrc [0, 4, 0, 0, 0, 0, 0]) (xmallocSrc "") "main") == "1"

/-- `allocsize` without `noalias` (envstep-3): `@grow`, `realloc`-like, returns at least 16 bytes or
null. `%a` (block 6) has 4: a pointer into it (`c = 1`) or a fresh block of 4 bytes (`c = 2`) is
replaced by a fresh block of 16 bytes, so the store at byte 15 is in bounds. The step reads `%a`'s
4 bytes, the action, then `c x y a p`. -/
def growSrc : String := "
declare noundef ptr @grow(ptr, i64) allocsize(1)
define i32 @main() {
  %a = alloca [4 x i8]
  %q = call ptr @grow(ptr %a, i64 16)
  %n = icmp eq ptr %q, null
  br i1 %n, label %z, label %u
u:
  %e = getelementptr i8, ptr %q, i64 15
  store i8 0, ptr %e
  br label %z
z:
  ret i32 0
}"

#guard result (runTextAt (envOrc [0, 0, 0, 0, 0, 1, 6, 0, 0, 0]) growSrc "main") == "0"
#guard result (runTextAt (envOrc [0, 0, 0, 0, 0, 2, 4, 0, 0, 0]) growSrc "main") == "0"
-- Without `allocsize`, the same answers give a pointer into `%a`: the store is out of bounds.
#guard isUB (runTextAt (envOrc [0, 0, 0, 0, 0, 1, 6, 0, 0, 0])
  (growSrc.replace " allocsize(1)" "") "main")

/-- `allockind("alloc,zeroed")` (envstep-3): the allocator's block is zeroed, so the branch on its
contents is defined; without `zeroed` its contents are poison, and the branch is UB. -/
def zallocSrc (kind : String) : String := s!"
declare noalias noundef align 16 ptr @zalloc(i64) allockind(\"{kind}\") allocsize(0)
define i32 @main() \{
  %p = call ptr @zalloc(i64 4)
  %n = icmp eq ptr %p, null
  br i1 %n, label %z, label %u
u:
  %v = load i32, ptr %p
  %c = icmp eq i32 %v, 0
  br i1 %c, label %y, label %z
y:
  ret i32 1
z:
  ret i32 0
}"

-- The first answer is the elision answer (`0`: not elided, `EnvFrame.elide`).
#guard result (runTextAt (envOrc [0, 0, 1, 0, 0, 0, 0]) (zallocSrc "alloc,zeroed") "main") == "1"
#guard isUB (runTextAt (envOrc [0, 0, 1, 0, 0, 0, 0]) (zallocSrc "alloc,uninitialized") "main")

end LLVM2Lean.Tests.IR.Sem.Env
