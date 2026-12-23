import Interp

/-!
# Tests of the `llvm2lean-run` executable's pure parts (`Interp.lean`)

`retValue` (llubi's exit status), `decodeOut` (Python's `errors="replace"`), the per-file
`; ORACLE-ARGS:` flags (`oracleArgs`, `Opts.apply`), and the `mustprogress` verdict of `runFile`
on a silent infinite loop (`ub` in a `mustprogress` function, `timeout` otherwise).
-/

namespace LLVM2Lean.Tests.InterpCli.Pure

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Interp

/-! ## `retValue` -/

def jv : JVal → String := JVal.render

#guard jv (retValue (.int 32) (.int 32 (.val 300))) == "44"
#guard jv (retValue (.int 32) (.int 32 (.val (BitVec.ofInt 32 (-1))))) == "255"
#guard jv (retValue (.int 8) (.int 8 .poison)) == "\"poison\""
#guard jv (retValue .void .unit) == "0"
#guard jv (retValue .ptr (.ptr (.val Ptr.null))) == "0"

/-! ## `decodeOut`: only ill-formed subparts are replaced -/

def dec (bs : List UInt8) : String := decodeOut (ByteArray.mk bs.toArray)

#guard dec [104, 105] == "hi"
-- Valid multi-byte sequences are kept next to an invalid byte.
#guard dec [0xC3, 0xA9, 0xFF, 0x41] == "é�A"
#guard dec [0xE2, 0x82, 0xAC, 0x80] == "€�"
-- A truncated sequence is one replacement (its maximal subpart), then the next byte resumes.
#guard dec [0xE2, 0x82, 0x41] == "�A"
#guard dec [0xE2, 0x28, 0xA1] == "�(�"
#guard dec [0xF0, 0x9F, 0x98] == "�"
#guard dec [0xF0, 0x9F, 0x98, 0x80, 0xC0] == "😀�"
-- Surrogates and overlong forms are ill-formed: each byte is replaced.
#guard dec [0xED, 0xA0, 0x80] == "���"
#guard dec [0xC0, 0xAF] == "��"
#guard dec [0xE0, 0x80, 0xAF] == "���"
#guard dec [0xF4, 0x90, 0x80, 0x80] == "����"

/-! ## `oracleArgs` and `Opts.apply` -/

def args (s : String) : List String := oracleArgs s.toUTF8

def optsOf (s : String) : Option (Nat × Option Nat) :=
  ((args s).foldlM Opts.apply { fuel := 7 }).toOption.map fun o => (o.fuel, o.heapLimit)

#guard args "; ORACLE-ARGS: --max-steps=10\ndefine void @f() {\n" == ["--max-steps=10"]
-- Split on all whitespace, CRLF included; several lines accumulate.
#guard args "; ORACLE-ARGS:\t--a  --b\r\n; ORACLE-ARGS: --c\n" == ["--a", "--b", "--c"]
-- Only lines that start with the marker.
#guard args ";; ORACLE-ARGS: --a\n ; ORACLE-ARGS: --b\n" == []
-- A header cut inside a UTF-8 sequence at byte 4096 is still read (lossily).
#guard oracleArgs ("; ORACLE-ARGS: --max-steps=3\n; ".toUTF8 ++
    ⟨(List.replicate 4064 (0x61 : UInt8) ++ [0xC3, 0xA9]).toArray⟩) == ["--max-steps=3"]

#guard optsOf "" == some (7, none)
#guard optsOf "; ORACLE-ARGS: --max-steps=10 --deterministic --max-stack-depth=10" ==
  some (10, none)
#guard optsOf "; ORACLE-ARGS: --max-steps=0" == some (unlimitedFuel, none)
#guard optsOf "; ORACLE-ARGS: --max-mem=100" == some (7, some 100)
#guard optsOf "; ORACLE-ARGS: --undef-behavior=zero --nan-behavior=quieting --disable-verify" ==
  some (7, none)
-- No heap cap unless asked: `--max-mem N` on the command line sets it, and a file's flag overrides
-- that.
#guard (parseArgs {} ["a.ll"]).toOption.map (·.maxMem) == some none
#guard (parseArgs {} ["--max-mem", "100", "a.ll"]).toOption.map (·.maxMem) == some (some 100)
#guard ((args "; ORACLE-ARGS: --max-mem=100").foldlM Opts.apply { fuel := 7, heapLimit := some 5 }
  ).toOption.map (·.heapLimit) == some (some 100)
-- Flags we do not model, a prefix of a known name, or a malformed value: `unsupported`.
#guard (optsOf "; ORACLE-ARGS: --vscale=4") == none
#guard (optsOf "; ORACLE-ARGS: --fuse-fmuladd=false") == none
#guard (optsOf "; ORACLE-ARGS: --deterministic-x") == none
#guard (optsOf "; ORACLE-ARGS: --max-steps") == none
#guard (optsOf "; ORACLE-ARGS: --max-steps=ten") == none
#guard (optsOf "; ORACLE-ARGS: --max-steps 10") == none

-- A file asking for an unmodelled flag is reported `unsupported`, not run.
def mainRet (header : String) (v : Nat) : ByteArray :=
  s!"{header}\ndefine i32 @main() \{\n  ret i32 {v}\n}\n".toUTF8

#guard (runFile 100 "f.ll" (mainRet "; ORACLE-ARGS: --vscale=4" 0)).verdict == "unsupported"
#guard (runFile 100 "f.ll" (mainRet "; ORACLE-ARGS: --max-steps=0" 3)).render ==
  "{\"file\": \"f.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": 3, " ++
  "\"stdout\": \"\", \"ub_message\": null, \"stderr\": \"\", \"outputs\": {}, " ++
  "\"inputs_used\": {}, \"signal\": null, \"detail\": null, \"stage\": \"run\", " ++
  "\"internal_choices\": 0, \"alloc_choices\": 0, \"layout_choices\": 4}"

/-- Standard output is the trace's `out 1` bytes, decoded as the oracle does. -/
def helloLl : String := "
@s = private constant [3 x i8] c\"\\C3\\A9\\00\"
declare i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr @s)
  ret i32 0
}
"

#guard (runFile 1000 "h.ll" helloLl.toUTF8).stdout == "é\n"

/-! ## `runFile`: a silent infinite loop -/

/-- `corpus/stage0/fidelity/{infloop,mustprogress}.ll`, with or without `mustprogress`. -/
def spin (mp : Bool) : String := s!"define i32 @main(){if mp then " mustprogress" else ""} \{
entry:
  br label %h
h:
  br label %h
}
"

#guard (runFile 1000 "mustprogress.ll" (spin true).toUTF8).verdict == "ub"
#guard ((runFile 1000 "mustprogress.ll" (spin true).toUTF8).ubMessage.getD "").startsWith
  "mustprogress:"
#guard (runFile 1000 "infloop.ll" (spin false).toUTF8).verdict == "timeout"

/-! ## The heap cap reaches the run (`heapLimit`, `--max-mem`)

`prepare` and `runFile` take the command line's cap (`--max-mem N`, `Cli.maxMem`) as `heapLimit`:
it is the run's `Opts.heapLimit`, and a `malloc` past it returns null, as llubi's does. Without it
there is no cap. -/

/-- `main` returns 1 when a 1000-byte `malloc` returns null, 0 otherwise. -/
def mallocNull : ByteArray :=
  "declare ptr @malloc(i64)\n\
  define i32 @main() {\n\
    %p = call ptr @malloc(i64 1000)\n\
    %z = icmp eq ptr %p, null\n\
    %r = zext i1 %z to i32\n\
    ret i32 %r\n\
  }\n".toUTF8

#guard (prepare 1000 "t.ll" mallocNull (heapLimit := some 100)).toOption.map (·.opts.heapLimit) ==
  some (some 100)
#guard (prepare 1000 "t.ll" mallocNull).toOption.map (·.opts.heapLimit) == some none
#guard jv (runFile 1000 "t.ll" mallocNull (heapLimit := some 100)).value == "1"
#guard jv (runFile 1000 "t.ll" mallocNull (heapLimit := some 1000)).value == "0"
#guard jv (runFile 1000 "t.ll" mallocNull).value == "0"
-- A file's own flag overrides the command line's cap, both ways.
#guard jv (runFile 1000 "t.ll" ("; ORACLE-ARGS: --max-mem=100\n".toUTF8 ++ mallocNull)).value ==
  "1"
#guard jv (runFile 1000 "t.ll" ("; ORACLE-ARGS: --max-mem=4096\n".toUTF8 ++ mallocNull)
  (heapLimit := some 100)).value == "0"

end LLVM2Lean.Tests.InterpCli.Pure
