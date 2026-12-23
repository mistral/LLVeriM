import LLVM2Lean.IR.Sem.Step
import LLVM2Lean.IR.Sem.Harness
import LLVM2Lean.IR.Sem.Run
import LLVM2Lean.Frontend.Elab

/-!
# Values of a byte type, `bitextract` and `bitinsert` (`LangRef c46feed:4745-4782`, `:11944-12037`)

Instructions at the zero oracle from a state with one frame (`Harness`), then whole programs from
text. A value of `bN` is its `N / 8` bytes (`Val.byte`): each bit an integer bit, part of a pointer
(a fragment), or poison.
-/

namespace LLVM2Lean.Tests.IR.Sem.Byte
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Harness LLVM2Lean.Frontend
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

def i8 (k : BitVec 8) : Opd := .const (.int 8 k)
def i16 (k : BitVec 16) : Opd := .const (.int 16 k)
def i32 (k : BitVec 32) : Opd := .const (.int 32 k)
def i64 (k : BitVec 64) : Opd := .const (.int 64 k)
/-- The byte constant `b32 k`, as the front end elaborates it. -/
def b32 (k : BitVec 32) : Opd := .const (.cast .bitcast {} (.int 32) (.byte 32) (.int 32 k))
def b32poison : Opd := .const (.poison (.byte 32))

/-- One instruction in `ρ`: an `alloca` through the frame step's `allocaStep`, any other through
`Inst.exec`. -/
def step (ρ : Env) : Inst → M Val
  | .alloca t cw c a sd => allocaStep {} ρ false sd t cw c a
  | i => i.exec ρ

/-- Run a list of instructions, pushing each result; the final environment. -/
def runInsts (ρ : Env) : List Inst → M Env
  | [] => pure ρ
  | i :: is => do runInsts (ρ.push (← step ρ i)) is

/-- The last value a straight-line run defines. -/
def last? (is : List Inst) (o : Orc := Orc.zero) : Option Val :=
  (value? (runInsts #[] is) o).bind (·.back?)

/-- The whole environment of a straight-line run. -/
def env? (is : List Inst) (o : Orc := Orc.zero) : Option Env := value? (runInsts #[] is) o

def ex (i : Inst) : M Val := step #[] i

/-! ## Constants and `bitcast` -/

-- A byte constant holds the integer's bits, little endian (`LangRef c46feed:5207-5209`).
#guard value? (ex (.cast .bitcast {} (.byte 32) (.byte 32) (b32 0x01020304))) ==
  some (.byte [.ofBits 4, .ofBits 3, .ofBits 2, .ofBits 1])
-- `bitcast b32 → i32` gives the integer back; a poison bit makes it poison.
#guard value? (ex (.cast .bitcast {} (.byte 32) (.int 32) (b32 0xDEADBEEF))) ==
  some (.int 32 (.val 0xDEADBEEF))
#guard value? (ex (.cast .bitcast {} (.byte 32) (.int 32) b32poison)) == some (.int 32 .poison)
-- `bitcast i32 poison → b32` is all poison bits.
#guard value? (ex (.cast .bitcast {} (.int 32) (.byte 32) (.const (.poison (.int 32))))) ==
  some (.byte (Byte.poisons 4))
-- `bitcast b32 → float` reads the bits.
#guard value? (ex (.cast .bitcast {} (.byte 32) (.fp .float) (b32 0x3F800000))) ==
  some (.int 32 (.val 0x3F800000))
-- `bitcast` between a byte type and a vector is outside the fragment.
#guard isUnsupported (ex (.cast .bitcast {} (.byte 32) (.vec 2 (.int 16)) (b32 0)))

/-! ## `bitextract` -/

-- Byte-aligned and unaligned ranges; bit 0 is the least significant (`LangRef c46feed:11971-11973`).
#guard value? (ex (.bitextract (.int 8) (.byte 32) (b32 0x01020304) (i32 24))) ==
  some (.int 8 (.val 0x01))
#guard value? (ex (.bitextract (.int 8) (.byte 32) (b32 0x01020304) (i32 4))) ==
  some (.int 8 (.val 0x30))
#guard value? (ex (.bitextract (.int 1) (.byte 32) (b32 0x01020304) (i32 0))) ==
  some (.int 1 (.val 0))
#guard value? (ex (.bitextract (.int 3) (.byte 32) (b32 0xE0) (i32 5))) ==
  some (.int 3 (.val 7))
-- A byte result keeps the bytes; `float` reads the bits.
#guard value? (ex (.bitextract (.byte 16) (.byte 32) (b32 0x01020304) (i32 16))) ==
  some (.byte [.ofBits 2, .ofBits 1])
#guard value? (ex (.bitextract (.fp .float) (.byte 32) (b32 0x3F800000) (i32 0))) ==
  some (.int 32 (.val 0x3F800000))
-- A range past the end, or a poison offset, gives poison (`LangRef c46feed:11975-11976`).
#guard value? (ex (.bitextract (.int 8) (.byte 32) (b32 0) (i32 25))) == some (.int 8 .poison)
#guard value? (ex (.bitextract (.int 8) (.byte 32) (b32 0) (.const (.poison (.int 32))))) ==
  some (.int 8 .poison)

/-! ## `bitinsert`: per-bit poison -/

-- Into an all-poison `b32`: the field is defined, every other bit stays poison.
#guard value? (ex (.bitinsert (.byte 32) (.int 16) b32poison (i16 16) (i32 0))) ==
  some (.byte [.ofBits 16, .ofBits 0, Byte.poison, Byte.poison])
#guard value? (ex (.bitinsert (.byte 32) (.int 3) b32poison (.const (.int 3 5)) (i32 5))) ==
  some (.byte [.bits 0xA0 0x1F, Byte.poison, Byte.poison, Byte.poison])
-- The inserted field reads back; a bit outside it is poison.
#guard last? [.bitinsert (.byte 32) (.int 3) b32poison (.const (.int 3 5)) (i32 5),
  .bitextract (.int 3) (.byte 32) (.loc 0) (i32 5)] == some (.int 3 (.val 5))
#guard last? [.bitinsert (.byte 32) (.int 3) b32poison (.const (.int 3 5)) (i32 5),
  .bitextract (.int 1) (.byte 32) (.loc 0) (i32 4)] == some (.int 1 .poison)
-- The whole word is poison as an integer while a bit is (`LangRef c46feed:13694-13695`).
#guard last? [.bitinsert (.byte 32) (.int 16) b32poison (i16 16) (i32 0),
  .cast .bitcast {} (.byte 32) (.int 32) (.loc 0)] == some (.int 32 .poison)
-- Past the end: poison.
#guard value? (ex (.bitinsert (.byte 32) (.int 16) (b32 0) (i16 1) (i32 17))) ==
  some (.byte (Byte.poisons 4))

/-! ## `freeze`, per bit (`LangRef c46feed:14120`) -/

-- The poison bits take the choice's bits (one choice per byte); the defined bits are kept.
#guard last? [.bitinsert (.byte 32) (.int 16) b32poison (i16 0x1234) (i32 0),
  .freeze (.byte 32) (.loc 0)] ⟨fun _ => 0xFF, fun _ => 0⟩ ==
  some (.byte [.ofBits 0x34, .ofBits 0x12, .ofBits 0xFF, .ofBits 0xFF])
#guard last? [.bitinsert (.byte 32) (.int 3) b32poison (.const (.int 3 5)) (i32 5),
  .freeze (.byte 32) (.loc 0)] ⟨fun _ => 0, fun _ => 0⟩ ==
  some (.byte [.ofBits 0xA0, .ofBits 0, .ofBits 0, .ofBits 0])

/-! ## Memory: loads and stores keep the bytes -/

-- Fresh memory read at `b32` is four poison bytes; at `i32` it is poison.
#guard last? [.alloca (.int 32) 64 (i64 1) 0, .load (.byte 32) (.loc 0) 0 false] ==
  some (.byte (Byte.poisons 4))
-- `!noundef` on a byte value with a poison bit is UB.
#guard isUB (runInsts #[] [.alloca (.int 32) 64 (i64 1) 0,
  .load (.byte 32) (.loc 0) 0 false { noundef := true }])
-- An `i32` stored and read back at `b32`, then at `i32` through `bitcast`.
#guard last? [.alloca (.int 32) 64 (i64 1) 0, .store (.int 32) (i32 0xCAFE) (.loc 0) 0 false,
  .load (.byte 32) (.loc 0) 0 false, .cast .bitcast {} (.byte 32) (.int 32) (.loc 2)] ==
  some (.int 32 (.val 0xCAFE))
-- **The bit-field route** (the program below at `b32`): a field written into fresh
-- memory through `bitinsert` reads back defined, and the bits nobody wrote stay poison.
#guard last? [.alloca (.int 32) 64 (i64 1) 0,
  .load (.byte 32) (.loc 0) 0 false,
  .bitinsert (.byte 32) (.int 8) (.loc 1) (i8 245) (i32 24),
  .store (.byte 32) (.loc 2) (.loc 0) 0 false,
  .load (.byte 32) (.loc 0) 0 false,
  .bitextract (.int 8) (.byte 32) (.loc 4) (i32 24)] == some (.int 8 (.val 245))
#guard last? [.alloca (.int 32) 64 (i64 1) 0,
  .load (.byte 32) (.loc 0) 0 false,
  .bitinsert (.byte 32) (.int 8) (.loc 1) (i8 245) (i32 24),
  .store (.byte 32) (.loc 2) (.loc 0) 0 false,
  .load (.byte 32) (.loc 0) 0 false,
  .bitextract (.int 8) (.byte 32) (.loc 4) (i32 16)] == some (.int 8 .poison)
-- The same field read by an `i8` load of its byte: defined.
#guard last? [.alloca (.int 32) 64 (i64 1) 0,
  .load (.byte 32) (.loc 0) 0 false,
  .bitinsert (.byte 32) (.int 8) (.loc 1) (i8 245) (i32 24),
  .store (.byte 32) (.loc 2) (.loc 0) 0 false,
  .gep {} (.int 8) (.loc 0) [(64, i64 3)],
  .load (.int 8) (.loc 4) 0 false] == some (.int 8 (.val 245))

/-! ## Pointers through byte values -/

-- A pointer stored, copied through `b64` (as `memcpy` lowered to byte loads and stores is), and
-- reloaded keeps its provenance: the store through it is defined.
#guard (last? [.alloca (.int 32) 64 (i64 1) 0, .alloca .ptr 64 (i64 2) 0,
  .store .ptr (.loc 0) (.loc 1) 0 false,
  .load (.byte 64) (.loc 1) 0 false,
  .gep {} .ptr (.loc 1) [(64, i64 1)],
  .store (.byte 64) (.loc 3) (.loc 4) 0 false,
  .load .ptr (.loc 4) 0 false,
  .store (.int 32) (i32 7) (.loc 6) 0 false,
  .load (.int 32) (.loc 0) 0 false]) == some (.int 32 (.val 7))
-- `bitcast ptr → b64 → ptr` is the pointer (`LangRef c46feed:13686-13687`).
#guard (env? [.alloca (.int 32) 64 (i64 1) 0,
  .cast .bitcast {} .ptr (.byte 64) (.loc 0),
  .cast .bitcast {} (.byte 64) .ptr (.loc 1)]).map (fun ρ => ρ[2]? == ρ[0]?) == some true
-- `bitcast b64 → i64` of a pointer's bytes is its address, without exposing it
-- (`LangRef c46feed:13714`): the same as `ptrtoaddr`.
#guard (env? [.alloca (.int 32) 64 (i64 1) 0,
  .cast .bitcast {} .ptr (.byte 64) (.loc 0),
  .cast .bitcast {} (.byte 64) (.int 64) (.loc 1),
  .cast .ptrtoaddr {} .ptr (.int 64) (.loc 0)]).map (fun ρ => ρ[2]? == ρ[3]?) == some true
-- A pointer moved off a byte boundary: LangRef keeps its bits as pointer bits, which a byte of the
-- semantics cannot hold beside data bits: `unsupported` at the `bitinsert`.
#guard isUnsupported (runInsts #[] [.alloca (.int 32) 64 (i64 1) 0,
  .bitinsert (.byte 128) .ptr (.const (.poison (.byte 128))) (.loc 0) (i32 4)])
-- Pointer bits off a byte boundary extracted into a byte type: `unsupported`; into an integer,
-- the address bits, without exposure; into a pointer, a pointer without provenance (LangRef
-- c46feed:13689-13690), poison when a bit is poison.
#guard isUnsupported (runInsts #[] [.alloca (.int 32) 64 (i64 1) 0,
  .cast .bitcast {} .ptr (.byte 64) (.loc 0),
  .bitextract (.byte 32) (.byte 64) (.loc 1) (i32 4)])
#guard match last? [.alloca (.int 32) 64 (i64 1) 0,
  .cast .bitcast {} .ptr (.byte 64) (.loc 0),
  .bitextract (.int 32) (.byte 64) (.loc 1) (i32 4)] with
  | some (.int 32 (.val _)) => true
  | _ => false
#guard match last? [.alloca (.int 32) 64 (i64 1) 0,
  .bitinsert (.byte 128) .ptr (.const (.poison (.byte 128))) (.loc 0) (i32 0),
  .bitinsert (.byte 128) (.int 64) (.loc 1) (i64 0) (i32 64),
  .bitextract .ptr (.byte 128) (.loc 2) (i32 4)] with
  | some (.ptr (.noprov _ ..)) => true
  | _ => false
#guard match last? [.alloca (.int 32) 64 (i64 1) 0,
  .bitinsert (.byte 128) .ptr (.const (.poison (.byte 128))) (.loc 0) (i32 0),
  .bitextract .ptr (.byte 128) (.loc 1) (i32 4)] with
  | some (.ptr .poison) => true
  | _ => false
-- On byte boundaries the pointer is kept.
#guard (last? [.alloca (.int 32) 64 (i64 1) 0,
  .bitinsert (.byte 128) .ptr (.const (.poison (.byte 128))) (.loc 0) (i32 64),
  .bitextract .ptr (.byte 128) (.loc 1) (i32 64),
  .store (.int 32) (i32 1) (.loc 2) 0 false,
  .load (.int 32) (.loc 0) 0 false]) == some (.int 32 (.val 1))

/-! ## The checker -/

#guard (Ty.byte 32).sized && !(Ty.byte 12).sized && !(Ty.byte 0).sized
#guard bitcastOk {} (.byte 64) .ptr && bitcastOk {} .ptr (.byte 64) && !bitcastOk {} .ptr (.byte 32)
#guard bitcastOk {} (.int 32) (.byte 32) && !bitcastOk {} (.int 16) (.byte 32)
-- Atomic accesses do not take byte types (`LangRef c46feed:12386-12388`).
#guard !(Ty.byte 32).atomicOk

/-! ## Whole programs -/

/-- Parse, elaborate, check and run function `fname` of the module `src`. -/
def runText (src fname : String) (args : List Val := []) : Except String (Except Outcome Ret) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == fname) | throw s!"no function {fname}"
  match LLVM2Lean.IR.runAt {} m f args with
  | .ret _ (r, _) => return r
  | .div _ => throw "diverges"

/-- A C bit-field program, with its storage unit written through
`b32` and `bitinsert` (`struct hdr { int rc; unsigned sz : 16; unsigned other : 8; unsigned tag :
8; }`): `tag` is written alone into fresh memory, then read back. -/
def bitfield : String := "
%struct.hdr = type { i32, i32 }

define i32 @tag() {
  %h = alloca %struct.hdr, align 4
  %f = getelementptr inbounds nuw %struct.hdr, ptr %h, i32 0, i32 1
  %u0 = load b32, ptr %f, align 4
  %u1 = bitinsert b32 %u0, i8 -11, i32 24
  store b32 %u1, ptr %f, align 4
  %u2 = load b32, ptr %f, align 4
  %t = bitextract i8, b32 %u2, i32 24
  %c = icmp eq i8 %t, -11
  %r = select i1 %c, i32 3, i32 4
  ret i32 %r
}

define i8 @other() {
  %h = alloca %struct.hdr, align 4
  %f = getelementptr inbounds nuw %struct.hdr, ptr %h, i32 0, i32 1
  %u0 = load b32, ptr %f, align 4
  %u1 = bitinsert b32 %u0, i8 -11, i32 24
  store b32 %u1, ptr %f, align 4
  %u2 = load b32, ptr %f, align 4
  %o = bitextract i8, b32 %u2, i32 16
  ret i8 %o
}

define i32 @consts() {
  %x = bitextract i16, b32 305419896, i32 16
  %y = zext i16 %x to i32
  ret i32 %y
}"

#guard match runText bitfield "tag" with
  | .ok (.ok (.ret (.int 32 (.val x)))) => x == 3
  | _ => false
-- A fragment of a pointer into an `unnamed_addr` constant read as an integer: its address is not
-- one the semantics gives (`Bytes.lostIn`), and LangRef gives a value: `unsupported`. A fragment of
-- a pointer to a named global reads as its address bits.
def lostSrc (attr : String) : String := s!"
@u = private {attr} constant i32 7
define i32 @main() \{
  %b = bitcast ptr @u to b64
  %i = bitcast b64 %b to i64
  %r = trunc i64 %i to i32
  ret i32 %r
}"
#guard match runText (lostSrc "unnamed_addr") "main" with
  | .ok (.error (.unsupported w)) => (w.splitOn "does not give").length > 1
  | _ => false
#guard match runText (lostSrc "") "main" with
  | .ok (.ok (.ret (.int 32 (.val _)))) => true
  | _ => false
#guard match runText bitfield "other" with
  | .ok (.ok (.ret (.int 8 .poison))) => true
  | _ => false
-- `b32 305419896` is `0x12345678`; its high half is `0x1234`.
#guard match runText bitfield "consts" with
  | .ok (.ok (.ret (.int 32 (.val x)))) => x == 0x1234
  | _ => false

-- Widths that are not whole bytes are outside the fragment.
#guard match elaborateText "define b12 @f(b12 %x) {\n  ret b12 %x\n}" with
  | .error e => (e.splitOn "unsupported").length > 1
  | .ok _ => false
-- Vectors of bytes too.
#guard match elaborateText "define <2 x b8> @f(<2 x b8> %x) {\n  ret <2 x b8> %x\n}" with
  | .error _ => true
  | .ok _ => false

end LLVM2Lean.Tests.IR.Sem.Byte
