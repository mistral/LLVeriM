import LLVM2Lean.Tests.Frontend.Common

/-!
# Tests of `LLVM2Lean.Frontend.Lexer`
-/

namespace LLVM2Lean.Tests.Frontend

open LLVM2Lean.Frontend
open LLVM2Lean.Frontend.Raw
open LLVM2Lean.IR (IFlags CastFlags GepFlags)

/-! ## Lexer -/

#guard (match lex "@\"a b\" = global i8 u0xFF, align 1 ; c\n" with
  | .ok ts => ts.map (·.tok) == #[.gvar (.named "a b"), .sym '=', .kw "global", .intTy 8, .int 255,
      .sym ',', .kw "align", .int 1, .eof]
  | .error _ => false)
-- `-1:` is a label; float spellings are kept.
#guard (match lex "s0xF -1: 1.5e+3 0xK4000 +inf -0x1.8p3" with
  | .ok ts => ts.map (·.tok) == #[.int (-1), .label (.named "-1"), .float "1.5e+3",
      .float "0xK4000", .float "+inf", .float "-0x1.8p3", .eof]
  | .error _ => false)

/-- The value of one integer token. -/
def intTok (s : String) : Option Int :=
  match lex s with
  | .ok #[⟨.int v, _⟩, ⟨.eof, _⟩] => some v
  | _ => none

-- `s0x…` is truncated to its active bits, then signed (`LLLexer.cpp` `HexIntConstant`), so every
-- nonzero `s0x` literal is negative (values checked with `opt -S` on `@a = global i32 s0x…`).
#guard intTok "s0x01" == some (-1)
#guard intTok "s0x7F" == some (-1)
#guard intTok "s0x10" == some (-16)
#guard intTok "s0x0F" == some (-1)
#guard intTok "s0x80" == some (-128)
#guard intTok "s0x0000000000000001" == some (-1)
#guard intTok "s0x00" == some 0
#guard intTok "u0xFF" == some 255
-- Signed hexadecimal constants must be hex float literals; kinded hex floats have no fraction.
#guard (lex "-0x3FF0000000000000").toOption.isNone
#guard (lex "0xK4000.8p3").toOption.isNone
-- Non-UTF-8 bytes in a string constant (LLVM accepts them).
#guard (match lexBytes ⟨#[99, 34, 0xFF, 34]⟩ with
  | .ok ts => ts.map (·.tok) == #[.kw "c", .str ⟨#[0xFF]⟩, .eof]
  | .error _ => false)

end LLVM2Lean.Tests.Frontend
