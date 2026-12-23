import FVM.Libraries.FrontendKit.Sha256

/-!
# Tests of `FVM.Libraries.FrontendKit.Sha256`

Two of NIST's SHA-256 examples (`abc` and the 448-bit message), the empty message, the 896-bit
message of NIST's SHA-512 examples, messages of `a`s at the padding edges: 55 bytes (one block), 56
(the length spills into a second block), 63, 64 (a full block of data), 65, 119, 120 and 128 bytes,
and bytes above `0x7f`. The expected digests are `shasum -a 256`'s.
-/

open FVM.FrontendKit

namespace FVM.Tests.FrontendKit.Sha256

/-- `n` bytes `a`. -/
def as (n : Nat) : ByteArray := (String.ofList (List.replicate n 'a')).toUTF8

#guard sha256Hex "".toUTF8 == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard sha256Hex "abc".toUTF8 == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard sha256Hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard sha256Hex ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno" ++
    "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu").toUTF8 ==
  "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"

#guard sha256Hex (as 55) == "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"
#guard sha256Hex (as 56) == "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"
#guard sha256Hex (as 63) == "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34"
#guard sha256Hex (as 64) == "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"
#guard sha256Hex (as 65) == "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0"
#guard sha256Hex (as 119) == "31eba51c313a5c08226adf18d4a359cfdfd8d2e816b13f4af952f7ea6584dcfb"
#guard sha256Hex (as 120) == "2f3d335432c70b580af0e8e1b3674a7c020d683aa5f73aaaedfdc55af904c21c"
#guard sha256Hex (as 128) == "6836cf13bac400e9105071cd6af47084dfacad4e5e302c94bfed24e013afb73e"

-- Bytes above 0x7f (UTF-8 of `é∀`).
#guard sha256Hex "é∀".toUTF8 == "68abcbe8ee53fa11453cb9293d7ee3eda69e94100a4d67e99d4fe6aeb695000b"

-- The padded length is a multiple of 64, and at least 9 bytes longer than the message.
#guard (List.range 130).all fun n =>
  let p := Sha256.pad (as n)
  p.size % 64 == 0 && n + 9 ≤ p.size && p.size < n + 9 + 64

end FVM.Tests.FrontendKit.Sha256
