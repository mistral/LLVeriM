/-!
# SHA-256 (FIPS 180-4)

The digest of a program text: it identifies the exact text a build compiled, so that a proof file
can check, with a `#guard` on the digest, that this text is the program its theorem is about. It
proves nothing about a binary by itself. Lean's core has no cryptographic hash, so this is
FIPS 180-4 §6.2 written out: padding (§5.1.1), the message schedule and the 64 rounds over
`UInt32`, whose arithmetic is modulo `2^32` as the standard's. Tested on two of NIST's SHA-256
examples and on messages whose digests were computed independently
(`FVM/Tests/FrontendKit/Sha256.lean`).

**Credits.** The digest is SHA-256 as the Secure Hash Standard, FIPS 180-4 (NIST, 2015), defines
it, with the standard's constants (docs: credits, "The front-end toolkit").
-/

namespace FVM.FrontendKit.Sha256

/-- The round constants `K` (FIPS 180-4 §4.2.2). -/
def roundK : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The initial hash value `H⁽⁰⁾` (FIPS 180-4 §5.3.3). -/
def initH : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Rotation right by `n` bits, `ROTR` of FIPS 180-4 §3.2, for `0 < n < 32`. -/
def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The message padded to a multiple of 64 bytes (§5.1.1): a `1` bit, zeros, and the length in
bits as a big-endian 64-bit integer. -/
def pad (msg : ByteArray) : ByteArray := Id.run do
  let len := msg.size
  let mut out := msg.push 0x80
  for _ in [0:(119 - len % 64) % 64] do
    out := out.push 0
  let bits := len * 8
  for i in [0:8] do
    out := out.push (UInt8.ofNat ((bits >>> (8 * (7 - i))) % 256))
  return out

/-- The big-endian 32-bit word at byte `i`. -/
def word (b : ByteArray) (i : Nat) : UInt32 :=
  (b[i]!.toUInt32 <<< 24) ||| (b[i + 1]!.toUInt32 <<< 16) ||| (b[i + 2]!.toUInt32 <<< 8) |||
    b[i + 3]!.toUInt32

/-- One block's compression (§6.2.2): the schedule `W`, 64 rounds, then the sum with `h`. -/
def compress (h : Array UInt32) (blk : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for i in [0:16] do
    w := w.push (word blk (off + 4 * i))
  for i in [16:64] do
    let s0 := rotr w[i - 15]! 7 ^^^ rotr w[i - 15]! 18 ^^^ (w[i - 15]! >>> 3)
    let s1 := rotr w[i - 2]! 17 ^^^ rotr w[i - 2]! 19 ^^^ (w[i - 2]! >>> 10)
    w := w.push (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut v := h
  for i in [0:64] do
    let (a, b, c, d, e, f, g, hh) := (v[0]!, v[1]!, v[2]!, v[3]!, v[4]!, v[5]!, v[6]!, v[7]!)
    let t1 := hh + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ ((~~~e) &&& g)) +
      roundK[i]! + w[i]!
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    v := #[t1 + t2, a, b, c, d + t1, e, f, g]
  return (h.zip v).map fun (x, y) => x + y

/-- The digest, as eight words. -/
def digest (msg : ByteArray) : Array UInt32 :=
  let p := pad msg
  (List.range (p.size / 64)).foldl (fun h j => compress h p (64 * j)) initH

/-- A word as eight lowercase hexadecimal digits. -/
def hex8 (x : UInt32) : String :=
  let ds := Nat.toDigits 16 x.toNat
  String.ofList (List.replicate (8 - ds.length) '0' ++ ds)

end FVM.FrontendKit.Sha256

namespace FVM.FrontendKit

/-- The SHA-256 digest of `msg`, as 64 lowercase hexadecimal digits (`shasum -a 256`). -/
def sha256Hex (msg : ByteArray) : String :=
  String.join ((Sha256.digest msg).toList.map Sha256.hex8)

end FVM.FrontendKit
