import LLVM2Lean.IR.Memory.DataLayout

/-!
# LangRef's default data layout against x86-64's

(docs: modules and global values, "Modules without a data layout or triple")

A module without `target datalayout` is read with LangRef's default specifications
(`LangRef c46feed:3708-3729`, `:3752-3756`); the semantics lays types out by x86-64's
(`IR/Memory/DataLayout.lean`). The two differ only on the integers wider than 32 bits, which the
default's widest integer spec `i64:32:64` (`:3721`) gives ABI alignment 4 and preferred alignment
8, and x86-64's `i64:64-i128:128` 8 up to 64 bits and 16 above; the pointer, floating-point,
vector and aggregate specs agree. One agreement rests on a reading (docs: modules and global values,
"Modules without a data layout or triple"): `x86_fp80` has no default spec, and LangRef's lookup
rules cover only exact matches and integers (`:3731-3742`); LLVM 23.1.3 gives a floating-point type
without a spec the power of two above its store size, 16 (`DataLayout::getAlignment`'s fallback),
which is x86-64's `f80:128`.

`defaultLayout` is `IR.Ty.layout` under the default specifications. `accessAgrees` says that the
bytes an access reads or writes are the same under both (sizes and field offsets), `layoutAgrees`
that everything but the ABI alignment is (also allocation sizes and preferred alignments),
`abiAgrees` that the ABI alignment is: the front end refuses a module without a data layout whose
meaning depends on the difference (`Elab.checkDefaultLayout`).
-/

namespace LLVM2Lean.Frontend.Elab

open LLVM2Lean

/-- LangRef's default ABI alignment of `iN` in bytes: `i8:8:8`, `i16:16:16`, `i32:32:32`,
`i64:32:64`, and a width without a spec takes the next wider one, else the widest, `i64`'s
(`LangRef c46feed:3713-3742`). -/
def defaultIntAlign (w : Nat) : Nat := if w ≤ 8 then 1 else if w ≤ 16 then 2 else 4

mutual
/-- The layout of a type under LangRef's default specifications: `IR.Ty.layout`'s rules with
`defaultIntAlign` for the integers; the other specs are x86-64's. -/
def defaultLayout : IR.Ty → IR.Layout
  | .int w | .byte w => ⟨w, defaultIntAlign w⟩
  | .arr n t =>
    let l := defaultLayout t
    ⟨8 * (n * l.allocSize), l.align⟩
  | .struct packed fs =>
    let r := defaultFields packed fs 0 1
    ⟨8 * IR.alignTo r.1 r.2, r.2⟩
  | t => t.layout
/-- `IR.Ty.layoutFields` under the default specifications. -/
def defaultFields (packed : Bool) : List IR.Ty → Nat → Nat → Nat × Nat
  | [], off, al => (off, al)
  | t :: ts, off, al =>
    let l := defaultLayout t
    let a := if packed then 1 else l.align
    defaultFields packed ts (IR.alignTo off a + l.allocSize) (max al a)
end

/-- `IR.Ty.fieldOffsetsFrom` under the default specifications. -/
def defaultOffsetsFrom (packed : Bool) : List IR.Ty → Nat → List Nat
  | [], _ => []
  | t :: ts, off =>
    let o := IR.alignTo off (if packed then 1 else (defaultLayout t).align)
    o :: defaultOffsetsFrom packed ts (o + (defaultLayout t).allocSize)

/-- `IR.Ty.prefAlign` under the default specifications: an integer wider than 32 bits takes
`i64:32:64`'s 8, an array its element's, a struct at least the aggregate spec's 8. -/
def defaultPref : IR.Ty → Nat
  | .int w | .byte w => if w ≤ 32 then defaultIntAlign w else 8
  | .arr _ e => defaultPref e
  | t@(.struct ..) => max 8 (defaultLayout t).align
  | t => t.prefAlign

/-- The ABI alignment of `t` is the same under LangRef's default specifications and x86-64's. -/
def abiAgrees (t : IR.Ty) : Bool := (defaultLayout t).align == t.abiAlign

mutual
/-- Everything but the ABI alignment of `t` is the same under both layouts: the size, the
allocation size and the preferred alignment of `t` and of every type in it, and the offsets of
every struct's fields. An integer agrees up to 64 bits (above, `i96` takes 12 bytes under the
default and 16 under x86-64, and the preferred alignments are 8 and 16); a struct may have fields
of other ABI alignments as long as they land at the same offsets (`{ i64, i64 }`). -/
def layoutAgrees : IR.Ty → Bool
  | .int w | .byte w => w ≤ 64
  | .arr _ e => layoutAgrees e
  | t@(.struct packed fs) =>
    layoutAgreesAll fs && IR.Ty.fieldOffsets packed fs == defaultOffsetsFrom packed fs 0 &&
      (defaultLayout t).bits == t.bits && defaultPref t == t.prefAlign
  | _ => true
/-- `layoutAgrees` of every field. -/
def layoutAgreesAll : List IR.Ty → Bool
  | [] => true
  | t :: ts => layoutAgrees t && layoutAgreesAll ts
end

mutual
/-- The bytes an access of `t` reads or writes are the same under both layouts: its size, the
offsets of every struct's fields in it, and the strides of its arrays (the allocation size of the
element). A scalar is its store size under both; the preferred alignment is never read. -/
def accessAgrees : IR.Ty → Bool
  | .arr _ e => accessAgrees e && (defaultLayout e).allocSize == e.allocSize
  | t@(.struct packed fs) =>
    accessAgreesAll fs && IR.Ty.fieldOffsets packed fs == defaultOffsetsFrom packed fs 0 &&
      (defaultLayout t).bits == t.bits
  | _ => true
/-- `accessAgrees` of every field. -/
def accessAgreesAll : List IR.Ty → Bool
  | [] => true
  | t :: ts => accessAgrees t && accessAgreesAll ts
end

end LLVM2Lean.Frontend.Elab
