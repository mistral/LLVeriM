import LLVM2Lean.Tests.Bench.B2.StrLen
import LLVM2Lean.Tests.Bench.OwnTests.StrLenFast
import LLVM2Lean.IR.Own.Concrete
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# B2 `str_len`'s native contract applies: concrete states

`LLVM2Lean/Tests/Bench/B2/StrLen.lean`'s `str_len_rel` asks `Mem.Wf` at the call, beside the string as loads
see it. It holds of a concrete state: a global block holding the string `"a"` (the bytes `97, 0`),
from the empty memory: well-formed, the string as loads see it, from a state where nothing is
active.

A second state stores the string as a pointer's bytes: `IntArr` reads them as their address byte,
`str_len_rel` applies there too, and owned data bytes (`ownBytes`) do not hold of them
(`fragMem_not_ownBytes`).

`str_len_call` itself applies at the first state, the string owned with its read guards read off
that state's memory (`own_strG`, `str_len_call_applies`), and so does the guarded load of a byte
that `str_len`'s walk takes (`ltripleL_loadInt8G`, `loadInt8G_applies`). The body's contract on
the fast path (`StrLenFast.lean`'s `str_len_body`: the guards kept, an innermost frame owning no
block) applies at the same memory with a frame pushed, as at a callee's entry (`stStrF`,
`str_len_body_applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.OwnTests.StrLenConcrete

open BenchProofs.B2 BenchProofs.B2.StrLen MProp

/-- The block holding `"a"`. -/
def strMem : Mem := globalsMem [{ size := 2, bytes := [.bits 97#8 0, .bits 0#8 0] }]

/-- The string's pointer. -/
def strPtr : Ptr := gptr 0

/-- The caller state: the string's memory, nothing active. -/
def stStr : St := { mem := strMem }

/-- **A string stored as a pointer**: two global blocks of eight bytes, the second holding a
pointer to the first (address `0x10`); read as `i8` values, its bytes are `0x10, 0, …`, the string
`"\x10"`. -/
def fragMem : Mem := globalsMem [{ size := 8 }, { size := 8, bytes := Ptr.frags (gptr 0) }]

def fragPtr : Ptr := gptr 1

def stFrag : St := { mem := fragMem }

section
variable {w : Who}

theorem strMem_wf : strMem.Wf := globalsMem_wf _ _

theorem strMem_intArr : IntArr strMem 8 1 1 strPtr (Str [97#8]) := by decide +kernel

theorem fragMem_wf : fragMem.Wf := globalsMem_wf _ _

theorem fragMem_intArr : IntArr fragMem 8 1 1 fragPtr (Str [0x10#8]) := by decide +kernel

/-- `str_len_rel` at the concrete state: `str_len("a")` returns 1. -/
example :
    wp (Module.call {} lenMod ⟨.fn 0, [.ptr (.val strPtr)], [], {}⟩ : M Ret)
      (Post stStr strPtr [97#8]) ET Orc.zero stStr [] :=
  (str_len_rel strPtr [97#8] (by decide) (by decide) [] stStr).le_wp Orc.zero stStr []
    ⟨rfl, List.not_mem_nil,
      .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false,
      strMem_intArr, strMem_wf, by decide +kernel⟩


/-- **The pointer's bytes are not owned data bytes**: `str_len_call` (over `ownBytes`) says nothing
of `stFrag`, whose string `IntArr` reads. -/
theorem fragMem_not_ownBytes (π : Perm) : ¬ own (ownBytes fragPtr π (Str [0x10#8])) fragMem := by
  rintro ⟨b, c, hj, hb⟩
  have h := Res.cell_of_join (μ := Mem) hj (hb.1 (2, 0) ⟨rfl, Nat.le_refl _, by decide⟩)
  revert h
  decide

/-- `str_len_rel` at a string stored as a pointer's bytes: `str_len` returns 1. -/
example :
    wp (Module.call {} lenMod ⟨.fn 0, [.ptr (.val fragPtr)], [], {}⟩ : M Ret)
      (Post stFrag fragPtr [0x10#8]) ET Orc.zero stFrag [] :=
  (str_len_rel fragPtr [0x10#8] (by decide) (by decide) [] stFrag).le_wp Orc.zero
    stFrag [] ⟨rfl, List.not_mem_nil,
      .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false,
      fragMem_intArr, fragMem_wf, by decide +kernel⟩


/-- `"a"` and its terminator, owned in full with their read guards, in `strMem`. -/
theorem own_strG : own (ownBytesG strMem strPtr Perm.full .read (Str [97#8])) strMem :=
  own_ownIntsG_of (by decide +kernel) (own_ownArr_of_holds (by decide +kernel))

/-- **`str_len_call` applies at a concrete state**: `"a"` owned with its read guards at `stStr`,
the guards read off `stStr`'s own memory. -/
theorem str_len_call_applies :
    Concrete.Applies (str_len_call (w := w) strPtr Perm.full [97#8] (by decide) (by decide) []
      strMem stStr) stStr := by
  concrete_applies

/-- The fact on the state the guarded load takes: the guards of `strMem` hold. -/
def ΦS (s : St) : Prop := GuardsKept strMem s.mem

/-- `"a"` and its terminator, owned in full in `strMem`. -/
theorem own_str : own (ownBytes strPtr Perm.full (Str [97#8])) strMem :=
  own_ownArr_of_holds (by decide +kernel)

/-- **The guarded load of byte 0 of `"a"` applies at `stStr`** (`ltripleL_loadInt8G`), the string
owned with its read guards. -/
theorem loadInt8G_applies :
    Concrete.Applies (ltripleL_loadInt8G (q := strPtr) (π := Perm.full) (acc := .read)
      (bs := Str [97#8]) ΦS (fun _ h => h) 0 MProp.emp (fun _ _ _ _ => False) DivPost.total
      (by decide) rfl) stStr :=
  fun _ _ => ⟨strMem_wf,
    own_mono (fun _ h => ⟨.refl _, by decide +kernel, by rw [sep_emp]; exact h⟩) own_str⟩

/-- `strMem` with a frame pushed: the innermost frame owns no block, as at a callee's entry. -/
def strMemF : Mem := globalsMem [{ size := 2, bytes := [.bits 97#8 0, .bits 0#8 0] }] 1

/-- The body's state: `strMemF`, nothing active. -/
def stStrF : St := { mem := strMemF }

/-- What `str_len`'s body keeps of the state holds at `stStrF`: the fast path, the guards of its
own memory, an innermost frame owning no block. -/
theorem inv_stStrF : StrLenFast.Inv strMemF stStrF :=
  ⟨rfl, .refl _, ⟨_, _, rfl, rfl⟩⟩

/-- **`str_len`'s body contract applies at a concrete state** (`str_len_body`): `"a"` owned with
its read guards at `stStrF`, the guards read off `stStrF`'s own memory. -/
theorem str_len_body_applies (call : CallTarget → M Ret) :
    Concrete.Applies (StrLenFast.str_len_body (w := w) strMemF strPtr
      Perm.full [97#8] (by decide) (by decide) call) stStrF :=
  fun _ _ => ⟨globalsMem_wf _ _, own_pure_and inv_stStrF
    (own_ownIntsG_of (by decide +kernel) (own_ownArr_of_holds (by decide +kernel)))⟩

end

end BenchProofs.OwnTests.StrLenConcrete
