import Equiv.Ops.MemIntrCopy
import Equiv.Ops.LiveBound

/-!
# `llvm.mem*` keep F3's side invariants

`InstrF3.MemF3` is `MemInv`, `LiveBound.SizeBound`, `LiveBound.NoCopy` and `PtrFragCanon`. The
call site needs the four after an `llvm.memset`/`memcpy`/`memmove`: `MemInv` comes from the exec
lemmas (`memsetExec_agree`, `memcpyExec_agree`, `memmoveExec_agree`) and `PtrFragCanon` from
`PtrRun` (`memset_i8`/`memset_poison`/`memcpy`/`memmove`). `SizeBound` and `NoCopy` read only the
block records (`meta?`), which the three operations do not change (`MetaSame`): they write bytes.
-/

namespace Equiv.Ops
open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Bridge (MemMap)

/-- The block records of `m'` are `m`'s. -/
def MetaSame (m m' : Mem) : Prop := ∀ b, m'.meta? b = m.meta? b

theorem LiveBound.SizeBound.of_metaSame {μ : MemMap} {m m' : Mem} (h : LiveBound.SizeBound μ m)
    (he : MetaSame m m') : LiveBound.SizeBound μ m' := fun aid b base k hι hk hal =>
  h aid b base k hι (by rw [← he b]; exact hk) hal

theorem LiveBound.NoCopy.of_metaSame {m m' : Mem} (h : LiveBound.NoCopy m) (he : MetaSame m m') :
    LiveBound.NoCopy m' := fun b k hk hal => h b k (by rw [← he b]; exact hk) hal

theorem metaSame_memset {m m' : Mem} {dst : PPtr} {v : PVal 8} {n : Nat}
    (h : Mem.memset m dst v n = .ok m') : MetaSame m m' := (memset_ok h).1

theorem metaSame_memcpy {m m' : Mem} {D S : Ptr} {n : Nat}
    (h : Mem.memcpy m (.val D) (.val S) n = .ok m') : MetaSame m m' := by
  rcases memcpy_okL h with ⟨-, rfl⟩ | ⟨ks, -, -, rfl⟩
  · exact fun _ => rfl
  · exact fun b => Mem.meta?_writeBytes _ _ _ _ b

theorem metaSame_memmove {m m' : Mem} {D S : Ptr} {n : Nat}
    (h : Mem.memmove m (.val D) (.val S) n = .ok m') : MetaSame m m' := by
  rcases memmove_okL h with ⟨-, rfl⟩ | ⟨ks, -, -, rfl⟩
  · exact fun _ => rfl
  · exact fun b => Mem.meta?_writeBytes _ _ _ _ b

end Equiv.Ops
