import Equiv.Sim.VRetype
import Equiv.Sim.VTactic

/-!
# `vload`: `vstep` through loads

`vstep`'s set stops at a `load`: the read path (`read_dvalue`, `read_bytes`, `Read_byte`,
`read_byte_raw`) reads the memory state through `Mget`, and the bytes it returns carry a width
`veval` left unreduced (`xH.xO.xO.xO` against `memory_byte`'s `8`). `vload [conv, …]` alternates
`vstep` with that read path, the memory-state lookup, `vbindRet` and the re-typing dsimprocs
(`vretypeByte` for the loaded bytes), a bounded number of times. Used by the Vellvm sides of
D-0017, D-0018 and D-0025 (`Equiv.Sim.Examples`).
-/
open ITree Vellvm.Semantics.Handlers.Memory

namespace Equiv.Sim

/-- `vstepG [conv, …]`: `vstep` with getelementptr (`VGep.lean`) and the library-function table. On
main's `vstep` these are not in the default set (main's own D-0006 needs `eval_gep` folded), so
the Vellvm sides that run a `gep` (D-0014, D-0017, D-0019, D-0025) pass them here. -/
macro "vstepG" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  vstep [$ls,*, Vellvm.Semantics.Libraries._LIBRARIES, List.cons_append,
    Vellvm.Semantics.Operations.Gep.eval_gep, Vellvm.Semantics.Operations.Gep.handle_gep_ptr, gep_steps_I, gep_steps_64, gep_steps_32,
    gep_steps_h_array, gep_steps_h_array_64, gep_steps_h_array_32, gep_steps_h_nil, Functor.map, Vellvm.Semantics.Operations.Gep.gep_trunc_violated,
    Vellvm.Semantics.Operations.Gep.gep_flags_violated, Vellvm.Semantics.Operations.Gep.gep_offset, Vellvm.Semantics.EOU.catch_pois])

/-- `vstep` through loads: repeats `vstep`, the read path of `load` (`read_dvalue` down to
`read_byte_raw`), the memory-state lookups, `vbindRet` and the re-typing dsimprocs, 12 times
(each round is a no-op once nothing applies). -/
macro "vload" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  vstepG [$ls,*, vretypeByte, vretypePair, vretype, memM_interp_Mget, memM_interp_Mret, memM_interp_Mput]
  iterate 12 (
    (try vstepG [$ls,*, vretypeByte, vretypePair, vretype, memM_interp_Mget, memM_interp_Mret, memM_interp_Mput])
    (try simp (config := {decide := true}) only [vretypeByte, vretypePair, vretype,
        Vellvm.Semantics.LLVMEvents.load, Vellvm.Semantics.Implementations.Memory.read_dvalue,
        Vellvm.Semantics.Implementations.Memory.read_bytes,
        Vellvm.Semantics.Interfaces.Memory.MemoryModelPrimitives.read_byte,
        Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV,
        Vellvm.Semantics.Implementations.Memory.Read_byte, Vellvm.Semantics.Implementations.Memory.read_byte_raw,
        Vellvm.Semantics.Implementations.Memory.read_byte_raw_mem,
        Vellvm.Semantics.Interfaces.Memory.state_get_memory,
        Vellvm.Semantics.Implementations.Memory.MemoryModelStateV, Vellvm.Utils.IntMaps.IM.find,
        Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, TreeMap_getElem?_empty, veval,
        Vellvm.Semantics.Interfaces.Memory.get, memS_bind_eq, memS_pure_eq, memS_bind_Mget,
        memS_bind_assoc, memM_interp_Mget, Vellvm.Semantics.Attributes.assert_load_dereferenceable,
        Vellvm.Semantics.DynamicValues.dvalue_well_defined,
        Vellvm.Semantics.DynamicValues.dvalue_base_well_defined, ObsV_Tau])
    (try dsimp only [vbindRet]))))

end Equiv.Sim
