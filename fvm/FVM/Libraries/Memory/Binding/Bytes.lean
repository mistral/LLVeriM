import FVM.Libraries.Memory.Binding.Bytes.Lab
import FVM.Libraries.Memory.Binding.Bytes.Req
import FVM.Libraries.Memory.Binding.Bytes.Onto
import FVM.Libraries.Memory.Binding.Bytes.Extend
import FVM.Libraries.Memory.Binding.Bytes.OneThread
import FVM.Libraries.Memory.Binding.Bytes.Lawful
import FVM.Libraries.Memory.Binding.Bytes.Rule
import FVM.Libraries.Memory.Binding.Bytes.Race

/-!
# The byte binding

Part of the library `Memory.Binding`, naming no language: the binding of the
library's memory models to an instance whose accesses read and write memory byte by byte,
generic in the access modes `Md` (`ModeClass`), the blocks `Blk`, the bytes `V` and the initial
value of a byte (`ByteInit`). A language instantiates it at its own access modes, blocks and
bytes, and may name the bindings and models it gets by abbreviations of its own.

* `Bytes.Lab`: locations, byte modes and their classification (two byte modes are apart when
  their access modes are or their extents differ), byte labels (`ILab.expand`).
* `Bytes.Req`: the requests, the guessing and sequential memories, the bindings
  (`byteBinding`), the models and bindings indexed by base, update atomicity and tearing
  (`byteModel`, `byteBind`), and the obligations that hold for every model.
* `Bytes.Onto`, `Bytes.Extend`, `Bytes.OneThread`: decoder completeness, the decoder's
  nonemptiness, one-thread agreement.
* `Bytes.Lawful`: lawfulness for a model fit for bytes and for every fit index.
* `Bytes.Rule`: the bindings under the race rule (a racing read reads the initial value),
  lawful on whole runs.
* `Bytes.Race`: race freedom and DRF-SC from the pool logic over byte labels, and the byte
  accesses of a step.
-/
