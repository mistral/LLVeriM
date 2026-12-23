import FVM.Tests.Core.Memory.Wasm.Bytes
import FVM.Tests.Core.Memory.Wasm.Linear
import FVM.Tests.Core.Memory.Wasm.LinearLaws
import FVM.Tests.Core.Memory.Wasm.LinearExamples

/-!
# Wasm's linear memories: a second instance of the memory interface

WebAssembly's (Wasm's) linear memories (Wasm 3.0, single-threaded) as a `MemModel` instance,
lawful for the three type classes of laws (`LawfulMemModel`, `ReadDetMemModel`,
`CoherentMemModel`), with concrete runs checked by the kernel. Beside the toy memory
(`FVM/Tests/Core/Memory/Toy.lean`), it checks the memory interface (`FVM/Core/Memory/Model.lean`)
against the memory of a real language.

* `Wasm/Bytes.lean`: little-endian byte codecs.
* `Wasm/Linear.lean`: the instance, its operations and footprints.
* `Wasm/LinearLaws.lean`: the three type classes.
* `Wasm/LinearExamples.lean`: concrete runs, and a law at work (`trap_transfers`).

The modules cite the WebAssembly specification's repository (github.com/WebAssembly/spec, commit
`e22ec2272bfb`) by path and line: `S3/` is its `specification/wasm-3.0/`, where `4.0`, `4.3`,
`4.4` and `7.1` stand for the files `4.0-execution.configurations`, `4.3-execution.instructions`,
`4.4-execution.modules` and `7.1-soundness.configurations` (`.spectec`), and `doc/` is its
`document/core/`. A citation that starts with `:` is in the file cited just before it.
-/
