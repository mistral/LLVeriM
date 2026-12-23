import FVM.Libraries.FrontendKit.Sha256

/-!
# SHA-256 of the verified module's text

The digest of the verified module's text (`llvm2lean-run --emit-verified`, `Frontend.verifiedDigest`)
is the toolkit's FIPS 180-4 SHA-256 (`FrontendKit/Sha256.lean`). Its names are re-exported here
under the front end's namespace. Checked against `shasum -a 256` on emitted modules
(`LLVM2Lean/Tests/InterpCli/emit.sh`).
-/

namespace LLVM2Lean.Frontend.Sha256
export FVM.FrontendKit.Sha256 (roundK initH rotr pad word compress digest hex8)
end LLVM2Lean.Frontend.Sha256

namespace LLVM2Lean.Frontend
export FVM.FrontendKit (sha256Hex)
end LLVM2Lean.Frontend
