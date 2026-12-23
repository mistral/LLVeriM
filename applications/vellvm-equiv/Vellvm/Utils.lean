/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Numeric.Rocqlib
import Vellvm.Utils.Assoc
import Vellvm.Utils.ListUtil
import Vellvm.Utils.IntMaps
import Vellvm.Utils.StringUtil
import Vellvm.Utils.BoolUtil
import Vellvm.Utils.OptionUtil
import Vellvm.Utils.ITreeUtil
import ITree.Core

/-!
# Utilities (Rocq: `Vellvm.Utils`)

Rocq's `Utils.v` re-exports `Numeric.Rocqlib` and the files of `Utils/`; here, imports of their
ports. Not imported, having no Lean file: `Utils.Tactics`, `Utils.RelationsUtil` (tactics, lemmas
and the relation `TT`) and `Utils.ZUtil` (its one definition, `concat_digits`, is not in the
closure).
`Utils.v` also exports ITree's `Basics.Monad` (`ITree.Core` here) and ExtLib's
`Structures.Functor`, which is Lean's `Functor`. It does not re-export
`Utils.DList`. Rocq's `Export` makes names available unqualified: open the namespaces
`Vellvm.Utils.ListUtil`, `Vellvm.Utils.IntMaps`, … where Rocq imports `Utils`.
-/
