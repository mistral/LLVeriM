<!-- This repository takes no pull requests for now: it holds copies of the packages' releases
(README.md, "Contributions and maintenance"). Please open an issue instead, with the change you
propose; a fix described in an issue is welcome. -->

<!-- The sections below are those of a pull request in the team's repository (AGENTS.md, "Pull
requests"), which AGENTS.md, DESIGN.md and llvm2lean/CONTRIBUTING.md cite. Fill in each section that
applies and delete the others. -->

**What changes:** <!-- the change and why, one idea per commit; each question that the rules settled, with the form they gave (DESIGN.md, "A design change", step 1); for a fix, the rule it restores and every place where that rule applies, each fixed or listed as a known limit (DESIGN.md, "A fix covers its class"); for each changed, renamed or removed declaration, the texts that name it, updated (DESIGN.md, "A claim says what its theorem proves") -->

**For requirers** (`fvm/CONTRIBUTING.md`, "Versions and tags"): <!-- each change that breaks code requiring this package, with what to do about it: a rename as `old → new` (its deprecated alias: `fvm/CONTRIBUTING.md`, "Keeping languages in step"); a changed statement, definition, instance or `@[simp]` lemma; a new field or toolchain. Or "none". -->

**Checks:** <!-- the checks run, on each commit: for fvm/, `sh scripts/check.sh` and `lake test` from fvm/, and the manual's build; for a language or an application, the checks of its AGENTS.md and FVM's three gates, layers, axioms and citations (AGENTS.md, "Checking a change"); each check added, removed or disabled, and the claims that rested on a removed one -->

**Asked for by a language, or generic:** <!-- for a change to fvm/ that a language needs: which language and why, and the language's branch that builds on this one and uses the change; for a generic piece that no language has asked for: what it serves and which kind of language could use it. Either enters as provisional: add it to the list of provisional pieces (`fvm/CONTRIBUTING.md`, "Versions and tags") -->

**Validation:** <!-- for a language, or an application with a validation: the validation run (against which reference, where, with what result), and each verdict that changed, with its reason; or why no validation needed rerunning -->

**Review:** <!-- for a change to a semantics or a claim: who or what reviewed it, independent of its author (AGENTS.md, "Pull requests"), and what was compared with what: each reading with the clauses of the specification, each claim with its theorem's statement, each text the change touches with the code (DESIGN.md, "A design change", step 6) -->

**Design:** <!-- for a choice put to the maintainers (DESIGN.md, "A design change", step 7), its design record (DESIGN.md, "The design record"): the question; the sources and their pins; the options, the exact form first; the check of each; the recommendation; the questions to settle before the merge -->
