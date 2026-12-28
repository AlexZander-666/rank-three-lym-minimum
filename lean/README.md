# Exact minimum LYM weight through rank three

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology.

The main declaration is `RankThree95.exact95` in [Main95.lean](Main95.lean).
It has type `RankThree95.Exact95`. See [Target95.lean](Target95.lean) for
the statement, [Domain95.lean](Domain95.lean) for the full Boolean lattice
and [Arithmetic95.lean](Arithmetic95.lean) for the six equality rows.
[Audit95.lean](Audit95.lean) independently assigns the proof to the expanded
conjunction, then displays the types and axioms of all named declarations.

Use Lean 4.33.1 and the Git revisions in lake-manifest.json. In this directory,
run `lake exe cache get` in a clean checkout to prepare the dependencies.
For the serial check use `bash replay.sh` with no existing project output
in .lake/build/lib/lean. Alternatively set PACKAGES to an absolute directory
of the already built, pinned Git dependencies. The script checks each pin,
compiles one project module at a time and calls leanchecker for each.
The proof uses no external computational certificate.

Bowen Zuo provided the ideas, decisions and methods. AI assisted with writing code.
