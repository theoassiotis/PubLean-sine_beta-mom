# Verification report

## Historical checks, 5 December 2026

The preceding mathematical source passed a clean Linux sandboxed Comparator
run for all nine `PaperComparator` targets, with exit status 0. The exported
types and shared definitions matched, and the solution closure used only
`propext`, `Classical.choice` and `Quot.sound`. Lean paranoid, lean4lean,
nanoda, con-leche, con-ron and Lean default all accepted. lean4lean reported
79,262 declarations; con-leche and con-ron each reported 79,261.

A separate default Comparator replay of the same exports also exited 0.
The ordinary project build passed in 8,995 Lake jobs. The solution axiom
probe and ordinary kernel replay each exited 0. These checks apply to the
historical inputs, before local dependency vendoring and comparator relocation.

The first launcher invocation failed because `/run/user` was absent in its
container. Host UID-map restrictions and the default container namespace
profile also prevented earlier launcher probes. An offline non-root container
with namespace and proc-mount support then ran Comparator with its inner
Bubblewrap sandbox enabled. No failed launcher is counted as acceptance.

[Comparator output](verification/evidence/comparator-summary.log) ·
[Default replay](verification/evidence/comparator-default-from-export.log) ·
[Axiom reports](verification/evidence/solution-axioms.log) ·
[Ordinary replay](verification/evidence/solution-kernel-replay.log) ·
[Ordinary build](verification/evidence/ordinary-build-summary.log) ·
[Startup failure](verification/evidence/comparator-startup-retry.log)

## Source preparation checks, 6 December 2026

The packaged mathematical Lean sources preserve the executable token streams
of the historically checked input sources. Public dependency revisions and
Lean version are preserved. Comment edits, the local companion path, comparator
source directory and release verification entry points are packaging changes.
The lightweight inventory, hash, import completeness, documentation link,
content and script-syntax checks passed. `verification/check.py` records the
public contracts and validates the final file inventory.

The historical logs are excerpts with paths and preparation material removed.
`verification/evidence/provenance.json` records original and excerpt hashes.
The original raw logs are retained separately.
`verification/evidence/source-binding.json` maps historical input hashes to
packaged paths and executable token hashes. Historical source hash checks
bind the main mathematical inputs; the companion source has been compared
with its pinned input tree. These checks establish source preservation.

This packaged snapshot has not undergone a fresh clean build, Comparator
run or standalone proof-export replay. The relocated Lake arrangement,
verification/Check.lean and shell entry points have not been compiled or
executed as a full verification campaign. A subsequent clean build and
Comparator run are needed to establish acceptance of this exact package.
