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

The optional Comparator run, standalone proof-export replay and
`verification/Check.lean` consumer have not been rerun for this release.
The clean default-library build below checks the packaged Lake arrangement
and its required companion imports. The historical Comparator and kernel
results retain the scope described above.

## Clean source build, 10 December 2026

The default `SineBetaMom` library build passed from a fresh checkout of release
source commit `be121e8fe6c698ff529386ef7039052cd46b8b70`, with exit status 0.
The checkout fetched the nine public Git dependencies at their exact lockfile
revisions. It began with no pre-existing project or dependency `.olean` files.
The companion source came exclusively from `vendor/cbetae-moments` in that
release source. No private companion checkout or development artifact was used.

The environment was Debian GNU/Linux 13, Linux x86_64, with Lean
`v4.36.0-rc1`, compiler `c9afcddf514a6772bd4d649f7cfc04eff0b9f15e`.
The command was `taskset -c 0,1,2,3 lake build`, with a 64 MiB stack limit.
It completed 9002 Lake jobs and compiled 648 owned library modules.
The remaining 11 production modules lie outside the default import closure.
An explicit supplementary `lake build +Module:irArts` invocation compiled
those modules in the same isolated checkout, also with exit status 0.
All 659 owned library modules have compiled artifacts. Neither build emitted
production proof-hole diagnostics. Existing linter warnings
remain in the log. This build did not invoke the optional Comparator targets,
independent kernel checkers or proof exports.

The source checker initially rejected the root `.git` metadata of an ordinary
checkout. Its check now accepts the checkout's root metadata and continues to
reject nested repositories and symlinks. The corrected lightweight checker
passed in the release checkout, and a negative nested-repository test passed.
This repair changes no Lean source, toolchain, dependency, Lake setting or
comparator configuration. All 1042 Lean inputs and all build inputs in the
final reported tree match the tested source byte for byte.

[Build summary](verification/evidence/clean-build-2026-12-10/build-summary.log) ·
[Complete compressed build log](verification/evidence/clean-build-2026-12-10/build.log.gz) ·
[Supplementary production-module build](verification/evidence/clean-build-2026-12-10/supplementary-build.log.gz) ·
[Source and environment record](verification/evidence/clean-build-2026-12-10/result.json)
