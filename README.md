# Moments of CβE field partition function, Sine beta correlations and stochastic zeta

Lean formalisation of the supercritical moment asymptotics and Sine beta
correlation formulas in Assiotis–Najnudel, arXiv:2602.08739v1 (9 February 2026).
The main results are Theorems 1.7 and 1.8, the sharp multipoint estimate in
Theorem 2.11, and Corollaries 1.9 and 2.12. The correlation formula includes
boundedness, continuity and strict positivity of its expectation factor.

The root module is `SineBetaMom.lean`. Mathematical declarations retain the
`SineBetaMom` namespace. The theorem comparisons use `PaperComparator`.
Lean is pinned to `v4.36.0-rc1`; Mathlib and its public dependencies are pinned.
The necessary circular beta ensemble source is bundled in `vendor/cbetae-moments`.

```sh
lake build
python3 verification/check.py
bash scripts/verify.sh
bash scripts/verify-comparator.sh --independent
```

The Python command performs lightweight source checks. The shell commands
run Comparator and compiled checks and require Linux and working Bubblewrap
user namespaces. `--independent` runs all bundled kernel checkers.

See [CORRESPONDENCE.md](CORRESPONDENCE.md) for exact scope and conventions,
[CORRECTIONS.md](CORRECTIONS.md) for differences from printed statements,
[DEPENDENCIES.md](DEPENDENCIES.md) for dependency and licence details,
[VERIFICATION.md](VERIFICATION.md) for reproduction, and
[VERIFICATION_REPORT.md](VERIFICATION_REPORT.md) for completed checks.

Distributed under the [Apache License 2.0](LICENSE). Required notices are
listed in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
