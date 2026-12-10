# Mathematical differences

The comparison uses arXiv:2602.08739v1. The main formalised results use
C01–C04 below. Scope limitations L01–L03 describe the declarations actually
provided. Observations O01–O02 concern statements outside the proved results.

## Printed formulas and finite domains

### C01 — §1.1 circular ensemble normalizer

The printed denominator has Γ(1+β/2) once. Dyson's integral requires
Γ(1+β/2)^N. At β=4,N=2 the normalized Haar mean of the fourth chord power
is 6; the printed expression would give 12. The law is normalized by its
actual mass, with the formula proved by `circularZ_eq_dysonCircularZ` in
[SineBetaMom/DysonBridge.lean](SineBetaMom/DysonBridge.lean). The probability
law underlying Theorem 1.7 uses this normalization.

### C02 — Theorem 1.8 (12) and Lemma 2.13

The printed correlation coefficient omits Γ(1+β/2)^m. Multiplication by this
factor follows from C01 and the finite factorial identity in Proposition 2.5.
At m=1 the resulting intensity is 1/(2π), including β=4. The explicit
coefficient is `correlationConstantDysonProposal` in
[SineBetaMom/Constants.lean](SineBetaMom/Constants.lean), with its limit in
[SineBetaMom/CorrelationPrefactor.lean](SineBetaMom/CorrelationPrefactor.lean).
`theorem1_8_checked` and `corollary1_9_checked` use this coefficient.
The moment coefficient (10) retains its printed value.

### C03 — Theorem 2.11 (18), spatial distances

Ordinary distances cannot yield the printed bound uniformly over all real
tuples at fixed N because the finite polynomial is periodic. With one
positive exponent δ and x=2πNj, its normalized value is one, whereas the
printed decaying bound tends to zero. Replace both distance families by
N‖exp(ix/N)−exp(iy/N)‖, including distances to zero. `scaledChord` and
`theorem2_11` are in [SineBetaMom/Ensembles.lean](SineBetaMom/Ensembles.lean);
`prove_theorem2_11` proves this bound. The fixed-tuple limit of the chord is
the Euclidean distance, preserving Corollary 2.12.

### C04 — Propositions 2.14–2.17, finite charts and domination

The finite density and tail estimates use the principal chart [-πN,πN).
The finite point density is extended by zero off that chart. The tail in
Proposition 2.16 is chart-restricted, and dominated convergence in Proposition
2.17 uses a chart indicator and a reflected-coordinate majorant to handle
wraparound. Proposition 2.14 is expressed as a scaled collision limit.
See [SineBetaMom/FiniteFactorial.lean](SineBetaMom/FiniteFactorial.lean),
[SineBetaMom/SpatialLimit.lean](SineBetaMom/SpatialLimit.lean),
[SineBetaMom/SupercriticalDCT.lean](SineBetaMom/SupercriticalDCT.lean), and
[SineBetaMom/RadialIntegrability.lean](SineBetaMom/RadialIntegrability.lean).
These repairs support both main limiting arguments with the stated constants.

## Alternative proof and scope

### A01 — Proposition 2.8 product identification

A general Cartwright multiplicative constant can be complex. The implementation
uses the real-on-real specialization, normalization at zero and a real test
argument near zero to identify the reciprocal sum without logarithm-period
ambiguity. See [SineBetaMom/SecularProducts.lean](SineBetaMom/SecularProducts.lean)
and [SineBetaMom/CartwrightCircleConvergence.lean](SineBetaMom/CartwrightCircleConvergence.lean).
The normalized product conclusion is the same.

### L01 — Propositions 3.3 and 3.4

`SzegoMomentDyadicEstimate33` and `SzegoMomentGrowth` are integrated
expectation inequalities. The printed a.s. conditional versions are stronger.
The sharp estimate uses the integrated consequences. See
[SineBetaMom/SzegoGrowth.lean](SineBetaMom/SzegoGrowth.lean).

### L02 — Equation (20)

Local count couplings and compact factorial tests supply the limit needed by
Theorem 1.8. A standalone weak convergence theorem on the space of random
point measures is outside scope. See
[SineBetaMom/SineLocalLimitBridge.lean](SineBetaMom/SineLocalLimitBridge.lean).

### L03 — Further comparisons

Equation (14), the unnumbered identity following Corollary 1.9 and the GMC
claims in Remark 2.4 have no standalone proved export here. Their omission
does not affect the checked main statements.

## Observations outside the formalised scope

### O01 — Unnumbered identity at the end of §1.3

Combining the printed moment constant with C02 changes the coefficient of
the weighted correlation integral to
π β^β / (2^(β−1) Γ(1+β/2)^2). The printed coefficient lacks the Gamma
factor in the denominator. This is an algebraic consequence of the constants
in [SineBetaMom/Constants.lean](SineBetaMom/Constants.lean); the integral
identity itself is outside coverage.

### O02 — Remark 2.4, GMC denominator

The printed Γ(1−2s/β)^k differs from Γ(1−2s²/β)^k obtained by substituting
γ=2s/√β into the Fyodorov–Bouchaud formula Γ(1−γ²/2)^k. At k=1 the latter
cancels the numerator, as required by the unit first moment. This background
GMC formula is outside the formalisation and the main proof dependency graph.
