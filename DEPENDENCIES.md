# Dependencies

Lean is pinned by `lean-toolchain` to `v4.36.0-rc1` (compiler
`c9afcddf514a6772bd4d649f7cfc04eff0b9f15e`). The TOML Lake configuration
retains its library names, options and default `SineBetaMom` target.

The required CβE source is bundled as the local package `cbetae-moments` in
`vendor/cbetae-moments`, with namespace `CBetaE`. Its only external dependency
is the same pinned Mathlib. The complete companion mathematical source is
included to preserve its import interfaces. Its other paper interfaces may
have explicit hypotheses such as the Matsumoto identity; the two imported
production interfaces here have checked proofs without those hypotheses.

`CBetaE.DysonNormalization` supplies `CBetaE.integral_cbetaDensity` for every
natural rank and β>0. `CBetaE.DirichletIntegral` supplies
`CBetaE.lintegral_dirichlet_simplex` for positive exponent parameters and
positive simplex scale. `SineBetaMom.DysonBridge` transports normalized Haar
in turns to radians; `SineBetaMom.SpectralWeightLaw` specializes the simplex
integral to Dirichlet weights with parameter β/2. No companion source depends
on another local package.

| Public external package | Fixed revision |
|---|---|
| mathlib | `625d8914199bc567cca9b91f90e8e5afafa5ae51` |
| plausible | `c2d7840c65673533e15b499f25beecdc6227f7d8` |
| LeanSearchClient | `9d39f9bb0c30aa2f6200808805ff16e6ce950890` |
| importGraph | `b3cc36c295aa5e3e3c0197b09a6556298e710447` |
| proofwidgets | `17137fad38a2cc782ff00b323a13c3a991d085ab` |
| aesop | `cbdde3aa2665915fb286c48bcd4cdf885c629511` |
| Qq | `6d26f8bb4b2bb78f929ad160feac508866821316` |
| batteries | `4453b52d2468f4c346a8711d728c0742e7483c9b` |
| Cli | `34d2efffcb6dc8d5f3537cf6a7f88bfaa999ec49` |

The exact public URLs and revisions occur in `lake-manifest.json` and
`verification/source.json`. Public dependencies retain their licences.
The bundled companion source is Apache-2.0, as is this distribution.
Comparator entry modules retain their names and use `srcDir = "comparators"`.
