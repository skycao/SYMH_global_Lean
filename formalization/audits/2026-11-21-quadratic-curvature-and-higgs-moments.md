# Higher moments of tested quadratic curvature and Higgs bands

This partial delivery for [#106](https://github.com/skycao/SYMH_global_Lean/issues/106)
proves the tested quadratic moments at pinned TeX L10995–10996. The
curvature result uses the second moments landed in
[#154](https://github.com/skycao/SYMH_global_Lean/pull/154).

| File | SHA-256 | Independent Claude Opus review |
| --- | --- | --- |
| `Stochastic/SecondChaosMoments.lean` | `e4d084bf79b791ee3554adff125d8b0b808d39a5935bfd37cad74281d215bd30` | `b96ee120-d250-4201-aafc-32cbfb7da25e`, PASS |
| `Stochastic/QuadraticHigherMoments.lean` | `18d4f6d7a975d64c7fe602324d31c45e947ad685fd093172fe9c11cb44060225` | `6c5219e5-33e5-41f9-81fd-d08eef655913`, scoped PASS |
| `Stochastic/CylindricalScalarTimeIntegral.lean` | `37d939f12eaa6733e29c010d75bb257dd1b30c8b696af384e649f9c826fe2542` | `69d3eeb8-16a2-4962-8634-cc92d17ce2ac`, PASS |
| `Stochastic/QuadraticBandAssembly.lean` | `449a778ae5b1f94024625413217e62674cb7d86c2f25df05d06c92a29d7067cc` | `69d3eeb8-16a2-4962-8634-cc92d17ce2ac`, PASS |
| `Stochastic/HiggsQuadraticBandMoments.lean` | `ed72d3eefb95fb81d0374fe6d3a05b7759dadb1bdb9c150fe1f7bb5aa0608197` | `69d3eeb8-16a2-4962-8634-cc92d17ce2ac`, PASS |

The second-chaos estimate gives `‖Z‖ₚ ≤ 24p ‖Z‖₂` for each real
`p ≥ 1`. Its proof passes from centered Gaussian pairs and their finite
diagonalization to the closed span and then to Bochner integrals. For the
actual curvature and Higgs bands, the centered versions are driven by the
same Wiener process, agree at each positive time with the lower-cutoff
limits, and have pointwise and ordinary sample time-integral estimates.
The covariance support yields the narrower-band time gain, which the
higher moment estimate preserves.

The two scalar row lemmas are exposed with their statements and proofs
preserved. The Higgs specialization uses the projected Higgs noise and
its scalar kernel row bound. The focused builds and 14 exact importing
checks passed with only the standard Lean axioms.
