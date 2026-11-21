# Linear stochastic cutoffs and integrated bands

This partial delivery for [#106](https://github.com/skycao/SYMH_global_Lean/issues/106) covers the actual linear scalar and curvature kernels with the prescribed regulators. The kernel terms match the pinned TeX L7853–7875. The time-integrated moments cover order zero in L10780–10808 for each fixed spatial point and deterministic time interval.

The initial-face cutoff removal, continuous modifications at fixed regulator and scalar and curved squared-row bounds passed independent Claude Opus reviews `572e58f0`, `d8bee6e8`, `c9db1eb5`, `bc7c8cc6` and `8d12c07d`. The subsequent independent reviews checked the following exact files.

| Exact component | Independent Claude Opus review |
| --- | --- |
| Curvature time localization and the integrated variance gain | `02847948-0db6-432a-beb3-e63ccc01cea2` |
| Samplewise time integral and actual mixed lower-limit identity | `a11a1f1c-d771-4dd4-8a37-bd40f911667e` |
| Curvature cutoff comparison using the same Wiener process | `0ff3ab47-af12-4848-8f77-101eaa4eb0e2` |
| Dyadic cutoff convergence on one event for all cutoffs and bands | `05675d73-d287-4ac3-9233-cdb6586dfb30` |
| Independence across two admissible profiles in the integrated curvature limit | `8d7f5878-6d93-4d3f-983e-14790bf723f4` |
| Frozen Higgs projection of cylindrical Wiener noise and scalar integrated moments | `c8410999-f596-4d1f-975e-8f151de39705` |
| Finite dyadic reconstruction of the undivided regulated curvature and Higgs integrals | `e329bf2b-5013-4d28-bd65-d085b13ffea9` |

The same-noise result gives a quantitative difference bound for the finite integrated band sums and their common almost-sure limit for each fixed spatial point and interval. The source partition of unity identifies the sums with the undivided regulated integrals. Constants have the dependencies in the checked statements. The higher covariant derivatives, uniform space-time bounds, quadratic renormalization and nonlinear cutoff limits remain in the campaign.

The focused build and all 71 exact importing checks passed. The axiom outputs contain only `propext`, `Classical.choice`, and `Quot.sound`.
