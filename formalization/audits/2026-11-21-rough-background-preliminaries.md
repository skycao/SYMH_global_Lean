# Rough Yang–Mills background preliminary estimates

These contributions to [#102](https://github.com/skycao/SYMH_global_Lean/issues/102) use the pinned TeX and existing frozen definitions.

| File | SHA-256 | Independent Claude Opus review |
| --- | --- | --- |
| `YMFlow/ApproximateCoulomb.lean` | `5690f3f617dd8471ca43bf2d38b4445063f822c1e954015e4e1b846ad0bbc587` | `c53bdb09-2f1f-4875-b820-a63e2925b714`, PASS |
| `YMFlow/RoughBackground.lean` | `ec121b6789cb279f311dd86a3b57926c0150d8f84d478b143fe3f75dbbe96bfc` | `880f8ab4-f52a-4b18-9b2f-eb0753ebbb6c`, PASS |
| `YMFlow/RoughComparison.lean` | `59016bf50f5663c8b26869a919072ed19e43eebf2dbc52ad2d970507d27d9f0e` | `1de2cb9c-5e7f-4928-82e8-cd256f00e199`, ACCEPT |
| `YMFlow/AdmissibleTimeScale.lean` | `3cc435d9f2835074f537c03bc6683023fe41b8091d4ba735e45d15060f07a285` | `1de2cb9c-5e7f-4928-82e8-cd256f00e199`, ACCEPT |
| `YMFlow/RoughBackgroundMild.lean` | `5599c7b9b6334c7e635e9cced5afb1d03fbc8e16644d22d581a802f99f7402e5` | `2bc91585-81d3-4148-be75-7fe6734bd040`, PASS |
| `YMFlow/RoughBackgroundNormalizedForce.lean` | `7841e80cf52cc728869163f50343774ce2f8772ab1fa0835bfe4d46801652bc3` | `d1b728c7-a8ed-4fea-b680-c4684a0d3a8b`, PASS |

The approximate Coulomb file proves the first two estimates at TeX L6164–6197 in the actual flow and Fourier negative Hölder norm, including the zero-time trace. The nonlinear background DeTurck identity and the forcing bounds match L2787–2830 and L6397–6426. The comparison file gives the pointwise algebraic weighted perturbation step at L6515–6543. The time-scale file gives the two-endpoint Volterra bounds, continuity of the running supremum, and the quadratic–cubic bootstrap supporting L6419–6452.

The time-dependent contraction gives the weighted first spatial jet and a genuine little negative Hölder trace. The normalized force follows from a compact parameter bound on the actual polynomial in the jet and from the checked covariant Laplacian expansion. This constructs a local weighted C¹ mild solution for the actual background DeTurck forcing. Positive-time classical regularity, higher weighted estimates, the remaining approximate Coulomb estimates, and the complete rough and smooth comparison remain in #102.

The focused builds and all 36 exact importing checks passed with only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
