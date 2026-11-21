# Curvature derivative band moments and Duhamel row bounds

2026-11-21. Issue #106. Pinned source `Yang-Mills_Global.tex` at `54eeb35`.

| Implementation | SHA-256 | Independent source review |
| --- | --- | --- |
| `Stochastic/DerivativeCurvatureBandMoments.lean` | `c6958b5bd60061308a2ad875999afe757fb3c834c2e458eec7d3aa1a55ec0f9b` | Claude Opus, scoped PASS for one terminal direction and p = 2 |
| `Stochastic/DerivativeDuhamelBandMoments.lean` | `51afd250969fa15a1307c30b0237d9b24d8a87fd9dabbc5d463ea0cfe2e13a1d` | Claude Opus `5023ad25-d52f-4c70-9d41-25be6ccbca22`, scoped PASS |

The derivative curvature band is the actual covariant terminal derivative of q, localized by the regulator and the lag profile. The fixed-time and ordinary sample-interval L² bounds use the original cylindrical Wiener process, its lower-cutoff pathwise limit and the disjoint-lag covariance estimate. This is the p = 2, m = 1 slice of TeX L10780–10808, using L10724–10738.

The Duhamel rows (TeX L11017–11039) compose the outer covariant derivative of p after the inner regulated q, componentwise on one-forms. The exact lag restriction gives the squared L² bound of order max(M,N)⁻², uniform in the regularization. The same-noise covariance and its vanishing on disjoint lag supports are proved for tests represented by the actual adjoint rows. Admission into the closed step domain, identification with the differentiated samplewise Duhamel integral, full Wick bounds and the named source loss factor remain open.

The root reran the focused build and both exact importing probes on the combined files. All 21 outputs used only `propext`, `Classical.choice`, and `Quot.sound`. The workers and source reviewers covered different roles. The full combined landing gate follows the queue.
