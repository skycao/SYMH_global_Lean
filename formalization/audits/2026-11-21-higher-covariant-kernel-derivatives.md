# Higher covariant kernel derivatives

This partial delivery for [#101](https://github.com/skycao/SYMH_global_Lean/issues/101)
extends the first and mixed endpoint estimates in
[#153](https://github.com/skycao/SYMH_global_Lean/pull/153).

| File | SHA-256 | Independent Claude Opus review |
| --- | --- | --- |
| `Heat/HigherCovariantCommutation.lean` | `d3c4b4ef8710c6dcabf8f7670526c769bdd2c2388318fe6bf4f0c827dc94548d` | `9076ed99-2ae8-401e-8078-dd86ef653928`, PASS |
| `Heat/HigherCurvatureKernelGradients.lean` | `ad9b2495131b94aa2890df6c6782a1e6f3be57503c20edef1ae4ff2c606fe83f` | `9076ed99-2ae8-401e-8078-dd86ef653928`, scoped PASS |
| `Heat/ThirdCovariantKernelGradients.lean` | `9b45e3ce4cd4f59a05de838df8dee7b53ada8bd9a335a6ddd439c41533f17612` | `c772e2ac-c18f-4007-8e15-36f22dc5674e`, scoped PASS |

The actual curvature kernel satisfies the ordered second terminal
derivative evolution with curvature acting on all three indices. The
component comparison includes terms from the first and second derivatives
of curvature. A selected terminal window gives the Gaussian bound with a
factor `(t - s)^(-2)` and explicit curvature integrals.

The first covariant gradient of the actual scalar kernel obeys the
homogeneous curvature heat equation. Applying the tensor estimate on its
selected terminal window gives the third scalar derivative bound at
positive source time. The order-three Gaussian has the scale
`(t - s)^(-5/2)` and is proved in operator norm for each ordered component.

The focused builds and 30 exact importing checks passed using only the
standard Lean axioms. The general-order statement at TeX L4343–4345 and the
initial-face limits remain tracked in #101.
