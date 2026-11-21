# Covariant kernel endpoint gradients

This partial delivery for [#101](https://github.com/skycao/SYMH_global_Lean/issues/101) extends the quantitative bounds landed in [#145](https://github.com/skycao/SYMH_global_Lean/pull/145). The source is the pinned TeX §4.

| File | SHA-256 | Independent Claude Opus review |
| --- | --- | --- |
| `Heat/BackwardRegularity.lean` | `4e97ea86bbe54506b7ef7573bcf534870e7cbbc6a880007a31a81033018af172` | `e668ff2a-e3e1-440f-a679-92e30bcd9ebf`, passed |
| `Heat/CurvatureGradientLocalization.lean` | `acce4f1e5cd0c5a6c6af7b08306beea66db90928aed13dea841d5919839f204b` | `726c83b8-ac22-4eea-bba7-880eff34acc5`, PASS |
| `Heat/CurvatureBackwardRegularity.lean` | `c08e18b1a014f40b5445de67e3e8b07bc0705e5398e1281441770092a0f6f11b` | `b998a809-16ec-4aeb-8665-90d6aff7ec27`, PASS |
| `Heat/MixedFirstKernelGradients.lean` | `4c4b196c862049e0a0f1df95f09c7c1dd5c3e2c4b7d9158f68e15c6bde709010` | `09a05cca-1ac3-4cf8-8d53-6417ecec52eb`, PASS |
| `Heat/HigherCovariantKernelGradients.lean` | `94349550ff7ccc9d655be31901a2dbd644245209ffa5bea2b07e07b51fb08a78` | `5c326f51-7b73-4650-93d7-9542c7138620`, PASS for the scalar terminal order-two estimate |

The scalar source endpoint proof uses the actual backward adjoint, reverses time with the covariant-divergence term, and localizes the forced gradient differential inequality on a selected source window. It gives the covariance integration-by-parts sign and the Gaussian profile with the source-time cutoff and curvature losses. The curved terminal endpoint proof differentiates the actual curvature potential, bounds the tensor forcing by the covariant curvature derivative, and localizes the squared gradient comparison on a terminal window. It gives the full first terminal derivative with the Gaussian scale `(t - s)^(-3/2)`.

The curved source endpoint proof adds the derivative of the curvature potential to the reverse-time divergence force. The same selected source window controls both terms, giving the first source derivative of the actual curved adjoint kernel with the stated Gaussian and source-time factors.

For both kernels, differentiating the exact semigroup composition at a fixed interior time gives a mixed source and terminal derivative. The source derivative uses the negative spatial derivative and right composition with the connection. At the midpoint the independent Gaussian gradient bounds combine to give the mixed Gaussian estimate with the explicit source-time cutoff and curvature controls.

For the actual scalar kernel, the ordered terminal covariant Hessian obeys the differentiated evolution with curvature acting on each tensor index and the first covariant curvature derivative acting on the first gradient. The terminal window gives the Gaussian bound with the second derivative scale, `(t - s)^(-2)`. The result holds for each ordered component in operator norm.

The focused builds and all 51 exact importing checks passed with only the standard Lean axioms. The curved kernel's second derivative and the higher orders remain in #101.
