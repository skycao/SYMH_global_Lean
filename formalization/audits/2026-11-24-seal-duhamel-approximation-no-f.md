# Section 8 curvature-free Duhamel approximation seal

The seal uses the existing A-020 approval for
`duhamel_approximation_no_F_v1`, tied to TeX L10288–10293. The submitted
provider is [PR #470](https://github.com/skycao/SYMH_global_Lean/pull/470)
at `8e676c0a49b499e26b13ee3dc3c860c5eb3fe3bb`.

An independent Claude Opus source review of that provider passed. It checked
the full quantifier order and premises, equal matter block cancellation, and
the identification of the curvature-free kernel by uniqueness on
`0 < s < t ≤ T`. The checked arguments establish integrability for the two
Bochner integrals before subtracting. The time-window estimate at L10303–10305
yields the dyadic exponent `-3 + roughDataWeightOf ϰ`. The finite and
infinite weighted input cases both use the exact approved statement.

An importing Lean probe verified definitional equality of the submitted
provider type and the A-020 frozen declaration at both universes. All six
submitted proof declarations use only `propext`, `Classical.choice`, and
`Quot.sound`. The seal applies the registered provider inside the proof
markers and includes the frozen export in the root library.
