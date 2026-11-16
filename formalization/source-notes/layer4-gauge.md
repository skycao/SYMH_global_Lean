# Layer 4: gauge group and action — source notes and proposed split

Initial notes: 2026-11-13. Layer 4a approved and frozen 2026-11-14 (A-006); remaining
layer-4 work below is still proposed.
Pinned source sha256 checked against `AGENTS.md`: `ab21a814…e96b7c` (matches).

## Source inventory

| Lines | Content |
|---|---|
| 1066–1067 (`intro:def-CG`) | Smooth gauge transformations are smooth maps from the torus to G; for α ∈ (1/2, 1], 𝒢_α is their closure in the α-Hölder topology. |
| 1069–1075 (`intro:eq-gauge-transform`) | g acts on A by Ad_g A − dg g⁻¹ and on Φ by ρ(g)Φ. The product at regularities α and α−1 is well-defined because α > 1/2. |
| 1076–1078 | Gauge equivalence uses a single g ∈ 𝒢_{1−κ}; equivalence of pairs requires that same g for both fields. |
| 1087–1088 | A genuine one-form transforms by Ad_g, without the derivative term. |
| 1944, 2233 | The two global theorems use 𝒢_{1−κ} to relate values at restart times to their right limits. |
| 3414–3415 (`def:Holder-space`) | 𝒞^α is the closure of smooth functions in the usual Besov–Hölder norm. |
| 15659–15660 | Little α-Hölder means a limit of smooth functions in the α-Hölder metric. |
| 15678–15682 | For κ < 1/2, multiplication extends continuously from 𝒞^{1−κ} × 𝒞^{−κ} into 𝒞^{−κ}; the pair action is (g•A, ρ(g)Φ). |

## Layer 4a (approved A-006 and frozen 2026-11-14)

The candidate defines `holderNormLtOne`, `littleHolderSpaceLtOne`, `gaugeMatrix`, `IsSmoothGauge`,
and `IsHolderGauge`. It covers 0 < α < 1 for the positive norm/space and 1/2 < α < 1 for
the gauge group. Thus it covers α = 1−κ for the target global theorems with 0 < κ < 1/2.
The source's endpoint α = 1 is explicitly deferred, not declared formalized by this candidate.

The norm is the supremum norm plus Mathlib's `eHolderNorm` seminorm for the standard
product quotient metric on `Torus2`. It is valued in ℝ≥0∞, with value ∞ outside 0 < α < 1.
At these noninteger exponents this is the classical realization of the usual Hölder norm.
Finite norm is explicit in both closure predicates. No truncation through `toReal` is used.

`gaugeMatrix S g` coerces the G-valued map to matrices, using the embedding in the approved
`YMHSetting`. The matrix norm is explicitly selected by `Matrix.Norms.Elementwise`.
This is a finite-dimensional ambient norm; it does not claim submultiplicativity with constant 1.

`IsSmoothGauge` means smoothness of the periodic matrix-valued lift, using R-012/R-013.
`IsHolderGauge` requires a sequence of smooth **G-valued** maps converging in the matrix
Hölder norm. Membership in `littleHolderSpaceLtOne` for the underlying matrix map alone is not
substituted for this requirement. Both are predicates on concrete maps; this draft does not
construct a bundled subgroup or assert its group laws.

On 2026-11-14, at Sky Cao's request, `posHolderNorm` and `posHolderSpace` were renamed
to `holderNormLtOne` and `littleHolderSpaceLtOne`, making the exponent restriction visible
in the names. A mechanical comparison verified these are the only candidate changes.

## Remaining work in layer 4

1. Derive that matrix conjugation preserves `LinearMap.range S.ι` from `mem_range_ι`, using
   conjugacy of the matrix exponential. Then define Ad and derive its linear/isometric and
   representation laws. No new standing-data field or range-invariance assumption is needed.
2. Specify the smooth action using the literal matrix formula and the approved `torusPartial`.
   Smoothness assumptions must accompany derivatives; off differentiability they have junk values.
3. Define the action on negative-regularity fields by continuous extension from smooth data.
   A candidate must make the extension precise and account for existence, uniqueness and
   independence of approximating sequences; these are obligations, not added hypotheses on
   source-facing global theorems. A literal graph relation is a possible encoding, still proposed.
4. Define equivalence of pairs with one common gauge map. Prove the identity, composition
   and inverse laws before using a bundled action or orbit construction.

The rough action and Ad are not part of the layer-4a approval surface. Only the five layer-4a
definitions are frozen; no layer-4 theorem is claimed proved at this stage.

## Layer 4b draft (2026-11-14, session 6; approved as A-007 and frozen 2026-11-16)

Candidate `formalization/candidates/Layer4b.lean.txt`, draft 2, sha256 `3e2c2b7f…5a43` (draft 1
`605d4ea2…2cac`; the audit's findings 1, 2, 5 were applied between them). Design:

- **Smooth action on one-forms** `IsSmoothGaugeActionConn S g A B`: the pointwise relation
  ι(B_j(x)) = g(x) ι(A_j(x)) g(x)⁻¹ − (∂_j g)(x) g(x)⁻¹ (layer-1 audit finding 4). Since ι is
  injective, B is unique when it exists; existence for smooth g needs (∂_j g) g⁻¹ ∈ range ι,
  which is proof work (tangent vectors of smooth curves in the closed subgroup G), not a
  definition. Ad as a map is not needed for any statement found so far; it stays deferred
  (useful as proof infrastructure, via the conjugation-range route below).
- **Rough actions** `IsGaugeActionConn S κ g A B`, `IsGaugeActionHiggs S κ g Φ Ψ`: g ∈ 𝒢_{1−κ},
  the field is in 𝒞^{−κ}_x, and the image is the 𝒞^{−κ}_x limit of the smooth actions along
  **every** sequence of smooth gauge maps g_k → g (in `holderNormLtOne (1−κ)`) and smooth
  fields → the field (in `negHolderNorm (−κ)`). This is the continuous extension of the smooth
  action (L1073–1075, L15678–15682). The membership conjuncts make approximating sequences
  exist, so the ∀ cannot hold vacuously. `IsHolderGauge S (1−κ) g` forces 0 < κ < 1/2.
- **∃! theorems** (R-014): for g ∈ 𝒢_{1−κ} and a field in 𝒞^{−κ}_x there is exactly one image.
  Existence is the joint continuity of (g, A) ↦ Ad_g A − dg g⁻¹ from 𝒞^{1−κ} × 𝒞^{−κ} to
  𝒞^{−κ} (products 𝒞^{1−κ} × 𝒞^{−κ} → 𝒞^{−κ} for κ < 1/2, ∂: 𝒞^{1−κ} → 𝒞^{−κ}).
- **Use in the theorems:** gauge equivalence of pairs (L1076–1078) is written inline as
  ∃ g, IsGaugeActionConn S κ g A B ∧ IsGaugeActionHiggs S κ g Φ Ψ (one common g).

## Scratch feasibility check for Ad

The orchestrator elaborated a scratch proof that conjugation by g ∈ G preserves
`LinearMap.range S.ι`, using only the frozen `YMHSetting` and
`Mathlib.Analysis.Normed.Algebra.MatrixExponential`. Axiom output: `propext`,
`Classical.choice`, `Quot.sound`. This is feasibility evidence, not a production export or
a sealed source result; the scratch file was deleted after the check.

Proof route: use the backward direction of `S.mem_range_ι`; for each t choose h ∈ G
representing exp(t ι(X)); use g h g⁻¹ as the new witness; apply `Matrix.exp_units_conj`
with `Unitary.toUnits g.val`; move the real scalar through both matrix multiplications.
The final coercion normalization needs
`Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self g.val)`: `Unitary.coe_inv` alone does
not apply to matrix rings (its division-ring specialization is insufficient).
