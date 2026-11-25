# Proof audits, wave 37 (#106 and #103 §5.3): almost-sure smooth limits, mid1, mid5

Each job had an independent Claude Opus 5.5 audit, read-only. No auditor wrote what it audited.
The lead also checked each job: a targeted build, the statement against the brief, `#print
axioms`, and a plain `lake env lean` of a copy of each file.

## J147 (#106): almost-sure smooth limits of the noise path integrals (PASS WITH NOTES)

The job adds four files:
- `Stochastic/CutoffPathwiseRegularity.lean` (854 lines);
- `…Two.lean` (284 lines);
- `…Three.lean` (650 lines);
- `…Four.lean` (1387 lines).

**Result.** `Proofs.ae_exists_smooth_limit_weightedNoisePathIntegral` covers a fundamental solution
with the composition identity and positive-gap bounds, and a smooth lag weight vanishing near 0.
For these, almost surely:
- the truncated frozen noise path integrals converge as the cutoff tends to 0;
- every terminal jet converges uniformly on positive slabs;
- the limit is smooth.

It also proves an O(ε) estimate for the jet differences between rational cutoffs.

**Checks.**
- `hComp` has the shape of the landed kernel composition identities. `hBound` is a genuine
  uniform positive-gap bound.
- The conclusion matches the `limUnder (𝓝[>] 0)` reading of `pathwiseResponse`.
- The route is sound:
  - pathwise smoothness at positive cutoffs, for every path;
  - the semigroup split;
  - jets as Wiener integrals, through countable sequences;
  - Kolmogorov continuous versions, including cutoff 0;
  - rational to real cutoffs, pathwise by joint continuity.
- `limUnder` appears only after the limit is proved.
- Standard axioms only.

**Notes.**
1. A plain `lake env lean` of `…Four.lean` needs the lakefile option `maxSynthPendingDepth = 3`.
   This is the pattern accepted in wave 35; `lake build` is clean.
2. Applying the theorem to the curved kernel q requires `hBound` for q, which needs a finite
   Gronwall factor of the background curvature. The #106 linear-equation job derives it from
   `IsInitialClassFlow`.

## J152 (#103 §5.3): mid1, the signed curvature expansion (PASS WITH NOTES)

The job adds `Deterministic/IterationCurvatureExpansion.lean` (939 lines).

**Result.** `Proofs.iteration_curvature_expansion_internal` (TeX L7336–7346):

‖F_{(B+C)(t)}‖² − ‖F_{Bs(t)}‖² ≤ D/10 + K t^{−1+κ} + K t^{−1−10a}(N₁² + N₂²)
  + ‖curl_{Bs(t)} L(t)‖² + 2⟨F, curl⟩ + 2⟨F, [L⁰, L¹]⟩,

on the given path.

**Checks.**
- The premises are the Job 1b data and witness premises, `IterationBackgroundBounds`, and Job 2's
  clauses, matching character for character. K is uniform.
- An earlier round showed that the Job 1b summary alone does not imply mid1: the sealed witness
  predicates are needed, and the theorem takes them.
- The finiteness of N₁ and N₂ is derived, not assumed.
- The codifferential norm equals ‖∇F‖ pointwise in two dimensions, consistent with Dec.
- Standard axioms only.

## J153 (#103 §5.3): mid5, transfer of the Higgs pairing (FAIL, then PASS WITH NOTES)

The job adds `Deterministic/IterationHiggsPairing.lean` (776 lines).

**Result.**
- `Proofs.iteration_higgsPairing_transfer_internal` (TeX L7566–7607):
  X^{γ₁−4}|∫‖h‖²⟨h, Rlin⟩| ≤ ε Δ₄ + K t^{−1+κ} + X^{γ₁−4}|∫‖P‖²⟨P, Q⟩|.
- `Proofs.eLpNorm_four_referencePropagation_le_internal`: the L⁴ contraction of the reference
  propagation.

**First audit: FAIL.** The proof was sound and faithful, but `Krough` was bound before the
eventual filters. The sealed `roughBackground_heat_comparison` supplies it only after them.

**Revision and re-audit: PASS WITH NOTES.**
- `Krough` and K₂ now come after the filters.
- The theorem is stated for the given path objects. Its premises match Job 2's conjuncts
  literally, so no order obstruction remains.
- The conclusion is unchanged.
- Four premises are unused, which is harmless.
- Standard axioms only.
