# Proof audits, #97 wave 1: Hessian identities, curvature endpoint, covariant Nash

The plan came from a research scan and an independent review (READY WITH FIXES). Two independent
Claude Opus 5.5 audits followed, both read-only; no auditor wrote what it audited. The lead also
checked each job (targeted build, statement against the plan, `#print axioms`, plain
`lake env lean`).

J186 (#97 H1; Prelim/GeometricIdentities.lean, now 620 lines; `two_mul_integral_inner_curvature_bracket_eq`): PASS WITH NOTES (Opus, static).
- The statement matches the plan modulo the name, and matches TeX L2859–2871 for d=2 (curl, codifferential, full gradient, covLap and bracket work).
- It is true: re-derived by hand from the frozen covD and curvature using the commutator [D_j,D_k] = [F_jk,·] and the skew pairing.
- The proof is genuine. Every integral split has an integrability proof (continuity on the compact torus), and the integrations by parts use the landed `integral_inner_covD_eq_neg_of_skew`.
- The re-wrap of `covD_commutator_eq_bracket_curvature` is whitespace-only.
- The new proof import YMFlow.Curvature2d creates no import cycle.
- Notes: a no-op `omit … in`; the `_hA`/`_hC` names suggest unused hypotheses, but both are used.

J187 (#97 C1; Prelim/DiamagneticComparison.lean, now 380 lines; `exists_curvature_endpoint_of_energy_decrease`): PASS WITH NOTES (Opus, static).
- It is the squared form of TeX L3481 for |F₀₁(B)| on [a, a+T] with T ≤ 1/2. It is true and is proved without assuming E₀ ≥ E₁.
- K = 312/(2π)² is consistent with Strichartz.lean:785.
- The comparison with the heat flow uses `norm_le_flatHeatEvolution_add_of_skew` with G = 0.
- The ⨆ is identified with the continuous sup norm, the integrability proofs are present, and the time shift is correct.
- Existing declarations are unchanged and the imports are acyclic.
- Note: rebuild both modules on the combined tree before landing, since this file imports GeometricIdentities, which was being edited concurrently.

J188 (#97 N1; Prelim/CovariantSobolev.lean, new, 306 lines as landed; `exists_covariantNashConstant`): PASS WITH NOTES (Opus, static).
- The statement matches the plan exactly and TeX L13063–13066: ‖φ‖₂ ≤ K(‖φ‖₁ + ‖φ‖₁^{1/2}‖∇_Bφ‖₂^{1/2}) for skew actions.
- K is uniform: it is chosen before the action, B and φ. The statement is not vacuous.
- The proof route is genuine:
  - Fourier/Parseval frequency energy, via periodic integration by parts and `HasSum.add`;
  - the spectral drop from `hasSum_flatHeatEvolution_energy_drop`, using 1 − e^{−2tλ} ≤ 2tλ;
  - L¹→L∞ smoothing and L¹ contraction from the landed `Heat.PositiveTimeL1Smoothing`;
  - the time choice s = m/(m+√D), with the zero-gradient and zero-mass cases handled;
  - the covariant reduction through w_ε = √(|φ|²+ε), using the landed diamagnetic lemmas, with ε → 0⁺.
- Integrability is proved before every split. Hygiene is clean and imports are acyclic.
- Notes: the FiniteDimensional instance arguments are unused (as in the plan); the module was added to the root imports at landing.
