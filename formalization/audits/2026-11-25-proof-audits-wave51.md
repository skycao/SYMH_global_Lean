# Proof audits, wave 51: #100 measurable kernels and H4

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited. The lead checked each statement textually against its reviewed target.

J205 (#100 H7; Global/MeasurableKernels.lean, new, 837 lines; `measurable_preparationKernels_internal`): PASS WITH NOTES (Opus, static).
- The statement is SAME as the target, true and non-vacuous, with data hypotheses only. The off-domain zeros are harmless, because the frozen IsFundamentalSolOn uses the kernel only for 0 < s < t ≤ T. The existence sources are SEALED, and the one-form kernel comes from the skew-action existence result.
- The moving terminal time t = T x is covered.
- The Lusin–Souslin step is genuine:
  - each domain point carries its own measurable KernelSlab parameter;
  - the parameter and path spaces are standard Borel or Polish;
  - the graph is Borel (dense intersection plus continuity, with the parametric Volterra integral handled);
  - injectivity comes from `heatSlabMild_unique`;
  - the metric instance is Mathlib's own.
- Point values of the kernel are recovered by heat-mollifier limits.
- Hygiene is clean and imports are acyclic.
- Notes: measurability is stated for the zero-extended witnesses (docstring could say so); a possibly duplicate local instance.

J207 (#100 H4; Global/OrdinaryCertificate.lean, new, 1238 lines): PASS WITH NOTES (Opus, static).
- The 23 shared declarations are identical to the J198 research module. Two deviations make it stronger: `removedBlock_early` with ≤, and the stopping-time theorem with `hData` discharged internally.
- The encoding matches TeX L10680–10685 and L13452–13461. The linear clause is an existential represented limit, matching the landed `ae_cutoffLinearSum_closed_negHolderLimit`.
- The downward closure is genuine:
  - removed blocks vanish via `cutoffEnhancedAnsatz_vanishesEarly`;
  - resonant sums go through indicators;
  - every time norm has a negative exponent, so only (0, T] matters.
- The endpoint is sound: the dyadic floor is locally constant from the left, Fatou is applied via `Lp.eLpNorm_le_of_ae_tendsto`, and the linear limits are identified by representation uniqueness. No junk values.
- Two internal conditionals remain, both legitimate:
  - `hadapted`: 𝓕_T-measurability of the certificate section, needing causality, countable norms and a countable Cauchy recast. The source only asserts it.
  - `hTestLim`: left lower-semicontinuity of the running linear-test norms, to be discharged from the lollipop pairing-continuity results.
- Notes:
  - `Bext` must be the extension of the flow to [0, 2·cap].
  - `Prepared` keeps the kernels fixed across horizons.
  - `timeReg_restrict` duplicates a private lemma.
