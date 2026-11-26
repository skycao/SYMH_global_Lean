# Proof audits, wave 49: #100 measurable preparation H7, first pieces

The route had three earlier reviews: a research probe, an independent route review (sound as a hybrid route), and an identification
gate (feasible, about 2,500–4,450 lines). Each worker job had one independent Claude Opus 5.5
audit, read-only; no auditor wrote what it audited. The lead also checked statements against the
reviewed targets and confirmed that the existing first-exit statement is unchanged.

J196 (#100 H7 groundwork; Global/OrdinaryRestartMeasurability.lean, 685 → 1044 lines): PASS WITH NOTES (Opus, static).
- The diff only adds: imports plus two new sections.
- `exists_measurable_picard_fixedPoint_internal` gains a uniqueness clause.
  - Measurability follows from measurable iterates and `measurable_of_tendsto_metrizable`.
  - The `choose` is pinned by uniqueness of limits.
  - Uniqueness comes from `ContractingWith.fixedPoint_unique'`.
- The Carathéodory adapter is correct.
- `measurable_slabMildPath_of_lipschitz_internal` matches the spec.
  - Picard runs in the complete closed ball, and the uniqueness clause holds.
  - The hypotheses are pointwise data measurability plus smallness, as in the landed `existsUnique_slabMildPath_of_lipschitz`.
  - The statement is non-vacuous.
- The four probe lemmas are textually identical to the probe; the rational infimum is exact.
- `measurable_timeScale1_internal` uses exactly the frozen zero guards.
- Hygiene is clean, imports are acyclic, and there is no DRAFT_SORRY in the closure.
- Notes:
  - Lands with or after the wave-48 Admissibility changes, because it uses `capOf`.
  - H7 must still discharge `hD`, the measurability of the dissipation at rational times.
  - Two redundant imports.

J201 (#100 H7; Global/MeasurableSmoothFlow.lean, new, 543 lines): PASS WITH NOTES (Opus, static).
- `measurable_smoothYMFlow_internal` and `measurable_timeScale2_of_smooth_family_internal` are SAME as the J191 targets. Measurable point evaluations into `borel Conn` are equivalent to measurability into C(Torus2, Conn), which is the weakest natural hypothesis.
- The Lusin–Souslin argument is genuine:
  - the encoding space (paths × countable jets) is Polish;
  - C^∞ is encoded as `HasFTaylorSeriesUpToOn ⊤`, rewritten into countably many Borel derivative relations (both directions checked);
  - the YM equation is tested on countable dense sets and extended by continuity;
  - injectivity comes from the SEALED `existsUnique_isSmoothYMFlowFrom`;
  - an arbitrary X is handled with no hidden standard-Borel assumption, via `image_of_measurable_injOn` into the countably separated target.
- The time-scale proof is correct: a shift trick, a measurable derivative via difference quotients, and Ioc/Icc a.e. equality.
- Hypotheses are data only, hygiene is clean, and imports are acyclic.
- Notes:
  - it lands together with OrdinaryRestartMeasurability (J196);
  - B equals B x 0 at negative times, which is harmless;
  - redundant inferInstance lines.

J199 (#100 H7; Global/MeasurableRoughSlab.lean, the first 470 lines; generic measurable initial rough slab): PASS WITH NOTES (Opus, static).
- The four statements are SAME as the gate targets. They are true and non-vacuous, and they model `exists_roughFlatMild_of_lipschitz` with cap-normalised time and a unit-slab pullback (bijective).
- The index selection is `Nat.find` with measurable fibers. It picks the least index, i.e. the largest passing length, and existence is proved genuinely.
- Picard runs per fiber at the fixed length d j via `measurable_slabMildPath_of_lipschitz_internal`. The pieces are rescaled to the unit slab, extended by 0 off the fiber (never read) and glued with `measurable_from_prod_countable_left`. `choose` does not break measurability.
- Hypotheses are data only. `hT₁` is redundant but harmless.
- Notes:
  - `set_option linter.unusedVariables false in` at L211 is not forbidden, but should be removed.
  - `absoluteDyadic_internal` is not exposed.
  - The local instance names are generic.

Follow-up audit (J199b/J199c; file now 968 lines): PASS WITH NOTES (Opus, static).
- The clean-ups in lines 1–465 are exactly the requested ones: the set_option was removed by moving the hypotheses before the colon, `@[expose]` was added, `absoluteDyadic_le_one_internal` was made public, and the rename to `_hT₁` was applied. The statement is otherwise unchanged.
- `exists_measurable_backgroundDeturck_roughMild_internal` (L892) takes the landed `exists_backgroundDeturck_roughMild` hypotheses pointwise, plus data-measurability hypotheses (cap, cap-normalised background evaluations, tested initial data). Its conclusion matches the landed theorem's clauses with T p, plus measurable T, U, f and W. It is non-vacuous.
- `roughSlabForce_eq` proves agreement of the copied polynomial with the public `backgroundFlatForcing` on genuine weighted jets for t > 0, and the power bookkeeping checks out. The measurable Lipschitz bound is a sup of the derivative norm over a compact set, measurable via `measurable_iff_eval`, combined with the mean value inequality.
- Notes: the binder `hkm` is misleadingly named; the landed private polynomial is duplicated (exporting it would avoid this); the file lands together with OrdinaryRestartMeasurability.

J200 (#100 H7; YMFlow/RoughBackgroundJetRecurrence.lean, 879 → 977 lines; first-exit flat mild history): PASS WITH NOTES (Opus, static).
- `HasBackgroundRoughFlatMildJet_internal` matches the gate target token for token.
- The companion `runningJet_classical_firstExit_on_prescribed_horizon_with_flatMildJet_internal` returns the old outputs plus the certificate. The certificate is built from the same U, f, J that the construction feeds to `hExit`, and u = value(J) is proved from `hExit`'s `hu` output, so it is not vacuous.
- The existing theorem's statement is unchanged; its proof is now a projection of the companion. No imports changed, and the companion adds no hypotheses.
- Note: later code must use this definition, not redefine it.

