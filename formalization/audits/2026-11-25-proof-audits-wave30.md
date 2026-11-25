# Proof audits, wave 30 (#102)

An independent Claude Opus 5.5 agent audited the job, read-only. It did not write the code.

## J133: the curved Ad comparison from a positive start time (internal): PASS WITH NOTES

`YMFlow/RoughBackgroundShiftedCurvedComparison.lean` (new, 591 lines) proves
`Proofs.eventually_exists_roughCurvedSameGaugeComparison_on_positive_slab`. This is the curved Ad
clause of `le:B-YMHFsmooth-heat-comparison` (L6343–6365) from a start time s > 0, on the
original `RoughAdmissibleWitness`. The proof of `le:lollipop_difference` uses it at L13119–13128.

A fresh time-0 application to translated data would not work. It may choose a different B and g,
and the translated linear path has the trace L(s), not U(s). A research probe found this, and an
independent audit confirmed it.

**The audit found:**
- **Statement.** The statement and docstring are character-identical to the fixed statement of the
  brief, and an exact-type `example` closes.
- **Module hygiene.** The module form is correct and no forbidden constructs appear. The import
  closure contains no `DRAFT_SORRY` anchor or provider.
- **Axioms and kernel.** `#print axioms` gives standard axioms only, and `leanchecker` exited 0.
- **Route.**
  - The gauge-paired data make the starting Duhamel term vanish.
  - The proof keeps the original K, using (s+r)^{−e} ≤ r^{−e}.
  - It bounds the shifted Gronwall loss by the original one.
  - Absorption comes after a compactness proof of finiteness; nothing assumes it.
  - The constants depend only on S, C₀, κ and C, so the estimate is uniform in s.
- **Junk values.** There are none: no ⊤ shortcut, no `toReal ⊤`, no rpow at 0.

**Notes.** Several private helpers duplicate private helpers of the time-0 files:
- the perturbation bound and the absorption step (`RoughBackgroundRepresentationCurvedComparison`,
  `RoughBackgroundSameGaugeComparisonTwo`);
- Icc-window copies of Duhamel field lemmas (`RoughBackgroundCurvedDuhamelGeneral`);
- slab smoothness lemmas (`RoughBackgroundCurvedDifferenceGeneral`).

One public "Internal" copy of each would be a later cleanup.

The consumer `le:lollipop_difference` (L13101–13130) is not formalized. Its issue, #107, is closed,
and its only consumer is the signed-bracket step of `pr:itobjectsmod_expectation` (L14800–14812,
in the range of #98).
