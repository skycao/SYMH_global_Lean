# Proof audits, wave 65: #100 C5 interface and option-A packet

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J229 — C5 interface (concrete restart maps)

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- Files (lines):
  - `Global/OrdinaryCloseAndSelect.lean` (818);
  - `…Two` (1409);
  - `…Three` (1406);
  - `…Four` (597);
  - `…Five` (1347).
- Contract: the research contract body with only the lead-approved changes.
  - `PreparedSlabBoundsWeak` replaces the exact slab bound.
  - The cutoff-class hypotheses are added, after a counterexample with χ ≡ 0.
  - The packet's parameter prefix replaces the fixed parameters.
- Statement:
  - All conclusion clauses are present.
  - `WienerFull` gives substance to E. The `by_cases` on the existence of a Wiener law is vacuous only in the same case as every consumer.
  - The fallbacks are confined to points off E, and on E the index set is non-empty and the endpoint norms are finite.
- Proof integrity:
  - **Linear-facts guard: sound.** J is built from countably many rational jet, band and equation tests, so it is jointly measurable and independent of the law. Fullness comes in the `∀ b, ∀ᵐ` shape of `WienerFull`. The converse is pointwise, transferred by adjoining a null atom to a Wiener law.
  - **Other ingredients:** cutoff-interior Borel measurability, endpoint-norm measurability, H13, the J230 checkpoints, H5, and a measurable countable-union least index.
  - All conditional helpers are discharged.
- Forbidden constructs: none. Module form OK. `@[expose]` OK. The import closure (1007 modules) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes:
  - Three contract hypotheses are unused (Hrough measurability, Krough > 0, HasIterationWitness).
  - Some "remaining"/"goal" names are left on proved lemmas.
  - The library has no existence theorem for a Wiener law (consistent with the campaign).

## J238 — option-A packet, unconditional

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryPacketWeak.lean` (27 lines).
- `closeAndSelectContract` and `ordinaryCloseAndSelect_internal` have textually identical bodies, so `unfold …; exact ordinaryCloseAndSelect_internal_thm` is legitimate. The universes line up.
- `ordinaryRestartAtWeak_internal` is word for word the source-facing packet `ordinaryRestartAt_candidates`, except that the C6 clause uses `PreparedSlabBoundsWeak` (option A). In that one clause it is strictly weaker than the candidate.
- Forbidden constructs: none. Module form OK. The import closure (1082 modules) avoids the DRAFT_SORRY anchors.
- Notes: this is not the source-facing packet; proving that needs the exact `PreparedSlabBounds` or an author ruling for option A. Nothing consumes it yet.
