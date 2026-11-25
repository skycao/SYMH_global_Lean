# Proof audit: #105, one T7 for every option of AQ2, AQ4 and AQ6

An independent Claude Opus 5.5 agent audited the worker job once, read-only. It did not write
the job.

| Job | Declaration | File | Verdict |
|---|---|---|---|
| J111 (#105) | `localMap_fixedPoints_tendsto_combined_blockwise` | `LocalTheory/LocalMainCombined.lean` (597 lines, sha256 `edfe0abc…1041e`) | PASS WITH NOTES |

## Findings

- **Statement.** The premises are T7's, verbatim. Diffed against the all-pairs variant, the
  statement differs in three places: the added guard conjunct, the added parentheses, and the
  appended limit block. The limit block's text is identical to the limit variant's.
  - `T₀` is the minimum of the all-pairs and guard horizons.
  - `K` is the all-pairs constant.
- **Probes.** The auditor recompiled four implication probes: the landed T7, all-pairs, guarded
  and limit forms. Each has the variant's exact type, uses the same `T₀` and `K`, and needs only
  standard axioms.
- **Honesty.**
  - The guards are proved directly for every pair: the ball theorem quantifies over arbitrary
    pairs.
  - The quadratic limits come from the data alone and are obtained before the pair is introduced.
  - No hypotheses are added, and the file contains no `set_option`.
  - A mutated copy of the file fails to compile, which confirms that the proofs are actually
    elaborated.
- **Junk values.**
  - Every right-hand side is finite.
  - The reconstruction sums are summable, which follows from the finite norm conjunct.
  - All suprema run over `Ioc 0 T`.
- **Form.** Axioms are standard, and the lint and module checks pass.
- **Imports.** No closure contains a `DRAFT_SORRY` anchor or provider.

## Notes

- **N1 (duplication).** About 430 lines repeat the private helpers of `LocalMainGuardsTwo.lean`,
  so the two copies could drift apart. Making the helpers public would remove the copy.
- **N2 (`as_aux_lemma`).** The file uses the core tactic `as_aux_lemma`, copied unchanged from the
  already-audited `LocalMainGuardsTwo.lean`.
- **N3 (combinations).** All eight combinations of AQ2 (a)/(b), AQ4 (a)/(a)+(b) and AQ6 no/yes
  follow by projection.
- **N4 (unstated form).** A form quantified over every limit triple is available through the
  private lemma but is not stated publicly.
