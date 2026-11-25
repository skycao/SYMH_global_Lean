# Proof audit: #105 AQ4 (b), the remainder estimates for the limit

An independent Claude Opus 5.5 agent audited the worker job below once, read-only. The auditor
did not write the code.

| Job | Declaration | File | Verdict |
|---|---|---|---|
| J109 (#105, AQ4 (b)) | `localMap_limit_remainder_le_blockwise` | `LocalTheory/LocalMainGuardsTwo.lean` (584 lines, sha256 `087b7419…b385b`) | PASS WITH NOTES |

## Statement

- **Diff against the landed T7.** Only three things differ: the name, the parentheses, and the
  appended conjunct with the existential limits.
- **Constants.** The theorem uses the same `T₀` and `K` as the landed T7.
- **Limits.** The limits converge in `solNorm` at regularity `1−2κ`, the native norm of the
  quadratic objects. This convergence is genuine, of C¹⁰ type on blocks.
- **Estimates.** The two limit estimates are T7's, with the cutoff objects replaced by the
  limits.

## Limit passage

- The bounds pass to the limit in `ℝ≥0∞` through `le_of_tendsto_of_tendsto`, applied to
  component sums. `const_mul` is used only with finite constants.
- Summability of the cutoff and limit reconstructions is proved before `tsum_sub`.
- Early-time vanishing of the limits is derived from ball membership.
- The `ϰ` range lies inside the filter, not in a premise.

## Checks

- **Probe.** A probe recovers the landed T7.
- **Axioms.** Standard axioms only.
- **Lint and module checks.** Both pass.
- **Imports.** The theorem uses the sealed `sol_different_regularities_weights_v1`. No `DRAFT_SORRY`
  anchor or provider is in its import closure.

## Notes

- Line 381 uses the core tactic `as_aux_lemma`. This is not a forbidden construct.
- The statement does not assert summability of the limit reconstruction, but it can be derived.
  This ties in with AQ6.
- A frozen form could hoist the existential limits.
- A "for every limit" form is also available at no cost.
