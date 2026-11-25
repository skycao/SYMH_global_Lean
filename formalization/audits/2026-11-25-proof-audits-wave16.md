# Proof audits: #103 S6 proved internally; #102 heat comparison (internal)

Each worker job below was audited once, read-only, by an independent Claude Opus 5.5 agent that
did not write it.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J104 (#103 S6) | `eventually_restart_N_short_le`, `eventually_restart_NV_short_le`, `restartShortComparison_holds`, `covHolderNorm_add_deterministicConnection_le_internal` | `Deterministic/RestartShortComparisonTwo.lean` (1080 lines, sha256 `3616cf8f…7148`) | PASS WITH NOTES |
| J105 (#102 Job 9) | `RoughDeltaBoundsInternal`, `RoughSameGaugeHeatBoundsInternal`, `roughAdmissibleWitness_mono_const`, `roughBackground_heat_comparison_internal_thm` | `YMFlow/RoughBackgroundHeatComparisonInternal.lean` (161 lines, sha256 `e3f9a20f…054f`) | PASS WITH NOTES |

## J104

- **S6 text.**
  - The statement is byte-identical to the packet text after whitespace normalisation.
  - The pasted `example` elaborates.
  - A mutation of the factor (`T ^ (-δ)` to `T ^ δ`) fails to elaborate.
  - `#print axioms`, including on A-026, shows no `sorryAx`. Stale oleans were ruled out.
- **One deterministic pair.** A single A-026 pair serves all three clauses. No uniqueness theorem
  is in the import closure. `T₀` is the minimum and `K` the maximum of the per-clause values, and
  `K` is uniform in `T`. R3's `T`-dependent constant enters only through smallness.
- **`N` and `NV` clauses.**
  - They use the Ad and Higgs comparisons at `α = κ`, `p = ∞`.
  - Both terms of `covHolderNormOf` are bounded by the order-0 and order-1 mixed norms.
  - The factor satisfies `Q²(1+z) ≤ 2T^{−δ}`.
  - The essential supremum is bridged to the pointwise supremum (terminal slice included) by
    continuity in time and full support in space.
  - Norm transport goes through the witness gauge. The `⊤` branch is handled first.
- **Hypotheses.** The private pair-level theorem takes A-026's connection estimate, which the
  sealed A-026 discharges.

## J105

- **Definitions.** They are text-identical to the scan drafts up to the renaming, and `rfl` against
  the verbatim draft definitions.
- **Theorem.** Its statement is the draft proposition, with the draft's order `∀ κ, ∀ᶠ C₀`.
- **Proof.** One construction serves all three clauses, with the witness constant. The threshold is
  the minimum and the constant the maximum, and the witness is lifted by monotonicity.

## Checks common to both

- **Axioms.** Standard axioms only.
- **Lint and module checks.** Both pass.
- **Imports.** No closure contains a `DRAFT_SORRY` anchor or provider.

## Notes

- **Duplication.** J104 re-proves J102's `NF` route under its own names. `RestartShortComparison.lean`
  is now redundant for S6. J104 also has a few unused-looking plain imports, which are cosmetic.
- **Scope.** As in J97 and J101: only the Higgs and componentwise-Ad cases, from start time 0. The
  general representation of L6344 is an author question.
