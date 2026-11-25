# Proof audits: T6 (conditional on G7), T5 X and pair rows

Each worker job below was audited once, read-only, by an independent Claude Opus 5.5 agent that
did not write it. No proof needed a fix.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J80 (#105 J10) | `localMap_existsUnique_fixedPoint_of_remainderRows` | `LocalTheory/LocalFixedPoint.lean` (872 lines, sha256 `11d637c0…05ee4`) | PASS WITH NOTES |
| J81 (#105 J11b, part 1) | `localMap_xRows_dataDifference_le`, `localMap_pairRows_dataDifference_le` | `LocalTheory/LocalDataDifferenceRows.lean` (1324 lines, sha256 `c88fd204…5419`) | PASS WITH NOTES |

## J80

- **Statement.** It is T6 from scan S34-T `Reviewed.lean` verbatim, with the hypotheses `hG7` and
  `hG7c`. These are exactly the audited G7 Props. The name is distinct, and the docstring says the
  theorem is conditional (HARD RULE 2).
- **Review F2.** One witness `(C, H)` is taken before the quantifier `∀ v`, and one constant K bounds
  all seven norm pairs. The resulting bound `detBlockSize ≤ 14K·T^{−3δ}(A+Rr)` is stronger than
  planned.
- **The remaining bounds.** `remainderNorm ≤ 3ξ² + 5·dist` and `smoothNorm ≤ 2·dist`.
- **Exponent closure.** The closure lemma has arithmetic premises only. The quantifier order is
  respected, and `T₀` is chosen before the data.
- **Fixed point.** It comes from Banach via `existsUnique_fixedPoint_localBall`, with every premise
  discharged. T4's premise `R ≠ ⊤` holds by `ofReal_ne_top`.
- **Axioms.** Standard; they were also checked in the clean verification checkout.

## J81

- **Statement.** The premises are T5's, verbatim, including both printed size constraints. The
  conclusions use the SEALED `enhancedDataDistance`. Decomposition probes with negative controls
  identify the rows.
- **Proof.**
  - No σ appears in these rows, and every difference is a whole-entry difference.
  - Both caps are lifted to `max(m+1, m'+1)`.
  - The bilinear split is genuine, and the exponent count gives `12M³`.
  - Integrability and summability are established before subtracting.
  - Zero distance gives genuine agreement, and the `⊤` cases are honest.

## Checks common to both

The forbidden-construct lint and the module check pass. No file uses `set_option` or declares an
instance, and no import closure contains a `DRAFT_SORRY` anchor or provider.

## Notes

- G3–G6 in J81 are stated as explicit row expressions. The T5 assembly still has to apply the
  projections and the output guard.
- The T5 assembly still needs the G2 rows (in progress) and the G1, G8 and G9 rows (in progress).
