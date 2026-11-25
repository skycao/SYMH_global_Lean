# Proof audits: §8.5 nonlinear estimates P1, P5, P6a (#105)

These three worker jobs prove statements from scans S33-P and S33-Q; independent reviews found
the statements READY with no text change. Each job was audited once, read-only, by an independent
Claude Opus 5.5 agent that did not write it. All three verdicts are PASS WITH NOTES, and no proof
fix was needed.

| Job | Lemma | File | Verdict |
|---|---|---|---|
| J40 | P1 `nlXterms_bilinear_le` (L9536–9547) | `LocalTheory/NonlinearXTerms.lean` (543 lines, sha256 `0a68d5e1…6275`) | PASS WITH NOTES |
| J41 | P5 `nlNonres_bilinear_le` (L9781–9825) | `LocalTheory/NonlinearNonresonant.lean` (322 lines, sha256 `8df9995f…6f241`) | PASS WITH NOTES |
| J42 | P6a `nlRemainderTerms_bilinear_le` (L9851–9890) | `LocalTheory/NonlinearRemainderTerms.lean` (263 lines, sha256 `8f58a1c0…3e024`) | PASS WITH NOTES |

## Checks common to all three

- **Statement.** Each statement is verbatim the draft. An exact-type `example` elaborates, and the
  proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
- **Form.** The lint and the module check pass. No file declares an instance, and no import closure
  contains a draft anchor or a provider.
- **Inputs.** Only SEALED A-024 and A-019 anchors are consumed.
- **Premises (HARD RULE 2).** Assumption B as printed, the kernel predicates and the A-024 support
  conditions.
- **Guards.** Each guard is derived from the finite right side, which is the correct direction.
- **Exponents.** All exponent comparisons were checked at the frozen parameter values.

## Per job

### J40 (P1)

- The forcing equals the A-028 X-forcing `xStructureLowSource … (Wd+Wr) U`, checked by `rfl`.
- The degenerate cases are handled genuinely: zero norms force the inputs to vanish on (0,T].
- The product rule is applied only on slices that are C¹ because their norms are finite.
- The per-pair guards give `IntegrableOn`, so Bochner linearity applies genuinely.
- The cap reduces the `tsum` to a finite sum.
- The parameter instances match L9571, L9596 and L9612.

### J41 (P5)

- Both anchors are used at (−κ, 1−ϱ₁, −1+ϱ₂, −1+ϱ₁−κ, −λ), as at L9805–9808; high–low is used at
  ε = κ.
- The two sectors are disjoint at admissible scales.
- The `tsum` is split only in the branch where Rhs ≠ ⊤, with absolute summability supplied by both
  guards.
- The Wr factor comes from the η-shift (L9820).

### J42 (P6a)

- The three product-estimate instances match L9859–9890.
- The exponent conditions ϱ₁+ϱ₂+κ+2δ ≤ λ₁ and 2ϱ₁+ϱ₂+λ+2δ ≤ λ₁ hold.
- A-019's constant is taken as `max 1 D`.
- There is no ‖Wd‖² term.

## Notes

- Small private helpers are duplicated across the `Nonlinear*` files: the loss-power collapse, the
  `ϰ^m ≤ ϰ²/16` step and the exponent filters. A later cleanup could hoist them into one public
  internal helper.
