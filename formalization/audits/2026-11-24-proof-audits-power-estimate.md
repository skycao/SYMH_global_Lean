# Proof audits: §8.5 power estimate P7b, P7c and the assembly (#105)

Three worker jobs were audited, each once and read-only, by an independent Claude Opus 5.5 agent
that did not write them. All three are PASS WITH NOTES, and no proof fix was needed. Scan S33-R
supplied the statements. Its independent review passed them and added the two-packet and polarised
forms.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J46 | `nlPowerStochastic_le`, `nlPowerStochastic_diff_le` | `LocalTheory/NonlinearPowerStochastic.lean` (1127 lines, sha256 `e23d2dc1…a207`) | PASS WITH NOTES |
| J47 | `nlPowerMixed_trilinear_le`, `nlPowerCubic_trilinear_le`, `nlPowerRemainder_le` | `LocalTheory/NonlinearPowerRemainder.lean` (1055 lines, sha256 `40c220ad…6ec6bb`) | PASS WITH NOTES |
| J48 | `nlPower_trilinear_le` | `LocalTheory/NonlinearPower.lean` (182 lines, sha256 `a849b1dc…3eb5a`) | PASS WITH NOTES |

## Checks common to the three audits

- **Statements.** Each statement matches its draft verbatim, apart from whitespace reflows of
  docstrings and the `OPTIONAL` → `Internal` prefix. Exact-type `example`s elaborate.
- **Axioms.** Only `propext`, `Classical.choice` and `Quot.sound` appear.
- **Build and form.** The lint and the module check pass. No file declares an anonymous instance.
- **Imports.** No import closure contains a draft anchor or a provider; this includes the new #101
  drafts.
- **HARD RULE 2.** The premises are the sealed §7 and §8 forms.

## J46

- P₂ and P₃ are `rfl`-equal to the `powerTwo` and `powerThree` of the frozen `makeEnhancedData`.
- Δ₂ and Δ₃ are `rfl`-equal to the corresponding entries of `enhancedDataDistance`.
- The case Δ = 0 uses a genuine almost-everywhere vanishing argument based on the guard of the
  temporal norm. It needs no integrability.
- The cases Ξ = ⊤, Wn = 0 and Wn = ⊤ are handled genuinely.
- The one-packet theorem is the two-packet one with the zero second packet.

## J47

- p6 takes its dyadic time gain from the landed `xStructure_weighted_reconstruction_holder`.
- p7 combines A-021 (1) with `iSup_weighted_enorm_tsum_le`.
- The decomposition www − sss = vww + svw + ssv holds pointwise on (0,T].
- The factor 3 in the tensor Hölder bound is correct.
- Each zero-factor case genuinely gives F = 0, so `⊤ * 0` never makes a false bound look true.

## J48

- The decomposition of the forcing is the pointwise Wick identity.
- The bounds are chained with `nlNorm_add_le` and monotone inequalities in ℝ≥0∞. No subtraction and
  no `⊤ * 0` case occur.
- The printed shape holds, and the exponent is stronger than the one at L9917–9919.

## Notes

- The fixed docstring of `nlPowerStochastic_le` says "four entries" where Ξ has three. Correct this at
  the next statement revision.
- Several private helpers are duplicated across the `Nonlinear*` files.
