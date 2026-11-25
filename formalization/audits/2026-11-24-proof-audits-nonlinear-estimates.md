# Proof audits: §8.5 nonlinear estimates P2–P4 (#105)

Three worker jobs proved statements that scan S33-P drafted; an independent review found them
READY with no text change. Each job was audited once, read-only, by an independent Claude Opus 5.5
agent that did not write it. All three audits are PASS WITH NOTES, and none needed a proof fix.

| Job | Lemma | File | Verdict |
|---|---|---|---|
| J37 | P2 `nlYHighHigh_bilinear_le` (L9640–9655) | `LocalTheory/NonlinearYHighHigh.lean` (213 lines, sha256 `e5e6757e…c2d3df0`) | PASS WITH NOTES |
| J38 | P3 `nlTotalDerivative_bilinear_le` (L9697–9711) | `LocalTheory/NonlinearTotalDerivative.lean` (227 lines, sha256 `67ecc2d2…55d8`) | PASS WITH NOTES |
| J39 | P4 `nlStochasticLow_bilinear_le` (L9737–9752) | `LocalTheory/NonlinearStochasticLow.lean` (191 lines, sha256 `61a10b29…6235`) | PASS WITH NOTES |

## Checks common to all three audits

- **Statements.** Each statement is verbatim the S33-P draft, and an exact-type `example`
  elaborates. Only the axioms `propext`, `Classical.choice` and `Quot.sound` appear.
- **Build and form.** The forbidden-construct lint and the module check pass. No file declares an
  instance, and no import closure contains a draft anchor or provider. Each file consumes one
  SEALED A-024 anchor.
- **HARD RULE 2.** The premises are Assumption B as printed, the kernel predicates, and the A-024
  support condition, imposed on U, Wd and Wr.
- **Junk values.** The left side of each statement is the sealed A-024 carrier, unchanged. The
  guard `Rhs ≠ ⊤ → …` is derived from A-024's own guard through `R ≤ Rhs`, so it runs in the
  correct direction. Every inequality is monotone in ℝ≥0∞, and no `toReal` appears.

## Per job

- **J37.**
  - Uses one high–high e1 instance at (−κ, 1+2κ, −1+ϱ₂, −1−3κ, −λ); the source uses two.
  - The auditor recomputed the time exponent by hand. The loss is absorbed into the constant.
  - Wr is handled by the η-shift and `solBlockNorm_mono_alpha`, landing in S^{1+ϱ₂,−λ} with
    T^{(1−λ₁)/2}.
- **J38.**
  - Uses one high–high e2 instance at (−κ, λ−κ, −1+ϱ₂, −λ, −λ), the instance of L9716.
  - Wr is handled by A-019. Its unsigned constant is taken care of with `max 1 D`.
  - The result is stronger than L9706–9709.
- **J39.**
  - Uses one low–high e1 instance at (−κ, 1−ϱ₁, −1+ϱ₂, −λ, −1+ϱ₁−κ) (L9756).
  - The Wr exponent (1−λ−ϱ₁+κ)/2 is the source's (L9768), weakened to (1−λ₁)/2.

All exponent comparisons were checked at the frozen parameter values (κ = ϰ⁶⁴, ϱ = ϰ³², θ = ϰ¹⁶,
λ = ϰ⁴, λ₁ = ϰ², δ = ϰ²⁵⁶).

## Notes

- Each of the three files reproves the private helper `nonlinear_pow_le_one_sixteenth` of
  `NonlinearEstimates.lean`. A later cleanup could make it public.
- `eventually_nlStochasticLow_exponents` could be made public for P5.
