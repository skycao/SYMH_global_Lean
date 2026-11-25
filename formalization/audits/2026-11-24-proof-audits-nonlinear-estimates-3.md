# Proof audits: §8.5 P6b, P7a, P8 (#105)

Each job was audited once by an independent Claude Opus 5.5 agent that did not write it, working
read-only. All three verdicts are PASS WITH NOTES, and none needed a proof fix. The statements come
from scans S33-Q and S33-R; independent reviews found them READY with no text change.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J43 | P6b `nlRemainders_bilinear_le` (L9830–9846) | `LocalTheory/NonlinearRemainders.lean` (297 lines, sha256 `37be34b4…482dc2`) | PASS WITH NOTES |
| J45 | P7a `wickCubic_expand`, `exists_norm_tensorCubic_sub_le`, `timeRegLrENorm_weighted_tsum_le` (L9904–9929) | `LocalTheory/NonlinearPowerAlgebra.lean` (300 lines, sha256 `52cc4cc6…beeb3`) | PASS WITH NOTES |
| J44 | P8 `nlCounterterm_linear_le` (L10053–10070) and two public helpers | `LocalTheory/NonlinearCounterterm.lean` (600 lines, sha256 `a9fc4472…d96694`) | PASS WITH NOTES |

## Checks common to all three

- **Statements.** Each is verbatim the draft, and an exact-type `example` elaborates.
- **Axioms.** Only `propext`, `Classical.choice` and `Quot.sound`.
- **Lint and module checks.** Both pass.
- **Instances.** None of the files declares an anonymous instance. The named proof-local `let`s do
  not appear in any statement.
- **Import closures.** None contains a draft anchor or a provider.
- **HARD RULE 2.** No hypothesis is a proof step or a bridge.

## J43 (P6b)

- The case Wr = 0 is proved directly: the forcing difference and its Duhamel blocks vanish on
  (0,T].
- In the other cases, finite norms give C¹ slices and the three-term decomposition. The Duhamel
  split uses `dyadicDuhamel_add`, with integrability taken from the cross-term guards. The sum is
  split with `Summable.tsum_add` under those same guards.

## J45 (P7a)

- `wickCubic_expand` matches the frozen `powerTwo` and `powerThree` token for token. It also matches
  the source split p2–p7 (L9968–9987), and the signs agree.
- In the weighted `tsum` bound, absolute convergence holds at every point of [0,T] whenever the norm
  is finite, so no non-summable junk arises.

## J44 (P8)

- The linear part uses A-021 (2) at (−1+ϱ₂, −2κ, 0, −λ, r). The remainder uses A-021 (1) at
  (−1+ϱ₂, −λ, −λ).
- The linear factor is read through `modSolBlockNorm` at a = −2κ, with the factor (1−2^{−κ})⁻¹. The
  constant is uniform in the cap J and in T.
- The `tsum` bound is unconditional, the ⊤ case is split off, and a.e.-measurability is derived
  from the finite norms.

## Notes

- Some private helpers are repeated across the `Nonlinear*` files.
- One helper carries an unneeded instance argument.
- The equality σ·T3(pairings) = σ²Cov is left to the assembly.
