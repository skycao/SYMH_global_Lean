# Proof audits: §8.4 tensor projections and §8.5 fixed-point ball (#105)

Two worker jobs were each audited once, read-only, by an independent Claude Opus 5.5 agent that had
not written them. Scan S31-L drafted the statements, and an independent statement review passed
them; the review added C7a. Both audits are PASS WITH NOTES, and neither needed a proof fix.

| Job | Declarations | File | Verdict |
|---|---|---|---|
| J29 | B0 `exists_nlNorm_projection_le_tensorNlSeminorm`, B0′ `paracontrolled_estimate_projected`, Bx1–Bx4, Bk1–Bk3 `paracontrolled_specific_{one,two,three}_counterterm`, Bz1–Bz3 | `LocalTheory/ParacontrolledForcing.lean` (401 lines, sha256 `1f3cba0a…5119e`) | PASS WITH NOTES |
| J30 | `LocalUnknowns`, `localUnknownsDist`, `IsLocalBlockSupported`, `localBall`; C1a–C7, C7a | `LocalTheory/LocalBall.lean` (546 lines, sha256 `b3f8585c…9ccc`) | PASS WITH NOTES |

## Checks common to both audits

- **Statements.** All statements and definition bodies are verbatim the reviewed text, apart from
  the `Internal` docstring prefix. The exact-type `example`s and the `rfl` body checks elaborate.
- **Axioms.** Every theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
- **Form.** The lint and the module check pass. Neither file declares an instance, and no import
  closure contains a draft anchor or a provider.

## J29: `ParacontrolledForcing.lean`

- **B0′.** Its hypotheses are exactly A-028's, plus the binder for the projection. The projection
  stays outside the resonant `tsum`. An auditor probe confirmed that this `tsum` equals a finite
  `Finset` sum.
- **Bk1.** Recomputed by hand against the frozen `casimirGG`, it gives −Cov^𝔤_𝔤(w_i). This agrees
  with L10531–10536.
- **Bz1.** It holds because the 𝔤² and V parts are orthogonal (L10520).
- **`ParacontrolledMap.lean`.** Unchanged.
- **Notes.**
  - Bx1–Bx4 drop their unused `FiniteDimensional` instances, which the brief allows.
  - The file adds the landed plain import `YMFlow.Bracket`.

## J30: `LocalBall.lean`

- **Distance and ball.** The distance is the printed maximum of five norms (L10579–10585). The
  ball adds the printed supports. The normalisation at inadmissible scales, for `t ≤ c/N²` and for
  `t > T`, touches no value that `solNorm` sees.
- **Separation, completeness and uniqueness.**
  - Separation (C2) is genuine and uses `0 < c`.
  - Completeness (C3) renormalises the limit into the same ball.
  - Uniqueness in C4 is genuine equality.
- **C7a.** C7a bounds the reconstruction in S^{1−λ,0}, with constants uniform in S, B, T, R and u
  (L10652–10657). C7 follows from it.
- **Exposure.** Checked from an importing module.
- **Notes.**
  - The outer `public section` is left open; Lean accepts this.
  - The C5 docstring cites L10696.
  - The eventual §8.5 map must normalise its outputs before they can lie in the ball.
