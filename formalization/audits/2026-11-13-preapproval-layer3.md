# Pre-approval audit: Phase 2 definitional layer 3 (drafts 1 and 2)

- Date: 2026-11-13. Auditor: independent subagent (Opus 5.5), not the author of the draft.
- Target: `formalization/candidates/Layer3.lean.txt` (git-ignored). Draft 1 sha256 `e0b50c81…f2af`;
  draft 2 sha256 `00d220344c3d6350071c35131c11429151cdbd42f8fc36aad71c5ac9f57648e7`; final candidate
  (draft 2 with one docstring paragraph rewrapped to ≤ 100 characters per line, no other change)
  sha256 `927d1ea2ec6ac3c343bfde35b01126be81346575d28339fd40d4adeec65dffec`.
- Source: L1018, L1108, L9250–9260, L2048, L13453–13462, L13655–13670, L1692–1701, L1795–1813,
  L1940–1954, L2022, L2229–2249, L2319, L18582. Rulings: R-008, R-009, R-014, R-015, R-018.

## Draft 1: no blocking findings

| Declaration / field | Verdict |
|---|---|
| `NoiseSpace` | PASS (SOURCE L9255) |
| `isDistribution` | PASS-WITH-NOTES (finding 1) |
| `zero`, `continuous`, `adapted`, `indep` | PASS (RULED D4/D5) |
| `gaussian` | PASS (normalization verified; forces P to be a probability measure) |
| `shiftNoise` | PASS-WITH-NOTES (finding 5) |

Findings: (1) MEDIUM — `isDistribution` gives an order/constant depending on t; pathwise
integration by parts in time (R-015) needs them locally uniform in t, otherwise a Banach–Steinhaus
argument on C^∞(𝕋²) is needed in Lean. Fix: locally uniform bound (same class of processes).
(2) LOW — strong Markov is provable from the fields; the theorem needs conditioning on τ < ∞, a
lemma that τ + t is a stopping time over ℝ≥0, and the shifted filtration. (3) LOW — `Y` generic:
infinite-dimensional Y makes the structure unsatisfiable; add `[FiniteDimensional ℝ Y]`.
(4) NOTE — completeness of 𝓕: not needed in the Phase 2 source; first visible at L18582; decide
at the theorem freeze. (5) NOTE — document that negative times are junk. (6) NOTE — module form
at freeze.

Verified in Lean (draft 1): elaboration clean; standard axioms only;
`IsCylindricalWiener → IsProbabilityMeasure P`; `volume (univ : Set Torus2) = (2π)²`;
`NoiseSpace` norm/inner product split as ‖C‖² + ‖Φ‖² (identity covariance on 𝔤² ⊕ V);
`shiftNoise` basics; a strong-Markov statement elaborates (shape only). Judgments: the fields
characterize an 𝓕-cylindrical Wiener process with identity covariance on L²(𝕋²; Y) (Cramér–Wold,
polarization, independence from 𝓕_s + adaptedness); existence via a Fourier construction
W(t)(φ) = Σ_k β_k(t)⟨φ, e_k⟩ restricted to a full-measure good set, with the right-continuous
natural filtration; `shiftNoise` matches 𝒯_t of L13660 after integration in time.

## Draft 2: no blocking findings; ready for approval

Findings 1, 3, 5 adopted; 2, 4, 6 recorded for the theorem layer / freeze. Verified in Lean: the
new `isDistribution` implies `∀ ω t, IsDistribution (W ω t)`; the probability-measure lemma still
holds; `FiniteDimensional ℝ (NoiseSpace 𝔤 V)` is found by instance search; a degenerate witness
(Y of dimension 0, W = 0) satisfies all fields. Judgment: the Fourier construction satisfies the
locally uniform bound with k = 3. Remaining notes: N1 long docstring line (fixed in the final
candidate by rewrapping); N2 strong-Markov scaffolding; N3 completeness open; N4 module form.
