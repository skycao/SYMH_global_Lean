# Source transcription: `prelim:lem-Z-supermartingale-bound` (evidence only)

- Source: `Yang-Mills_Global.tex` sha256 `ab21a814…96b7c`; statement lines
  3668–3678; proof 3680–3787 (five steps). §3.5 "Supermartingale estimates"
  (3626–4016). Line 3628 / 1419: proofs in §3.5 were AI-suggested (GPT-6 Astra).
- Consumers: proof of Prop. `prelim:prop-X-supermartingale` (applied at 3825
  with Z = X + 2W, c', K'); Prop. `prelim:prop-stopping-time` reuses R, A, B
  and the proof's supermartingales (3864–4016).

## Statement as printed

Let (𝒢_m)_{m≥0} be a filtration and (Z_m)_{m≥0} an adapted process with
Z_m ≥ 10 for all m almost surely. Let c > 0, K ≥ 1, p > 3/2. Assume for all m ≥ 0

  E[Z_{m+1}^p | 𝒢_m]^{1/p} ≤ Z_m − c √Z_m / log Z_m + K.

Then for all 0 < r < p − 1/2, 1/2 < α < min(p − r, 1), and m ≥ 0,

  E[Z_m^r | 𝒢_0] ≤ min(Z_0^r, C Z_0^p / (m+1)^{(p−r)/α}) + C,

where C = C(α, c, p, r, K).

## Normalized fields

- Premises: filtration on a probability space; Z adapted; a.s. ∀m Z_m ≥ 10;
  c > 0, K ≥ 1, p > 3/2; the conditional-moment recursion for every m (a.s.).
- Quantifiers: ∀ c K p, ∀ r α (side conditions), ∃ C, ∀ (probability space,
  filtration, Z satisfying premises), ∀ m, a.s. conclusion.
- Constant scope: C depends only on (α, c, p, r, K) — not on Z, 𝒢, Ω, m.
- Implicit conventions: conditional expectations of nonnegative random
  variables, no integrability assumed (Remark 3656–3658 suggests the authors
  treat X_0, Y_0 as possibly unbounded); inequalities between conditional
  expectations hold a.s.

## Lean design notes (orchestrator)

- Conditional expectation = `MeasureTheory.condLExp` (ℝ≥0∞-valued, no
  integrability). Proposed ruling R-001 (pending).
- `ENNReal.ofReal` on real right-hand sides; with Z ≥ 10 a.s. the
  conditional expectations are ≥ 10^p > 0 a.s., so clipping a negative RHS to 0
  yields the same (unsatisfiable) constraint as the real reading.
- Adaptedness written literally as `∀ m, Measurable[𝒢 m] (Z m)`.
- Universe: `Ω : Type u` quantified under `∃ C` (typing choice).
