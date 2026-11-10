# Source transcription: `lemma:gronwall` (evidence only, not a declaration)

- Source: `Yang-Mills_Global.tex` sha256 `ab21a814…96b7c`, lines 3551–3561
  (§3.4 "Analytic preliminaries"). Stated without proof (standard result).
- Downstream uses: lines 4059, 4256, 4631 (§4 covariant parabolic estimates).

## Statement as printed

Let f, a, b : [0,T] → [0,∞) with a ∈ L¹([0,T]), f, b ∈ L^∞([0,T]), and
‖f‖_{L^∞([0,t])} ≤ ‖af‖_{L¹([0,t])} + ‖b‖_{L^∞([0,t])} uniformly over t ∈ [0,T].
Then ‖f‖_{L^∞([0,t])} ≤ ‖b‖_{L^∞([0,t])} · exp ‖a‖_{L¹([0,t])} uniformly over t ∈ [0,T].

## Normalized fields

- Premises: T (real; [0,T] the domain); f, a, b nonnegative on [0,T];
  a ∈ L¹([0,T]); f, b ∈ L^∞([0,T]) (hence a.e.-measurable);
  ∀ t ∈ [0,T]: hypothesis inequality.
- Quantifiers: ∀ T f a b, premises → ∀ t ∈ [0,T], conclusion. No constants
  (sharp constant 1 in front, exp of the L¹ norm).
- Carriers/conventions: Lebesgue measure; L^∞ = essential supremum; norms on
  [0,t] (closed vs. half-open interval is immaterial: endpoints are null).
- "uniformly over t ∈ [0,T]" read as "for every t ∈ [0,T]" (no constant to
  make uniform).

## Lean design notes (orchestrator)

- Carrier `f a b : ℝ → ℝ`, nonnegativity only on `Icc 0 T`; all norms use
  `volume.restrict (Icc 0 t)`, so values off [0,T] are irrelevant.
- Norms are `eLpNorm` in `ℝ≥0∞` (source norms are [0,∞]-valued).
- Exponential factor (v2, chosen by the author 2026-11-10): `EReal.exp` applied to
  the L¹ norm coerced `ℝ≥0∞ → EReal`, replacing v1's
  `ENNReal.ofReal (Real.exp (…).toReal)`. Removes the only `toReal` (∞ ↦ 0
  fallback) from the statement; equal to v1 whenever the L¹ norm is finite,
  which `MemLp a 1` on [0,T] ⊇ [0,t] guarantees.
- No `0 < T` premise: for T < 0 both sides are vacuous; this is a harmless
  generalization (flagged for the auditor).
