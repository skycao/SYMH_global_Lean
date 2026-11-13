# Pre-approval audit: Phase 2 definitional layer 1 (draft 1)

- Date: 2026-11-11. Auditor: independent subagent (Opus 5.5), not the author of the draft.
- Target: transient draft `Layer1.lean` (job scratch; untracked): `fact_two_pi_pos`, `Torus2`,
  `torusProj`, `torusPartial`, `YMHSetting`, `covD`, `curvature`, `covDivCurvature`,
  `IsYMFlowOn`, `NoiseSpace`, `spaceTimeMeasure`, `IsWhiteNoise`.
- Source: Setting 1.1 L965–974, L984–992, L1052–1065, L1096–1112, L2276–2280, L2528–2634.

## Verdicts

| Declaration | Verdict |
|---|---|
| `fact_two_pi_pos` | PASS-WITH-NOTES (global instance; cosmetic) |
| `Torus2`, `torusProj`, `spaceTimeMeasure` | PASS (total mass (2π)² checked) |
| `torusPartial` | PASS-WITH-NOTES (`deriv` junk value 0 off differentiability) |
| `YMHSetting` | PASS-WITH-NOTES (no EXCESS, no MISSING; encoding needs explicit author sign-off under R-012) |
| `covD` | PASS-WITH-NOTES (`act` unconstrained) |
| `curvature` | PASS-WITH-NOTES (junk for non-differentiable A; value type has the sup norm) |
| `covDivCurvature` | PASS (sign and indices as L2632) |
| `IsYMFlowOn` | PASS (C^∞ not analytic; depends only on B on I × 𝕋²; sign matches L1116) |
| `NoiseSpace` | PASS (ℓ² on 𝔤² ⊕ V) |
| `IsWhiteNoise` | PASS-WITH-NOTES on fidelity; **HOLD for freezing** |

## Findings (summary; most severe first)

1. **`IsWhiteNoise` is not consumable by item (i) of the global theorems.** An isonormal
   process indexed by deterministic L² classes, with each `W f` defined only a.e., cannot express
   (a) the noise shifted by a random stopping time t_m (R-008), (b) integrals of
   𝓕_{t_m}-measurable random kernels (ξ_{B,ε} with B the flow from A(t_m+), L1694), or
   (c) a pathwise smooth ξ_{B,ε}(ω, ·, ·) needed to solve SYMH-ε for each ω (L1707), without
   an unspecified choice of version. Options: (A) pathwise random distribution; (B) cylindrical
   Wiener process (pathwise shifts); (C) keep isonormal + a realization predicate. Decide before
   freezing.
2. **One-forms typed `Fin 2 → 𝔤` carry the sup norm**, while the source's |C| is ℓ² (L2601) and
   the two-form norm has a factor ½ (L2606); the noise already uses `PiLp 2`. Fix: `OneFormVal 𝔤 :=
   PiLp 2 (fun _ : Fin 2 => 𝔤)`; explicit two-form norm.
3. `IsWhiteNoise` lacks `Measurable (W f)` (only AEMeasurable is forced); Mathlib `Indep`/condexp
   lemmas need `m ≤ mΩ`. Fix: add a `measurable` field (STANDING).
4. (Next layer) Gauge action: define g•A as a relation in the matrix picture
   (ι(B) = g ι(A) g⁻¹ − (∂_j g) g⁻¹) to avoid needing Cartan's closed-subgroup theorem.
5. `covD` takes an arbitrary `act : 𝔤 → E → E`. Fix: linear `act`, or source-facing
   specializations for ad and ρ_*.
6. Junk values of `torusPartial`/`curvature` off differentiability: document; never use
   `curvature` for C^{−κ} data.
7. `fact_two_pi_pos` is a global instance (Prop-valued, no diamond): cosmetic.
8. `IsStoppingTime` takes `Ω → WithTop NNReal` in this Mathlib.
9. `YMHSetting` encoding (abstract 𝔤 with ι, `mem_range_ι` via `NormedSpace.exp`, `ρStar` via
   `ρ_exp`) needs explicit author approval (R-012 says so).
10. `IsYMFlowOn` on non-interval I is weak; document that I is an interval.

`YMHSetting` field bins: SOURCE/RULED(R-012)/TYPING/STANDING only; EXCESS none; MISSING none.
`ρStar` is uniquely determined by `ρ_exp` (differentiate at t = 0; existence via the continuous
one-parameter group t ↦ ρ(exp tιX)).

Consumability notes: define `Ad` from `ι` and `inner_Ad`; derive 𝐁 (L1110) from `ρStar` via
`InnerProductSpace.toDual`; smooth maps 𝕋² → G via `ContDiff` of the matrix-valued lift; the
C^{−κ} carrier is needed before ℐ_T; strong Markov at stopping times is a lemma, not a field.

The auditor edited nothing in the repository; its scratch directory was deleted.

## Re-audit of draft 2 (same auditor, 2026-11-11)

Draft 2 removes white noise (finding 1 → author; R-015 later chose the pathwise model), types
one-forms as `OneFormVal 𝔤 := PiLp 2 (fun _ : Fin 2 => 𝔤)`, makes `covD`'s action linear, and
documents junk values and interval domains. Verdicts: all PASS / PASS-WITH-NOTES; no regression.
Checked by elaboration: `A x j = (A x).ofLp j` (rfl); partial derivatives commute with
components for differentiable maps; `ContDiff` through `PiLp` ⇔ componentwise; the PDE's value
type is `OneFormVal 𝔤` with components matching L2632 by `rfl`; `‖C‖² = Σ_j ‖C_j‖²`;
`covD S.bracket` and `covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)` reduce by `rfl` to the
literal formulas. Residual: two-forms need an explicit norm `½ Σ_{ij} ‖Q_ij‖²` (L2606) before any
statement uses |F|; R-012 encoding sign-off pending; cosmetic: unused `open MeasureTheory`.
