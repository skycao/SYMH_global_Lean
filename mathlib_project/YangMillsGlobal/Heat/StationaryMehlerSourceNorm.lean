module

public import YangMillsGlobal.Heat.StationaryMehlerNearYMProof
public import YangMillsGlobal.Heat.CurvatureGradientLocalization
public import YangMillsGlobal.Heat.LocalizedRayTransport
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import YangMillsGlobal.Heat.StationaryMehlerNearYMProfiles

/-! # The source curvature and five-term flow profiles for the Mehler estimate -/

public section

open Set
open scoped ENNReal NNReal

namespace YangMillsGlobal.Proofs

/-- The supremum of the pointwise norms on a time interval times the torus. -/
@[expose] noncomputable def slabUniformNorm {E : Type*} [NormedAddCommGroup E]
    (I : Set ℝ) (f : ℝ → Torus2 → E) : ℝ≥0∞ :=
  ⨆ p : I × Torus2, ‖f p.1 p.2‖ₑ

private theorem slabUniformNorm_ne_top_of_bound {E : Type*} [NormedAddCommGroup E]
    {I : Set ℝ} {f : ℝ → Torus2 → E} {M : ℝ}
    (h : ∀ r ∈ I, ∀ x, ‖f r x‖ ≤ M) : slabUniformNorm I f ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) (iSup_le fun p => ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h p.1 p.1.property p.2)

private theorem enorm_le_slabUniformNorm {E : Type*} [NormedAddCommGroup E]
    {I : Set ℝ} (f : ℝ → Torus2 → E) {r : ℝ} (hr : r ∈ I) (x : Torus2) :
    ‖f r x‖ₑ ≤ slabUniformNorm I f :=
  le_iSup (fun p : I × Torus2 => ‖f p.1 p.2‖ₑ) (⟨r, hr⟩, x)

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The uniform curvature size on the closed initial slab. In dimension two the
two-form norm of the curvature is the norm of its `01` component. -/
@[expose] noncomputable def nearYangMillsCurvatureSize
    (S : YMHSetting n 𝔤 V) (T : ℝ≥0) (B : ℝ → Torus2 → OneFormVal 𝔤) : ℝ≥0∞ :=
  slabUniformNorm (Icc 0 (T : ℝ)) (fun r x => curvature S (B r) x 0 1)

/-- The five terms of `e:YMFnorm` (TeX 5495–5502) on the initial slab.
The suprema use interior times for the time derivatives, so the expression
is invariant under changes to the flow outside the slab. On a smooth
positive slab, the continuous interior profiles have the uniform norm
represented by these suprema. -/
@[expose] noncomputable def nearYangMillsFlowNorm
    (S : YMHSetting n 𝔤 V) (T : ℝ≥0) (B : ℝ → Torus2 → OneFormVal 𝔤) : ℝ≥0∞ :=
  let I := Ioo (0 : ℝ) T
  let dB (r : ℝ) (x : Torus2) := deriv (fun s => B s x) r
  let F (r : ℝ) (x : Torus2) := curvature S (B r) x 0 1
  ENNReal.ofReal ((T : ℝ) ^ (3 / 2 : ℝ)) *
    slabUniformNorm I (fun r x => deriv (fun s => dB s x) r) +
    (T : ℝ≥0∞) * (slabUniformNorm I (fun r x => deriv (fun s => F s x) r) +
      slabUniformNorm I (fun r x => covariantGradientOneForm S.bracket (B r) (dB r) x)) +
    ENNReal.ofReal (Real.sqrt T) *
      (slabUniformNorm I (fun r x => covariantGradient S.bracket (B r) (F r) x) +
        slabUniformNorm I dB)

private theorem sourceProfile_sizes_of_bounded
    (S : YMHSetting n 𝔤 V) {T : ℝ≥0} {B : ℝ → Torus2 → OneFormVal 𝔤} {M : ℝ}
    (hF : ∀ r ∈ Icc 0 (T : ℝ), ∀ x, ‖curvature S (B r) x 0 1‖ ≤ M)
    (hB : ∀ r ∈ Ioo 0 (T : ℝ), ∀ x,
      ‖deriv (fun t => B t x) r‖ ≤ M ∧
      ‖deriv (fun t => deriv (fun s => B s x) t) r‖ ≤ M ∧
      ‖deriv (fun t => curvature S (B t) x 0 1) r‖ ≤ M ∧
      ‖covariantGradientOneForm S.bracket (B r) (fun y => deriv (fun t => B t y) r) x‖ ≤ M ∧
      ‖covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) x‖ ≤ M) :
    let Φ := nearYangMillsCurvatureSize S T B
    let Υ := nearYangMillsFlowNorm S T B
    Φ ≠ ⊤ ∧ Υ ≠ ⊤ ∧
      (∀ r ∈ Icc 0 (T : ℝ), ∀ x, ‖curvature S (B r) x 0 1‖ ≤ Φ.toReal) ∧
      (∀ r ∈ Ioo 0 (T : ℝ), ∀ x, Real.sqrt T *
        ‖covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) x‖ ≤ Υ.toReal) ∧
      (∀ r ∈ Ioo 0 (T : ℝ), ∀ x, (T : ℝ) *
        ‖deriv (fun t => curvature S (B t) x 0 1) r‖ ≤ Υ.toReal) := by
  intro Φ Υ
  let I := Ioo 0 (T : ℝ)
  let dB (r : ℝ) (x : Torus2) := deriv (fun s => B s x) r
  let F (r : ℝ) (x : Torus2) := curvature S (B r) x 0 1
  let G (r : ℝ) (x : Torus2) := covariantGradient S.bracket (B r) (F r) x
  let dF (r : ℝ) (x : Torus2) := deriv (fun s => F s x) r
  let A := ENNReal.ofReal ((T : ℝ) ^ (3 / 2 : ℝ)) *
    slabUniformNorm I (fun r x => deriv (fun s => dB s x) r)
  let D := (T : ℝ≥0∞) * (slabUniformNorm I dF +
    slabUniformNorm I (fun r x => covariantGradientOneForm S.bracket (B r) (dB r) x))
  let E := ENNReal.ofReal (Real.sqrt T) * (slabUniformNorm I G + slabUniformNorm I dB)
  have hΦ : Φ ≠ ⊤ := slabUniformNorm_ne_top_of_bound hF
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (slabUniformNorm_ne_top_of_bound (fun r hr x => (hB r hr x).2.1))
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨slabUniformNorm_ne_top_of_bound (fun r hr x => (hB r hr x).2.2.1),
      slabUniformNorm_ne_top_of_bound (fun r hr x => (hB r hr x).2.2.2.1)⟩)
  have hE : E ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨slabUniformNorm_ne_top_of_bound (fun r hr x => (hB r hr x).2.2.2.2),
      slabUniformNorm_ne_top_of_bound (fun r hr x => (hB r hr x).1)⟩)
  have hΥ : Υ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hA, hD⟩, hE⟩
  refine ⟨hΦ, hΥ, ?_, ?_, ?_⟩
  · intro r hr x
    apply (ENNReal.ofReal_le_iff_le_toReal hΦ).1
    rw [ofReal_norm]
    exact enorm_le_slabUniformNorm F hr x
  · intro r hr x
    apply (ENNReal.ofReal_le_iff_le_toReal hΥ).1
    change ENNReal.ofReal (Real.sqrt T * ‖G r x‖) ≤ A + D + E
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm]
    have hTerm : ‖G r x‖ₑ ≤ slabUniformNorm I G + slabUniformNorm I dB :=
      (enorm_le_slabUniformNorm G hr x).trans le_self_add
    exact (mul_le_mul' le_rfl hTerm).trans le_add_self
  · intro r hr x
    apply (ENNReal.ofReal_le_iff_le_toReal hΥ).1
    change ENNReal.ofReal ((T : ℝ) * ‖dF r x‖) ≤ A + D + E
    rw [ENNReal.ofReal_mul T.coe_nonneg, ofReal_norm, ENNReal.ofReal_coe_nnreal]
    have hTerm : ‖dF r x‖ₑ ≤ slabUniformNorm I dF +
        slabUniformNorm I (fun r x => covariantGradientOneForm S.bracket (B r) (dB r) x) :=
      (enorm_le_slabUniformNorm dF hr x).trans le_self_add
    exact (mul_le_mul' le_rfl hTerm).trans (le_add_self.trans le_self_add)

/-- The near–Yang–Mills operator estimate of TeX 5514–5522 in the centered
torus coordinates, using the curvature size and all five terms in the
printed flow norm. -/
theorem exists_norm_stationaryMehler_rayRemainder_le_sourceNorm
    (S : YMHSetting n 𝔤 V) {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2})
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
      ∀ {T : ℝ≥0} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 (T : ℝ)) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q → (T : ℝ) ≤ 1 →
        ∀ {c₀ : ℝ},
          let Φ := (nearYangMillsCurvatureSize S T B).toReal
          let Υ := (nearYangMillsFlowNorm S T B).toReal
          (T : ℝ) * (1 + T * Φ) ^ 5 * Υ * (1 + T * Υ) ^ 5 ≤ c₀ →
          ∀ b ∈ Ioc 0 (T : ℝ), ∀ (y : Fin 2 → ℝ) (x : Torus2),
            let _ : CompleteSpace (OneFormVal 𝔤) :=
              FiniteDimensional.complete ℝ (OneFormVal 𝔤)
            let z := centredCellLift y x - y
            let X := curvature S (B 0) (torusProj y) 0 1
            let D := oneFormDiagonalAction S.bracket
            let P := transportAlongRay D
              (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
              hB.1.continuousOn y b z 1
            let K := curvatureKernelTimeZeroTrace q b (torusProj y) x
            ‖χ z • (P.adjoint.comp K -
              stationaryMehlerF (S.bracket X) (S.inner_bracket_left X) b z)‖ ≤
                C * (c₀ + b ^ (10 : ℕ)) * Real.exp (C₀ * T * Φ) *
                  b ^ (-1 : ℝ) * Real.exp (-(C₀⁻¹ * planeSq z / b)) := by
  obtain ⟨C₀, C, hC₀, hC, hRay⟩ :=
    exists_norm_stationaryMehler_rayRemainder_le_smallness_gaussian S hχ hχs hχ₁
  refine ⟨C₀, C, hC₀, hC, ?_⟩
  intro T B hB q hq hT₁ c₀ Φ Υ hSmall b hb y x _ z X D P K
  obtain ⟨M, _, hCurv, hJets⟩ :=
    exists_bound_stationaryMehler_sourceProfiles S (hb.1.trans_le hb.2) hB
  obtain ⟨_, _, hF, hGrad, hTime⟩ :=
    sourceProfile_sizes_of_bounded (T := T) S hCurv hJets
  have h := hRay hB hq hT₁ ENNReal.toReal_nonneg ENNReal.toReal_nonneg hGrad hF hTime
    hSmall b hb y z
  have hx : torusProj (y + z) = x := by
    dsimp only [z]
    rw [add_sub_cancel, torusProj_centredCellLift]
  simpa only [hx] using h

end YangMillsGlobal.Proofs

end
