/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.InvNorm.RelativeGaugeSplitDuhamel
public import YangMillsGlobal.InvNorm.RelativeGaugeReferenceDefect
public import YangMillsGlobal.InvNorm.RelativeGaugeChartForcing
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The actual mild relative-gauge chart trajectory -/

public section

section

open Set

namespace YangMillsGlobal

noncomputable local instance splitForceJetGroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
noncomputable local instance splitForceJetSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

namespace YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

open Set in
/-- On one chart ball, the weighted actual chart force is a map of the split-weight jet path
`A = (u, t^(κ/2) p)` into `C([0,T], C(Torus2, 𝔤))`, equal at positive times to
`t^b • force ((β, δ), (u, t^(-(κ/2)) • A.2))`, zero at `t = 0`, and Lipschitz with the
explicit constant `C * ((r^2 + r*B + D) + (2*r + B))` (the `t^e` factor, `e = b - κ`, is `≤ 1`
and dropped). `B`, `D` are the actual weighted bounds of `β` and corrected `δ`. -/
theorem exists_relativeSplitWeight_forceMap :
    ∃ r > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : 𝔤, ‖u‖ ≤ r → (S.gaugeExpRightLogDifferential u).IsInvertible) ∧
      ∀ {κ b T : ℝ}, 0 ≤ κ → κ < b → T ≤ 1 → ∀ hT : 0 ≤ T,
      ∀ (β : ℝ → C(Torus2, OneFormVal 𝔤)) (δ : ℝ → C(Torus2, 𝔤)) (B D : ℝ),
        0 ≤ B → 0 ≤ D →
        ContinuousOn β (Ioc 0 T) → ContinuousOn δ (Ioc 0 T) →
        (∀ t ∈ Ioc 0 T, t ^ (κ / 2) * ‖β t‖ ≤ B) →
        (∀ t ∈ Ioc 0 T, t ^ (κ / 2) * ‖δ t‖ ≤ D) →
        ∃ Φ : {A : C(Icc (0 : ℝ) T, TorusJetFields 𝔤) // ‖A‖ ≤ r} →
            C(Icc (0 : ℝ) T, C(Torus2, 𝔤)),
          (∀ A, Φ A ⟨0, le_rfl, hT⟩ = 0) ∧
          (∀ A (t : Ioc (0 : ℝ) T) x, Φ A ⟨t, t.2.1.le, t.2.2⟩ x =
            (t : ℝ) ^ b • S.gaugeExpChartPointwiseForce ((β t x, δ t x),
              ((A.1 ⟨t, t.2.1.le, t.2.2⟩).1 x,
                (t : ℝ) ^ (-(κ / 2)) • (A.1 ⟨t, t.2.1.le, t.2.2⟩).2 x))) ∧
          (∀ A, ‖Φ A‖ ≤ C * (r ^ 2 + r * B + D)) ∧
          ∀ A A', ‖Φ A - Φ A'‖ ≤
            C * ((r ^ 2 + r * B + D) + (2 * r + B)) * ‖A.1 - A'.1‖ := by
  obtain ⟨r₁, hr₁, hCont⟩ := S.exists_continuous_relativeTimeWeighted_gaugeExpChartPointwiseForce
  obtain ⟨r₂, hr₂, C, hC, hEst⟩ :=
    S.exists_gaugeExpChartPointwiseForce_relativeTimeWeighted_bounds
  obtain ⟨ε, hε, hInv⟩ := Metric.mem_nhds_iff.mp
    S.eventually_isInvertible_gaugeExpRightLogDifferential
  let r := min (min r₁ r₂) (ε / 2)
  have hrpos : 0 < r := lt_min (lt_min hr₁ hr₂) (half_pos hε)
  have hr₁le : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂le : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨r, hrpos, C, hC, ?_, ?_⟩
  · intro u hu
    apply hInv
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    exact hu.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε))
  intro κ b T hκ hκb hT₁ hT β δ B D hB hD hβc hδc hβ hδ
  -- the actual derivative path `p = t^(-κ/2) • A.2` and the value path `u`
  let uP (A : C(Icc (0 : ℝ) T, TorusJetFields 𝔤)) (t : ℝ) : C(Torus2, 𝔤) :=
    (IccExtend hT A t).1
  let pP (A : C(Icc (0 : ℝ) T, TorusJetFields 𝔤)) (t : ℝ) :
      C(Torus2, (Fin 2 → ℝ) →L[ℝ] 𝔤) := t ^ (-(κ / 2)) • (IccExtend hT A t).2
  have hExt (A : C(Icc (0 : ℝ) T, TorusJetFields 𝔤)) (t : Ioc (0 : ℝ) T) :
      IccExtend hT A t = A ⟨t, t.2.1.le, t.2.2⟩ := IccExtend_of_mem hT A _
  have hW (t : ℝ) (ht : 0 < t) : t ^ (κ / 2) * t ^ (-(κ / 2)) = 1 := by
    rw [← Real.rpow_add ht]; simp
  -- weighted bound of the actual derivative: `t^(κ/2) ‖p t‖ = ‖(A t).2‖ ≤ ‖A‖`
  have hpW (A : C(Icc (0 : ℝ) T, TorusJetFields 𝔤)) (t : Ioc (0 : ℝ) T) :
      (t : ℝ) ^ (κ / 2) * ‖pP A t‖ = ‖(A ⟨t, t.2.1.le, t.2.2⟩).2‖ := by
    simp only [pP, hExt A t, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg t.2.1.le _)]
    rw [← mul_assoc, hW t t.2.1, one_mul]
  have hjet (A : C(Icc (0 : ℝ) T, TorusJetFields 𝔤)) (t : Icc (0 : ℝ) T) :
      ‖(A t).1‖ ≤ ‖A‖ ∧ ‖(A t).2‖ ≤ ‖A‖ :=
    ⟨(le_max_left _ _).trans (A.norm_coe_le_norm t),
      (le_max_right _ _).trans (A.norm_coe_le_norm t)⟩
  have hstep : ∀ A : {A : C(Icc (0 : ℝ) T, TorusJetFields 𝔤) // ‖A‖ ≤ r},
      ∃ F : C(Icc (0 : ℝ) T, C(Torus2, 𝔤)), F ⟨0, le_rfl, hT⟩ = 0 ∧
        ∀ (t : Ioc (0 : ℝ) T) x, F ⟨t, t.2.1.le, t.2.2⟩ x =
          (t : ℝ) ^ b • S.gaugeExpChartPointwiseForce ((β t x, δ t x),
            ((A.1 ⟨t, t.2.1.le, t.2.2⟩).1 x,
              (t : ℝ) ^ (-(κ / 2)) • (A.1 ⟨t, t.2.1.le, t.2.2⟩).2 x)) := by
    intro A
    have hA : ‖A.1‖ ≤ r := A.2
    -- continuity of the unrescaled value path and of the rescaled derivative path on `Ioc 0 T`
    have hu : ContinuousOn (uP A.1) (Ioc 0 T) :=
      (continuous_fst.comp (A.1.continuous.Icc_extend' (h := hT))).continuousOn
    have hPow : ContinuousOn (fun t : ℝ => t ^ (-(κ / 2))) (Ioc 0 T) :=
      continuousOn_id.rpow_const fun _ ht => Or.inl ht.1.ne'
    have hp : ContinuousOn (pP A.1) (Ioc 0 T) :=
      hPow.smul
        (continuous_snd.comp (A.1.continuous.Icc_extend' (h := hT))).continuousOn
    obtain ⟨F, hF0, hF⟩ := hCont (b := b) hκ hκb hT₁ hT β δ (uP A.1) (pP A.1) r B D
      hβc hδc hu hp
      (fun t ht => by
        have := (hjet A.1 ⟨t, ht.1.le, ht.2⟩).1
        simpa only [uP, hExt A.1 ⟨t, ht⟩] using (this.trans hA).trans hr₁le)
      (fun t ht => by
        have := hpW A.1 ⟨t, ht⟩
        simp only at this
        rw [this]; exact ((hjet A.1 ⟨t, ht.1.le, ht.2⟩).2.trans hA))
      hβ hδ
    refine ⟨F, hF0, fun t x => ?_⟩
    rw [hF t x]
    simp only [uP, pP, hExt A.1 t]
    rfl
  choose Φ hΦ0 hΦ using hstep
  refine ⟨Φ, hΦ0, hΦ, ?_, fun A A' => ?_⟩
  · intro A
    have hM : 0 ≤ C * (r ^ 2 + r * B + D) := by positivity
    refine (ContinuousMap.norm_le _ hM).2 fun t =>
      (ContinuousMap.norm_le _ hM).2 fun x => ?_
    rcases t.2.1.eq_or_lt with h0 | hpos
    · have : t = ⟨0, le_rfl, hT⟩ := Subtype.ext h0.symm
      subst this
      rw [hΦ0 A]
      simpa using hM
    let t' : Ioc (0 : ℝ) T := ⟨t, hpos, t.2.2⟩
    let u := (A.1 t).1 x
    let p := (t : ℝ) ^ (-(κ / 2)) • (A.1 t).2 x
    have hu : ‖u‖ ≤ r₂ :=
      ((A.1 t).1.norm_coe_le_norm x).trans (((hjet A.1 t).1.trans A.2).trans hr₂le)
    have hp : (t : ℝ) ^ (κ / 2) * ‖p‖ ≤ r := by
      dsimp only [p]
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
        ← mul_assoc, hW t hpos, one_mul]
      exact ((A.1 t).2.norm_coe_le_norm x).trans ((hjet A.1 t).2.trans A.2)
    have hβx := (mul_le_mul_of_nonneg_left ((β t).norm_coe_le_norm x)
      (Real.rpow_nonneg hpos.le _)).trans (hβ t t'.2)
    have hδx := (mul_le_mul_of_nonneg_left ((δ t).norm_coe_le_norm x)
      (Real.rpow_nonneg hpos.le _)).trans (hδ t t'.2)
    have ht1 : (t : ℝ) ≤ 1 := t.2.2.trans hT₁
    have hte := Real.rpow_le_one hpos.le ht1 (sub_nonneg.2 hκb.le)
    have h := (hEst κ b (b - κ) hκ le_rfl t hpos ht1 (β t x) (δ t x) u u p p
      r r B D hu hu hp hp hβx hδx).1
    rw [hΦ A t' x, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    exact h.trans ((mul_le_mul_of_nonneg_right hte hM).trans_eq (one_mul _))
  have hA : ‖A.1‖ ≤ r := A.2
  have hA' : ‖A'.1‖ ≤ r := A'.2
  have hLnn : 0 ≤ C * ((r ^ 2 + r * B + D) + (2 * r + B)) * ‖A.1 - A'.1‖ := by positivity
  refine (ContinuousMap.norm_le _ hLnn).2 fun t => ?_
  refine (ContinuousMap.norm_le _ hLnn).2 fun x => ?_
  simp only [ContinuousMap.sub_apply]
  rcases t.2.1.eq_or_lt with h0 | hpos
  · have : t = ⟨0, le_rfl, hT⟩ := Subtype.ext h0.symm
    subst this
    rw [hΦ0 A, hΦ0 A']; simpa using hLnn
  · let t' : Ioc (0 : ℝ) T := ⟨t, hpos, t.2.2⟩
    have ht1 : (t : ℝ) ≤ 1 := t.2.2.trans hT₁
    have hte : (t : ℝ) ^ (b - κ) ≤ 1 :=
      Real.rpow_le_one hpos.le ht1 (sub_nonneg.2 hκb.le)
    -- weighted pointwise data at `(t, x)`
    have hβx : (t : ℝ) ^ (κ / 2) * ‖β t x‖ ≤ B :=
      (mul_le_mul_of_nonneg_left ((β t).norm_coe_le_norm x)
        (Real.rpow_nonneg hpos.le _)).trans (hβ t ⟨hpos, t.2.2⟩ |>.trans le_rfl)
    have hδx : (t : ℝ) ^ (κ / 2) * ‖δ t x‖ ≤ D :=
      (mul_le_mul_of_nonneg_left ((δ t).norm_coe_le_norm x)
        (Real.rpow_nonneg hpos.le _)).trans (hδ t ⟨hpos, t.2.2⟩)
    set z := A.1 t; set z' := A'.1 t
    have hpx : (t : ℝ) ^ (κ / 2) * ‖(t : ℝ) ^ (-(κ / 2)) • z.2 x‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← mul_assoc,
        hW t hpos, one_mul]
      exact ((z.2.norm_coe_le_norm x).trans ((hjet A.1 t).2)).trans hA
    have hpx' : (t : ℝ) ^ (κ / 2) * ‖(t : ℝ) ^ (-(κ / 2)) • z'.2 x‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← mul_assoc,
        hW t hpos, one_mul]
      exact ((z'.2.norm_coe_le_norm x).trans ((hjet A'.1 t).2)).trans hA'
    have hux : ‖z.1 x‖ ≤ r₂ :=
      ((z.1.norm_coe_le_norm x).trans (hjet A.1 t).1).trans (hA.trans hr₂le)
    have hux' : ‖z'.1 x‖ ≤ r₂ :=
      ((z'.1.norm_coe_le_norm x).trans (hjet A'.1 t).1).trans (hA'.trans hr₂le)
    obtain ⟨-, hDiff⟩ := hEst κ b (b - κ) hκ le_rfl t hpos ht1 (β t x) (δ t x)
      (z.1 x) (z'.1 x) ((t : ℝ) ^ (-(κ / 2)) • z.2 x) ((t : ℝ) ^ (-(κ / 2)) • z'.2 x)
      r r B D hux hux' hpx hpx' hβx hδx
    -- rewrite via `hΦ` and compare
    have hcoe : (t : ℝ) ^ (κ / 2) *
        ‖(t : ℝ) ^ (-(κ / 2)) • z.2 x - (t : ℝ) ^ (-(κ / 2)) • z'.2 x‖ =
        ‖z.2 x - z'.2 x‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
        ← mul_assoc, hW t hpos, one_mul]
    rw [hcoe] at hDiff
    have hΔ : ‖z.2 x - z'.2 x‖ ≤ ‖A.1 - A'.1‖ :=
      (((z.2 - z'.2).norm_coe_le_norm x).trans
        ((le_max_right _ _).trans ((A.1 - A'.1).norm_coe_le_norm t)))
    have hΔ₁ : ‖z.1 x - z'.1 x‖ ≤ ‖A.1 - A'.1‖ :=
      (((z.1 - z'.1).norm_coe_le_norm x).trans
        ((le_max_left _ _).trans ((A.1 - A'.1).norm_coe_le_norm t)))
    rw [hΦ A t' x, hΦ A' t' x, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    -- `hDiff : t^b * ‖ΔF‖ ≤ t^(b-κ) * (C * (…))`
    refine hDiff.trans ?_
    have hr0 : 0 ≤ r := hrpos.le
    have hX : 0 ≤ r ^ 2 + r * B + D := by positivity
    have hY : 0 ≤ r + r + B := by positivity
    have hBound : (r ^ 2 + r * B + D) * ‖z.1 x - z'.1 x‖ + (r + r + B) * ‖z.2 x - z'.2 x‖ ≤
        ((r ^ 2 + r * B + D) + (2 * r + B)) * ‖A.1 - A'.1‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hΔ₁ hX, mul_le_mul_of_nonneg_left hΔ hY]
    calc (t : ℝ) ^ (b - κ) * (C * _) ≤ 1 * (C * (((r ^ 2 + r * B + D) + (2 * r + B)) *
            ‖A.1 - A'.1‖)) :=
          mul_le_mul hte (mul_le_mul_of_nonneg_left hBound hC)
            (by positivity) zero_le_one
      _ = _ := by ring

end YMHSetting

end YangMillsGlobal

end

section

namespace YangMillsGlobal

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance smallTimeDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
noncomputable local instance smallTimeDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)
noncomputable local instance smallTimeDerivativeGroup :
    NormedAddCommGroup C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance
noncomputable local instance smallTimeDerivativeSpace :
    NormedSpace ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance
noncomputable local instance smallTimeFieldsGroup :
    NormedAddCommGroup (TorusJetFields E) := inferInstance
noncomputable local instance smallTimeFieldsSpace :
    NormedSpace ℝ (TorusJetFields E) := inferInstance
noncomputable local instance smallTimeValueSpace : NormedSpace ℝ C(Torus2, E) := inferInstance
noncomputable local instance smallTimeInputSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, C(Torus2, E)) := inferInstance
noncomputable local instance smallTimeOutputGroup (T : ℝ) :
    NormedAddCommGroup C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance
noncomputable local instance smallTimeOutputSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance

/-- On a sufficiently short interval, the heat seed of the given initial
logarithm and its Duhamel operator satisfy the two Picard smallness bounds. -/
theorem exists_relativeChart_smallTime_seed_and_operator
    {κ b T₀ r M L : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (hb : b < 1 / 2 + κ / 2)
    (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ 1) (hr : 0 < r) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (z₀ : C(Torus2, E)) (hz₀ : (z₀ : Torus2 → E) ∈ littleHolderSpaceLtOne (1 - κ))
    (hz : ‖z₀‖ ≤ r / 4) :
    ∃ T : Ioc (0 : ℝ) T₀,
      ∃ A : C(Icc (0 : ℝ) (T : ℝ), TorusJetFields E),
      ∃ Q : C(Icc (0 : ℝ) (T : ℝ), C(Torus2, E)) →L[ℝ]
          C(Icc (0 : ℝ) (T : ℝ), TorusJetFields E),
        ‖A‖ ≤ r / 2 ∧ ‖Q‖ * (M + L * r) ≤ r / 2 ∧ ‖Q‖ * L ≤ 1 / 2 ∧
        A ⟨0, le_rfl, T.property.1.le⟩ = (z₀, 0) ∧
        (∀ t : Icc (0 : ℝ) (T : ℝ), 0 < (t : ℝ) →
          A t = roughJetSplitWeight (κ / 2) t (flatHeatSmoothing E t z₀)) ∧
        ∀ f (t : Icc (0 : ℝ) (T : ℝ)),
          Q f t = roughJetSplitWeight (κ / 2) t
            (roughFlatJetDuhamel T.property.1.le b f t) := by
  obtain ⟨A₀, hA₀, hAeval⟩ := exists_initialLogSeed_splitWeightPath hκ hκ₁ hT₀.le z₀ hz₀
  obtain ⟨C, -, hDuh⟩ :=
    exists_roughFlatJetDuhamelCLM_splitWeight (E := E) (κ / 2) b (by linarith) hb
  let α := 1 / 2 + κ / 2 - b
  have hα : 0 < α := sub_pos.mpr hb
  have hsmall (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, C * t ^ α * K < ε := by
    have hc : Continuous (fun t : ℝ => C * t ^ α * K) :=
      ((Real.continuous_rpow_const hα.le).const_mul C).mul_const K
    have h0 : Tendsto (fun t : ℝ => C * t ^ α * K) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hα.ne', mul_zero, zero_mul] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact h0.eventually_lt_const hε
  let Aext := IccExtend hT₀.le A₀
  have hAext : Continuous Aext := A₀.continuous.Icc_extend'
  have hAext0 : Aext 0 = (z₀, 0) := by
    change IccExtend hT₀.le A₀ 0 = _
    rw [IccExtend_left, hA₀]
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hAext.continuousAt (x := (0 : ℝ)))
    (r / 4) (by positivity)
  have hT' : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc 0 (min (δ / 2) T₀) :=
    Ioc_mem_nhdsGT (lt_min (half_pos hδ) hT₀)
  obtain ⟨T, hT, hQT, hLT⟩ :=
    (hT'.and ((hsmall (M + L * r) (half_pos hr)).and
      (hsmall L (ε := (1 / 2 : ℝ)) (by norm_num)))).exists
  let Tend : Ioc (0 : ℝ) T₀ := ⟨T, hT.1, hT.2.trans (min_le_right _ _)⟩
  let i : C(Icc (0 : ℝ) T, Icc (0 : ℝ) T₀) :=
    ⟨fun t => ⟨t, t.2.1, t.2.2.trans Tend.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  let A := A₀.comp i
  obtain ⟨Q, hQ, heval⟩ := hDuh hT.1.le (Tend.2.2.trans hT₁)
  refine ⟨Tend, A, Q, ?_, ?_, ?_, hA₀, fun t ht => hAeval (i t) ht, heval⟩
  · refine (ContinuousMap.norm_le _ (half_pos hr).le).2 fun t => ?_
    have htδ : dist (t : ℝ) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
      exact (t.2.2.trans (hT.2.trans (min_le_left _ _))).trans_lt (half_lt_self hδ)
    have hAt : ‖A t - (z₀, 0)‖ < r / 4 := by
      have ht' := hclose htδ
      rw [hAext0, dist_eq_norm] at ht'
      change ‖IccExtend hT₀.le A₀ t - (z₀, 0)‖ < r / 4 at ht'
      have ht₀ : (t : ℝ) ∈ Icc 0 T₀ := ⟨t.2.1, t.2.2.trans Tend.2.2⟩
      rw [IccExtend_of_mem hT₀.le A₀ ht₀] at ht'
      exact ht'
    have hz' : ‖((z₀, 0) : TorusJetFields E)‖ = ‖z₀‖ := by
      change max ‖z₀‖ ‖(0 : C(Torus2, (Fin 2 → ℝ) →L[ℝ] E))‖ = _
      rw [norm_zero, max_eq_left (norm_nonneg _)]
    calc
      ‖A t‖ = ‖(A t - (z₀, 0)) + (z₀, 0)‖ := congrArg norm (sub_add_cancel _ _).symm
      _ ≤ ‖A t - (z₀, 0)‖ + ‖((z₀, 0) : TorusJetFields E)‖ := norm_add_le _ _
      _ ≤ r / 2 := by linarith
  · exact (mul_le_mul_of_nonneg_right hQ (add_nonneg hM (mul_nonneg hL hr.le))).trans hQT.le
  · exact (mul_le_mul_of_nonneg_right hQ hL).trans hLT.le

end YangMillsGlobal

end

section

namespace YangMillsGlobal

section BallContraction

open Set
open scoped NNReal

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Picard on the closed `R`-ball for a forcing defined only on the ball. A bound at
the origin and a Lipschitz bound replace the pointwise vanishing hypothesis of
`existsUnique_slabMildPath_of_lipschitz`. -/
theorem existsUnique_ballMildPath_of_lipschitz {R L M : ℝ} (hL : 0 ≤ L)
    (Q : X →L[ℝ] P) (a : P) (Φ : {A : P // ‖A‖ ≤ R} → X)
    (o : {A : P // ‖A‖ ≤ R}) (ho : o.1 = 0) (hΦo : ‖Φ o‖ ≤ M)
    (hLip : ∀ A A', ‖Φ A - Φ A'‖ ≤ L * ‖A.1 - A'.1‖)
    (hBall : ‖a‖ + ‖Q‖ * (M + L * R) ≤ R) (hSmall : ‖Q‖ * L < 1) :
    ∃! A : {A : P // ‖A‖ ≤ R}, A.1 = a + Q (Φ A) := by
  classical
  let D := Metric.closedBall (0 : P) R
  have hD (u : P) : u ∈ D ↔ ‖u‖ ≤ R := by
    simp only [D, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  let Ψ (u : P) : P := if h : ‖u‖ ≤ R then a + Q (Φ ⟨u, h⟩) else a
  have hΨ (u : P) (h : ‖u‖ ≤ R) : Ψ u = a + Q (Φ ⟨u, h⟩) := dite_eq_left h
  have hForce (A : {A : P // ‖A‖ ≤ R}) : ‖Φ A‖ ≤ M + L * R := by
    have h := hLip A o
    rw [ho, sub_zero] at h
    calc ‖Φ A‖ = ‖(Φ A - Φ o) + Φ o‖ := by rw [sub_add_cancel]
      _ ≤ ‖Φ A - Φ o‖ + ‖Φ o‖ := norm_add_le _ _
      _ ≤ L * R + M := add_le_add (h.trans (mul_le_mul_of_nonneg_left A.2 hL)) hΦo
      _ = M + L * R := add_comm _ _
  have hMaps : MapsTo Ψ D D := by
    intro u hu
    have hu' : ‖u‖ ≤ R := (hD u).1 hu
    apply (hD _).2
    rw [hΨ u hu']
    calc ‖a + Q (Φ ⟨u, hu'⟩)‖ ≤ ‖a‖ + ‖Q (Φ ⟨u, hu'⟩)‖ := norm_add_le _ _
      _ ≤ ‖a‖ + ‖Q‖ * (M + L * R) := add_le_add le_rfl
          ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hForce _) (norm_nonneg Q)))
      _ ≤ R := hBall
  let q : ℝ≥0 := ⟨‖Q‖ * L, mul_nonneg (norm_nonneg Q) hL⟩
  have hContr : ContractingWith q (hMaps.restrict Ψ D D) := by
    refine ⟨hSmall, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    have hu : ‖u.1‖ ≤ R := (hD _).1 u.2
    have hv : ‖v.1‖ ≤ R := (hD _).1 v.2
    change dist (Ψ u.1) (Ψ v.1) ≤ (‖Q‖ * L) * dist u.1 v.1
    rw [hΨ u.1 hu, hΨ v.1 hv, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
    calc _ ≤ ‖Q‖ * ‖Φ ⟨u.1, hu⟩ - Φ ⟨v.1, hv⟩‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * (L * ‖u.1 - v.1‖) := mul_le_mul_of_nonneg_left (hLip _ _) (norm_nonneg Q)
      _ = _ := (mul_assoc _ _ _).symm
  have hR : 0 ≤ R := (norm_nonneg _).trans o.2
  obtain ⟨u, hu, hFix, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hMaps hContr
    ((hD 0).2 (by rw [norm_zero]; exact hR)) (edist_ne_top _ _)
  have hu' : ‖u‖ ≤ R := (hD u).1 hu
  refine ⟨⟨u, hu'⟩, hFix.symm.trans (hΨ u hu'), ?_⟩
  intro B hB
  have hBFix : Function.IsFixedPt (hMaps.restrict Ψ D D) ⟨B.1, (hD _).2 B.2⟩ :=
    Subtype.ext ((hΨ B.1 B.2).trans hB.symm)
  have hUFix : Function.IsFixedPt (hMaps.restrict Ψ D D) ⟨u, hu⟩ := Subtype.ext hFix
  exact Subtype.ext (congrArg (fun v : D => (v : P)) (hContr.fixedPoint_unique' hBFix hUFix))

end BallContraction

end YangMillsGlobal

end

section

open Set

namespace YangMillsGlobal

noncomputable local instance relChartDirGroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
noncomputable local instance relChartDirSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)
noncomputable local instance relChartDerGroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedAddCommGroup C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance
noncomputable local instance relChartDerSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedSpace ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance
noncomputable local instance relChartFieldsGroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedAddCommGroup (TorusJetFields E) := inferInstance
noncomputable local instance relChartFieldsSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedSpace ℝ (TorusJetFields E) := inferInstance
noncomputable local instance relChartOutGroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, TorusJetFields E) :=
  inferInstance
noncomputable local instance relChartOutSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, TorusJetFields E) :=
  inferInstance

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Heat seed of the logarithm plus the Duhamel integral of the forcing. -/
@[expose] noncomputable def relativeChartMildJet (z₀ : C(Torus2, E)) {T : ℝ} (hT : 0 ≤ T)
    (b : ℝ) (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (t : ℝ) : torusC1Submodule E :=
  flatHeatSmoothing E t z₀ + roughFlatJetDuhamel hT b f t

omit [CompleteSpace E] in
private theorem roughJetSplitWeight_add_relChart (c t : ℝ) (z w : torusC1Submodule E) :
    roughJetSplitWeight c t (z + w) = roughJetSplitWeight c t z + roughJetSplitWeight c t w := by
  apply Prod.ext
  · rfl
  · change t ^ c • (z.1.2 + w.1.2) = t ^ c • z.1.2 + t ^ c • w.1.2
    rw [smul_add]
end

private theorem rpow_mul_norm_le_of_forall_relChart {F : Type*} [NormedAddCommGroup F]
    {t c B : ℝ} (ht : 0 < t) (hB : 0 ≤ B) (f : C(Torus2, F))
    (h : ∀ x, t ^ c * ‖f x‖ ≤ B) : t ^ c * ‖f‖ ≤ B := by
  have hp : 0 < t ^ c := Real.rpow_pos_of_pos ht c
  have hp' : t ^ c ≠ 0 := hp.ne'
  have hf : ‖f‖ ≤ B / t ^ c := (ContinuousMap.norm_le f (div_nonneg hB hp.le)).2 fun x => by
    rw [le_div_iff₀ hp, mul_comm]; exact h x
  calc t ^ c * ‖f‖ ≤ t ^ c * (B / t ^ c) := mul_le_mul_of_nonneg_left hf hp.le
    _ = B := by field_simp

namespace YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- Internal assembly: mild relative-chart trajectory from a little Hölder gauge and a
reference connection path with the actual reference-gauged profiles. -/
theorem exists_actualRelativeChartMildTrajectory :
    ∃ r > (0 : ℝ), ∀ {κ T₀ K : ℝ} {g : Torus2 → S.G}, IsHolderGauge S (1 - κ) g →
      0 < T₀ → T₀ ≤ 1 →
      ∀ U : ℝ → C(Torus2, OneFormVal 𝔤), ContinuousOn U (Ioc 0 T₀) →
        (∀ t ∈ Ioc 0 T₀, Differentiable ℝ (⇑(U t) ∘ torusProj)) →
        (∀ t ∈ Ioc 0 T₀, t ^ (κ / 2) * ‖U t‖ ≤ K) →
      ∃ href : Torus2 → S.G, IsSmoothGauge S href ∧
      ∃ z₀ : C(Torus2, 𝔤), (⇑z₀) ∈ littleHolderSpaceLtOne (1 - κ) ∧
        (∀ x, S.gaugeExpElement (z₀ x) * href x = g x) ∧
      ∃ T : Ioc (0 : ℝ) T₀,
      ∃ A : C(Icc (0 : ℝ) (T : ℝ), TorusJetFields 𝔤),
      ∃ f : C(Icc (0 : ℝ) (T : ℝ), C(Torus2, 𝔤)),
        ‖A‖ ≤ r ∧ A ⟨0, le_rfl, T.2.1.le⟩ = (z₀, 0) ∧ f ⟨0, le_rfl, T.2.1.le⟩ = 0 ∧
        ∀ t : Ioc (0 : ℝ) (T : ℝ),
          A ⟨t, t.2.1.le, t.2.2⟩ = roughJetSplitWeight (κ / 2) t
            (relativeChartMildJet z₀ T.2.1.le ((1 + 3 * κ) / 4) f t) ∧
          ∀ x,
            (S.gaugeExpRightLogDifferential
              ((relativeChartMildJet z₀ T.2.1.le ((1 + 3 * κ) / 4) f t).1.1 x)).IsInvertible ∧
            f ⟨t, t.2.1.le, t.2.2⟩ x = (t : ℝ) ^ ((1 + 3 * κ) / 4) •
              S.gaugeExpChartPointwiseForce
                ((S.matrixGaugeActionConn href (U t) x, S.relativeReferenceDefect href (U t) x),
                  ((relativeChartMildJet z₀ T.2.1.le ((1 + 3 * κ) / 4) f t).1.1 x,
                   (relativeChartMildJet z₀ T.2.1.le ((1 + 3 * κ) / 4) f t).1.2 x)) := by
  obtain ⟨r, hr, C, hC, hInv, hForce⟩ := S.exists_relativeSplitWeight_forceMap
  refine ⟨r, hr, ?_⟩
  intro κ T₀ K g hg hT₀ hT₀₁ U hUc hUd hUK
  have hκ₀ : 0 < κ := by linarith [hg.2.1]
  have hκ₁ : κ < 1 := by linarith [hg.1]
  set b : ℝ := (1 + 3 * κ) / 4 with hb_def
  have hκb : κ < b := by rw [hb_def]; linarith
  have hb : b < 1 / 2 + κ / 2 := by rw [hb_def]; linarith
  -- smooth reference and small logarithm (η = r/4)
  obtain ⟨href, hhref, z₀, hz₀r, hz₀, hexp⟩ :=
    S.exists_small_relativeGauge_initialLog (η := r / 4) (by linarith) hg
  -- actual profiles and their T-independent weighted bounds
  obtain ⟨Cβ, hCβ, hβw⟩ := S.exists_timeWeighted_matrixGaugeActionConn_le href hhref
  obtain ⟨Cδ, hCδ, hδw⟩ := S.exists_timeWeighted_relativeReferenceDefect_le href hhref
  have hK : 0 ≤ K := (mul_nonneg (Real.rpow_nonneg hT₀.le _) (norm_nonneg _)).trans
    (hUK T₀ ⟨hT₀, le_rfl⟩)
  have hUpt : ∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (κ / 2) * ‖U t x‖ ≤ K := fun t ht x =>
    (mul_le_mul_of_nonneg_left ((U t).norm_coe_le_norm x)
      (Real.rpow_nonneg ht.1.le _)).trans (hUK t ht)
  let B := Cβ + K
  let D := Cδ * (1 + K)
  have hB : 0 ≤ B := add_nonneg hCβ hK
  have hD : 0 ≤ D := mul_nonneg hCδ (by linarith)
  let β : ℝ → C(Torus2, OneFormVal 𝔤) := fun t => S.matrixGaugeActionConnCM href hhref (U t)
  let δ : ℝ → C(Torus2, 𝔤) := fun t => S.relativeReferenceDefectCM href hhref (U t)
  have hβ₀ : ∀ t ∈ Ioc 0 T₀, t ^ (κ / 2) * ‖β t‖ ≤ B := fun t ht =>
    rpow_mul_norm_le_of_forall_relChart ht.1 hB (β t) fun x => by
      simp only [β, S.matrixGaugeActionConnCM_apply]
      exact hβw (U := fun s => ⇑(U s)) hκ₀.le hT₀₁ hUpt t ht x
  have hδ₀ : ∀ t ∈ Ioc 0 T₀, t ^ (κ / 2) * ‖δ t‖ ≤ D := fun t ht =>
    rpow_mul_norm_le_of_forall_relChart ht.1 hD (δ t) fun x => by
      simp only [δ, S.relativeReferenceDefectCM_apply href hhref (U t) (hUd t ht) x]
      exact hδw (U := fun s => ⇑(U s)) hκ₀.le hT₀₁ hUd hUpt t ht x
  have hβc : ContinuousOn β (Ioc 0 T₀) := S.continuousOn_matrixGaugeActionConnCM href hhref hUc
  have hδc : ContinuousOn δ (Ioc 0 T₀) :=
    S.continuousOn_relativeReferenceDefectCM href hhref hUc
  -- Picard constants, fixed before T
  have hX : 0 ≤ r ^ 2 + r * B + D :=
    add_nonneg (add_nonneg (sq_nonneg r) (mul_nonneg hr.le hB)) hD
  let M := C * (r ^ 2 + r * B + D)
  let L := C * ((r ^ 2 + r * B + D) + (2 * r + B))
  have hM : 0 ≤ M := mul_nonneg hC hX
  have hL : 0 ≤ L :=
    mul_nonneg hC (add_nonneg hX (add_nonneg (mul_nonneg zero_le_two hr.le) hB))
  -- the horizon
  obtain ⟨T, a, Q, ha, hQM, hQL, ha0, haPos, hQeval⟩ :=
    exists_relativeChart_smallTime_seed_and_operator (E := 𝔤) (M := M) (L := L)
      hκ₀ hκ₁ hb hT₀ hT₀₁ hr hM hL z₀ hz₀ hz₀r.le
  have hT : 0 ≤ (T : ℝ) := T.2.1.le
  have hT1 : (T : ℝ) ≤ 1 := T.2.2.trans hT₀₁
  have hsub : Ioc 0 (T : ℝ) ⊆ Ioc 0 T₀ := Ioc_subset_Ioc_right T.2.2
  obtain ⟨Φ, hΦ0, hΦ, hΦnorm, hΦLip⟩ := hForce hκ₀.le hκb hT1 hT β δ B D hB hD
    (hβc.mono hsub) (hδc.mono hsub) (fun t ht => hβ₀ t (hsub ht)) (fun t ht => hδ₀ t (hsub ht))
  let o : {A : C(Icc (0 : ℝ) (T : ℝ), TorusJetFields 𝔤) // ‖A‖ ≤ r} :=
    ⟨0, by rw [norm_zero]; exact hr.le⟩
  obtain ⟨Aball, hAeq, -⟩ := existsUnique_ballMildPath_of_lipschitz (R := r) (M := M) hL
    Q a Φ o rfl (hΦnorm o) hΦLip (by linarith) (by linarith)
  set A := Aball.1 with hA_def
  -- matched initial value
  have hQ0 : Q (Φ Aball) ⟨0, le_rfl, hT⟩ = 0 := by
    rw [hQeval]
    simp only [roughFlatJetDuhamel, intervalIntegral.integral_same, roughJetSplitWeight]
    exact Prod.ext rfl (smul_zero _)
  have hA0 : A ⟨0, le_rfl, hT⟩ = (z₀, 0) := by
    have h := congrArg (fun F : C(Icc (0 : ℝ) (T : ℝ), TorusJetFields 𝔤) =>
      F ⟨0, le_rfl, hT⟩) hAeq
    simp only [ContinuousMap.add_apply] at h
    rw [h, ha0, hQ0, add_zero]
  -- actual jet at positive times
  have hjet (t : Ioc (0 : ℝ) (T : ℝ)) : A ⟨t, t.2.1.le, t.2.2⟩ =
      roughJetSplitWeight (κ / 2) t (relativeChartMildJet z₀ hT b (Φ Aball) t) := by
    have h := congrArg (fun F : C(Icc (0 : ℝ) (T : ℝ), TorusJetFields 𝔤) =>
      F ⟨t, t.2.1.le, t.2.2⟩) hAeq
    simp only [ContinuousMap.add_apply] at h
    rw [h, haPos ⟨t, t.2.1.le, t.2.2⟩ t.2.1, hQeval, relativeChartMildJet,
      roughJetSplitWeight_add_relChart]
  -- recovery of the actual derivative (t > 0)
  have hrec (t : Ioc (0 : ℝ) (T : ℝ)) (x : Torus2) :
      (A ⟨t, t.2.1.le, t.2.2⟩).1 x = (relativeChartMildJet z₀ hT b (Φ Aball) t).1.1 x ∧
      (t : ℝ) ^ (-(κ / 2)) • (A ⟨t, t.2.1.le, t.2.2⟩).2 x =
        (relativeChartMildJet z₀ hT b (Φ Aball) t).1.2 x := by
    rw [hjet t]
    refine ⟨rfl, ?_⟩
    change (t : ℝ) ^ (-(κ / 2)) •
      ((t : ℝ) ^ (κ / 2) • (relativeChartMildJet z₀ hT b (Φ Aball) t).1.2) x = _
    rw [ContinuousMap.smul_apply, smul_smul, ← Real.rpow_add t.2.1, neg_add_cancel,
      Real.rpow_zero, one_smul]
  refine ⟨href, hhref, z₀, hz₀, fun x => ?_, T, A, Φ Aball, Aball.2, hA0, hΦ0 Aball,
    fun t => ⟨hjet t, fun x => ⟨?_, ?_⟩⟩⟩
  · rw [hexp x, Pi.mul_apply, Pi.inv_apply, inv_mul_cancel_right]
  · apply hInv
    rw [← (hrec t x).1]
    exact ((A _).1.norm_coe_le_norm x).trans ((le_max_left _ _).trans
      ((A.norm_coe_le_norm _).trans Aball.2))
  · rw [hΦ Aball t x, (hrec t x).1, (hrec t x).2]
    simp only [β, δ, S.matrixGaugeActionConnCM_apply,
      S.relativeReferenceDefectCM_apply href hhref (U t) (hUd t (hsub t.2)) x]

end YMHSetting
end YangMillsGlobal

end

end
