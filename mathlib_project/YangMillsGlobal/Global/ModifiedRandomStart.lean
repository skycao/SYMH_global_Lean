/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts

import Mathlib.Analysis.Complex.ExponentialBounds
import YangMillsGlobal.Global.ModifiedMainIteration
import YangMillsGlobal.Global.ModifiedRareErrors
import YangMillsGlobal.Global.ModifiedRareErrorsTwo
import YangMillsGlobal.Global.ModifiedStepPacket
import YangMillsGlobal.Global.OrdinaryCloseAndSelect
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.Global.OrdinaryStepEnergy
import YangMillsGlobal.Prelim.PerturbedSupermartingale
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.SmoothData.TimeScaleEstimates

/-! # Inverse duration moments from a random step of the modified iteration -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

section StoppedHistory

variable {Ω : Type uLaw} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {J : Ω → ℕ}

private theorem stoppingIndex_fiber (hJ : IsStoppingTime R.G (fun x => (J x : WithTop ℕ)))
    (m : ℕ) : MeasurableSet[R.G m] {x | J x = m} := by
  cases m with
  | zero =>
    convert hJ 0 using 1
    ext x
    change J x = 0 ↔ WithTop.some (J x) ≤ WithTop.some (0 : ℕ)
    rw [WithTop.coe_le_coe, Nat.le_zero]
  | succ m =>
    have he : {x | J x = m + 1} =
        {x | (J x : WithTop ℕ) ≤ (↑(m + 1) : WithTop ℕ)} ∩
          {x | (J x : WithTop ℕ) ≤ (↑m : WithTop ℕ)}ᶜ := by
      ext x
      change J x = m + 1 ↔ WithTop.some (J x) ≤ WithTop.some (m + 1) ∧
        ¬ WithTop.some (J x) ≤ WithTop.some m
      simp only [WithTop.coe_le_coe]
      omega
    rw [he]
    exact (hJ (m + 1)).inter ((R.G.mono (Nat.le_succ m) _ (hJ m)).compl)

/-- Internal (#98; TeX L15610–15614). A finite stopping index of the discrete history
gives a stopping time of the physical history. -/
theorem stoppingTime_atModifiedIndex
    (hJ : IsStoppingTime R.G (fun x => (J x : WithTop ℕ))) :
    IsStoppingTime 𝓕 (fun x => R.t (J x) x) := by
  intro t
  rw [show {x | R.t (J x) x ≤ (t : WithTop ℝ≥0)} =
      ⋃ m : ℕ, {x | J x = m} ∩ {x | R.t m x ≤ (t : WithTop ℝ≥0)} by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun hx => ⟨J x, rfl, hx⟩, fun ⟨m, hm, ht⟩ => hm ▸ ht⟩]
  exact MeasurableSet.iUnion fun m => (stoppingIndex_fiber hJ m).2 t

private theorem stoppedHistory_fiber_iff
    (hJ : IsStoppingTime R.G (fun x => (J x : WithTop ℕ))) (s : Set Ω) (m : ℕ) :
    MeasurableSet[(stoppingTime_atModifiedIndex hJ).measurableSpace] (s ∩ {x | J x = m}) ↔
      MeasurableSet[R.G m] (s ∩ {x | J x = m}) := by
  change (_ ∧ _) ↔ (_ ∧ _)
  refine and_congr_right fun _ => forall_congr' fun t => ?_
  have he : (s ∩ {x | J x = m}) ∩ {x | R.t (J x) x ≤ (t : WithTop ℝ≥0)} =
      (s ∩ {x | J x = m}) ∩ {x | R.t m x ≤ (t : WithTop ℝ≥0)} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact and_congr_right fun hx => by rw [hx.2]
  rw [he]
  rfl

private theorem measurable_atModifiedIndex {β : Type*} [MeasurableSpace β] {f : ℕ → Ω → β}
    (hJ : IsStoppingTime R.G (fun x => (J x : WithTop ℕ))) (hf : ∀ m, Measurable[R.G m] (f m)) :
    Measurable[(stoppingTime_atModifiedIndex hJ).measurableSpace] (fun x => f (J x) x) := by
  intro s hs
  rw [show (fun x => f (J x) x) ⁻¹' s = ⋃ m : ℕ, f m ⁻¹' s ∩ {x | J x = m} by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hx => ⟨J x, hx, rfl⟩, fun ⟨m, hx, hm⟩ => hm ▸ hx⟩]
  exact MeasurableSet.iUnion fun m => (stoppedHistory_fiber_iff hJ _ m).2
    ((hf m hs).inter (stoppingIndex_fiber hJ m))

private theorem condLExp_atModifiedIndex {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    (hJ : IsStoppingTime R.G (fun x => (J x : WithTop ℕ))) (f : ℕ → Ω → ℝ≥0∞) :
    condLExp (stoppingTime_atModifiedIndex hJ).measurableSpace P (fun x => f (J x) x) =ᵐ[P]
      fun x => condLExp (R.G (J x)) P (f (J x)) x := by
  let hσ := stoppingTime_atModifiedIndex hJ
  let A (m : ℕ) := {x | J x = m}
  have hA (m : ℕ) : MeasurableSet[hσ.measurableSpace] (A m) := by
    have hm : MeasurableSet[R.G m] (univ ∩ A m) := by
      simpa only [univ_inter] using stoppingIndex_fiber hJ m
    simpa only [univ_inter] using (stoppedHistory_fiber_iff hJ univ m).2 hm
  symm
  -- Test the proposed conditional expectation on each fiber of the stopped index.
  refine ae_eq_condLExp hσ.measurableSpace_le P _
    (measurable_atModifiedIndex hJ fun m => measurable_condLExp (R.G m) P _) fun s hs => ?_
  have hCover : (⋃ m, s ∩ A m) = s := by
    ext x
    simp [A, and_comm]
  have hMeas (m : ℕ) : MeasurableSet[mΩ] (s ∩ A m) :=
    hσ.measurableSpace_le _ (hs.inter (hA m))
  have hDisj : Pairwise (fun i j => Disjoint (s ∩ A i) (s ∩ A j)) := by
    intro i j hij
    refine disjoint_left.2 fun x hi hj => hij ?_
    exact hi.2.symm.trans hj.2
  rw [← hCover, lintegral_iUnion hMeas hDisj, lintegral_iUnion hMeas hDisj]
  congr 1
  funext m
  have hm := (stoppedHistory_fiber_iff hJ s m).1 (hs.inter (hA m))
  calc
    _ = ∫⁻ x in s ∩ A m, condLExp (R.G m) P (f m) x ∂P :=
      setLIntegral_congr_fun (hMeas m) fun x hx => by rw [show J x = m from hx.2]
    _ = ∫⁻ x in s ∩ A m, f m x ∂P := setLIntegral_condLExp (R.G.le m) P _ hm
    _ = _ := setLIntegral_congr_fun (hMeas m) fun x hx => by rw [show J x = m from hx.2]

end StoppedHistory

/-- Internal (#98; TeX L15610–15624). Inverse duration moments after a stopping index
are bounded uniformly in the number of subsequent steps by the actual starting energy and level. -/
@[expose] def randomStartGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ForModifiedRuns.{uLaw} S (ℝ → ℝ → ℝ)
    fun _ _ _ C _ _ {_ _ _ δ _ Ω} [_] _ D k R P W =>
      ∀ q ≥ (1 : ℝ), 0 < C δ q ∧ ∀ (J : Ω → ℕ)
        (hJ : IsStoppingTime R.G (fun x => (J x : WithTop ℕ))),
        (∀ᵐ x ∂P, 1 ≤ J x) →
        ∀ᵐ x ∂P, (⨆ l : ℕ, condLExp (stoppingTime_atModifiedIndex hJ).measurableSpace P
          (fun y => ENNReal.ofReal (R.τ D W (J y + l + 1) y ^ (-q))) x) ≤
          ENNReal.ofReal (C δ q) *
            (R.XENN k (J x) x ^ (4 * q) + ENNReal.ofReal (R.L (J x) x) ^ (4 * q))

private theorem randomStart_drift_constant {ϰ γ₀ γ₁ ε : ℝ} (S : YMHSetting n 𝔤 V)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hParams : Proofs.IterationParameterBounds γ₀ γ₁ a ϰ) :
    ∃ J > (0 : ℝ), ∀ {δ : ℝ} (b : RestartState S ϰ a ε δ γ₀),
      let T := (stateCap S ϰ a ε δ γ₀ b : ℝ)
      let X := (covEnergy S (rOf ϰ) γ₁ 3 b.val.1.Aplus b.val.1.Hplus).toReal
      0 < T → Real.sqrt X / Real.log X ≤ J * T⁻¹ := by
  let q := rOf ϰ
  let v := ((volume : Measure Torus2) univ ^
    (1 / (4 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal)).toReal
  let C := v ^ (γ₁ / 2) + 1 + Real.sqrt 10
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  refine ⟨1 + C / Real.log 10, by positivity, ?_⟩
  intro δ b T X hT
  let A := b.val.1.Aplus
  let H := b.val.1.Hplus
  let F₀ := eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume
  let U₀ := eLpNorm H 4 volume
  let Z₀ := eLpNorm H (ENNReal.ofReal q) volume
  let F := F₀.toReal
  let U := U₀.toReal
  let Z := Z₀.toReal
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hU : 0 ≤ U := ENNReal.toReal_nonneg
  have hZ : 0 ≤ Z := ENNReal.toReal_nonneg
  have hγ₁ : 0 ≤ γ₁ := by linarith [hParams.gammaOne_gt]
  have hγ₀ : 0 < γ₀ := by linarith [hParams.gammaZero_gt]
  have hγhalf : γ₁ / 2 ≤ γ₀ := by
    have hr := one_div_nonneg.mpr (by linarith [hParams.r_ge_four] : 0 ≤ rOf ϰ)
    linarith [hParams.regular_smallness_gain, hParams.a_pos, hParams.gammaZero_gt]
  have hH : Continuous H := continuous_of_continuous_comp_torusProj b.property.2.2.1.continuous
  have hHfin (p : ℝ≥0∞) : eLpNorm H p volume ≠ ⊤ :=
    (hH.memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_ne_top
  have hFfin : F₀ ≠ ⊤ :=
    (eLpNorm_twoFormNorm_curvature_lt_top S (b.property.2.1.of_le (by simp))).ne
  have hFFin : F₀ ^ (2 : ℕ) ≠ ⊤ := ENNReal.pow_ne_top hFfin
  have hUFin : U₀ ^ γ₁ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hγ₁ (hHfin _)
  have hZFin : Z₀ ^ (3 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hHfin _)
  have hX : X = F ^ 2 + U ^ γ₁ + Z ^ (3 : ℝ) + 10 := by
    change (F₀ ^ (2 : ℕ) + U₀ ^ γ₁ + Z₀ ^ (3 : ℝ) + 10).toReal = _
    have hf := ENNReal.add_ne_top.mpr ⟨hFFin, hUFin⟩
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf, hZFin⟩) (by simp),
      ENNReal.toReal_add hf hZFin, ENNReal.toReal_add hFFin hUFin, ENNReal.toReal_pow,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat]
  have hX₁₀ : 10 ≤ X := by
    rw [hX]
    exact le_add_of_nonneg_left (by positivity)
  have hlog : Real.log 10 ≤ Real.log X := Real.log_le_log (by norm_num) hX₁₀
  have hlogX := hlog10.trans_le hlog
  have hT₁ : T ≤ (timeScale1 S ε δ q γ₀ A H).toReal :=
    forecast_cap_timeScale1_internal S A H b.val.2
  have hTle : T ≤ 1 := by
    have hL : (1 : ℝ) ≤ (b.val.2 : ℝ) := by exact_mod_cast b.property.1
    exact (forecast_stateCap_le_inv_index_internal S b).trans (inv_le_one_of_one_le₀ hL)
  have hTF : T * F ≤ Real.log X := by
    by_cases hf : F₀ = 0
    · simp [F, hf, hlogX.le]
    · have hfpos : 0 < F := ENNReal.toReal_pos hf hFfin
      have hFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ q γ₀ A H)
      have hc : ENNReal.ofReal T ≤ ENNReal.ofReal (ε * F⁻¹ * Real.log (max F 2)) := by
        refine (ENNReal.ofReal_le_ofReal hT₁).trans ?_
        rw [ENNReal.ofReal_toReal hFin]
        unfold timeScale1
        exact (min_le_left _ _).trans_eq (ite_eq_right hf)
      have hmax : 1 ≤ max F 2 := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)
      have hlogF := Real.log_nonneg hmax
      have hfX : F ≤ X := by
        rw [hX]
        nlinarith only [sq_nonneg (F - 1 / 2), Real.rpow_nonneg hU γ₁,
          Real.rpow_nonneg hZ (3 : ℝ)]
      calc
        _ ≤ (ε * F⁻¹ * Real.log (max F 2)) * F :=
          mul_le_mul_of_nonneg_right
            ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hε.1.le
              (inv_nonneg.mpr hF)) hlogF)).mp hc) hF
        _ = ε * Real.log (max F 2) := by field_simp
        _ ≤ Real.log (max F 2) := mul_le_of_le_one_left hlogF hε.2
        _ ≤ _ := Real.log_le_log (zero_lt_one.trans_le hmax) (max_le hfX (by linarith))
  have hZbound : Z ≤ T ^ (-γ₀⁻¹) :=
    ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hT.le _)
      (AdmissibleRestart.eLpNorm_le_of_le_timeScale1 S hγ₀ hT hT₁)
  have hUv : U ≤ v * Z := by
    have hq : (4 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hParams.r_ge_four
    have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume) hq hH.aestronglyMeasurable
    have hvol := ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        (by simpa [ENNReal.toReal_ofReal (by linarith [hParams.r_ge_four] : 0 ≤ q)] using
          hParams.r_ge_four))) (measure_ne_top (volume : Measure Torus2) univ)
    have hVol : ((volume : Measure Torus2) univ ^
        (1 / (4 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal)) ≠ ⊤ := by
      have hq₀ : 0 ≤ q := by linarith [hParams.r_ge_four]
      simpa only [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hq₀] using hvol
    have hFin : (Z₀ * (volume : Measure Torus2) univ ^
        (1 / (4 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal)) ≠ ⊤ :=
      ENNReal.mul_ne_top (hHfin _) hVol
    exact (ENNReal.toReal_mono hFin hh).trans_eq
      (by rw [ENNReal.toReal_mul, mul_comm])
  have hzPow (e : ℝ) (he : 0 ≤ e) (he' : e ≤ γ₀) : T * Z ^ e ≤ 1 := by
    have hPow := Real.rpow_le_rpow hZ hZbound he
    rw [← Real.rpow_mul hT.le] at hPow
    have hExp : -1 ≤ -γ₀⁻¹ * e := by
      rw [neg_mul, ← div_eq_inv_mul, neg_le_neg_iff]
      exact (div_le_one hγ₀).2 he'
    have heq : T * T ^ (-1 : ℝ) = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hT.ne']
    exact (mul_le_mul_of_nonneg_left (hPow.trans
      (Real.rpow_le_rpow_of_exponent_ge hT hTle hExp)) hT.le).trans_eq heq
  have hTU : T * U ^ (γ₁ / 2) ≤ v ^ (γ₁ / 2) := by
    have hh := Real.rpow_le_rpow hU hUv (by positivity : 0 ≤ γ₁ / 2)
    rw [Real.mul_rpow ENNReal.toReal_nonneg hZ] at hh
    refine (mul_le_mul_of_nonneg_left hh hT.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (hzPow _ (by positivity) hγhalf)
  have hTZ := hzPow (3 / 2) (by norm_num) (by linarith [hParams.gammaZero_gt])
  have hSqrt : Real.sqrt X ≤ F + U ^ (γ₁ / 2) + Z ^ (3 / 2 : ℝ) + Real.sqrt 10 := by
    have hU₂ : (U ^ (γ₁ / 2)) ^ 2 = U ^ γ₁ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU]; congr 1; push_cast; ring
    have hZ₂ : (Z ^ (3 / 2 : ℝ)) ^ 2 = Z ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hZ]; norm_num
    calc
      _ ≤ Real.sqrt ((F + U ^ (γ₁ / 2) + Z ^ (3 / 2 : ℝ) + Real.sqrt 10) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have h10 : (10 : ℝ) = (Real.sqrt 10) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        conv_lhs => rw [hX, ← hU₂, ← hZ₂, h10]
        have h₁ := Real.rpow_nonneg hU (γ₁ / 2)
        have h₂ := Real.rpow_nonneg hZ (3 / 2)
        have h₃ := Real.sqrt_nonneg 10
        nlinarith only [mul_nonneg hF h₁, mul_nonneg hF h₂, mul_nonneg hF h₃,
          mul_nonneg h₁ h₂, mul_nonneg h₁ h₃, mul_nonneg h₂ h₃]
      _ = _ := Real.sqrt_sq (by positivity)
  have hTotal := mul_le_mul_of_nonneg_left hSqrt hT.le
  simp only [mul_add] at hTotal
  have hBound : T * Real.sqrt X ≤ Real.log X + C := by
    dsimp only [C]
    linarith only [hTotal, hTF, hTU, hTZ, mul_le_of_le_one_left (Real.sqrt_nonneg 10) hTle]
  rw [div_le_iff₀ hlogX, mul_comm (1 + C / Real.log 10), mul_assoc]
  apply (le_inv_mul_iff₀ hT).2
  refine hBound.trans ?_
  rw [add_mul, one_mul]
  exact add_le_add_right (by
    calc
      C = (C / Real.log 10) * Real.log 10 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (div_nonneg hC hlog10.le)) _

private theorem randomStart_energy_formula {k : Coefficients} (hγ : 0 ≤ k.γ₁)
    {A : Torus2 → OneFormVal 𝔤} {H : Torus2 → V}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hH : Continuous H) :
    (covEnergy S (rOf ϰ) k.γ₁ 3 A H).toReal = curvatureL2 S A ^ 2 +
      (eLpNorm H 4 volume).toReal ^ k.γ₁ +
      (eLpNorm H (ENNReal.ofReal (rOf ϰ)) volume).toReal ^ (3 : ℝ) + 10 := by
  have hF := ENNReal.pow_lt_top (eLpNorm_twoFormNorm_curvature_lt_top S hA)
    (n := 2)
  have hHfin (p : ℝ≥0∞) := (hH.memLp_of_hasCompactSupport (μ := volume) (p := p)
    (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top
  have h₄ := ENNReal.rpow_ne_top_of_nonneg hγ (hHfin 4)
  have hr := ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    (hHfin (ENNReal.ofReal (rOf ϰ)))
  have hF₄ := ENNReal.add_ne_top.mpr ⟨hF.ne, h₄⟩
  unfold covEnergy curvatureL2
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hF₄, hr⟩) (by simp),
    ENNReal.toReal_add hF₄ hr, ENNReal.toReal_add hF.ne h₄, ENNReal.toReal_pow,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat]

section Run

variable {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
  {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
  {χ ρ : ℝ → ℝ} {b₀ : RestartState S ϰ a ε δ γ₀}

private theorem randomStart_level_ge_one (m : ℕ) (x : Ω) : 1 ≤ R.L m x := by
  change (1 : ℝ) ≤ ((R.state m x).val.2 : ℝ)
  exact_mod_cast (R.state m x).property.1

private theorem randomStart_level_measurable {m : ℕ} (h : Measurable[R.G m] (R.state m)) :
    Measurable[R.G m] (R.L m) := by
  let : MeasurableSpace (OneFormVal 𝔤) := borel _
  let : MeasurableSpace V := borel _
  let coords (b : RestartState S ϰ a ε δ γ₀) :=
    (b.val.2, b.val.1.Aplus, b.val.1.Hplus,
      (fun φ : testFunctions => b.val.1.Aminus φ), (fun φ : testFunctions => b.val.1.Hminus φ))
  have hc : Measurable coords := Measurable.of_comap_le le_rfl
  exact (measurable_of_countable (f := fun j : ℕ => (j : ℝ))).comp
    (measurable_fst.comp (hc.comp h))

private theorem randomStart_energy_ge_ten (hγ : 0 ≤ k.γ₁) (m : ℕ) :
    ∀ᵐ x ∂P, 10 ≤ R.X k m x := by
  filter_upwards [actualEnergy_lt_top R P k hγ m] with x hx
  change (10 : ℝ≥0∞).toReal ≤ (R.XENN k m x).toReal
  exact ENNReal.toReal_mono hx.ne (show 10 ≤ R.XENN k m x from le_add_self)

private theorem randomStart_energy_power (hγ : 0 ≤ k.γ₁) {p : ℝ} (hp : 0 ≤ p) (m : ℕ) :
    (fun x => ENNReal.ofReal (R.X k m x ^ p)) =ᵐ[P] (fun x => R.XENN k m x ^ p) := by
  filter_upwards [actualEnergy_lt_top R P k hγ m] with x hx
  rw [ModifiedRun.X, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp,
    ENNReal.ofReal_toReal hx.ne]

private theorem randomStart_endpoint_bound
    {C₀ Krough Ct Ce : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData.{uLaw} D k χ ρ C₀ Krough E)
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    (hγ : 0 ≤ k.γ₁) (hCt : 0 ≤ Ct) (hCe : 0 ≤ Ce)
    (hTransfer : TransferExpansionAt D k R P W Ct)
    (hCrude : ∀ m x, 0 < R.τ D W (m + 1) x → R.τ D W (m + 1) x ≤ R.T (m + 1) x →
      let d := D.base.plan (R.state m x)
      let t := R.τ D W (m + 1) x
      (covEnergy S (rOf ϰ) k.γ₁ 3 (d.B t + d.C t) (d.H t)).toReal ≤
        R.X k m x + Ce * t ^ (-7 / 4 : ℝ))
    (m : ℕ) : ∀ᵐ x ∂P,
      R.X k (m + 1) x ≤ R.X k m x + (Ce + Ct) * R.τ D W (m + 1) x ^ (-4 : ℝ) := by
  classical
  filter_upwards [hRun.2.2.2.2 m, hTransfer m] with x hs hw
  let i := R.runInput W m x
  let d := D.base.plan (R.state m x)
  let t := R.τNN D W (m + 1) x
  let T := R.TNN (m + 1) x
  let z := (D.base.path i).state t
  let z' := (R.state (m + 1) x).val.1
  have ht : 0 < (t : ℝ) := NNReal.coe_pos.mpr hs.1
  have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr hs.2.1
  have ht₁ : (t : ℝ) ≤ 1 := htT.trans
    ((forecast_stateCap_le_inv_index_internal S (R.state m x)).trans
      (inv_le_one_of_one_le₀ (randomStart_level_ge_one (R := R) m x)))
  have hspl : z' = modifiedSplitAt D k i t :=
    (congrArg (fun b : RestartState S ϰ a ε δ γ₀ => b.val.1) hs.2.2.2.2.2.2.2.2.1).trans
      hs.2.2.2.2.2.2.2.2.2.1
  have hEnd := hs.2.2.2.2.1.2.2.2.2.2.2.2 t ⟨ht, le_rfl⟩
  have hA : z.Aplus = d.B t + d.C t := hEnd.1
  have hH : z.Hplus = d.H t := hEnd.2.1
  have hBase := hCrude m x ht htT
  change (covEnergy S (rOf ϰ) k.γ₁ 3 (d.B t + d.C t) (d.H t)).toReal ≤
    R.X k m x + Ce * (t : ℝ) ^ (-7 / 4 : ℝ) at hBase
  rw [← hA, ← hH] at hBase
  have hPow := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (show (-4 : ℝ) ≤ -7 / 4 by norm_num)) hCe
  change (covEnergy S (rOf ϰ) k.γ₁ 3 z'.Aplus z'.Hplus).toReal ≤
    R.X k m x + (Ce + Ct) * (t : ℝ) ^ (-4 : ℝ)
  by_cases hx : x ∈ R.active D k (m + 1) ∩ R.whole D W (m + 1)
  · have htT' : t = T := hx.2
    rw [modifiedSplitAt, ite_eq_left ⟨hx.1, htT', htT'⟩] at hspl
    have hPlus : z'.Aplus = R.plannedPlus D W (m + 1) x := by
      rw [hspl, hA, htT']
      rfl
    have hPhi : z'.Hplus = z.Hplus := by rw [hspl]
    obtain ⟨hSmoothA, hSmoothH⟩ := ordinaryPrepared_smoothSlice_internal
      (hOrd.2.2.2.1 (R.state m x)).1.1 ⟨ht, htT⟩
    have hA₁ : ContDiff ℝ 1 (z.Aplus ∘ torusProj) := hA.symm ▸ hSmoothA.of_le (by simp)
    have hA₂ : ContDiff ℝ 1 (z'.Aplus ∘ torusProj) :=
      (R.state (m + 1) x).property.2.1.of_le (by simp)
    have hH₁ : Continuous z.Hplus := hH.symm ▸
      continuous_of_continuous_comp_torusProj hSmoothH.continuous
    rw [hPhi, randomStart_energy_formula hγ hA₂ hH₁, hPlus]
    rw [randomStart_energy_formula hγ hA₁ hH₁] at hBase
    have hTransfer' := (hw hx.1 hx.2).2
    change _ ≤ Ct * (T : ℝ) ^ (-4 : ℝ) at hTransfer'
    rw [← htT'] at hTransfer'
    linarith only [hBase, hPow, hTransfer', sq_nonneg (curvatureL2 S z.Aplus)]
  · have hx' : ¬ (plannedHalf D k i.1 ≠ 0 ∧ t = stateCap S ϰ a ε δ γ₀ i.1 ∧
        D.base.duration i = stateCap S ϰ a ε δ γ₀ i.1) := fun h => hx ⟨h.1, h.2.1⟩
    rw [modifiedSplitAt, ite_eq_right hx'] at hspl
    rw [hspl]
    linarith only [hBase, hPow, mul_nonneg hCt (Real.rpow_nonneg ht.le (-4 : ℝ))]

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem randomStart_inverse
    {c : ℝ} {Cshort : ℝ → ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hℓ : 0 < lambda1Of ϰ)
    (hInv : ModifiedInverseAt D k R P W c Cshort) (q : ℝ) (hq : 1 ≤ q) (m : ℕ) :
    let A := 2 / ε + δ⁻¹ + ε⁻¹ + 1
    let K := q / (lambda1Of ϰ * c ^ (1 + q / lambda1Of ϰ)) * Real.Gamma (q / lambda1Of ϰ)
    condLExp (R.G m) P (fun x => ENNReal.ofReal (R.τ D W (m + 1) x ^ (-q))) ≤ᵐ[P]
      fun x => ENNReal.ofReal ((A ^ q + K) * (max (R.X k m x) (R.L m x)) ^ q) := by
  dsimp only
  apply ((hInv.2.2 q hq).2 m).2.1.trans
  refine ae_of_all P fun x => ENNReal.ofReal_le_ofReal ?_
  let U := max (R.X k m x) (R.L m x)
  let A := 2 / ε + δ⁻¹ + ε⁻¹ + 1
  have hU : 1 ≤ U := (randomStart_level_ge_one (R := R) m x).trans (le_max_right _ _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hq₀ := zero_le_one.trans hq
  have hT : 0 ≤ R.T (m + 1) x := NNReal.coe_nonneg _
  have hCap : (R.T (m + 1) x)⁻¹ ≤ A * U := by
    refine (hInv.2.1 m x).trans ?_
    dsimp only [A]
    nlinarith only [mul_le_mul_of_nonneg_left (le_max_left (R.X k m x) (R.L m x))
      (show 0 ≤ 2 / ε by positivity), le_max_right (R.X k m x) (R.L m x),
      mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hδ.le),
      mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hε.le)]
  rw [Real.rpow_neg hT, ← Real.inv_rpow hT, add_mul]
  refine add_le_add ?_ (le_mul_of_one_le_right ?_ (Real.one_le_rpow hU hq₀))
  · exact (Real.rpow_le_rpow (inv_nonneg.mpr hT) hCap hq₀).trans_eq
      (Real.mul_rpow hA (zero_le_one.trans hU))
  · exact mul_nonneg (div_nonneg hq₀ (by positivity [hInv.1]))
      (Real.Gamma_pos_of_pos (div_pos (zero_lt_one.trans_le hq) hℓ)).le

private theorem randomStart_initial_moment
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) {p B H : ℝ}
    (hp : 1 ≤ p) (hB : 0 ≤ B) (hH : 0 ≤ H) (m : ℕ)
    (hStep : ∀ᵐ x ∂P, R.X k (m + 1) x ≤ R.X k m x + B * R.τ D W (m + 1) x ^ (-4 : ℝ))
    (hInv : condLExp (R.G m) P (fun x => ENNReal.ofReal (R.τ D W (m + 1) x ^ (-(4 * p)))) ≤ᵐ[P]
      fun x => ENNReal.ofReal (H * (max (R.X k m x) (R.L m x)) ^ (4 * p))) :
    let M := 1 + 2 ^ (p - 1) * (1 + B ^ p * H)
    condLExp (R.G m) P (fun x => ENNReal.ofReal (R.X k (m + 1) x ^ p)) ≤ᵐ[P]
      fun x => ENNReal.ofReal (M * (max (R.X k m x) (R.L m x)) ^ (4 : ℝ)) ^ p := by
  dsimp only
  let X := R.X k m
  let U (x : Ω) := max (X x) (R.L m x)
  let f (x : Ω) := ENNReal.ofReal (X x ^ p)
  let g (x : Ω) := ENNReal.ofReal (R.τ D W (m + 1) x ^ (-(4 * p)))
  let A := (2 : ℝ≥0∞) ^ (p - 1)
  let M := 1 + 2 ^ (p - 1) * (1 + B ^ p * H)
  have hX (x : Ω) : 0 ≤ X x := ENNReal.toReal_nonneg
  have hU (x : Ω) : 1 ≤ U x := (randomStart_level_ge_one (R := R) m x).trans (le_max_right _ _)
  have hp₀ := zero_le_one.trans hp
  have hmF : Measurable[R.G m] f := ((hRun.2.2.1 m).2.ennreal_toReal.pow_const p).ennreal_ofReal
  have hmG : AEMeasurable g P := (((hRun.1.2.2.2.1 m).2.2.2.1.coe_nnreal_real.mono
    (R.G.le (m + 1)) le_rfl).pow_const _).ennreal_ofReal.aemeasurable
  have hdom : (fun x => ENNReal.ofReal (R.X k (m + 1) x ^ p)) ≤ᵐ[P]
      fun x => A * (f x + ENNReal.ofReal (B ^ p) * g x) := by
    filter_upwards [hStep] with x hx
    let t := R.τ D W (m + 1) x
    have ht : 0 ≤ t := NNReal.coe_nonneg _
    have hr : 0 ≤ t ^ (-4 : ℝ) := Real.rpow_nonneg ht _
    calc
      _ ≤ ENNReal.ofReal ((X x + B * t ^ (-4 : ℝ)) ^ p) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ENNReal.toReal_nonneg hx hp₀)
      _ = (ENNReal.ofReal (X x) + ENNReal.ofReal (B * t ^ (-4 : ℝ))) ^ p := by
        rw [← ENNReal.ofReal_add (hX x) (mul_nonneg hB hr),
          ENNReal.ofReal_rpow_of_nonneg (add_nonneg (hX x) (mul_nonneg hB hr)) hp₀]
      _ ≤ _ := by
        refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp).trans_eq ?_
        dsimp only [f, g, t, A]
        have he : ENNReal.ofReal (B * R.τ D W (m + 1) x ^ (-4 : ℝ)) ^ p =
            ENNReal.ofReal (B ^ p) * ENNReal.ofReal (R.τ D W (m + 1) x ^ (-(4 * p))) := by
          change ENNReal.ofReal (B * t ^ (-4 : ℝ)) ^ p = _
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hB hr) hp₀, Real.mul_rpow hB hr,
            ← Real.rpow_mul ht, neg_mul, ENNReal.ofReal_mul (Real.rpow_nonneg hB p)]
        rw [he, ← ENNReal.ofReal_rpow_of_nonneg (hX x) hp₀]
  refine (condLExp_mono hdom).trans ?_
  have ho := condLExp_smul (mΩ := R.G m) (fun x => f x + ENNReal.ofReal (B ^ p) * g x)
    ((hmF.mono (R.G.le m) le_rfl).aemeasurable.add (aemeasurable_const.mul hmG)) A
  have hAdd := condLExp_add_right (mΩ := R.G m) f (aemeasurable_const.mul hmG :
    AEMeasurable (fun x => ENNReal.ofReal (B ^ p) * g x) P)
  have hMul := condLExp_smul (mΩ := R.G m) g hmG (ENNReal.ofReal (B ^ p))
  rw [condLExp_eq_self (R.G.le m) P hmF] at hAdd
  filter_upwards [ho, hAdd, hMul, hInv] with x ho hAdd hMul hinv
  change condLExp (R.G m) P (fun y => A * (f y + ENNReal.ofReal (B ^ p) * g y)) x = _ at ho
  change condLExp (R.G m) P (fun y => f y + ENNReal.ofReal (B ^ p) * g y) x = _ at hAdd
  change condLExp (R.G m) P ((fun _ => ENNReal.ofReal (B ^ p)) * g) x = _ at hMul
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at ho hAdd hMul
  rw [ho, hAdd, hMul]
  have hUpow : X x ^ p ≤ U x ^ (4 * p) := (Real.rpow_le_rpow (hX x)
    (le_max_left _ _) hp₀).trans (Real.rpow_le_rpow_of_exponent_le (hU x) (by linarith))
  refine (mul_le_mul_right (add_le_add (ENNReal.ofReal_le_ofReal hUpow)
    (mul_le_mul_right hinv _)) _).trans ?_
  have hU₀ := zero_le_one.trans (hU x)
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hMp : M ≤ M ^ p := by
    nth_rw 1 [← Real.rpow_one M]
    exact Real.rpow_le_rpow_of_exponent_le hM hp
  have hA : A = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) := by
    change (2 : ℝ≥0∞) ^ (p - 1) = _
    rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hp),
      ENNReal.ofReal_ofNat]
  change A * (ENNReal.ofReal (U x ^ (4 * p)) + ENNReal.ofReal (B ^ p) *
    ENNReal.ofReal (H * U x ^ (4 * p))) ≤ ENNReal.ofReal (M * U x ^ (4 : ℝ)) ^ p
  rw [hA, ← ENNReal.ofReal_mul (Real.rpow_nonneg hB p),
    ← ENNReal.ofReal_add (Real.rpow_nonneg hU₀ _) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ M * U x ^ (4 : ℝ)) hp₀,
    Real.mul_rpow (zero_le_one.trans hM) (Real.rpow_nonneg hU₀ _), ← Real.rpow_mul hU₀]
  apply ENNReal.ofReal_le_ofReal
  have hM' : 2 ^ (p - 1) * (1 + B ^ p * H) ≤ M ^ p := by
    exact (le_add_of_nonneg_left zero_le_one).trans hMp
  calc
    _ = (2 ^ (p - 1) * (1 + B ^ p * H)) * U x ^ (4 * p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hM' (Real.rpow_nonneg hU₀ _)

private theorem randomStart_energy_moments {K₀ J B H q p : ℝ} {Cp : ℝ → ℝ}
    (hq : 1 ≤ q) (hp : q + 1 / 2 < p) (hJ : 0 < J) (hChange : 0 < k.Cchange)
    (hγ : 0 ≤ k.γ₁) (hB : 0 ≤ B) (hH : 0 ≤ H) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {D : ModifiedData S ϰ a ε δ γ₀}
      {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
      {χ ρ : ℝ → ℝ} {b₀ : RestartState S ϰ a ε δ γ₀} {L₀ : ℝ},
      IsModifiedRun D k χ ρ P 𝓕 W b₀ R →
      MainAt k R P L₀ K₀ Cp →
      (∀ m, ∀ᵐ x ∂P,
        Real.sqrt (R.X k m x) / Real.log (R.X k m x) ≤ J * (R.T (m + 1) x)⁻¹) →
      (∀ m, ∀ᵐ x ∂P,
        R.X k (m + 1) x ≤ R.X k m x + B * R.τ D W (m + 1) x ^ (-4 : ℝ)) →
      (∀ m, condLExp (R.G m) P
        (fun x => ENNReal.ofReal (R.τ D W (m + 1) x ^ (-(4 * p)))) ≤ᵐ[P]
        fun x => ENNReal.ofReal (H * (max (R.X k m x) (R.L m x)) ^ (4 * p))) →
      ∀ m l : ℕ, condLExp (R.G m) P (fun x => ENNReal.ofReal (R.X k (m + l) x ^ q)) ≤ᵐ[P]
        fun x => ENNReal.ofReal (C * (max (R.X k m x) (R.L m x)) ^ (4 * q)) := by
  let c := min 1 (3 * k.Cchange / J)
  let K := max 1 (max K₀ (Cp p))
  let M := 1 + 2 ^ (p - 1) * (1 + B ^ p * H)
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  have hK : 1 ≤ K := le_max_left _ _
  have hp₁ : 1 ≤ p := by linarith
  obtain ⟨C₀, hBound⟩ := x_supermartingale_bound.{uLaw} (2 / 3) c p q K hq hp
    (by norm_num) (by norm_num) hc hK
  let C := max 1 C₀ * (2 + M ^ q)
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Ω mΩ P hP 𝓕 D R W χ ρ b₀ L₀ hRun hMain hDrift hStep hInv m l
  obtain ⟨_, _, Ybase, hYbase, hRec, hFluct, _⟩ := hMain
  let G : Filtration ℕ mΩ :=
    { seq := fun j => R.G (m + j)
      mono' := fun _ _ h => R.G.mono (Nat.add_le_add_left h m)
      le' := fun j => R.G.le (m + j) }
  let X (j : ℕ) := R.X k (m + j)
  let U (x : Ω) := max (X 0 x) (R.L m x)
  let d₀ (x : Ω) := Real.sqrt (X 0 x) / Real.log (X 0 x)
  let Dr : ℕ → Ω → ℝ
    | 0 => d₀
    | j + 1 => fun x => 3 * k.Cchange * (R.T (m + (j + 1) + 1) x)⁻¹
  -- The first post-restart fluctuation is bounded at the restart history using the
  -- crude endpoint moment. The centered estimates apply to the subsequent steps.
  let Y : ℕ → Ω → ℝ
    | 0 => fun x => M * U x ^ (4 : ℝ)
    | 1 => X 1
    | j + 2 => Ybase (m + (j + 2))
  have hX j : Measurable[G j] (X j) := (hRun.2.2.1 (m + j)).2.ennreal_toReal
  have hU : Measurable[G 0] U := (hX 0).max (randomStart_level_measurable (hRun.1.2.2.2.1 m).1)
  have hU₁ (x : Ω) : 1 ≤ U x := (randomStart_level_ge_one (R := R) m x).trans (le_max_right _ _)
  have hd₀ : Measurable[G 0] d₀ := (Real.continuous_sqrt.measurable.comp (hX 0)).div (hX 0).log
  have hD (j : ℕ) : Measurable[G j] (Dr j) := by
    cases j with
    | zero => exact hd₀
    | succ j => exact measurable_const.mul ((hRun.1.2.2.2.1 (m + (j + 1))).2.1.coe_nnreal_real.inv)
  have hY (j : ℕ) : Measurable[G j] (Y j) := by
    rcases j with _ | _ | j
    · exact measurable_const.mul (hU.pow_const _)
    · exact hX 1
    · simpa only [Y, G, ← Nat.add_assoc] using hYbase (m + j + 1) (by omega)
  have hX10 : ∀ᵐ x ∂P, ∀ j, 10 ≤ X j x :=
    ae_all_iff.2 fun j => randomStart_energy_ge_ten hγ (m + j)
  have hY0 : ∀ᵐ x ∂P, 0 ≤ Y 0 x := ae_of_all P fun x =>
    mul_nonneg (zero_le_one.trans hM) (Real.rpow_nonneg (zero_le_one.trans (hU₁ x)) _)
  have hFirst : ∀ᵐ x ∂P, 0 ≤ d₀ x ∧ d₀ x ≤ X 0 x := by
    filter_upwards [hX10] with x hx
    have hlog : 1 ≤ Real.log (X 0 x) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (by linarith [hx 0]))
    have hs : Real.sqrt (X 0 x) ≤ X 0 x :=
      Real.sqrt_le_self_iff.2 (Or.inr (by linarith [hx 0]))
    exact ⟨div_nonneg (Real.sqrt_nonneg _) (by linarith),
      (div_le_self (Real.sqrt_nonneg _) hlog).trans hs⟩
  have hRec' : ∀ᵐ x ∂P, ∀ j, X (j + 1) x ≤ X j x - Dr j x + Y (j + 1) x + K := by
    refine ae_all_iff.2 fun j => ?_
    cases j with
    | zero =>
      exact hFirst.mono fun x hx => by
        change X 1 x ≤ X 0 x - d₀ x + X 1 x + K
        linarith [hx.2, hK]
    | succ j =>
      exact (hRec (m + j)).mono fun x hx => by
        simpa only [X, Dr, Y, ← Nat.add_assoc] using
          hx.trans (add_le_add_right ((le_max_left _ _).trans (le_max_right _ _)) _)
  have hDec : ∀ᵐ x ∂P, ∀ j, c * Real.sqrt (X j x) / Real.log (X j x) ≤ Dr j x := by
    refine ae_all_iff.2 fun j => ?_
    cases j with
    | zero =>
      exact hFirst.mono fun x hx => by
        rw [mul_div_assoc]
        exact mul_le_of_le_one_left hx.1 (min_le_left _ _)
    | succ j =>
      filter_upwards [hDrift (m + (j + 1))] with x hx
      rw [mul_div_assoc]
      calc
        _ ≤ c * (J * (R.T (m + (j + 1) + 1) x)⁻¹) := mul_le_mul_of_nonneg_left hx hc.le
        _ = (c * J) * (R.T (m + (j + 1) + 1) x)⁻¹ := by rw [mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hJ).1 (min_le_right _ _))
          (inv_nonneg.mpr (NNReal.coe_nonneg _))
  have hFluct' j : condLExp (G j) P
      (fun x => ENNReal.ofReal (Y (j + 2) x - (2 / 3 : ℝ) * Dr (j + 1) x) ^ p) ≤ᵐ[P]
      fun _ => ENNReal.ofReal K := by
    have he (x : Ω) : (2 / 3 : ℝ) * Dr (j + 1) x =
        2 * k.Cchange * (R.T (m + (j + 2)) x)⁻¹ := by
      simp only [Dr, ← Nat.add_assoc]
      ring
    simp only [Y, he, ← Nat.add_assoc, G]
    exact (hFluct (m + j) p hp₁).mono fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal
      ((le_max_right K₀ (Cp p)).trans (le_max_right 1 _)))
  have hInit : condLExp (G 0) P
      (fun x => ENNReal.ofReal (Y 1 x - (2 / 3 : ℝ) * Dr 0 x) ^ p) ≤ᵐ[P]
      fun x => ENNReal.ofReal (Y 0 x) ^ p := by
    refine (condLExp_mono (mΩ := G 0) ?_).trans
      (randomStart_initial_moment hRun hp₁ hB hH m (hStep m) (hInv m))
    filter_upwards [hFirst] with x hx
    change ENNReal.ofReal (X 1 x - (2 / 3 : ℝ) * d₀ x) ^ p ≤ ENNReal.ofReal (X 1 x ^ p)
    rw [← ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ X 1 x from ENNReal.toReal_nonneg)
      (by linarith : 0 ≤ p)]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith [hx.1])) (by linarith)
  filter_upwards [(hBound P G X Y Dr hX hY hD hX10 hY0 hRec' hDec hFluct' hInit).1] with x hx
  refine (le_iSup (fun j => condLExp (G 0) P (fun y => ENNReal.ofReal (X j y ^ q)) x) l).trans
    (hx.trans (ENNReal.ofReal_le_ofReal ?_))
  have hU₀ := zero_le_one.trans (hU₁ x)
  have hq₀ := zero_le_one.trans hq
  have hXq : X 0 x ^ q ≤ U x ^ (4 * q) := (Real.rpow_le_rpow ENNReal.toReal_nonneg
    (le_max_left _ _) hq₀).trans (Real.rpow_le_rpow_of_exponent_le (hU₁ x) (by linarith))
  have hOne := Real.one_le_rpow (hU₁ x) (show 0 ≤ 4 * q by positivity)
  have hYq : Y 0 x ^ q = M ^ q * U x ^ (4 * q) := by
    change (M * U x ^ (4 : ℝ)) ^ q = _
    rw [Real.mul_rpow (zero_le_one.trans hM) (Real.rpow_nonneg hU₀ _), ← Real.rpow_mul hU₀]
  calc
    _ ≤ max 1 C₀ * (X 0 x ^ q + Y 0 x ^ q + 1) := mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity [Real.rpow_nonneg (show 0 ≤ X 0 x from ENNReal.toReal_nonneg) q,
        Real.rpow_nonneg (show 0 ≤ Y 0 x from mul_nonneg (zero_le_one.trans hM)
          (Real.rpow_nonneg hU₀ _)) q])
    _ ≤ C * U x ^ (4 * q) := by
      rw [show C = max 1 C₀ * (2 + M ^ q) from rfl, mul_assoc, hYq]
      exact mul_le_mul_of_nonneg_left (by linarith only [hXq, hOne]) (by positivity)

private theorem randomStart_later_inverse
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (hγ : 0 ≤ k.γ₁)
    {q H M : ℝ} (hq : 1 ≤ q) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hInv : ∀ m, condLExp (R.G m) P
      (fun x => ENNReal.ofReal (R.τ D W (m + 1) x ^ (-q))) ≤ᵐ[P]
      fun x => ENNReal.ofReal (H * (max (R.X k m x) (R.L m x)) ^ q))
    (hLevel : ∀ m, condMoment P (R.G m) q (R.L (m + 1)) ≤ᵐ[P] fun x =>
      ENNReal.ofReal M * condMoment P (R.G m) (q / 10) (R.X k (m + 1)) x + ENNReal.ofReal M)
    (m j : ℕ) (hmj : m ≤ j) :
    condLExp (R.G m) P (fun x => ENNReal.ofReal (R.τ D W (j + 2) x ^ (-q))) ≤ᵐ[P]
      fun x => ENNReal.ofReal H * (ENNReal.ofReal (1 + M) *
        condLExp (R.G m) P (fun y => ENNReal.ofReal (R.X k (j + 1) y ^ q)) x +
        ENNReal.ofReal M) := by
  let F (x : Ω) := ENNReal.ofReal (R.τ D W (j + 2) x ^ (-q))
  let X (x : Ω) := ENNReal.ofReal (R.X k (j + 1) x ^ q)
  let L (x : Ω) := ENNReal.ofReal (R.L (j + 1) x ^ q)
  let H' := ENNReal.ofReal H
  let M' := ENNReal.ofReal M
  let A := ENNReal.ofReal (1 + M)
  have hq₀ := zero_le_one.trans hq
  have hXm : AEMeasurable X P := (((hRun.2.2.1 (j + 1)).2.ennreal_toReal.mono
    (R.G.le (j + 1)) le_rfl).pow_const q).ennreal_ofReal.aemeasurable
  have hMeasLevel := randomStart_level_measurable (hRun.1.2.2.2.1 (j + 1)).1
  have hLm : AEMeasurable L P :=
    (((hMeasLevel.mono (R.G.le (j + 1)) le_rfl).pow_const q).ennreal_ofReal).aemeasurable
  have hPoint : condLExp (R.G (j + 1)) P F ≤ᵐ[P] fun x => H' * (X x + L x) := by
    refine (hInv (j + 1)).trans (ae_of_all P fun x => ?_)
    change ENNReal.ofReal (H * (max (R.X k (j + 1) x) (R.L (j + 1) x)) ^ q) ≤ H' * (X x + L x)
    rw [ENNReal.ofReal_mul hH]
    apply mul_le_mul_right
    dsimp only [X, L]
    rcases le_total (R.X k (j + 1) x) (R.L (j + 1) x) with h | h
    · rw [max_eq_right h]; exact le_add_self
    · rw [max_eq_left h]; exact le_self_add
  have hLvl : condLExp (R.G j) P L ≤ᵐ[P] fun x => M' * condLExp (R.G j) P X x + M' := by
    have he : (fun x => ENNReal.ofReal (R.L (j + 1) x) ^ q) = L := funext fun x =>
      ENNReal.ofReal_rpow_of_nonneg
        (zero_le_one.trans (randomStart_level_ge_one (R := R) (j + 1) x)) hq₀
    have hPow : (fun x => ENNReal.ofReal (R.X k (j + 1) x) ^ (q / 10)) ≤ᵐ[P] X := by
      filter_upwards [randomStart_energy_ge_ten (R := R) (P := P) hγ (j + 1)] with x hx
      rw [ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ R.X k (j + 1) x from ENNReal.toReal_nonneg)
        (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R.X k (j + 1) x) (by linarith))
    have hh := hLevel j
    unfold condMoment at hh
    rw [he] at hh
    exact hh.trans ((condLExp_mono (mΩ := R.G j) hPow).mono fun x hx =>
      add_le_add_left (mul_le_mul_right hx _) _)
  have hFirst : condLExp (R.G j) P F ≤ᵐ[P]
      fun x => H' * (A * condLExp (R.G j) P X x + M') := by
    refine (condLExp_condLExp_of_le (R.G.mono (Nat.le_succ j)) (R.G.le (j + 1)) F).symm.le.trans
      ((condLExp_mono hPoint).trans ?_)
    filter_upwards [condLExp_smul (mΩ := R.G j) (fun x => X x + L x) (hXm.add hLm) H',
      condLExp_add_right (mΩ := R.G j) X hLm, hLvl] with x hmul hadd hlvl
    change condLExp (R.G j) P (fun y => H' * (X y + L y)) x = _ at hmul
    change condLExp (R.G j) P (fun y => X y + L y) x = _ at hadd
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hmul hadd
    rw [hmul, hadd]
    apply mul_le_mul_right
    refine (add_le_add_right hlvl _).trans_eq ?_
    rw [show A = 1 + M' by
      change ENNReal.ofReal (1 + M) = 1 + ENNReal.ofReal M
      rw [ENNReal.ofReal_add zero_le_one hM, ENNReal.ofReal_one],
      add_mul, one_mul, add_assoc]
  refine (condLExp_condLExp_of_le (R.G.mono hmj) (R.G.le j) F).symm.le.trans
    ((condLExp_mono hFirst).trans ?_)
  let Y := condLExp (R.G j) P X
  have hmY : AEMeasurable Y P := (measurable_condLExp' _ _ _).aemeasurable
  have hSum := condLExp_add_left (mΩ := R.G m) (fun _ : Ω => M') (aemeasurable_const.mul hmY :
    AEMeasurable (fun x => A * Y x) P)
  rw [condLExp_const (R.G.le m) P M'] at hSum
  filter_upwards [condLExp_smul (mΩ := R.G m) (fun x => A * Y x + M')
    ((aemeasurable_const.mul hmY).add aemeasurable_const) H', hSum,
    condLExp_smul (mΩ := R.G m) Y hmY A,
    condLExp_condLExp_of_le (R.G.mono hmj) (R.G.le j) X] with x hmul hsum hscale htower
  change condLExp (R.G m) P (fun y => H' * (A * Y y + M')) x = _ at hmul
  change condLExp (R.G m) P (fun y => A * Y y + M') x = _ at hsum
  change condLExp (R.G m) P ((fun _ => A) * Y) x = _ at hscale
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hmul hsum hscale
  change _ ≤ H' * (A * condLExp (R.G m) P X x + M')
  rw [hmul, hsum, hscale, htower]

private theorem randomStart_of_rows
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (hγ : 0 ≤ k.γ₁)
    {q H M CE C : ℝ} (hq : 1 ≤ q) (hH : 0 < H) (hM : 0 ≤ M) (hCE : 0 < CE)
    (hC : C = H * ((1 + M) * CE + M + 1))
    (hInv : ∀ m, condLExp (R.G m) P
      (fun x => ENNReal.ofReal (R.τ D W (m + 1) x ^ (-q))) ≤ᵐ[P]
      fun x => ENNReal.ofReal (H * (max (R.X k m x) (R.L m x)) ^ q))
    (hLevel : ∀ m, condMoment P (R.G m) q (R.L (m + 1)) ≤ᵐ[P] fun x =>
      ENNReal.ofReal M * condMoment P (R.G m) (q / 10) (R.X k (m + 1)) x + ENNReal.ofReal M)
    (hEnergy : ∀ m l, condLExp (R.G m) P
      (fun x => ENNReal.ofReal (R.X k (m + l) x ^ q)) ≤ᵐ[P]
      fun x => ENNReal.ofReal (CE * (max (R.X k m x) (R.L m x)) ^ (4 * q)))
    (I : Ω → ℕ) (hI : IsStoppingTime R.G (fun x => (I x : WithTop ℕ))) :
    ∀ᵐ x ∂P, (⨆ l : ℕ, condLExp (stoppingTime_atModifiedIndex hI).measurableSpace P
      (fun y => ENNReal.ofReal (R.τ D W (I y + l + 1) y ^ (-q))) x) ≤ ENNReal.ofReal C *
      (R.XENN k (I x) x ^ (4 * q) + ENNReal.ofReal (R.L (I x) x) ^ (4 * q)) := by
  have hCq : H ≤ C := hC ▸ le_mul_of_one_le_right hH.le
    (by nlinarith only [hCE, hM, mul_nonneg hM hCE.le])
  have hFixed (m l : ℕ) :
      condLExp (R.G m) P (fun x => ENNReal.ofReal (R.τ D W (m + l + 1) x ^ (-q))) ≤ᵐ[P]
        fun x => ENNReal.ofReal (C * (max (R.X k m x) (R.L m x)) ^ (4 * q)) := by
    have hU (x : Ω) : 1 ≤ max (R.X k m x) (R.L m x) :=
      (randomStart_level_ge_one (R := R) m x).trans (le_max_right _ _)
    cases l with
    | zero =>
      refine (hInv m).trans (ae_of_all P fun x => ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul hCq (Real.rpow_le_rpow_of_exponent_le (hU x) (by linarith))
        (Real.rpow_nonneg (zero_le_one.trans (hU x)) _) (hH.trans_le hCq).le
    | succ l =>
      have hE := hEnergy m (l + 1)
      refine (randomStart_later_inverse hRun hγ hq hH.le hM hInv hLevel
        m (m + l) (Nat.le_add_right _ _)).trans ?_
      filter_upwards [hE] with x hx
      let U := max (R.X k m x) (R.L m x)
      have hu := Real.one_le_rpow (hU x) (show 0 ≤ 4 * q by positivity)
      have hz : 0 ≤ U ^ (4 * q) := zero_le_one.trans hu
      refine (mul_le_mul_right (add_le_add_left (mul_le_mul_right hx _) _) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + M),
        ← ENNReal.ofReal_add (by positivity) hM, ← ENNReal.ofReal_mul hH.le]
      apply ENNReal.ofReal_le_ofReal
      rw [hC, mul_assoc H ((1 + M) * CE + M + 1)]
      apply mul_le_mul_of_nonneg_left _ hH.le
      change (1 + M) * (CE * U ^ (4 * q)) + M ≤ ((1 + M) * CE + M + 1) * U ^ (4 * q)
      nlinarith only [mul_le_mul_of_nonneg_left hu hM, hz]
  have hEach (m l : ℕ) :
      condLExp (R.G m) P (fun x => ENNReal.ofReal (R.τ D W (m + l + 1) x ^ (-q))) ≤ᵐ[P]
        fun x => ENNReal.ofReal C *
          (R.XENN k m x ^ (4 * q) + ENNReal.ofReal (R.L m x) ^ (4 * q)) := by
    filter_upwards [hFixed m l, randomStart_energy_power (P := P) (R := R) (k := k) hγ
      (show 0 ≤ 4 * q by positivity) m] with x hx hX
    refine hx.trans ?_
    rw [ENNReal.ofReal_mul (hH.trans_le hCq).le, ← hX,
      ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans (randomStart_level_ge_one (R := R) m x))
        (show 0 ≤ 4 * q by positivity)]
    apply mul_le_mul_right
    rcases le_total (R.X k m x) (R.L m x) with h | h
    · rw [max_eq_right h]; exact le_add_self
    · rw [max_eq_left h]; exact le_self_add
  have hCond (l : ℕ) := condLExp_atModifiedIndex (P := P) hI
    (fun m x => ENNReal.ofReal (R.τ D W (m + l + 1) x ^ (-q)))
  filter_upwards [ae_all_iff.2 hCond, ae_all_iff.2 (fun m => ae_all_iff.2 (hEach m))]
    with x hx hEach
  exact iSup_le fun l => (hx l).trans_le (hEach (I x) l)

end Run

/-- Internal (#98; TeX L15610–15624). The modified run satisfies the inverse moment
bound at its own stopped history, with the same constant for all later steps. -/
theorem randomStartGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    randomStartGoal.{uLaw, _, _} S := by
  classical
  have hStep := stepEstimates_forModifiedRuns_internal.{uLaw, _, _} S
  have hMain := mainIterationGoal_internal_thm.{uLaw, _, _} S
  have hRare := rareErrorsGoal_internal_thm.{uLaw, _, _} S
  unfold mainIterationGoal at hMain
  unfold rareErrorsGoal at hRare
  have hRows := rareErrors_forModifiedRuns_prod hStep (rareErrors_forModifiedRuns_prod hMain hRare)
  unfold randomStartGoal
  intro χ hχ
  filter_upwards [hRows χ hχ, ordinaryStep_midEnergy_internal S] with C₀ hRows hMid
  filter_upwards [hRows, hMid, Proofs.eventually_iterationParameterBounds_internal]
    with γ₀ hRows hMid hParams
  filter_upwards [hRows, hMid, hParams] with γ₁ hRows hMid hParams
  filter_upwards [hRows, hMid, hParams] with a hRows hMid hParams
  filter_upwards [hRows, hMid, hParams] with ϰ hRows hMid hParams
  obtain ⟨c₄max, cᵣmax, hc₄max, hcᵣmax, hRows⟩ := hRows
  obtain ⟨_, _, _, _, hMid⟩ := hMid
  refine ⟨c₄max, cᵣmax, hc₄max, hcᵣmax, fun c₄ hc₄ cᵣ hcᵣ Krough hKrough => ?_⟩
  obtain ⟨Kmin, hKmin, hRows⟩ := hRows c₄ hc₄ cᵣ hcᵣ Krough hKrough
  obtain ⟨B₀, hB₀, e, he, hMid⟩ := hMid Krough hKrough
  refine ⟨Kmin, hKmin, fun Kmid hKmid => ?_⟩
  obtain ⟨eRows, heRows, hRows⟩ := hRows Kmid hKmid
  refine ⟨min eRows e, ⟨lt_min heRows.1 he.1, (min_le_left _ _).trans heRows.2⟩,
    fun ε hε => ?_⟩
  have hεRows : ε ∈ Ioc 0 eRows := Ioc_subset_Ioc_right (min_le_left _ _) hε
  have hεe : ε ≤ e := hε.2.trans (min_le_right _ _)
  obtain ⟨J, hJ, hDrift⟩ :=
    randomStart_drift_constant (a := a) S ⟨hε.1, hεe.trans he.2⟩ hParams
  obtain ⟨Cmin, hCmin, hRows⟩ := hRows ε hεRows
  refine ⟨Cmin, hCmin, fun Cchange hCchange => ?_⟩
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  have hChange : 0 < k.Cchange := hCmin.trans_le hCchange
  have hγ : 0 ≤ k.γ₁ := by change 0 ≤ γ₁; linarith [hParams.gammaOne_gt]
  have hℓ : 0 < lambda1Of ϰ := pow_pos hParams.base_pos _
  obtain ⟨d, hd, ⟨step, ⟨K₀, Cmain⟩, Crare⟩, hRows⟩ := hRows Cchange hCchange
  let c := stepLifetimeCoefficient.{uLaw, _, _} S χ C₀ ϰ
  let B := B₀ + max 0 step.transfer
  have hB : 0 ≤ B := add_nonneg hB₀.le (le_max_left _ _)
  have hOrder (δ : ℝ) (hδ : δ ∈ Ioc 0 d) (q : ℝ) (hq : 1 ≤ q) : ∃ C > (0 : ℝ),
      ∀ ρ ∈ mollifierClass,
      ∀ (D : ModifiedData S ϰ a ε δ γ₀) (E : Set (Input S ϰ a ε δ γ₀)),
      OrdinaryMapData.{uLaw} D k χ ρ C₀ Krough E →
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
        (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)),
        IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
        ∀ (L₀ : ℝ), 1 ≤ L₀ → ∀ (z : Split 𝔤 V)
        (hz : IsLAdmissible S ϰ a ε δ γ₀ ⌈L₀⌉₊ z),
        z.Aminus ∈ negHolderSpace (-kappaOf ϰ) → z.Hminus ∈ negHolderSpace (-kappaOf ϰ) →
        ∀ R : ModifiedRun S ϰ a ε δ γ₀ 𝓕,
        IsModifiedRun D k χ ρ P 𝓕 W ⟨(z, ⌈L₀⌉₊), hz⟩ R →
        ∀ (J : Ω → ℕ) (hJ : IsStoppingTime R.G (fun x => (J x : WithTop ℕ))),
        ∀ᵐ x ∂P, (⨆ l : ℕ, condLExp (stoppingTime_atModifiedIndex hJ).measurableSpace P
          (fun y => ENNReal.ofReal (R.τ D W (J y + l + 1) y ^ (-q))) x) ≤ ENNReal.ofReal C *
          (R.XENN k (J x) x ^ (4 * q) + ENNReal.ofReal (R.L (J x) x) ^ (4 * q)) := by
    let A := 2 / ε + δ⁻¹ + ε⁻¹ + 1
    let corr (r : ℝ) :=
      r / (lambda1Of ϰ * c ^ (1 + r / lambda1Of ϰ)) * Real.Gamma (r / lambda1Of ϰ)
    let H (r : ℝ) := A ^ r + max 0 (corr r)
    have hA : 0 < A := by dsimp [A]; positivity [hε.1, hδ.1]
    have hH r : 0 < H r := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hA _) (le_max_left _ _)
    let p := q + 1
    obtain ⟨CE, hCE, hEnergy⟩ := randomStart_energy_moments.{uLaw} (S := S) (a := a) (ε := ε)
      (δ := δ) (γ₀ := γ₀) (ϰ := ϰ) (K₀ := K₀ δ) (Cp := Cmain δ) (p := p)
      hq (by dsimp [p]; linarith) hJ hChange hγ hB (hH (4 * p)).le
    let M := max 0 (Crare δ 1 q)
    have hM : 0 ≤ M := le_max_left _ _
    let C := H q * ((1 + M) * CE + M + 1)
    have hCq : H q ≤ C := le_mul_of_one_le_right (hH q).le
      (by nlinarith only [hCE, hM, mul_nonneg hM hCE.le])
    refine ⟨C, (hH q).trans_le hCq, ?_⟩
    intro ρ hρ D E hOrd Ω mΩ P hP 𝓕 hRight W hW hNull L₀ hL₀ z hz hAz hHz R hRun I hI
    obtain ⟨hStep, hMain, hRare⟩ := hRows ρ hρ δ hδ D E hOrd
      P 𝓕 W hW hNull L₀ hL₀ z hz hAz hHz R hRun
    obtain ⟨hTransferPos, _, _, _, hInverse, hTransfer, _⟩ := hStep
    have hPrep m x := hOrd.2.2.2.1 (R.state m x)
    have hCrude (m : ℕ) (x : Ω) (ht : 0 < R.τ D W (m + 1) x)
        (htT : R.τ D W (m + 1) x ≤ R.T (m + 1) x) :
        let d := D.base.plan (R.state m x)
        let t := R.τ D W (m + 1) x
        (covEnergy S (rOf ϰ) k.γ₁ 3 (d.B t + d.C t) (d.H t)).toReal ≤
          R.X k m x + B₀ * t ^ (-7 / 4 : ℝ) := by
      let b := R.state m x
      let t := R.τ D W (m + 1) x
      let T := R.TNN (m + 1) x
      obtain ⟨hCap, hSlab, hWitness, _, _⟩ := hPrep m x
      have hTε : (T : ℝ) ≤ ε := by
        change (capOf S ε δ (rOf ϰ) γ₀ b.val.1.Aplus b.val.1.Hplus b.val.2 : ℝ) ≤ ε
        unfold capOf
        rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
        exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ b.val.2
          hε.1.le b.val.1.Aplus b.val.1.Hplus
      obtain ⟨_, _, _, _, _, _, _, hBounds⟩ :=
        hMid ⟨ht.trans_le htT, hTε.trans hεe⟩ b.property.2.2.1 hCap.1 hSlab hWitness
      obtain ⟨_, _, _, _, hFlow, _⟩ := hCap.1
      have hBound := (hBounds t ⟨ht, htT⟩).1.2.2.2.2
      have hCrude := hBound.1
      simp only [Pi.add_apply, hFlow.2] at hCrude
      have h := hCrude.trans
        (add_le_add_left (sub_le_self _ (mul_nonneg (by norm_num) hBound.2.1)) _)
      simpa only [ModifiedRun.X, ModifiedRun.XENN, k, neg_div] using h
    have hTransferPos' : 0 < step.transfer := hTransferPos
    have hEndpoint (m : ℕ) := randomStart_endpoint_bound hOrd hRun.1 hγ hTransferPos'.le
      hB₀.le hTransfer hCrude m
    have hBEq : B₀ + step.transfer = B := by dsimp [B]; rw [max_eq_right hTransferPos'.le]
    rw [hBEq] at hEndpoint
    have hInv (r : ℝ) (hr : 1 ≤ r) (m : ℕ) :
        condLExp (R.G m) P (fun x => ENNReal.ofReal (R.τ D W (m + 1) x ^ (-r))) ≤ᵐ[P]
          fun x => ENNReal.ofReal (H r * (max (R.X k m x) (R.L m x)) ^ r) := by
      refine (randomStart_inverse hε.1 hδ.1 hℓ hInverse r hr m).trans (ae_of_all P fun x => ?_)
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (add_le_add_right (le_max_right 0 (corr r)) _) (Real.rpow_nonneg
          (zero_le_one.trans ((randomStart_level_ge_one (R := R) m x).trans (le_max_right _ _))) _))
    have hD (m : ℕ) : ∀ᵐ x ∂P, Real.sqrt (R.X k m x) / Real.log (R.X k m x) ≤
        J * (R.T (m + 1) x)⁻¹ := by
      filter_upwards [hRun.1.2.2.2.2 m] with x hx
      exact hDrift (R.state m x) (NNReal.coe_pos.mpr (hx.1.trans_le hx.2.1))
    have hLevel (m : ℕ) : condMoment P (R.G m) q (R.L (m + 1)) ≤ᵐ[P] fun x =>
        ENNReal.ofReal M * condMoment P (R.G m) (q / 10) (R.X k (m + 1)) x + ENNReal.ofReal M := by
      filter_upwards [(hRare 1 q zero_lt_one (zero_lt_one.trans_le hq)).2 m] with x hx
      exact hx.2.2.2.1.trans (add_le_add
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right 0 _)) _)
        (ENNReal.ofReal_le_ofReal (le_max_right 0 _)))
    exact randomStart_of_rows hRun hγ hq (hH q) hM hCE rfl (hInv q hq) hLevel
      (hEnergy hRun hMain hD hEndpoint (hInv (4 * p) (by dsimp [p]; linarith))) I hI
  let Cp (δ q : ℝ) := if h : δ ∈ Ioc 0 d ∧ 1 ≤ q then (hOrder δ h.1 q h.2).choose else 1
  refine ⟨d, hd, Cp, ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hP 𝓕 hRight W hW hNull L₀ hL₀ z hz hAz hHz R hRun q hq
  have h : δ ∈ Ioc 0 d ∧ 1 ≤ q := ⟨hδ, hq⟩
  simp only [Cp, dite_eq_left h]
  obtain ⟨hC, hBound⟩ := (hOrder δ hδ q hq).choose_spec
  exact ⟨hC, fun I hI _ =>
    hBound ρ hρ D E hOrd P 𝓕 W hW hNull L₀ hL₀ z hz hAz hHz R hRun I hI⟩

end YangMillsGlobal.Modified
