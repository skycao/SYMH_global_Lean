module

public import YangMillsGlobal.Global.Admissibility
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
import YangMillsGlobal.Global.MeasurableSmoothFlow
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Measurable smooth forecast for the ordinary iteration -/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; H12; TeX `defn:star_objects`, L13911–13949). The energy-only index L★. -/
@[expose] noncomputable def forecastIndex (S : YMHSetting n 𝔤 V) (ϰ γ₁ : ℝ)
    (A : Torus2 → Conn) (H : Torus2 → V) : ℕ :=
  max 1 ⌈((covEnergy S (rOf ϰ) γ₁ 3 A H).toReal ^ (1 / 10 : ℝ))⌉₊

/-- Internal (#100; H12; TeX `defn:star_objects`, L13911–13949). The two-star duration τ★★. -/
@[expose] noncomputable def forecastCap (S : YMHSetting n 𝔤 V) (ϰ ε δ γ₀ γ₁ : ℝ)
    (A : Torus2 → Conn) (H : Torus2 → V) : ℝ≥0 :=
  capOf S ε δ (rOf ϰ) γ₀ A H (forecastIndex S ϰ γ₁ A H)

/-- Internal (#100; H12; TeX L13937–13947, R-052). The forecast decrease Dec★. -/
@[expose] noncomputable def forecastDecrease (S : YMHSetting n 𝔤 V) (r γ₁ c₄ cᵣ T : ℝ)
    (Bplus : ℝ → Torus2 → Conn) (H : Torus2 → V) : ℝ :=
  let R := (eLpNorm H (ENNReal.ofReal r) volume).toReal
  let Q := (eLpNorm H 4 volume).toReal
  curvatureL2 S (Bplus 0) ^ 2 - curvatureL2 S (Bplus T) ^ 2 +
    (if 1 ≤ Q then c₄ * Q ^ (γ₁ + 2) * T else 0) +
    (if 1 ≤ R then cᵣ * R ^ (3 + 2 : ℝ) * T else 0)

/-- Internal (#100; H12). The smooth flow, forecast index, cap and decrease are measurable. -/
@[expose] def measurableSmoothForecast_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (ϰ ε δ γ₀ γ₁ c₄ cᵣ : ℝ),
    0 < ε → 0 < δ → 4 < γ₁ →
    ∀ (A : X → Torus2 → Conn) (H : X → Torus2 → V),
      (∀ x, ContDiff ℝ (⊤ : ℕ∞) (A x ∘ torusProj) ∧
        ContDiff ℝ (⊤ : ℕ∞) (H x ∘ torusProj)) →
      (∀ y, Measurable[_, borel Conn] (fun x => A x y) ∧
        Measurable[_, borel V] (fun x => H x y)) →
      let L := fun x => forecastIndex S ϰ γ₁ (A x) (H x)
      let T := fun x => forecastCap S ϰ ε δ γ₀ γ₁ (A x) (H x)
      ∃ B : X → ℝ → Torus2 → Conn, Measurable L ∧ Measurable T ∧
        Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2) ∧
        Measurable[_, borel ℝ]
          (fun x => forecastDecrease S (rOf ϰ) γ₁ c₄ cᵣ (T x) (B x) (H x)) ∧
        ∀ x, 0 < T x ∧ IsSmoothYMFlowFrom S (A x) (B x) ∧
          IsLeast {k : ℕ | 1 ≤ k ∧ covEnergy S (rOf ϰ) γ₁ 3 (A x) (H x) ^ (1 / 10 : ℝ) ≤
            (k : ℝ≥0∞)} (L x)

/-- Internal (#100; H12). Finite-exponent torus seminorms of a continuous family are
measurable from its point evaluations. -/
private theorem measurable_forecast_eLpNorm_internal
    {X E : Type*} [mX : MeasurableSpace X] [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp : p ≠ ⊤) {f : X → Torus2 → E}
    (hc : ∀ x, Continuous (f x)) (hm : ∀ y, Measurable[mX, borel E] (fun x => f x y)) :
    Measurable[mX, borel ℝ≥0∞] (fun x => eLpNorm (f x) p volume) := by
  borelize E
  have hf : Measurable[_, borel E] (Function.uncurry f) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun y x => f x y) hc hm).comp
      measurable_swap
  have hs (x : X) : AEStronglyMeasurable (f x) volume := (hc x).aestronglyMeasurable
  by_cases hp₀ : p = 0
  · simp only [hp₀, eLpNorm_exponent_zero (hs _)]
    exact measurable_const
  · simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp (hs _)]
    exact ENNReal.continuous_rpow_const.measurable.comp
      ((ENNReal.continuous_rpow_const.measurable.comp hf.enorm).lintegral_prod_right' (ν := volume))

/-- Internal (#100; H12). The extended curvature norm is measurable for a smooth family. -/
private theorem measurable_forecast_curvature_internal (S : YMHSetting n 𝔤 V)
    {X : Type*} [mX : MeasurableSpace X] (A : X → Torus2 → Conn)
    (hA : ∀ x, ContDiff ℝ (⊤ : ℕ∞) (A x ∘ torusProj))
    (hAm : ∀ y, Measurable[mX, borel Conn] (fun x => A x y)) :
    Measurable[mX, borel ℝ≥0∞] (fun x =>
      eLpNorm (fun y => twoFormNorm (curvature S (A x) y)) 2 volume) := by
  borelize 𝔤 Conn
  refine measurable_forecast_eLpNorm_internal ENNReal.ofNat_ne_top (fun x => ?_) (fun y => ?_)
  · apply continuous_twoFormNorm.comp
    refine continuous_pi fun j => continuous_pi fun k => ?_
    exact continuous_of_continuous_comp_torusProj
      (contDiff_curvature S (m := 0) ((hA x).of_le (by simp)) j k).continuous
  · have hEval (z : Torus2) (i : Fin 2) : Measurable[mX, borel 𝔤] (fun x => A x z i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.measurable.comp (hAm z)
    have hCurv : Measurable[mX, _] (fun x => curvature S (A x) y) :=
      Measurable.of_eval fun j => Measurable.of_eval fun k =>
        measurable_curvature_apply S hEval (fun x => (hA x).differentiable (by simp)) y j k
    exact continuous_twoFormNorm.measurable.comp hCurv

/-- Internal (#100; H12). Smooth data have finite forecast energy. -/
private theorem forecast_covEnergy_lt_top_internal (S : YMHSetting n 𝔤 V)
    {r γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) {A : Torus2 → Conn} {H : Torus2 → V}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) (hH : Continuous H) :
    covEnergy S r γ₁ 3 A H < ⊤ := by
  have hF := eLpNorm_twoFormNorm_curvature_lt_top S (hA.of_le (by simp))
  have hHlp (p : ℝ≥0∞) := hH.memLp_of_hasCompactSupport (μ := volume) (p := p)
    (HasCompactSupport.of_compactSpace _)
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr
        ⟨ENNReal.pow_lt_top hF, ENNReal.rpow_lt_top_of_nonneg hγ₁ (hHlp 4).eLpNorm_ne_top⟩,
        ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hHlp (ENNReal.ofReal r)).eLpNorm_ne_top⟩,
      ENNReal.ofNat_lt_top⟩

/-- Internal (#100; H12). The ceiling selects the least positive index for finite energy. -/
private theorem isLeast_forecastIndex_internal (S : YMHSetting n 𝔤 V)
    {ϰ γ₁ : ℝ} {A : Torus2 → Conn} {H : Torus2 → V}
    (hE : covEnergy S (rOf ϰ) γ₁ 3 A H < ⊤) :
    IsLeast {k : ℕ | 1 ≤ k ∧ covEnergy S (rOf ϰ) γ₁ 3 A H ^ (1 / 10 : ℝ) ≤ (k : ℝ≥0∞)}
      (forecastIndex S ϰ γ₁ A H) := by
  have hroot := ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) hE.ne
  have htest (k : ℕ) :
      (1 ≤ k ∧ covEnergy S (rOf ϰ) γ₁ 3 A H ^ (1 / 10 : ℝ) ≤ (k : ℝ≥0∞)) ↔
        forecastIndex S ϰ γ₁ A H ≤ k := by
    rw [← ENNReal.toReal_le_toReal hroot (ENNReal.natCast_ne_top k), ENNReal.toReal_natCast,
      ← ENNReal.toReal_rpow, forecastIndex, max_le_iff, Nat.ceil_le]
  exact ⟨(htest _).2 le_rfl, fun k hk => (htest k).1 hk⟩

/-- Internal (#100; H12). Construct the measurable smooth forecast and identify its index. -/
theorem measurableSmoothForecast_internal_thm (S : YMHSetting n 𝔤 V) :
    measurableSmoothForecast_internal S := by
  intro X mX ϰ ε δ γ₀ γ₁ c₄ cᵣ hε hδ hγ₁ A H hs hm L T
  have hA x := (hs x).1
  have hH x := (hs x).2
  have hAm y := (hm y).1
  have hHm y := (hm y).2
  have hHc (x : X) : Continuous (H x) :=
    continuous_of_continuous_comp_torusProj (hH x).continuous
  have hF := measurable_forecast_curvature_internal S A hA hAm
  have hQ := measurable_forecast_eLpNorm_internal ENNReal.ofNat_ne_top (p := 4) hHc hHm
  have hR := measurable_forecast_eLpNorm_internal (p := ENNReal.ofReal (rOf ϰ))
    ENNReal.ofReal_ne_top hHc hHm
  have hE : Measurable[mX, borel ℝ≥0∞] (fun x => covEnergy S (rOf ϰ) γ₁ 3 (A x) (H x)) :=
    (((hF.pow_const 2).add (ENNReal.continuous_rpow_const.measurable.comp hQ)).add
      (ENNReal.continuous_rpow_const.measurable.comp hR)).add_const 10
  have hL : Measurable[mX, _] L := by
    have hRoot : Measurable[mX, borel ℝ] (fun x =>
        (covEnergy S (rOf ϰ) γ₁ 3 (A x) (H x)).toReal ^ (1 / 10 : ℝ)) :=
      (Real.continuous_rpow_const (by norm_num)).measurable.comp
        (ENNReal.measurable_toReal.comp hE)
    exact measurable_const.max hRoot.nat_ceil
  obtain ⟨B, hB, hBm⟩ := measurable_smoothYMFlow_internal S A hA hAm
  have h₁ := measurable_timeScale1_internal S ε δ (rOf ϰ) γ₀ A H hA hH hAm hHm
  have h₂ := measurable_timeScale2_of_smooth_family_internal S ε hε.le A B hB hBm
  have hT : Measurable[mX, _] T :=
    measurable_capOf_of_timeScales_internal S ε δ (rOf ϰ) γ₀ A H L h₁ h₂ hL
  have hTpos (x : X) : 0 < T x := by
    have hLp := (hHc x).memLp_of_hasCompactSupport (μ := volume) (p := ENNReal.ofReal (rOf ϰ))
      (HasCompactSupport.of_compactSpace _)
    have hLpos : 0 < L x := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    apply NNReal.coe_pos.mp
    dsimp only [T, forecastCap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.restartHorizon_pos S (rOf ϰ) γ₀ hε hδ (by exact_mod_cast hLpos)
      (hA x) hLp.eLpNorm_ne_top
  refine ⟨B, hL, hT, hBm, ?_, fun x => ⟨hTpos x, hB x, ?_⟩⟩
  · classical
    have hTreal : Measurable[mX, borel ℝ] (fun x => (T x : ℝ)) := hT.coe_nnreal_real
    have hEnd (x : X) : ContDiff ℝ (⊤ : ℕ∞) (B x (T x) ∘ torusProj) :=
      contDiff_torusLift_slice (hB x).1.1 (Set.mem_Ici.mpr (NNReal.coe_nonneg _))
    have hEndm (y : Torus2) : Measurable[mX, borel Conn] (fun x => B x (T x) y) :=
      hBm.comp (measurable_id.prodMk (hTreal.prodMk measurable_const))
    have hFend := measurable_forecast_curvature_internal S _ hEnd hEndm
    have hFreal := ENNReal.measurable_toReal.comp hF
    have hFendreal := ENNReal.measurable_toReal.comp hFend
    let Q (x : X) := (eLpNorm (H x) 4 volume).toReal
    let R (x : X) := (eLpNorm (H x) (ENNReal.ofReal (rOf ϰ)) volume).toReal
    have hQreal : Measurable[mX, borel ℝ] Q := ENNReal.measurable_toReal.comp hQ
    have hRreal : Measurable[mX, borel ℝ] R := ENNReal.measurable_toReal.comp hR
    have hDecQ : Measurable[mX, borel ℝ]
        (fun x => if 1 ≤ Q x then c₄ * Q x ^ (γ₁ + 2) * (T x : ℝ) else 0) := by
      refine Measurable.ite (measurableSet_le measurable_const hQreal) ?_ measurable_const
      have hPow := (Real.continuous_rpow_const (by linarith : 0 ≤ γ₁ + 2)).measurable.comp hQreal
      exact (hPow.const_mul c₄).mul hTreal
    have hDecR : Measurable[mX, borel ℝ]
        (fun x => if 1 ≤ R x then cᵣ * R x ^ (3 + 2 : ℝ) * (T x : ℝ) else 0) := by
      refine Measurable.ite (measurableSet_le measurable_const hRreal) ?_ measurable_const
      have hPow := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 + 2)).measurable.comp
        hRreal
      exact (hPow.const_mul cᵣ).mul hTreal
    have hBzero (x : X) : B x 0 = A x := (hB x).2
    simp only [forecastDecrease, curvatureL2, hBzero]
    exact (((hFreal.pow_const 2).sub (hFendreal.pow_const 2)).add hDecQ).add hDecR
  · exact isLeast_forecastIndex_internal S
      (forecast_covEnergy_lt_top_internal S (by linarith) (hA x) (hHc x))

end YangMillsGlobal

end
