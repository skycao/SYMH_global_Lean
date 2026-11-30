/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import YangMillsGlobal.Stochastic.CylindricalRestartKernelTerminalVariation

import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.FieldSimp
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.CylindricalKernelParametricFrom
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Joint continuity of the regularized restart windows -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Y}

/-- Construct a continuous Wiener version over the unit box for intervals
whose endpoints and regularized kernels vary with the parameter. -/
theorem exists_continuous_unitBox_varyingWindows
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W) (d : ℕ)
    {T : ℝ} (l u : (Fin d → unitInterval) → Icc (0 : ℝ) T)
    (hlu : ∀ x, (l x : ℝ) ≤ u x)
    (K : (Fin d → unitInterval) → ℝ → Torus2 → Y →L[ℝ] Y)
    (A₁ A₂ B D : ℝ≥0) (hl : LipschitzWith A₁ l) (hu : LipschitzWith A₂ u)
    (hSmooth : ∀ x, KernelSmoothOnPositiveTails (K x) ⟨u x, (u x).2.1⟩)
    (hB : ∀ x, ∀ s ∈ Ioc (0 : ℝ) (u x : ℝ), ∀ z, ‖K x s z‖ ≤ (B : ℝ))
    (hD : ∀ x y, ∀ s ∈ Ioc (max (l x : ℝ) (l y : ℝ)) (min (u x : ℝ) (u y : ℝ)),
      ∀ z, ‖K x s z - K y s z‖ ≤ (D : ℝ) * dist x y) :
    ∃ (V : (Fin d → unitInterval) × Ω → Y) (C : ℝ), 0 ≤ C ∧ Measurable V ∧
      (∀ ω, Continuous (fun x => V (x, ω))) ∧
      (∀ x, 0 < (l x : ℝ) →
        (fun ω => V (x, ω)) =ᵐ[P] fun ω => noisePathIntegral (W ω) (K x) (l x) (u x)) ∧
      (∀ x, (l x : ℝ) = 0 → 0 < (u x : ℝ) →
        ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) (K x) r (u x))
          (𝓝[>] (0 : ℝ)) (𝓝 (V (x, ω)))) ∧
      (∀ x, (u x : ℝ) = 0 → (fun ω => V (x, ω)) =ᵐ[P] 0) ∧
      ∀ p : ℝ, 2 ≤ p → ∀ x y,
        eLpNorm (fun ω => V (x, ω) - V (y, ω)) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * (C * dist x y ^ (1 / 2 : ℝ))) := by
  let l' (x : Fin d → unitInterval) : ℝ≥0 := ⟨l x, (l x).2.1⟩
  let u' (x : Fin d → unitInterval) : ℝ≥0 := ⟨u x, (u x).2.1⟩
  have hrows (x : Fin d → unitInterval) :=
    hW.exists_powerWindowIntegrationRows (K x) (l := l' x) (t := u' x)
      (NNReal.coe_le_coe.1 (hlu x)) (hSmooth x) (γ := 0) le_rfl (by norm_num) B
      (fun s hs z => by simpa only [neg_zero, Real.rpow_zero, mul_one] using hB x s hs z)
  choose F hF hPos hInit hZero using hrows
  have hDiam (x y : Fin d → unitInterval) : edist x y ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_one, edist_dist, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply (dist_pi_le_iff zero_le_one).2
    intro j
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith only [(x j).2.1, (y j).2.2], by linarith only [(x j).2.2, (y j).2.1]⟩
  obtain ⟨C, hc⟩ := exists_holderWith_cylindricalKernelRows_varyingWindows_of_power
    l u hlu K F A₁ A₂ B D 1 hl hu hDiam (γ := 0) le_rfl (by norm_num) hF
    (fun x s hs z => by
      simpa only [neg_zero, Real.rpow_zero, mul_one] using
        (hB x s ⟨(l x).2.1.trans_lt hs.1, hs.2⟩ z))
    (fun x y s hs z => by simpa only [neg_zero, Real.rpow_zero, mul_one] using hD x y s hs z)
  let H := Real.sqrt (Module.finrank ℝ Y) * (C : ℝ)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hRow (x y : Fin d → unitInterval) :
      Real.sqrt (∑ j, ‖F x j - F y j‖ ^ 2) ≤ H * dist x y ^ (1 / 2 : ℝ) := by
    have h := sqrt_sum_norm_sub_sq_le_of_holderWith F hc x y
    rw [sub_zero, Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    simpa only [H, mul_assoc] using h
  obtain ⟨V, hV, hCont, hVeq⟩ :=
    hW.exists_continuous_modification_unitBox_cylindricalVectorIntegral d F
      (show (0 : ℝ) < 1 / 2 by norm_num) hH hRow
  refine ⟨V, H, hH, hV, hCont, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hVeq x).trans (hPos x (NNReal.coe_lt_coe.1 hx))
  · intro x hx ht
    have h := hInit x (NNReal.eq hx) (NNReal.coe_lt_coe.1 ht)
    filter_upwards [h, hVeq x] with ω hs he
    rwa [he]
  · intro x hx
    exact (hVeq x).trans (hZero x (NNReal.eq hx))
  · intro p hp x y
    have he : (fun ω => V (x, ω) - V (y, ω)) =ᵐ[P]
        fun ω => hW.cylindricalVectorIntegral (F x) ω - hW.cylindricalVectorIntegral (F y) ω :=
      (hVeq x).sub (hVeq y)
    rw [eLpNorm_congr_ae he]
    exact hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound _ _ hp (hRow x y)

/-- The actual regulated restart kernel, extended by zero past its terminal time. -/
@[expose] noncomputable def restartZeroExtendedRegularizedKernel
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    (ρ : ℝ → ℝ) (ε b : ℝ) (x : Torus2)
    (s : ℝ) (y : Torus2) : Y →L[ℝ] Y :=
  if s < b then regularizedCovariantHeatKernel K ρ ε b x s y else 0

/-- The actual regularized restart kernel is smooth on positive source-time
tails, including where it is extended by zero through the terminal time. -/
theorem kernelSmoothOnPositiveTails_restartZeroExtendedRegularizedKernel
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε)
    {b : ℝ≥0} (hbT : (b : ℝ) ≤ T) (x : Torus2) :
    KernelSmoothOnPositiveTails (restartZeroExtendedRegularizedKernel K ρ ε b x) b := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let X := Fin 2 → ℝ
  let A : Set (ℝ × X) := Ioo 0 (b : ℝ) ×ˢ univ
  let B : Set (ℝ × X) := Ioi ((b : ℝ) - ε ^ 2) ×ˢ univ
  let J (z : ℝ × X) := restartZeroExtendedRegularizedKernel K ρ ε b (torusProj ξ)
    z.1 (torusProj z.2)
  have hCover : Ioi (0 : ℝ) ×ˢ (univ : Set X) ⊆ A ∪ B := by
    intro z hz
    by_cases h : z.1 < (b : ℝ)
    · exact Or.inl ⟨⟨hz.1, h⟩, mem_univ _⟩
    · exact Or.inr ⟨(sub_lt_self _ (sq_pos_of_pos hε)).trans_le (le_of_not_gt h), mem_univ _⟩
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) J A := by
    refine (contDiffOn_regularizedCovariantHeatKernel_source hK hρ ε hbT ξ).congr fun z hz => ?_
    exact ite_eq_left hz.1.2
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) J B := by
    refine (contDiffOn_const (c := (0 : Y →L[ℝ] Y))).congr fun z hz => ?_
    have hz₁ : (b : ℝ) - ε ^ 2 < z.1 := hz.1
    by_cases h : z.1 < (b : ℝ)
    · simp only [J, restartZeroExtendedRegularizedKernel, ite_eq_left h,
        regularizedCovariantHeatKernel]
      rw [deriv_rhoEps_eq_zero_of_mem_Icc hρ hε ⟨sub_nonneg.2 h.le, by linarith⟩, zero_smul]
    · exact ite_eq_right h
  intro r hr
  exact ⟨Ioi 0, isOpen_Ioi, fun _ hu => hr.1.trans_le hu.1,
    (hA.union_of_isOpen hB (isOpen_Ioo.prod isOpen_univ)
      (isOpen_Ioi.prod isOpen_univ)).mono hCover⟩

/-- Zero extension beyond the terminal time leaves the regularized path integral unchanged. -/
theorem noisePathIntegral_restartZeroExtendedRegularizedKernel
    (w : ℝ → TestDual Y) (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε r b : ℝ} (hε : 0 < ε) (hrb : r ≤ b)
    (x : Torus2) :
    noisePathIntegral w (restartZeroExtendedRegularizedKernel K ρ ε b x) r b =
      noisePathIntegral w (regularizedCovariantHeatKernel K ρ ε b x) r b := by
  let U := restartZeroExtendedRegularizedKernel K ρ ε b x
  let V := regularizedCovariantHeatKernel K ρ ε b x
  have h (s : ℝ) (hs : s ≤ b) : U s = V s := by
    funext y
    rcases hs.lt_or_eq with hlt | rfl
    · exact ite_eq_left hlt
    · simp only [U, V, restartZeroExtendedRegularizedKernel, lt_irrefl, ite_false,
        regularizedCovariantHeatKernel, sub_self, deriv_rhoEps_eq_zero_of_mem_Icc hρ hε
          (show (0 : ℝ) ∈ Icc 0 (ε ^ 2) from ⟨le_rfl, sq_nonneg _⟩), zero_smul]
  have hDeriv (s : ℝ) (hs : s ∈ Ioo r b) :
      (fun y => deriv (fun t => U t y) s) = fun y => deriv (fun t => V t y) s := by
    funext y
    have hn : ∀ᶠ t in 𝓝 s, t ∈ Iio b := isOpen_Iio.mem_nhds hs.2
    have hNear : (fun t => U t y) =ᶠ[𝓝 s] fun t => V t y :=
      hn.mono fun t ht => congrFun (h t ht.le) y
    exact hNear.deriv_eq
  change noisePathIntegral w U r b = noisePathIntegral w V r b
  unfold noisePathIntegral
  rw [h r hrb, h b le_rfl]
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le hrb fun s hs =>
    congrArg (pairKernel (w s)) (hDeriv s hs)

private theorem abs_unitInterval_coord_sub_le_dist {d : ℕ} (j : Fin d)
    (x y : Fin d → unitInterval) : |(x j : ℝ) - y j| ≤ dist x y := by
  rw [← Real.dist_eq]
  simpa only [Subtype.dist_eq] using dist_le_pi_dist x y j

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The actual regularized restart integral has a jointly continuous version in
the cutoff and terminal time. Its value on the initial face is the full right
limit at each fixed positive terminal time. -/
theorem IsCylindricalWiener.exists_continuous_regularizedRestart_jointWindow
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} (hW : IsCylindricalWiener 𝓕 P W)
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) (x : Torus2) :
    let A := {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ T}
    ∃ (Z : A × Ω → OneFormVal 𝔤) (C : ℝ), 0 ≤ C ∧ Measurable Z ∧
      (∀ ω, Continuous fun z => Z (z, ω)) ∧
      (∀ z : A, 0 < z.1.1 → (fun ω => Z (z, ω)) =ᵐ[P]
        fun ω => noisePathIntegral (W ω) (regularizedCovariantHeatKernel q ρ ε z.1.2 x)
          z.1.1 z.1.2) ∧
      (∀ z : A, z.1.1 = 0 → 0 < z.1.2 → ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral (W ω) (regularizedCovariantHeatKernel q ρ ε z.1.2 x)
          r z.1.2)
          (𝓝[>] (0 : ℝ)) (𝓝 (Z (z, ω)))) ∧
      (∀ z : A, z.1.2 = 0 → (fun ω => Z (z, ω)) =ᵐ[P] 0) ∧
      ∀ p : ℝ, 2 ≤ p → ∀ z z' : A,
        eLpNorm (fun ω => Z (z, ω) - Z (z', ω)) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * (C *
            (|z.1.1 - z'.1.1| + |z.1.2 - z'.1.2|) ^ (1 / 2 : ℝ))) := by
  intro A
  let U := Fin 2 → unitInterval
  let b (θ : U) : Icc (0 : ℝ) T :=
    ⟨T * (θ 1 : ℝ), mul_nonneg hT.le (θ 1).2.1, mul_le_of_le_one_right hT.le (θ 1).2.2⟩
  let r (θ : U) : Icc (0 : ℝ) T :=
    ⟨T * min (θ 0 : ℝ) (θ 1 : ℝ), mul_nonneg hT.le (le_min (θ 0).2.1 (θ 1).2.1),
      mul_le_of_le_one_right hT.le ((min_le_right _ _).trans (θ 1).2.2)⟩
  have hrb (θ : U) : (r θ : ℝ) ≤ b θ := mul_le_mul_of_nonneg_left (min_le_right _ _) hT.le
  have hbL : LipschitzWith T.toNNReal b := by
    refine LipschitzWith.of_dist_le_mul fun θ θ' => ?_
    rw [Subtype.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hT.le]
    change |T * (θ 1 : ℝ) - T * (θ' 1 : ℝ)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hT.le]
    exact mul_le_mul_of_nonneg_left (abs_unitInterval_coord_sub_le_dist 1 θ θ') hT.le
  have hrL : LipschitzWith T.toNNReal r := by
    refine LipschitzWith.of_dist_le_mul fun θ θ' => ?_
    rw [Subtype.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hT.le]
    change |T * min (θ 0 : ℝ) (θ 1 : ℝ) - T * min (θ' 0 : ℝ) (θ' 1 : ℝ)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hT.le]
    exact mul_le_mul_of_nonneg_left ((abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (abs_unitInterval_coord_sub_le_dist 0 θ θ')
        (abs_unitInterval_coord_sub_le_dist 1 θ θ'))) hT.le
  let K (θ : U) := restartZeroExtendedRegularizedKernel q ρ ε (b θ) x
  obtain ⟨C, D, hSize, hLip⟩ :=
    exists_regularizedCovariantHeatKernel_restart_terminal_bounds S hT hB hq hρ hε
  obtain ⟨F, H, hH, hF, hCont, hPos, hLim, hZero, hMom⟩ :=
    exists_continuous_unitBox_varyingWindows hW 2 r b hrb K T.toNNReal T.toNNReal C
      (D * T.toNNReal) hrL hbL
      (fun θ => kernelSmoothOnPositiveTails_restartZeroExtendedRegularizedKernel hq hρ hε
        (b := ⟨b θ, (b θ).2.1⟩) (b θ).2.2 x)
      (fun θ s hs y => hSize s hs.1 (b θ) (b θ).2 x y)
      (fun θ θ' s hs y => by
        have hs₀ : 0 < s := (r θ).2.1.trans_lt ((le_max_left _ _).trans_lt hs.1)
        have ht := (hLip s hs₀ x y).dist_le_mul (b θ : ℝ) (b θ).2 (b θ' : ℝ) (b θ').2
        rw [dist_eq_norm] at ht
        calc
          ‖K θ s y - K θ' s y‖ ≤ (D : ℝ) * dist (b θ : ℝ) (b θ' : ℝ) := ht
          _ ≤ _ := by
            rw [NNReal.coe_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (by simpa only [Subtype.dist_eq] using hbL.dist_le_mul θ θ') D.coe_nonneg)
  have hr0 (z : A) : (0 : ℝ) ≤ z.1.1 := z.2.1
  have hrT (z : A) : z.1.1 ≤ T := z.2.2.1.trans z.2.2.2
  have hb0 (z : A) : (0 : ℝ) ≤ z.1.2 := z.2.1.trans z.2.2.1
  let v₀ (z : A) : unitInterval :=
    ⟨z.1.1 / T, div_nonneg (hr0 z) hT.le,
      (div_le_iff₀ hT).2 (by simpa only [one_mul] using hrT z)⟩
  let v₁ (z : A) : unitInterval :=
    ⟨z.1.2 / T, div_nonneg (hb0 z) hT.le,
      (div_le_iff₀ hT).2 (by simpa only [one_mul] using z.2.2.2)⟩
  let θ (z : A) : U := ![v₀ z, v₁ z]
  have hθ : Continuous θ := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).div_const T) _
    · exact Continuous.subtype_mk
        ((continuous_snd.comp continuous_subtype_val).div_const T) _
  have hbθ (z : A) : (b (θ z) : ℝ) = z.1.2 := by
    change T * (z.1.2 / T) = z.1.2
    field_simp
  have hrθ (z : A) : (r (θ z) : ℝ) = z.1.1 := by
    change T * min (z.1.1 / T) (z.1.2 / T) = z.1.1
    rw [min_eq_left (div_le_div_of_nonneg_right z.2.2.1 hT.le)]
    field_simp
  let Z (a : A × Ω) := F (θ a.1, a.2)
  let J := H * (T⁻¹ ^ (1 / 2 : ℝ))
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  refine ⟨Z, J, hJ, hF.comp (hθ.measurable.comp measurable_fst |>.prodMk measurable_snd),
    fun ω => (hCont ω).comp hθ, ?_, ?_, ?_, ?_⟩
  · intro z hz
    filter_upwards [hPos (θ z) (by rwa [hrθ])] with ω hω
    change F (θ z, ω) = _
    simpa only [K, hrθ, hbθ, noisePathIntegral_restartZeroExtendedRegularizedKernel
      (W ω) q hρ hε z.2.2.1 x] using hω
  · intro z hz hpos
    filter_upwards [hLim (θ z) (by rwa [hrθ]) (by rwa [hbθ])] with ω hω
    simp only [K, hbθ] at hω
    refine hω.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with s hs
    exact noisePathIntegral_restartZeroExtendedRegularizedKernel (W ω) q hρ hε hs.2.le x
  · intro z hz
    exact hZero (θ z) (by rwa [hbθ])
  · intro p hp z z'
    have hdist : dist (θ z) (θ z') ≤ (|z.1.1 - z'.1.1| + |z.1.2 - z'.1.2|) * T⁻¹ := by
      apply (dist_pi_le_iff (by positivity)).2
      intro j
      rw [Subtype.dist_eq, Real.dist_eq]
      fin_cases j
      · change |z.1.1 / T - z'.1.1 / T| ≤ _
        rw [← sub_div, abs_div, abs_of_pos hT, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (abs_nonneg _)) (inv_nonneg.2 hT.le)
      · change |z.1.2 / T - z'.1.2 / T| ≤ _
        rw [← sub_div, abs_div, abs_of_pos hT, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (inv_nonneg.2 hT.le)
    refine (hMom p hp (θ z) (θ z')).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow := Real.rpow_le_rpow dist_nonneg hdist (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (by positivity) (inv_nonneg.2 hT.le)] at hpow
    calc
      _ ≤ Real.sqrt (p + 2) * (H *
          ((|z.1.1 - z'.1.1| + |z.1.2 - z'.1.2|) ^ (1 / 2 : ℝ) * T⁻¹ ^ (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hH) (Real.sqrt_nonneg _)
      _ = _ := by dsimp only [J]; ring

end YangMillsGlobal

end
