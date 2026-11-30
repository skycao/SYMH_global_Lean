/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalTestedTerminalGaussianIncrements

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import YangMillsGlobal.Stochastic.CylindricalKernelGaussianBounds
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase

/-! # Time endpoints of the flat-tested curvature lag band -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

/-- For fixed positive source time, the actual lag-localized kernel is
continuous in the terminal pair up to the closed time horizon. The lag
cutoff supplies a neighborhood of zero across the diagonal. -/
theorem continuous_lagLocalizedCovariantHeatKernel_terminalPair
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : Continuous χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε N : ℝ) {s : ℝ} (hs : 0 < s) (y : Torus2) :
    Continuous (fun p : Icc (0 : ℝ) T × Torus2 =>
      lagLocalizedCovariantHeatKernel K ρ χ ε N (p.1 : ℝ) p.2 s y) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let X := Fin 2 → ℝ
  let π : Icc (0 : ℝ) T × X → Icc (0 : ℝ) T × Torus2 := Prod.map id torusProj
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  let f (p : Icc (0 : ℝ) T × X) := lagLocalizedCovariantHeatKernel K ρ χ ε N
    (p.1 : ℝ) (torusProj p.2) s (torusProj η)
  have hTime : Continuous (fun p : Icc (0 : ℝ) T × X => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  let A : Set (Icc (0 : ℝ) T × X) := (fun p => (p.1 : ℝ)) ⁻¹' Ioi s
  let B : Set (Icc (0 : ℝ) T × X) :=
    (fun p => N ^ 2 * ((p.1 : ℝ) - s)) ⁻¹' Iio (1 / 16)
  have hLag := hTime.sub (continuous_const (y := s))
  have hScaled := hLag.const_mul (N ^ 2)
  have hOpenA : IsOpen A := isOpen_Ioi.preimage hTime
  have hOpenB : IsOpen B := isOpen_Iio.preimage hScaled
  let g (p : Icc (0 : ℝ) T × X) : ℝ × X × ℝ × X := (s, η, (p.1 : ℝ), p.2)
  have hg : Continuous g :=
    continuous_const.prodMk (continuous_const.prodMk (hTime.prodMk continuous_snd))
  have hRaw := hK.1.continuousOn.comp (s := A) hg.continuousOn
    (fun p (hp : s < (p.1 : ℝ)) => ⟨hs, hp, p.1.2.2⟩)
  have hρc : Continuous (rhoEps ρ ε) := (hρ.1.comp (contDiff_const.mul contDiff_id)).continuous
  have hA : ContinuousOn f A :=
    (((hρc.comp hLag).mul (hχ.comp hScaled)).continuousOn.smul hRaw)
  have hB : ContinuousOn f B := by
    have hZero : ContinuousOn (fun _ : Icc (0 : ℝ) T × X => (0 : Y →L[ℝ] Y)) B :=
      continuousOn_const
    refine hZero.congr fun p hp => ?_
    have hp' : N ^ 2 * ((p.1 : ℝ) - s) < 1 / 16 := hp
    exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N _ _ _ _
      (fun h => (not_le_of_gt hp') h.1)
  apply hπ.continuous_comp_iff.mp
  refine continuousOn_univ.1 ((hA.union_of_isOpen hB hOpenA hOpenB).mono fun p _ => ?_)
  by_cases hp : s < (p.1 : ℝ)
  · exact Or.inl hp
  · right
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) (sub_nonpos.2 (le_of_not_gt hp))).trans_lt
      (by norm_num)

/-- The spatially tested row is continuous in closed terminal time at each
fixed noise index. The time window is held fixed throughout. -/
theorem continuous_cylindricalTimeWindow_tested_lagLocalized_terminal
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : Continuous χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε N : ℝ) (H : ℝ≥0) (φ : C(Torus2, Y)) (z : ℝ × Torus2) :
    Continuous (fun t : Icc (0 : ℝ) T => cylindricalTimeWindow H (fun p => ∫ x : Torus2,
      (lagLocalizedCovariantHeatKernel K ρ χ ε N (t : ℝ) x p.1 p.2).adjoint (φ x)) z) := by
  by_cases hz : z.1 ∈ Ioc (0 : ℝ) (H : ℝ)
  · have hRow := continuous_lagLocalizedCovariantHeatKernel_terminalPair
      hK hρ hχ hSupp ε N hz.1 z.2
    let F (t : Icc (0 : ℝ) T) (x : Torus2) :=
      (lagLocalizedCovariantHeatKernel K ρ χ ε N (t : ℝ) x z.1 z.2).adjoint (φ x)
    have h : Continuous (Function.uncurry F) :=
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Y) (F := Y)).continuous.comp
        hRow).clm_apply (φ.continuous.comp continuous_snd)
    have hInt := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (s := univ) (f := F) h isCompact_univ
    simpa only [F, cylindricalTimeWindow, indicator_of_mem
      (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hz), setIntegral_univ] using hInt
  · simpa only [cylindricalTimeWindow, indicator_of_notMem
      (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hz)] using
      (continuous_const : Continuous (fun _ : Icc (0 : ℝ) T => (0 : Y)))

private theorem norm_sub_coe_cylindricalIntervalClosure {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (u v : cylindricalIntervalClosure Y) :
    ‖(u : Lp Y 2 (volume : Measure (ℝ × Torus2))) - (v : Lp Y 2 volume)‖ = ‖u - v‖ := by
  rw [← Submodule.coe_sub, Submodule.norm_coe]

/-- The interior closure vectors have an \(L^2\) limit along any sequence
approaching the terminal time. A subsequence identifies that limit with
the actual pointwise row. -/
theorem exists_tendsto_cylindricalIntervalClosure_of_pointwise_continuous
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {T C : ℝ} (hC : 0 ≤ C)
    {F : ℝ → cylindricalIntervalClosure Y} {R : ℝ → ℝ × Torus2 → Y}
    (hFR : ∀ u ∈ Ioo 0 T,
      (F u : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] R u)
    (hcont : ∀ z : ℝ × Torus2, ContinuousOn (fun u => R u z) (Icc 0 T))
    (hB : ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, ‖F b - F a‖ ≤ C * |b - a|)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Ioo 0 T) (htT : Tendsto t atTop (𝓝 T)) :
    ∃ G : cylindricalIntervalClosure Y,
      Tendsto (fun n => F (t n)) atTop (𝓝 G) ∧
        (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] R T := by
  let g (n : ℕ) : Lp Y 2 (volume : Measure (ℝ × Torus2)) := F (t n)
  have hC₁ : 0 < C + 1 := add_pos_of_nonneg_of_pos hC one_pos
  have hCauchy : CauchySeq g := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.1 htT.cauchySeq (ε / (C + 1)) (div_pos hε hC₁)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hd : |t i - t j| < ε / (C + 1) := by
      rw [← Real.dist_eq]
      exact hN i hi j hj
    calc
      dist (g i) (g j) = ‖F (t i) - F (t j)‖ := by
        rw [dist_eq_norm]
        exact norm_sub_coe_cylindricalIntervalClosure _ _
      _ ≤ C * |t i - t j| := hB _ (ht j) _ (ht i)
      _ ≤ (C + 1) * |t i - t j| :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hd hC₁
      _ = ε := by field_simp
  have hComplete : IsComplete (cylindricalIntervalClosure Y :
      Set (Lp Y 2 (volume : Measure (ℝ × Torus2)))) :=
    (Submodule.isClosed_topologicalClosure (cylindricalIntervalSteps Y)).isComplete
  obtain ⟨G, hG, hLim⟩ :=
    cauchySeq_tendsto_of_isComplete hComplete (fun n => (F (t n)).2) hCauchy
  refine ⟨⟨G, hG⟩, tendsto_subtype_rng.2 hLim, ?_⟩
  obtain ⟨k, hk, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hLim).exists_seq_tendsto_ae
  have hRep : ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)), ∀ n, g n z = R (t n) z :=
    ae_all_iff.2 (fun n => hFR (t n) (ht n))
  have ht₀ : 0 ≤ T := ((ht 0).1.trans (ht 0).2).le
  filter_upwards [hae, hRep] with z hz hRepz
  have h₁ : Tendsto (fun i => R (t (k i)) z) atTop (𝓝 (G z)) :=
    hz.congr (fun i => hRepz (k i))
  have htk : Tendsto (t ∘ k) atTop (𝓝[Icc 0 T] T) :=
    tendsto_nhdsWithin_iff.2 ⟨htT.comp hk.tendsto_atTop,
      Eventually.of_forall (fun i => Ioo_subset_Icc_self (ht (k i)))⟩
  have h₂ : Tendsto (fun i => R (t (k i)) z) atTop (𝓝 (R T z)) :=
    (hcont z T ⟨ht₀, le_rfl⟩).tendsto.comp htk
  exact tendsto_nhds_unique h₁ h₂

private theorem norm_sub_le_of_sequence_bound {Y : Type*} [NormedAddCommGroup Y]
    {u : ℕ → Y} {G : Y} (v : Y) (hLim : Tendsto u atTop (𝓝 G))
    {m : ℕ → ℝ} {b : ℝ} (hLimM : Tendsto m atTop (𝓝 b))
    (hB : ∀ n, ‖u n - v‖ ≤ m n) : ‖G - v‖ ≤ b :=
  le_of_tendsto_of_tendsto' (hLim.sub_const v).norm hLimM hB

/-- The same closure estimate holds on the closed interval, with the
terminal vector representing the actual row. -/
theorem exists_cylindricalIntervalClosure_extension_Icc
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {T c m : ℝ} (hT : 0 < T) (hc : 0 ≤ c) (hm : 0 ≤ m)
    {F : ℝ → cylindricalIntervalClosure Y} {R : ℝ → ℝ × Torus2 → Y}
    (hFR : ∀ u ∈ Ico 0 T,
      (F u : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] R u)
    (hcont : ∀ z : ℝ × Torus2, ContinuousOn (fun u => R u z) (Icc 0 T))
    (hB : ∀ a ∈ Ico 0 T, ∀ b ∈ Ico 0 T, ‖F b - F a‖ ≤ c * min 1 (m * |b - a|)) :
    ∃ G : ℝ → cylindricalIntervalClosure Y,
      (∀ u ∈ Icc 0 T, (G u : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] R u) ∧
      ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, ‖G b - G a‖ ≤ c * min 1 (m * |b - a|) := by
  let t (n : ℕ) := T * (1 - 1 / ((n : ℝ) + 2))
  have ht (n : ℕ) : t n ∈ Ioo 0 T := by
    have hden : 1 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).2 hden
    exact ⟨mul_pos hT (sub_pos.2 hlt), mul_lt_of_lt_one_right hT (by linarith)⟩
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).2 tendsto_id
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hshift
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
      using h
  have htT : Tendsto t atTop (𝓝 T) := by
    simpa only [t, sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul T
  have hFR' (a : ℝ) (ha : a ∈ Ioo 0 T) :
      (F a : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] R a := hFR a ⟨ha.1.le, ha.2⟩
  have hLip (a : ℝ) (ha : a ∈ Ioo 0 T) (b : ℝ) (hb : b ∈ Ioo 0 T) :
      ‖F b - F a‖ ≤ (c * m) * |b - a| := by
    calc
      _ ≤ c * min 1 (m * |b - a|) := hB a ⟨ha.1.le, ha.2⟩ b ⟨hb.1.le, hb.2⟩
      _ ≤ c * (m * |b - a|) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc
      _ = _ := by ring
  obtain ⟨G, hG, hGR⟩ :=
    exists_tendsto_cylindricalIntervalClosure_of_pointwise_continuous
      (mul_nonneg hc hm) hFR' hcont hLip ht htT
  have hEnd (a : ℝ) (ha : a ∈ Ico 0 T) : ‖G - F a‖ ≤ c * min 1 (m * |T - a|) := by
    have hR : Tendsto (fun n => c * min 1 (m * |t n - a|)) atTop
        (𝓝 (c * min 1 (m * |T - a|))) :=
      (tendsto_const_nhds.min ((htT.sub_const a).abs.const_mul m)).const_mul c
    exact norm_sub_le_of_sequence_bound (F a) hG hR
      (fun n => hB a ha (t n) ⟨(ht n).1.le, (ht n).2⟩)
  let G' (u : ℝ) := if u = T then G else F u
  have hGT : G' T = G := by simp [G']
  have hGI {u : ℝ} (hu : u < T) : G' u = F u := by simp [G', hu.ne]
  refine ⟨G', ?_, ?_⟩
  · intro u hu
    rcases hu.2.eq_or_lt with h | h
    · subst u
      rw [hGT]
      exact hGR
    · rw [hGI h]
      exact hFR u ⟨hu.1, h⟩
  · intro a ha b hb
    rcases ha.2.eq_or_lt with haT | haT <;> rcases hb.2.eq_or_lt with hbT | hbT
    · subst a
      subst b
      simp
    · subst a
      rw [hGT, hGI hbT, norm_sub_rev, abs_sub_comm]
      exact hEnd b ⟨hb.1, hbT⟩
    · subst b
      rw [hGI haT, hGT]
      exact hEnd a ⟨ha.1, haT⟩
    · rw [hGI haT, hGI hbT]
      exact hB a ⟨ha.1, haT⟩ b ⟨hb.1, hbT⟩

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- Internal (TeX L11564–11572). The time increment bound for the actual
flat-tested lag band on the original Wiener process extends from `(0, T)` to
`[0, T)`: the band vanishes near time `0`, so the zero row at `0` is the actual
representative. -/
theorem exists_norm_sub_and_eLpNorm_sub_tested_terminal_lagLocalizedCurvature_le_Ico
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N r : ℝ} {H : ℝ≥0}, 0 < ε → 0 < N → T ≤ (H : ℝ) →
          ∀ (hr : 0 < r), r ≤ 1 → ∀ (x₀ : Torus2) (v : OneFormVal 𝔤)
            (hW : IsCylindricalWiener 𝓕 P W),
            let R (u : ℝ) := cylindricalTimeWindow H (fun z => ∫ x : Torus2,
              (lagLocalizedCovariantHeatKernel q ρ χ ε N u x z.1 z.2).adjoint
                (torusHeatSmoothingTest hr x₀ v x))
            let μ : Measure (ℝ × Torus2) := volume
            ∃ F : ℝ → cylindricalIntervalClosure (OneFormVal 𝔤),
              (∀ u ∈ Ico 0 T, (F u : Lp (OneFormVal 𝔤) 2 μ) =ᵐ[μ] R u) ∧
              ∀ a ∈ Ico 0 T, ∀ b ∈ Ico 0 T,
                let D := C * M.toReal * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖ *
                  min 1 (N ^ 2 * |b - a|)
                ‖F b - F a‖ ≤ D ∧
                ∀ p : ℝ, 2 ≤ p →
                  eLpNorm (fun ω => hW.cylindricalIntegration (F b) ω -
                    hW.cylindricalIntegration (F a) ω) (ENNReal.ofReal p) P ≤
                    ENNReal.ofReal (Real.sqrt (p + 2) * D) := by
  filter_upwards [exists_norm_sub_and_eLpNorm_sub_tested_terminal_lagLocalizedCurvature_le
    (P := P) (W := W) S] with C₀ h
  obtain ⟨hC₀, h⟩ := h
  refine ⟨hC₀, ?_⟩
  intro χ hχ hχ01 hSupp
  obtain ⟨C, hC, h⟩ := h hχ hχ01 hSupp
  refine ⟨C, hC, ?_⟩
  intro κ T A₀ B hI hκ hT q hq M
  obtain ⟨hM, h⟩ := h hI hκ hT hq
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N r H hε hN hH hr hr₁ x₀ v hW R μ
  obtain ⟨F, hF, hF2⟩ := h hρ hε hN hH hr hr₁ x₀ v hW
  let c : ℝ := C * M.toReal * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖
  have hσ : 0 ≤ min 1 (N * Real.sqrt r)⁻¹ :=
    le_min zero_le_one (inv_nonneg.2 (mul_nonneg hN.le (Real.sqrt_nonneg r)))
  have hc : 0 ≤ c :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le ENNReal.toReal_nonneg) hσ) (norm_nonneg _)
  let F' : ℝ → cylindricalIntervalClosure (OneFormVal 𝔤) := fun u => if u = 0 then 0 else F u
  have hF'0 : F' 0 = 0 := by simp [F']
  have hF'pos {u : ℝ} (hu : 0 < u) : F' u = F u := by simp [F', hu.ne']
  -- The window of the band vanishes at any time `a` with `N² a < 1/16`.
  have hRzero : ∀ a : ℝ, N ^ 2 * a < 1 / 16 → ∀ z, R a z = 0 := by
    intro a hsmall z
    simp only [R]
    unfold cylindricalTimeWindow
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) (H : ℝ)
    · have hOut : N ^ 2 * (a - z.1) ∉ Icc (1 / 16 : ℝ) 16 := fun hmem =>
        absurd hmem.1 (not_le.2 (lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left (sub_le_self _ hz.1.le) (sq_nonneg N)) hsmall))
      rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hz)]
      simp only [lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N a _ _ _ hOut,
        map_zero, zero_apply, integral_zero]
    · exact indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hz) _
  have hZero {a : ℝ} (ha : a ∈ Ioo 0 T) (hsmall : N ^ 2 * a < 1 / 16) : F a = 0 := by
    have h0 : ((F a : cylindricalIntervalClosure (OneFormVal 𝔤)) :
        Lp (OneFormVal 𝔤) 2 μ) = 0 :=
      Lp.ext (((hF a ha).trans (Eventually.of_forall (hRzero a hsmall))).trans
        (Lp.coeFn_zero _ _ _).symm)
    exact Subtype.ext h0
  -- Increment from the zero row at time `0` to an interior time.
  have hcore : ∀ b ∈ Ioo 0 T, ‖F' b - F' 0‖ ≤ c * min 1 (N ^ 2 * |b - 0|) ∧
      ∀ p : ℝ, 2 ≤ p →
        eLpNorm (fun ω => hW.cylindricalIntegration (F' b) ω -
          hW.cylindricalIntegration (F' 0) ω) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * (c * min 1 (N ^ 2 * |b - 0|))) := by
    intro b hb
    have hN2 : 0 < N ^ 2 := by positivity
    let a₀ : ℝ := min b (1 / (16 * N ^ 2)) / 2
    have hpos : 0 < min b (1 / (16 * N ^ 2)) := lt_min hb.1 (by positivity)
    have ha₀pos : 0 < a₀ := by positivity
    have ha₀b : a₀ < b := lt_of_lt_of_le (half_lt_self hpos) (min_le_left _ _)
    have ha₀small : N ^ 2 * a₀ < 1 / 16 := by
      have h1 : a₀ < 1 / (16 * N ^ 2) :=
        lt_of_lt_of_le (half_lt_self hpos) (min_le_right _ _)
      calc N ^ 2 * a₀ < N ^ 2 * (1 / (16 * N ^ 2)) := mul_lt_mul_of_pos_left h1 hN2
        _ = 1 / 16 := by field_simp
    have ha₀ : a₀ ∈ Ioo 0 T := ⟨ha₀pos, ha₀b.trans hb.2⟩
    have hFa₀ : F a₀ = 0 := hZero ha₀ ha₀small
    obtain ⟨hn, he⟩ := hF2 a₀ ha₀ b hb
    have hmono : min 1 (N ^ 2 * |b - a₀|) ≤ min 1 (N ^ 2 * |b - 0|) := by
      refine min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_ hN2.le)
      rw [abs_of_pos (sub_pos.2 ha₀b), sub_zero, abs_of_pos hb.1]
      linarith
    have hFb : F' b = F b := hF'pos hb.1
    have hSub : F' b - F' 0 = F b - F a₀ := by rw [hFb, hF'0, hFa₀]
    have hEq : (fun ω => hW.cylindricalIntegration (F' b) ω -
          hW.cylindricalIntegration (F' 0) ω) =
        (fun ω => hW.cylindricalIntegration (F b) ω - hW.cylindricalIntegration (F a₀) ω) := by
      rw [hFb, hF'0, hFa₀]
    refine ⟨?_, fun p hp => ?_⟩
    · rw [hSub]
      exact hn.trans (mul_le_mul_of_nonneg_left hmono hc)
    · rw [hEq]
      exact (he p hp).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hc) (Real.sqrt_nonneg _)))
  refine ⟨F', ?_, ?_⟩
  · intro u hu
    rcases hu.1.eq_or_lt with h0 | hpos
    · subst h0
      rw [hF'0]
      exact (Lp.coeFn_zero _ _ _).trans
        (Eventually.of_forall fun z => (hRzero 0 (by norm_num) z).symm)
    · rw [hF'pos hpos]
      exact hF u ⟨hpos, hu.2⟩
  · intro a ha b hb D
    rcases ha.1.eq_or_lt with ha0 | hapos <;> rcases hb.1.eq_or_lt with hb0 | hbpos
    · subst ha0
      subst hb0
      have hD : 0 ≤ D := mul_nonneg hc (le_min zero_le_one (by positivity))
      refine ⟨by simpa using hD, fun p hp => ?_⟩
      simp
    · subst ha0
      exact hcore b ⟨hbpos, hb.2⟩
    · subst hb0
      obtain ⟨h1, h2⟩ := hcore a ⟨hapos, ha.2⟩
      have hD : D = c * min 1 (N ^ 2 * |a - 0|) := by
        dsimp only [D, c]
        rw [abs_sub_comm 0 a]
      refine ⟨?_, fun p hp => ?_⟩
      · rw [norm_sub_rev, hD]
        exact h1
      · let f : Ω → ℝ := fun ω => hW.cylindricalIntegration (F' 0) ω
        let g : Ω → ℝ := fun ω => hW.cylindricalIntegration (F' a) ω
        change eLpNorm (f - g) (ENNReal.ofReal p) P ≤ _
        rw [eLpNorm_sub_comm, hD]
        exact h2 p hp
    · rw [hF'pos hapos, hF'pos hbpos]
      exact hF2 a ⟨hapos, ha.2⟩ b ⟨hbpos, hb.2⟩

/-- On the entire closed terminal interval of a positive slab, the actual
flat-tested lag band on the original Wiener space has the same Gaussian
increment bound, including the row at `T`. TeX L11564–11572. -/
theorem exists_norm_sub_and_eLpNorm_sub_tested_terminal_lagLocalizedCurvature_le_Icc
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → 0 < T → T ≤ 1 →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N r : ℝ} {H : ℝ≥0}, 0 < ε → 0 < N → T ≤ (H : ℝ) →
          ∀ (hr : 0 < r), r ≤ 1 → ∀ (x₀ : Torus2) (v : OneFormVal 𝔤)
            (hW : IsCylindricalWiener 𝓕 P W),
            let R (u : ℝ) := cylindricalTimeWindow H (fun z => ∫ x : Torus2,
              (lagLocalizedCovariantHeatKernel q ρ χ ε N u x z.1 z.2).adjoint
                (torusHeatSmoothingTest hr x₀ v x))
            let μ : Measure (ℝ × Torus2) := volume
            ∃ F : ℝ → cylindricalIntervalClosure (OneFormVal 𝔤),
              (∀ u ∈ Icc 0 T, (F u : Lp (OneFormVal 𝔤) 2 μ) =ᵐ[μ] R u) ∧
              ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T,
                let D := C * M.toReal * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖ *
                  min 1 (N ^ 2 * |b - a|)
                ‖F b - F a‖ ≤ D ∧
                ∀ p : ℝ, 2 ≤ p →
                  eLpNorm (fun ω => hW.cylindricalIntegration (F b) ω -
                    hW.cylindricalIntegration (F a) ω) (ENNReal.ofReal p) P ≤
                    ENNReal.ofReal (Real.sqrt (p + 2) * D) := by
  filter_upwards [exists_norm_sub_and_eLpNorm_sub_tested_terminal_lagLocalizedCurvature_le_Ico
    (P := P) (W := W) S] with C₀ h
  obtain ⟨hC₀, h⟩ := h
  refine ⟨hC₀, ?_⟩
  intro χ hχ hχ01 hSupp
  obtain ⟨C, hC, h⟩ := h hχ hχ01 hSupp
  refine ⟨C, hC, ?_⟩
  intro κ T A₀ B hI hκ hT₀ hT₁ q hq M
  obtain ⟨hM, h⟩ := h hI hκ hT₁ hq
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N r H hε hN hH hr hr₁ x₀ v hW R μ
  obtain ⟨F, hF, hF2⟩ := h hρ hε hN hH hr hr₁ x₀ v hW
  let : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
  have hK : IsFundamentalSolOn (fun t => covLapCurv S S.bracket (B t)) T q := hq
  have hRow (z : ℝ × Torus2) : ContinuousOn (fun u => R u z) (Icc 0 T) :=
    continuousOn_iff_continuous_domRestrict.2
      (continuous_cylindricalTimeWindow_tested_lagLocalized_terminal
        hK hρ hχ.continuous hSupp ε N H (torusHeatSmoothingTest hr x₀ v) z)
  have hσ : 0 ≤ min 1 (N * Real.sqrt r)⁻¹ :=
    le_min zero_le_one (inv_nonneg.2 (mul_nonneg hN.le (Real.sqrt_nonneg r)))
  have hC' : 0 ≤ C * M.toReal * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le ENNReal.toReal_nonneg) hσ) (norm_nonneg _)
  obtain ⟨G, hG, hG2⟩ := exists_cylindricalIntervalClosure_extension_Icc
    hT₀ hC' (sq_nonneg N) hF hRow (fun a ha b hb => (hF2 a ha b hb).1)
  refine ⟨G, hG, fun a ha b hb => ?_⟩
  intro D
  have hB : ‖G b - G a‖ ≤ D := hG2 a ha b hb
  refine ⟨hB, fun p hp => ?_⟩
  exact (hW.eLpNorm_sub_cylindricalIntegration_le_sqrt_add_two (G b) (G a) hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)))

end YangMillsGlobal

end
