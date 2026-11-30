/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm
public import YangMillsGlobal.Stochastic.CurvatureBandTensorWick
public import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Hölder moments of time primitives of Wick fields -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace YangMillsGlobal

private theorem eLpNorm_sub_le_of_dense_time
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {T γ : ℝ} {D : Set ℝ} (hD : closure D = Icc 0 T)
    (hγ : 0 ≤ γ) {r C : ℝ≥0∞} (hC : C ≠ ∞) {F : ℝ → Torus2 → E}
    (hM : ∀ t, Measurable (F t))
    (hF : ∀ᵐ x ∂(volume : Measure Torus2), ContinuousOn (fun t => F t x) (Icc 0 T))
    (hB : ∀ s ∈ D, ∀ t ∈ D, eLpNorm (fun x => F t x - F s x) r volume ≤
      C * ENNReal.ofReal (|t - s| ^ γ))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    eLpNorm (fun x => F t x - F s x) r volume ≤ C * ENNReal.ofReal (|t - s| ^ γ) := by
  have hsub : D ⊆ Icc 0 T := hD ▸ subset_closure
  rw [← hD] at hs ht
  obtain ⟨a, ha, hal⟩ := mem_closure_iff_seq_limit.1 hs
  obtain ⟨b, hb, hbl⟩ := mem_closure_iff_seq_limit.1 ht
  have has : Tendsto a atTop (𝓝[Icc 0 T] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hal, .of_forall fun n => hsub (ha n)⟩
  have hbt : Tendsto b atTop (𝓝[Icc 0 T] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hbl, .of_forall fun n => hsub (hb n)⟩
  have hLim : ∀ᵐ x ∂(volume : Measure Torus2),
      Tendsto (fun n => F (b n) x - F (a n) x) atTop (𝓝 (F t x - F s x)) := by
    filter_upwards [hF] with x hx
    have hsI : s ∈ Icc 0 T := hD ▸ hs
    have htI : t ∈ Icc 0 T := hD ▸ ht
    exact ((hx t htI).tendsto.comp hbt).sub ((hx s hsI).tendsto.comp has)
  have hle := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := r)
    (fun n => ((hM (b n)).sub (hM (a n))).aestronglyMeasurable)
    (fun x => F t x - F s x) ((hM t).sub (hM s)).aestronglyMeasurable hLim
  have hReal : Tendsto (fun n => |b n - a n| ^ γ) atTop (𝓝 (|t - s| ^ γ)) :=
    (Real.continuous_rpow_const hγ).continuousAt.tendsto.comp ((hbl.sub hal).abs)
  have hLimit : Tendsto (fun n => C * ENNReal.ofReal (|b n - a n| ^ γ)) atTop
      (𝓝 (C * ENNReal.ofReal (|t - s| ^ γ))) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hReal) (Or.inr hC)
  exact hle.trans ((liminf_le_liminf (.of_forall fun n =>
    hB (a n) (ha n) (b n) (hb n))).trans_eq hLimit.liminf_eq)


private theorem timeHolderLrENorm_eq_of_dense_time
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {T γ : ℝ} {D : Set ℝ} (hD : closure D = Icc 0 T)
    (hγ : 0 ≤ γ) {r : ℝ≥0∞} {F : ℝ → Torus2 → E}
    (hM : ∀ t, Measurable (F t))
    (hF : ∀ᵐ x ∂(volume : Measure Torus2), ContinuousOn (fun t => F t x) (Icc 0 T)) :
    timeHolderLrENorm T γ r F =
      (⨆ t : D, eLpNorm (F t.1) r volume) +
        ⨆ s : D, ⨆ t : D, if s.1 < t.1 then
          eLpNorm (F t.1 - F s.1) r volume / ENNReal.ofReal ((t.1 - s.1) ^ γ) else 0 := by
  classical
  have hsub : D ⊆ Icc 0 T := hD ▸ subset_closure
  let A := ⨆ t : D, eLpNorm (F t.1) r volume
  let B := ⨆ s : D, ⨆ t : D, if s.1 < t.1 then
    eLpNorm (F t.1 - F s.1) r volume / ENNReal.ofReal ((t.1 - s.1) ^ γ) else 0
  have hA : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (F t) r volume) = A := by
    apply le_antisymm
    · apply iSup_le
      intro t
      apply iSup_le
      intro ht
      have ht' : t ∈ closure D := hD.symm ▸ ht
      obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.1 ht'
      have hWithin : Tendsto u atTop (𝓝[Icc 0 T] t) :=
        tendsto_nhdsWithin_iff.mpr ⟨hul, .of_forall fun n => hsub (hu n)⟩
      have hLim : ∀ᵐ x ∂(volume : Measure Torus2), Tendsto (fun n => F (u n) x) atTop (𝓝 (F t x)) :=
        hF.mono fun x hx => (hx t ht).tendsto.comp hWithin
      have hle := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := r)
        (fun n => (hM (u n)).aestronglyMeasurable) (F t) (hM t).aestronglyMeasurable hLim
      exact hle.trans ((liminf_le_liminf (.of_forall fun n =>
        le_iSup (fun z : D => eLpNorm (F z.1) r volume) ⟨u n, hu n⟩)).trans_eq (liminf_const A))
    · refine iSup_le fun t => ?_
      exact le_iSup_of_le t.1 (le_iSup_of_le (hsub t.2) le_rfl)
  have hB : (⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
      eLpNorm (F t - F s) r volume / ENNReal.ofReal ((t - s) ^ γ)) = B := by
    apply le_antisymm
    · by_cases htop : B = ∞
      · simp [htop]
      have hDense (s t : ℝ) (hs : s ∈ D) (ht : t ∈ D) (hst : s < t) :
          eLpNorm (fun x => F t x - F s x) r volume ≤ B * ENNReal.ofReal (|t - s| ^ γ) := by
        have harg : 0 < ENNReal.ofReal ((t - s) ^ γ) :=
          ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hst) _)
        have hq : (if s < t then
            eLpNorm (F t - F s) r volume / ENNReal.ofReal ((t - s) ^ γ) else 0) ≤ B := by
          let f (a b : D) := if a.1 < b.1 then
              eLpNorm (F b.1 - F a.1) r volume / ENNReal.ofReal ((b.1 - a.1) ^ γ) else 0
          exact (le_iSup (f ⟨s, hs⟩) ⟨t, ht⟩).trans (le_iSup (fun a => ⨆ b, f a b) ⟨s, hs⟩)
        rw [ite_eq_left hst] at hq
        rw [abs_of_pos (sub_pos.mpr hst)]
        exact (ENNReal.div_le_iff_le_mul (Or.inl harg.ne') (Or.inl ENNReal.ofReal_ne_top)).mp hq
      have hAll : ∀ s ∈ D, ∀ t ∈ D, eLpNorm (fun x => F t x - F s x) r volume ≤
          B * ENNReal.ofReal (|t - s| ^ γ) := by
        intro s hs t ht
        rcases lt_trichotomy s t with hst | he | hts
        · exact hDense s t hs ht hst
        · subst t
          simp
        · have heq : (fun x => F t x - F s x) = -(fun x => F s x - F t x) :=
            funext fun x => (neg_sub (F s x) (F t x)).symm
          rw [heq, eLpNorm_neg, abs_sub_comm]
          exact hDense t s ht hs hts
      refine iSup_le fun s => iSup_le fun hs => iSup_le fun t => iSup_le fun ht => ?_
      have htI : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
      have hle := eLpNorm_sub_le_of_dense_time hD hγ htop hM hF hAll hs htI
      have harg : 0 < ENNReal.ofReal ((t - s) ^ γ) :=
        ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _)
      apply (ENNReal.div_le_iff_le_mul (Or.inl harg.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
      change eLpNorm (fun x => F t x - F s x) r volume ≤ _
      simpa only [abs_of_pos (sub_pos.mpr ht.1)] using hle
    · refine iSup_le fun s => iSup_le fun t => ?_
      by_cases hst : s.1 < t.1
      · rw [ite_eq_left hst]
        exact le_iSup_of_le s.1 (le_iSup_of_le (hsub s.2)
          (le_iSup_of_le t.1 (le_iSup_of_le ⟨hst, (hsub t.2).2⟩ le_rfl)))
      · rw [ite_eq_right hst]
        exact zero_le
  rw [timeHolderLrENorm, hA, hB]

private theorem ae_primitive_continuousOn_of_jointly_measurable
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ} (hT : 0 ≤ T) {Q : ℝ → Torus2 → Ω → E}
    (hQ : Measurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2))
    (hInt : ∀ x : Torus2, ∀ᵐ ω ∂P, IntervalIntegrable (fun t => Q t x ω) volume 0 T) :
    ∀ᵐ ω ∂P,
      AEStronglyMeasurable (fun z : ℝ × Torus2 => Q z.1 z.2 ω)
        ((volume.restrict (Ioc 0 T)).prod volume) ∧
      ∀ᵐ x ∂(volume : Measure Torus2),
        IntegrableOn (fun t => Q t x ω) (Ioc 0 T) ∧
        ContinuousOn (fun t => ∫ s in 0..t, Q s x ω) (Icc 0 T) := by
  let η : Measure ℝ := volume.restrict (Ioc 0 T)
  have hF : Measurable (fun z : (Torus2 × Ω) × ℝ => Q z.2 z.1.1 z.1.2) :=
    hQ.comp ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst))
  have hLin : Measurable (fun z : Torus2 × Ω => ∫⁻ t, ‖Q t z.1 z.2‖ₑ ∂η) :=
    hF.enorm.lintegral_prod_right'
  have hSection (z : Torus2 × Ω) : Measurable (fun t => Q t z.1 z.2) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hMeas : MeasurableSet {z : Torus2 × Ω | Integrable (fun t => Q t z.1 z.2) η} := by
    have hEq : {z : Torus2 × Ω | Integrable (fun t => Q t z.1 z.2) η} =
        {z : Torus2 × Ω | (∫⁻ t, ‖Q t z.1 z.2‖ₑ ∂η) < ⊤} := by
      ext z
      constructor
      · intro hz
        exact hasFiniteIntegral_iff_enorm.mp hz.2
      · intro hz
        exact ⟨(hSection z).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr hz⟩
    rw [hEq]
    exact measurableSet_lt hLin measurable_const
  have hSec : ∀ᵐ x : Torus2 ∂volume, ∀ᵐ ω ∂P, Integrable (fun t => Q t x ω) η :=
    ae_of_all _ fun x => (hInt x).mono fun _ h =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp h
  have hSwap : ∀ᵐ ω ∂P, ∀ᵐ x : Torus2 ∂volume, Integrable (fun t => Q t x ω) η :=
    (Measure.ae_ae_comm (p := fun x ω => Integrable (fun t => Q t x ω) η) hMeas).1 hSec
  filter_upwards [hSwap] with ω hω
  have hQω : Measurable (fun z : ℝ × Torus2 => Q z.1 z.2 ω) :=
    hQ.comp (measurable_id.prodMk measurable_const)
  refine ⟨hQω.aestronglyMeasurable, hω.mono fun x hx => ⟨hx, ?_⟩⟩
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hx
  simpa only [uIcc_of_le hT] using
    (intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc)

private theorem dyadic_moment_series_eq {γ β p : ℝ} (hgap : p⁻¹ < β - γ) :
    let q := ((2 : ℝ≥0∞)⁻¹) ^ (β - γ - p⁻¹)
    ((∑' n : ℕ, ((2 : ℝ≥0∞) ^ n) ^ γ * ((2 : ℝ≥0∞) ^ n) ^ p⁻¹ *
      (((2 : ℝ≥0∞)⁻¹) ^ n) ^ β) = (1 - q)⁻¹) ∧ (1 - q)⁻¹ ≠ ∞ := by
  intro q
  have hComm (b : ℝ≥0∞) (n : ℕ) (x : ℝ) : (b ^ n) ^ x = (b ^ x) ^ n := by
    rw [← ENNReal.rpow_natCast_mul, mul_comm (n : ℝ) x, ENNReal.rpow_mul_natCast]
  have hTerm (n : ℕ) : ((2 : ℝ≥0∞) ^ n) ^ γ * ((2 : ℝ≥0∞) ^ n) ^ p⁻¹ *
      (((2 : ℝ≥0∞)⁻¹) ^ n) ^ β = q ^ n := by
    rw [hComm, hComm, hComm, ← mul_pow, ← mul_pow]
    change ((2 : ℝ≥0∞) ^ γ * (2 : ℝ≥0∞) ^ p⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ β) ^ n =
      (((2 : ℝ≥0∞)⁻¹) ^ (β - γ - p⁻¹)) ^ n
    rw [← ENNReal.rpow_add _ _ (by norm_num) (by simp),
      ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ (by norm_num) (by simp),
      ENNReal.inv_rpow, ← ENNReal.rpow_neg]
    congr 2
    ring
  have hq : q < 1 :=
    ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num)) (by linarith)
  have ht : ∑' n : ℕ, q ^ n = (1 - q)⁻¹ := ENNReal.tsum_geometric _
  refine ⟨by simp only [hTerm, ht], ?_⟩
  rw [← ht]
  exact (tsum_geometric_lt_top.mpr hq).ne

section SpatialNorm

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]

omit [NormedSpace ℝ E] in
private theorem measurable_spatial_eLpNorm {F : Torus2 × Ω → E} (hF : Measurable F)
    {r : ℝ≥0∞} (hr₀ : r ≠ 0) (hr : r ≠ ∞) :
    Measurable (fun ω => eLpNorm (fun x => F (x, ω)) r volume) := by
  have hEq : (fun ω => eLpNorm (fun x => F (x, ω)) r volume) =
      fun ω => (∫⁻ x : Torus2, ‖F (x, ω)‖ₑ ^ r.toReal) ^ (1 / r.toReal) := by
    funext ω
    exact eLpNorm_eq_lintegral_rpow_enorm_toReal hr₀ hr
      (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  rw [hEq]
  exact (((hF.comp measurable_swap).enorm.pow_const _).lintegral_prod_right').pow_const _

/-- Dyadic increment moments bound the full time-Hölder moment of the spatial
norm, including for fields whose time paths are continuous pointwise almost everywhere. -/
theorem eLpNorm_timeHolderLrENorm_le_of_dyadic_moments
    {P : Measure Ω} {T γ p : ℝ} (hT₀ : 0 < T) (hT₁ : T ≤ 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {r : ℝ≥0∞} (hr : 1 ≤ r) (hrt : r ≠ ∞) (hp : 1 ≤ p)
    {Φ : ℝ → Torus2 → Ω → E}
    (hΦ : Measurable (fun z : (ℝ × Torus2) × Ω => Φ z.1.1 z.1.2 z.2))
    (hΦ₀ : ∀ x ω, Φ 0 x ω = 0)
    (hCont : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure Torus2),
      ContinuousOn (fun t => Φ t x ω) (Icc 0 T))
    (B : ℕ → ℝ≥0∞)
    (hInc : ∀ n (j : Fin (2 ^ n)),
      eLpNorm (fun ω => eLpNorm (fun x =>
        Φ ((dyadicTime n (j + 1) (Nat.succ_le_of_lt j.isLt) : ℝ) * T) x ω -
          Φ ((dyadicTime n j j.isLt.le : ℝ) * T) x ω) r volume) (ENNReal.ofReal p) P ≤ B n) :
    let N (ω : Ω) := timeHolderLrENorm T γ r (fun t x => Φ t x ω)
    AEStronglyMeasurable N P ∧ eLpNorm N (ENNReal.ofReal p) P ≤
      ∑' n, (12 * ENNReal.ofReal (((2 : ℝ) ^ n) ^ γ) * (ENNReal.ofReal (T ^ γ))⁻¹) *
        (((2 : ℝ≥0∞) ^ n) ^ p⁻¹ * B n) := by
  intro N
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hAt (t : ℝ) : Measurable (fun z : Torus2 × Ω => Φ t z.1 z.2) :=
    hΦ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hSec (t : ℝ) (ω : Ω) : Measurable (fun x => Φ t x ω) :=
    (hAt t).comp (measurable_id.prodMk measurable_const)
  have hNorm (t : ℝ) : Measurable (fun ω => eLpNorm (fun x => Φ t x ω) r volume) :=
    measurable_spatial_eLpNorm (hAt t) hr₀ hrt
  have hSub (s t : ℝ) :
      Measurable (fun ω => eLpNorm (fun x => Φ t x ω - Φ s x ω) r volume) :=
    measurable_spatial_eLpNorm ((hAt t).sub (hAt s)) hr₀ hrt
  let D := Set.range (fun k : Σ n : ℕ, Fin (2 ^ n + 1) =>
    (dyadicTime k.1 k.2 (Nat.le_of_lt_succ k.2.isLt) : ℝ) * T)
  have hD : closure D = Icc 0 T := closure_range_mul_dyadicTime hT₀
  let : Countable D := (Set.countable_range _).to_subtype
  let Nd (ω : Ω) := (⨆ t : D, eLpNorm (fun x => Φ t.1 x ω) r volume) +
    ⨆ s : D, ⨆ t : D, if s.1 < t.1 then
      eLpNorm (fun x => Φ t.1 x ω - Φ s.1 x ω) r volume / ENNReal.ofReal ((t.1 - s.1) ^ γ)
      else 0
  have hNd : Measurable Nd := by
    apply (Measurable.iSup fun t : D => hNorm t.1).add
    refine Measurable.iSup fun s => Measurable.iSup fun t => ?_
    by_cases h : s.1 < t.1
    · simp only [ite_eq_left h]
      exact (hSub s.1 t.1).div_const _
    · simp only [ite_eq_right h]
      exact measurable_const
  have hN : AEStronglyMeasurable N P :=
    hNd.aestronglyMeasurable.congr (hCont.mono fun ω hω =>
      (timeHolderLrENorm_eq_of_dense_time hD hγ (fun t => hSec t ω) hω).symm)
  let scaled (u : unitInterval) : ℝ := (u : ℝ) * T
  have hScaled (u : unitInterval) : scaled u ∈ Icc 0 T :=
    ⟨mul_nonneg u.2.1 hT₀.le, mul_le_of_le_one_left hT₀.le u.2.2⟩
  let δ (ω : Ω) (u v : unitInterval) :=
    eLpNorm (fun x => Φ (scaled v) x ω - Φ (scaled u) x ω) r volume
  let J (n : ℕ) (j : Fin (2 ^ n)) (ω : Ω) :=
    δ ω (dyadicTime n j j.isLt.le) (dyadicTime n (j + 1) (Nat.succ_le_of_lt j.isLt))
  have hJ (n : ℕ) (j : Fin (2 ^ n)) : Measurable (J n j) := hSub _ _
  let a (n : ℕ) := ENNReal.ofReal (((2 : ℝ) ^ n) ^ γ)
  let A := ENNReal.ofReal (T ^ γ)
  have hA : A ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT₀ _)).ne'
  have hAtop : A ≠ ∞ := ENNReal.ofReal_ne_top
  let H (ω : Ω) := ∑' n, a n * ⨆ j, J n j ω
  let W (ω : Ω) := ∑' n, (12 * a n * A⁻¹) * ⨆ j, J n j ω
  have hW (ω : Ω) : W ω = 12 * H ω * A⁻¹ := by
    rw [show 12 * H ω * A⁻¹ = (12 * A⁻¹) * H ω by ac_rfl]
    dsimp only [H, W]
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro n
    ac_rfl
  have hBound : ∀ᵐ ω ∂P, N ω ≤ W ω := by
    filter_upwards [hCont] with ω hω
    have hZero (t : unitInterval) : δ ω t t = 0 := by simp [δ]
    have hSym (s t : unitInterval) : δ ω s t = δ ω t s := by
      change eLpNorm (fun x => Φ (scaled t) x ω - Φ (scaled s) x ω) r volume =
        eLpNorm (fun x => Φ (scaled s) x ω - Φ (scaled t) x ω) r volume
      rw [show (fun x => Φ (scaled t) x ω - Φ (scaled s) x ω) =
        -(fun x => Φ (scaled s) x ω - Φ (scaled t) x ω) from funext fun _ => (neg_sub _ _).symm,
        eLpNorm_neg]
    have hTri (s u t : unitInterval) : δ ω s t ≤ δ ω s u + δ ω u t := by
      change eLpNorm (fun x => Φ (scaled t) x ω - Φ (scaled s) x ω) r volume ≤
        eLpNorm (fun x => Φ (scaled u) x ω - Φ (scaled s) x ω) r volume +
          eLpNorm (fun x => Φ (scaled t) x ω - Φ (scaled u) x ω) r volume
      rw [show (fun x => Φ (scaled t) x ω - Φ (scaled s) x ω) =
          (fun x => Φ (scaled t) x ω - Φ (scaled u) x ω) +
            (fun x => Φ (scaled u) x ω - Φ (scaled s) x ω) from
          funext fun x => (sub_add_sub_cancel _ _ _).symm, add_comm]
      exact eLpNorm_add_le hr
    have hLim (s t : unitInterval) {u v : ℕ → unitInterval}
        (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t)) :
        δ ω s t ≤ liminf (fun n => δ ω (u n) (v n)) atTop := by
      have hLimF : ∀ᵐ x ∂(volume : Measure Torus2),
          Tendsto (fun n => Φ (scaled (v n)) x ω - Φ (scaled (u n)) x ω)
            atTop (𝓝 (Φ (scaled t) x ω - Φ (scaled s) x ω)) := by
        filter_upwards [hω] with x hx
        have hC : Continuous (fun a : unitInterval => Φ (scaled a) x ω) :=
          hx.comp_continuous (continuous_subtype_val.mul_const T) hScaled
        exact (hC.continuousAt.tendsto.comp hv).sub (hC.continuousAt.tendsto.comp hu)
      exact Lp.eLpNorm_lim_le_liminf_eLpNorm (p := r)
        (fun n => ((hSec _ ω).sub (hSec _ ω)).aestronglyMeasurable)
        (fun x => Φ (scaled t) x ω - Φ (scaled s) x ω)
        ((hSec _ ω).sub (hSec _ ω)).aestronglyMeasurable hLimF
    have hDiff (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
        eLpNorm (fun x => Φ t x ω - Φ s x ω) r volume ≤
          (6 * H ω * A⁻¹) * ENNReal.ofReal ((t - s) ^ γ) := by
      let us : unitInterval := ⟨s / T, div_nonneg hs.1 hT₀.le, (div_le_one₀ hT₀).2 hs.2⟩
      let ut : unitInterval := ⟨t / T, div_nonneg ht.1 hT₀.le, (div_le_one₀ hT₀).2 ht.2⟩
      have hss : scaled us = s := div_mul_cancel₀ _ hT₀.ne'
      have htt : scaled ut = t := div_mul_cancel₀ _ hT₀.ne'
      have hd : dist us ut = (t - s) / T := by
        rw [Subtype.dist_eq, Real.dist_eq]
        change |s / T - t / T| = _
        rw [← sub_div, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hst) hT₀.le),
          ← neg_div, neg_sub]
      have h := holder_bound_of_dyadic_adjacent hZero hSym hTri hLim hγ hγ₁
        (K := fun n => ⨆ j, J n j ω) (fun n j => le_iSup (fun k => J n k ω) j) us ut
      change δ ω us ut ≤ 6 * H ω * ENNReal.ofReal (dist us ut ^ γ) at h
      rw [hd, Real.div_rpow (sub_nonneg.mpr hst) hT₀.le,
        ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hT₀ _), div_eq_mul_inv] at h
      change eLpNorm (fun x => Φ (scaled ut) x ω - Φ (scaled us) x ω) r volume ≤ _ at h
      rw [hss, htt] at h
      exact h.trans_eq (by dsimp only [A]; ac_rfl)
    have hVal : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (fun x => Φ t x ω) r volume) ≤ 6 * H ω * A⁻¹ := by
      refine iSup_le fun t => iSup_le fun ht => ?_
      have h := hDiff 0 t ⟨le_rfl, hT₀.le⟩ ht ht.1
      simp only [hΦ₀, sub_zero] at h
      refine h.trans (mul_le_of_le_one_right bot_le ?_)
      exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one ht.1 (ht.2.trans hT₁) hγ)
    have hSem : (⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
        eLpNorm ((fun x => Φ t x ω) - (fun x => Φ s x ω)) r volume /
          ENNReal.ofReal ((t - s) ^ γ)) ≤ 6 * H ω * A⁻¹ := by
      refine iSup_le fun s => iSup_le fun hs => iSup_le fun t => iSup_le fun ht => ?_
      have hdenom := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) γ)
      exact (ENNReal.div_le_iff_le_mul (Or.inl hdenom.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
        (hDiff s t hs ⟨hs.1.trans ht.1.le, ht.2⟩ ht.1.le)
    rw [hW]
    change timeHolderLrENorm T γ r (fun t x => Φ t x ω) ≤ _
    rw [timeHolderLrENorm]
    refine (add_le_add hVal hSem).trans_eq ?_
    calc
      6 * H ω * A⁻¹ + 6 * H ω * A⁻¹ =
          (6 + 6) * (H ω * A⁻¹) := by rw [add_mul, mul_assoc]
      _ = 12 * H ω * A⁻¹ := by norm_num [mul_assoc]
  refine ⟨hN, ?_⟩
  calc
    eLpNorm N (ENNReal.ofReal p) P ≤ eLpNorm W (ENNReal.ofReal p) P :=
      eLpNorm_mono_enorm_ae hN (hBound.mono fun _ h => by simpa only [enorm_eq_self] using h)
    _ ≤ _ := by
      have hWeight (n : ℕ) : 12 * a n * A⁻¹ ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
          (ENNReal.inv_ne_top.2 hA)
      simpa only [W, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
        (eLpNorm_tsum_weighted_iSup_ennreal_le hJ hp _ B hWeight hInc)

private theorem measurable_time_primitive
    {Q : ℝ → Torus2 → Ω → E}
    (hQ : Measurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2)) :
    Measurable (fun z : (ℝ × Torus2) × Ω => ∫ s in 0..z.1.1, Q s z.1.2 z.2) := by
  let X := (ℝ × Torus2) × Ω
  let F (z : X × ℝ) := Q z.2 z.1.1.2 z.1.2
  have ht : Measurable (fun z : X × ℝ => z.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hF : Measurable F := hQ.comp
    ((measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst))
  let I (z : X × ℝ) := z.2 ∈ Ioc 0 z.1.1.1
  let J (z : X × ℝ) := z.2 ∈ Ioc z.1.1.1 0
  have hI : MeasurableSet {z | I z} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd ht)
  have hJ : MeasurableSet {z | J z} :=
    (measurableSet_lt ht measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
  have hA := (hF.indicator hI).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  have hB := (hF.indicator hJ).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  have hEq : (fun z : X => ∫ s in 0..z.1.1, Q s z.1.2 z.2) =
      (fun z : X => ∫ s, ({y | I y}.indicator F) (z, s)) -
        (fun z : X => ∫ s, ({y | J y}.indicator F) (z, s)) := by
    funext z
    change _ = (∫ s, (Ioc 0 z.1.1).indicator (fun u => Q u z.1.2 z.2) s) -
      (∫ s, (Ioc z.1.1 0).indicator (fun u => Q u z.1.2 z.2) s)
    rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
    rfl
  rw [hEq]
  exact hA.measurable.sub hB.measurable

/-- A mixed spatial increment bound with exponent `β` controls the negative temporal norm
of order `γ - 1` when the gap exceeds the dyadic counting loss `1 / p`. -/
theorem eLpNorm_timeRegLrENorm_le_of_interval_moments
    {P : Measure Ω} [IsProbabilityMeasure P] {T γ β p : ℝ}
    (hT₀ : 0 < T) (hT₁ : T ≤ 1) (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hp : 1 ≤ p) (hgap : p⁻¹ < β - γ) {r : ℝ≥0∞} (hr : 1 ≤ r) (hrt : r ≠ ∞)
    {Q : ℝ → Torus2 → Ω → E}
    (hQ : Measurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2))
    (hInt : ∀ x : Torus2, ∀ᵐ ω ∂P, IntervalIntegrable (fun t => Q t x ω) volume 0 T)
    {C : ℝ≥0∞}
    (hInc : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      eLpNorm (fun ω => eLpNorm (fun x => ∫ u in s..t, Q u x ω) r volume)
        (ENNReal.ofReal p) P ≤ C * ENNReal.ofReal ((t - s) ^ β)) :
    let N (ω : Ω) := timeRegLrENorm T (γ - 1) r (fun t x => Q t x ω)
    AEStronglyMeasurable N P ∧ eLpNorm N (ENNReal.ofReal p) P ≤
      12 * C * (1 - ((2 : ℝ≥0∞)⁻¹) ^ (β - γ - p⁻¹))⁻¹ := by
  intro N
  have hγβ : γ ≤ β := by
    have := inv_nonneg.mpr (zero_le_one.trans hp)
    linarith
  let Φ (t : ℝ) (x : Torus2) (ω : Ω) := ∫ u in 0..t, Q u x ω
  have hCont := ae_primitive_continuousOn_of_jointly_measurable hT₀.le hQ hInt
  let B (n : ℕ) := C * ENNReal.ofReal (T ^ β) * (((2 : ℝ≥0∞)⁻¹) ^ n) ^ β
  have hIncr (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      eLpNorm (fun ω => eLpNorm (fun x => Φ t x ω - Φ s x ω) r volume)
        (ENNReal.ofReal p) P ≤ C * ENNReal.ofReal ((t - s) ^ β) := by
    refine (eLpNorm_congr_ae ?_).le.trans (hInc s t hs hst ht)
    filter_upwards [hCont] with ω hω
    apply eLpNorm_congr_ae
    filter_upwards [hω.2] with x hx
    have h0s : IntervalIntegrable (fun u => Q u x ω) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2
        (hx.1.mono_set (Ioc_subset_Ioc_right (hst.trans ht)))
    have h0t : IntervalIntegrable (fun u => Q u x ω) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hs.trans hst)).2
        (hx.1.mono_set (Ioc_subset_Ioc_right ht))
    change Φ t x ω - Φ s x ω = _
    exact intervalIntegral.integral_interval_sub_left h0t h0s
  have hDyadic (n : ℕ) (j : Fin (2 ^ n)) :
      let s := (dyadicTime n j j.isLt.le : ℝ) * T
      let t := (dyadicTime n (j + 1) (Nat.succ_le_of_lt j.isLt) : ℝ) * T
      eLpNorm (fun ω => eLpNorm (fun x => Φ t x ω - Φ s x ω) r volume)
        (ENNReal.ofReal p) P ≤ B n := by
    intro s t
    have hd : t - s = T * ((2 : ℝ)⁻¹) ^ n := by
      change ((↑(j.val + 1) : ℝ) / (2 : ℝ) ^ n) * T - ((j.val : ℝ) / (2 : ℝ) ^ n) * T = _
      rw [Nat.cast_add, Nat.cast_one, inv_pow, div_eq_mul_inv, div_eq_mul_inv]
      ring
    have hs : 0 ≤ s := mul_nonneg (dyadicTime n j j.isLt.le).2.1 hT₀.le
    have hst : s ≤ t := sub_nonneg.mp (hd ▸ (by positivity : 0 ≤ T * ((2 : ℝ)⁻¹) ^ n))
    have ht : t ≤ T :=
      mul_le_of_le_one_left hT₀.le (dyadicTime n (j + 1) (Nat.succ_le_of_lt j.isLt)).2.2
    refine (hIncr s t hs hst ht).trans_eq ?_
    rw [hd, Real.mul_rpow hT₀.le (by positivity), ENNReal.ofReal_mul (Real.rpow_nonneg hT₀.le _),
      ← ENNReal.ofReal_rpow_of_pos (by positivity : 0 < ((2 : ℝ)⁻¹) ^ n)]
    simp only [B, ENNReal.ofReal_pow (by positivity : 0 ≤ (2 : ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat, mul_assoc]
  have hH := eLpNorm_timeHolderLrENorm_le_of_dyadic_moments hT₀ hT₁ hγ.le hγ₁.le
    hr hrt hp (measurable_time_primitive hQ) (fun _ _ => intervalIntegral.integral_same)
    (hCont.mono fun _ hω => hω.2.mono fun _ h => h.2) B hDyadic
  have hEq : (fun ω => timeHolderLrENorm T γ r (fun t x => Φ t x ω)) =ᵐ[P] N := by
    filter_upwards [hCont] with ω hω
    have hGood : AEStronglyMeasurable (Function.uncurry fun t x => Q t x ω)
        ((volume.restrict (Ioc 0 T)).prod volume) ∧
        ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun t => Q t x ω) (Ioc 0 T) :=
      ⟨hω.1, hω.2.mono fun _ h => h.1⟩
    simp only [N, timeRegLrENorm, sub_neg.mpr hγ₁, ite_true, hGood, true_and,
      show 1 + (γ - 1) = γ by ring, Φ]
  refine ⟨hH.1.congr hEq, ?_⟩
  rw [← eLpNorm_congr_ae hEq]
  refine hH.2.trans ?_
  let A := ENNReal.ofReal (T ^ γ)
  let At := ENNReal.ofReal (T ^ β)
  have hA : A ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT₀ _)).ne'
  have hRatio : At * A⁻¹ ≤ 1 :=
    (ENNReal.div_le_iff_le_mul (Or.inl hA) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by simpa only [one_mul] using
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT₀ hT₁ hγβ))
  have hCast (n : ℕ) : ENNReal.ofReal (((2 : ℝ) ^ n) ^ γ) = ((2 : ℝ≥0∞) ^ n) ^ γ := by
    rw [← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]
    norm_num
  have hFactor :
      (∑' n, (12 * ENNReal.ofReal (((2 : ℝ) ^ n) ^ γ) * A⁻¹) *
          (((2 : ℝ≥0∞) ^ n) ^ p⁻¹ * B n)) =
        (12 * C * (At * A⁻¹)) * ∑' n, ((2 : ℝ≥0∞) ^ n) ^ γ *
          ((2 : ℝ≥0∞) ^ n) ^ p⁻¹ * (((2 : ℝ≥0∞)⁻¹) ^ n) ^ β := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro n
    rw [hCast]
    change _ * (_ * (C * At * _)) = _
    ac_rfl
  change (∑' n, (12 * ENNReal.ofReal (((2 : ℝ) ^ n) ^ γ) * A⁻¹) *
    (((2 : ℝ≥0∞) ^ n) ^ p⁻¹ * B n)) ≤ _
  rw [hFactor, (dyadic_moment_series_eq hgap).1]
  exact mul_le_mul_left (mul_le_of_le_one_right bot_le hRatio) _

end SpatialNorm

private theorem sqrt_mul_min_le_bandwidth_rpow {d R M σ : ℝ}
    (hd : 0 ≤ d) (hR : 0 < R) (hM : 0 ≤ M) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1 / 2) :
    Real.sqrt (d * min d R * M) ≤ d ^ (1 - σ) * R ^ σ * Real.sqrt M := by
  rcases hd.eq_or_lt with h | hd
  · subst d
    have hσ : 1 - σ ≠ 0 := by linarith
    simp [Real.zero_rpow hσ]
  have hm : 0 < min d R := lt_min hd hR
  have hmin : min d R ≤ d ^ (1 - 2 * σ) * R ^ (2 * σ) := by
    calc
      _ = (min d R) ^ ((1 - 2 * σ) + 2 * σ) := by
        rw [show 1 - 2 * σ + 2 * σ = 1 by ring, Real.rpow_one]
      _ = _ := Real.rpow_add hm _ _
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hm.le (min_le_left _ _) (by linarith))
        (Real.rpow_le_rpow hm.le (min_le_right _ _) (by positivity))
        (by positivity) (by positivity)
  calc
    Real.sqrt (d * min d R * M) ≤ Real.sqrt (d * (d ^ (1 - 2 * σ) * R ^ (2 * σ)) * M) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hd.le) hM)
    _ = d ^ (1 - σ) * R ^ σ * Real.sqrt M := by
      rw [show d * (d ^ (1 - 2 * σ) * R ^ (2 * σ)) * M =
        ((d ^ (1 : ℝ) * d ^ (1 - 2 * σ)) * R ^ (2 * σ)) * M by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hd, Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hM,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd.le, ← Real.rpow_mul hR.le]
      rw [show (1 + (1 - 2 * σ)) * (1 / 2) = 1 - σ by ring,
        show 2 * σ * (1 / 2) = σ by ring, ← Real.sqrt_eq_rpow]

section CurvatureBand

variable {n : ℕ} {𝔤 E Ω : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Order-zero curvature Wick band in `C_t^{γ-1} L_x^r` (L11478–11480).
The bound keeps the decay `(2 * R)^(1-β)` in the common window of the two bands. -/
theorem IsInitialClassFlow.exists_measurable_lagLocalizedCurvature_tensorBand_timeRegLrENorm_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    [MeasurableSpace (OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤)]
    [BorelSpace (OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤)]
    {w : Ω → ℝ → TestDual (OneFormVal 𝔤)} (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
      ContDiff ℝ (⊤ : ℕ∞) χ → (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ (ε : ℝ) (N : Fin 2 → ℝ), (∀ i, 0 < N i) →
      let ι := Fin (Module.finrank ℝ (OneFormVal 𝔤))
      let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
      let R := 16 * min ((N 0 ^ 2)⁻¹) ((N 1 ^ 2)⁻¹)
      let M := 2 * (C * G ^ 2) * (C * G ^ 2)
      ∃ (F : Fin 2 → Icc (0 : ℝ) T × Torus2 → ι → cylindricalIntervalClosure (OneFormVal 𝔤))
        (X : Fin 2 → (Icc (0 : ℝ) T × Torus2) × Ω → OneFormVal 𝔤)
        (Q : (Icc (0 : ℝ) T × Torus2) × Ω → OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤),
        (∀ i j, Continuous (fun a => F i a j)) ∧
        (∀ i a j, (F i a j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε (N i) a.1 a.2)
            j 0 a.1) ∧
        (∀ i, Measurable (X i)) ∧ Measurable Q ∧
        (∀ i a, (fun ω => X i (a, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F i a)) ∧
        (∀ a, Integrable (fun ω => X 0 (a, ω) ⊗ₜ[ℝ] X 1 (a, ω)) P) ∧
        (∀ a ω, Q (a, ω) = X 0 (a, ω) ⊗ₜ[ℝ] X 1 (a, ω) -
          ∫ ξ, X 0 (a, ξ) ⊗ₜ[ℝ] X 1 (a, ξ) ∂P) ∧
        (∀ a ij, (fun ω => (e.tensorProduct e).repr (Q (a, ω)) ij) =ᵐ[P]
          hW.centeredPairLp (F 0 a ij.1) (F 1 a ij.2)) ∧
        (∀ i (a : Icc (0 : ℝ) T × Torus2), 0 < (a.1 : ℝ) → ∀ᵐ ω ∂P,
          Tendsto (fun r => noisePathIntegral (w ω)
            (lagLocalizedCovariantHeatKernel q ρ χ ε (N i) a.1 a.2) r a.1)
            (𝓝[>] (0 : ℝ)) (𝓝 (X i (a, ω)))) ∧
        ∀ (γ β p : ℝ) (r : ℝ≥0∞), 0 < γ → γ < 1 → p⁻¹ < β - γ → 1 / 2 ≤ β → β ≤ 1 →
          1 ≤ p → 1 ≤ r → r ≤ ENNReal.ofReal p →
          let U (ω : Ω) := timeRegLrENorm T (γ - 1) r
            (fun t x => Q ((projIcc (0 : ℝ) T hI.1.1.le t, x), ω))
          AEStronglyMeasurable U P ∧
          eLpNorm U (ENNReal.ofReal p) P ≤
            12 * ((Module.finrank ℝ (OneFormVal 𝔤) ^ 2 : ℕ) *
                ENNReal.ofReal (24 * p * Real.sqrt M * (2 * R) ^ (1 - β)) *
                (volume (univ : Set Torus2)) ^ (1 / r.toReal)) *
              (1 - ((2 : ℝ≥0∞)⁻¹) ^ (β - γ - p⁻¹))⁻¹ := by
  intro G
  obtain ⟨C, hC, hBand⟩ :=
    hI.exists_measurable_lagLocalizedCurvature_tensorBand_eLpNorm_le hW hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχsmooth hχ hSupp ε N hN ι e R M
  obtain ⟨F, X, Q, hF, hRows, hX, hQ, hXAe, hInt, hCenter, hCoords, hLink, -, hInterval,
    hSpatial⟩ := hBand hρ hχsmooth hχ hSupp ε N hN
  refine ⟨F, X, Q, hF, hRows, hX, hQ, hXAe, hInt, hCenter, hCoords, hLink, ?_⟩
  intro γ β p r hγ₀ hγ₁ hgap hβ₀ hβ₁ hp hr hrp
  have hT₀ : 0 < T := hI.1.1
  have hR : 0 < 2 * R := by
    dsimp only [R]
    have hN₀ := hN 0
    have hN₁ := hN 1
    positivity
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  let Q' (t : ℝ) (x : Torus2) (ω : Ω) := Q ((projIcc 0 T hT₀.le t, x), ω)
  have hQ' : Measurable (fun z : (ℝ × Torus2) × Ω => Q' z.1.1 z.1.2 z.2) :=
    hQ.comp (((continuous_projIcc.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  let C' : ℝ≥0∞ := (Module.finrank ℝ (OneFormVal 𝔤) ^ 2 : ℕ) *
    ENNReal.ofReal (24 * p * Real.sqrt M * (2 * R) ^ (1 - β)) *
    (volume (univ : Set Torus2)) ^ (1 / r.toReal)
  have hInc (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      eLpNorm (fun ω => eLpNorm (fun x => ∫ u in s..t, Q' u x ω) r volume)
        (ENNReal.ofReal p) P ≤ C' * ENNReal.ofReal ((t - s) ^ β) := by
    refine (hSpatial hs hst ht r p (zero_lt_one.trans_le hr) hp hrp).trans ?_
    have h := sqrt_mul_min_le_bandwidth_rpow (σ := 1 - β) (sub_nonneg.mpr hst) hR hM
      (sub_nonneg.mpr hβ₁) (by linarith)
    rw [show 1 - (1 - β) = β by ring] at h
    have hreal : 24 * p * Real.sqrt ((t - s) * min (t - s) (2 * R) * M) ≤
        (24 * p * Real.sqrt M * (2 * R) ^ (1 - β)) * (t - s) ^ β := by
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
    have hA : 0 ≤ 24 * p * Real.sqrt M * (2 * R) ^ (1 - β) := by positivity
    refine (mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal hreal) _) _).trans_eq ?_
    dsimp only [C']
    rw [ENNReal.ofReal_mul hA]
    ac_rfl
  exact eLpNorm_timeRegLrENorm_le_of_interval_moments hT₀ hT hγ₀ hγ₁ hp hgap hr
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrp) hQ'
    (fun x => (hInterval x le_rfl hT₀.le le_rfl).1) hInc

end CurvatureBand

end YangMillsGlobal

end
