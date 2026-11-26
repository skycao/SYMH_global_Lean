module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import YangMillsGlobal.Frozen.Section11.StateCap
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Inverse moments for the modified iteration -/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem condLExp_le_of_setLIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {F R : Ω → ℝ≥0∞} (hR : Measurable[G] R)
    (h : ∀ s, MeasurableSet[G] s → ∫⁻ ω in s, F ω ∂P ≤ ∫⁻ ω in s, R ω ∂P) :
    condLExp G P F ≤ᵐ[P] R := by
  apply ae_le_of_ae_le_trim
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_condLExp G P F)
    (μ := P.trim hG) (fun s hs _ => ?_)
  rw [setLIntegral_condLExp_trim hG P F hs, setLIntegral_trim hG hR hs]
  exact h s hs

private theorem lintegral_lt_indicator {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {X : Ω → ℝ} (hX : Measurable X) :
    ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ =
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ ω, {z | y < X z}.indicator (1 : Ω → ℝ≥0∞) ω ∂μ := by
  let F : Ω × ℝ → ℝ≥0∞ :=
    {z | z.2 < X z.1}.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator
    (measurableSet_lt measurable_snd (hX.comp measurable_fst))
  calc
    _ = ∫⁻ ω, ∫⁻ y in Ioi (0 : ℝ), F (ω, y) ∂volume ∂μ := by
      apply lintegral_congr
      intro ω
      have he : (fun y => F (ω, y)) = (Iio (X ω)).indicator (1 : ℝ → ℝ≥0∞) := rfl
      rw [he, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
        Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
    _ = _ := by
      rw [← lintegral_prod F hF.aemeasurable, lintegral_prod_symm F hF.aemeasurable]
      rfl

-- The tail comparison is used one level at a time, after restricting to a history set.
private theorem condLExp_layerCake_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {X B : Ω → ℝ} (hX : Measurable[mΩ, borel ℝ] X) (hB : Measurable[G, borel ℝ] B)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (htail : ∀ y > (0 : ℝ),
      condLExp G P ({z | y < X z}.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
        fun ω => {z | y < B z}.indicator (1 : Ω → ℝ≥0∞) ω + φ y) :
    condLExp G P (fun ω => ENNReal.ofReal (X ω)) ≤ᵐ[P]
      fun ω => ENNReal.ofReal (B ω) + ∫⁻ y in Ioi (0 : ℝ), φ y ∂volume := by
  let : MeasurableSpace Ω := mΩ
  have hR : Measurable[G] (fun ω => ENNReal.ofReal (B ω) +
      ∫⁻ y in Ioi (0 : ℝ), φ y ∂volume) := hB.ennreal_ofReal.add measurable_const
  refine @condLExp_le_of_setLIntegral Ω mΩ P _ G hG _ _ hR (fun s hs => ?_)
  let μ := P.restrict s
  have hB' : Measurable B := hB.mono hG le_rfl
  rw [lintegral_lt_indicator μ hX]
  calc
    _ ≤ ∫⁻ y in Ioi (0 : ℝ),
        ∫⁻ ω, ({z | y < B z}.indicator (1 : Ω → ℝ≥0∞) ω + φ y) ∂μ ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
      rw [← setLIntegral_condLExp hG P _ hs]
      exact lintegral_mono_ae (ae_restrict_of_ae (htail y hy))
    _ = _ := by
      have hI (y : ℝ) : Measurable ({z | y < B z}.indicator (1 : Ω → ℝ≥0∞)) :=
        measurable_const.indicator (measurableSet_lt measurable_const hB')
      simp_rw [lintegral_add_left (hI _), lintegral_const]
      rw [lintegral_add_right _ (hφ.mul_const _), ← lintegral_lt_indicator μ hB',
        lintegral_mul_const _ hφ, ← lintegral_const (μ := μ),
        ← lintegral_add_right _ measurable_const]

private theorem lintegral_inverse_tail {c ell p : ℝ} (hc : 0 < c) (hell : 0 < ell)
    (hp : 0 < p) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (c⁻¹ * Real.exp (-c * y ^ (ell / p))) ∂volume =
      ENNReal.ofReal (p / (ell * c ^ (1 + p / ell)) * Real.Gamma (p / ell)) := by
  have hq : 0 < ell / p := div_pos hell hp
  have h' : IntegrableOn (fun y : ℝ => Real.exp (-c * y ^ (ell / p))) (Ioi 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) neg_one_lt_zero hq hc)
  rw [← ofReal_integral_eq_lintegral_ofReal (h'.const_mul _)
    (ae_of_all _ (fun _ => mul_nonneg (inv_nonneg.mpr hc.le) (Real.exp_pos _).le)),
    integral_const_mul, integral_exp_neg_mul_rpow hq hc]
  have he : 1 / (ell / p) = p / ell := by field_simp
  have hn : -1 / (ell / p) = -(p / ell) := by rw [neg_div, he]
  rw [he, hn, Real.Gamma_add_one (div_pos hp hell).ne', Real.rpow_neg hc.le,
    Real.rpow_add hc, Real.rpow_one]
  congr 1
  ring

/-- Internal (#98; TeX L14335–14362). Conditional layer cake for a strict lifetime tail at a
random planned horizon. -/
theorem inverseMoment_layerCake_internal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (G : MeasurableSpace Ω) (T τ : Ω → ℝ≥0) (c ell : ℝ)
    (hG : G ≤ mΩ) (hT : Measurable[G] T) (hτ : Measurable[mΩ] τ) (hc : 0 < c) (hell : 0 < ell)
    (hpos : ∀ᵐ ω ∂P, 0 < τ ω ∧ τ ω ≤ T ω)
    (htail : ∀ k : Ω → ℝ, Measurable[G, borel ℝ] k →
      (∀ᵐ ω ∂P, (T ω : ℝ)⁻¹ ≤ k ω) →
      condLExp G P ({ω | τ ω < Real.toNNReal (k ω)⁻¹}.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
        fun ω => ENNReal.ofReal (c⁻¹ * Real.exp (-c * (k ω) ^ ell)))
    (p : ℝ) (hp : 1 ≤ p) :
    condLExp G P (fun ω => ENNReal.ofReal ((τ ω : ℝ) ^ (-p))) ≤ᵐ[P]
      fun ω => ENNReal.ofReal ((T ω : ℝ) ^ (-p) +
        p / (ell * c ^ (1 + p / ell)) * Real.Gamma (p / ell)) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  let X (ω : Ω) : ℝ := (τ ω : ℝ) ^ (-p)
  let B (ω : Ω) : ℝ := (T ω : ℝ) ^ (-p)
  let φ (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (c⁻¹ * Real.exp (-c * y ^ (ell / p)))
  have hX : Measurable[mΩ, borel ℝ] X := by
    dsimp [X]
    fun_prop
  have hB : Measurable[G, borel ℝ] B := by dsimp [B]; fun_prop
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  have h := @condLExp_layerCake_le Ω mΩ P _ G hG X B hX hB φ hφ
  have hlevels : ∀ y > (0 : ℝ),
      condLExp G P ({z | y < X z}.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
        fun ω => {z | y < B z}.indicator (1 : Ω → ℝ≥0∞) ω + φ y := by
    intro y hy
    let k (ω : Ω) : ℝ := max (y ^ p⁻¹) (T ω : ℝ)⁻¹
    let E : Set Ω := {z | y < B z}
    let I : Ω → ℝ≥0∞ := E.indicator 1
    let J : Ω → ℝ≥0∞ := {ω | τ ω < Real.toNNReal (k ω)⁻¹}.indicator 1
    have hk : Measurable[G, borel ℝ] k := by dsimp [k]; fun_prop
    have hI : Measurable[G] I :=
      measurable_const.indicator (measurableSet_lt measurable_const hB)
    have hy' : 0 < y ^ p⁻¹ := Real.rpow_pos_of_pos hy _
    have hle : {z | y < X z}.indicator (1 : Ω → ℝ≥0∞) ≤ᵐ[P] I + J := by
      filter_upwards [hpos] with ω hω
      have hτω : 0 < (τ ω : ℝ) := NNReal.coe_pos.mpr hω.1
      have hTω : 0 < (T ω : ℝ) := NNReal.coe_pos.mpr (hω.1.trans_le hω.2)
      by_cases hx : y < X ω
      · rw [indicator_of_mem (show ω ∈ {z | y < X z} from hx), Pi.one_apply, Pi.add_apply]
        by_cases hb : y < B ω
        · rw [show I ω = 1 by simp [I, E, hb]]
          exact le_self_add
        · have hTk : (T ω : ℝ)⁻¹ ≤ y ^ p⁻¹ := by
            apply (Real.le_rpow_inv_iff_of_pos (inv_nonneg.mpr hTω.le) hy.le hp₀).mpr
            rw [Real.inv_rpow hTω.le, ← Real.rpow_neg hTω.le]
            exact le_of_not_gt hb
          have hkω : k ω = y ^ p⁻¹ := max_eq_left hTk
          have hτω' : (τ ω : ℝ) < (k ω)⁻¹ := by
            rw [hkω, lt_inv_comm₀ hτω hy']
            apply (Real.rpow_inv_lt_iff_of_pos hy.le (inv_nonneg.mpr hτω.le) hp₀).mpr
            rwa [Real.inv_rpow hτω.le, ← Real.rpow_neg hτω.le]
          have hj : J ω = 1 := by
            apply indicator_of_mem (s := {ω | τ ω < Real.toNNReal (k ω)⁻¹})
            change (τ ω : ℝ) < (Real.toNNReal (k ω)⁻¹ : ℝ)
            rwa [Real.coe_toNNReal _ ((lt_of_le_of_lt (NNReal.coe_nonneg _) hτω').le)]
          rw [hj]
          exact le_add_self
      · rw [indicator_of_notMem (show ω ∉ {z | y < X z} from hx)]
        exact zero_le
    have hm := condLExp_mono (P := P) (mΩ := G) hle
    have hadd := condLExp_add_left (P := P) (mΩ := G) J (hI.mono hG le_rfl).aemeasurable
    have hj := htail k hk (ae_of_all _ (fun ω => le_max_right _ _))
    filter_upwards [hm, hadd, hj] with ω hmω haω hjω
    rw [haω, Pi.add_apply, condLExp_eq_self hG P hI] at hmω
    refine hmω.trans (add_le_add_right (hjω.trans ?_) _)
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hc.le)
    rw [← show p⁻¹ * ell = ell / p by ring, Real.rpow_mul hy.le]
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow hy'.le (le_max_left _ _) hell.le)
      (neg_nonpos.mpr hc.le)
  have hb := h hlevels
  rw [show (∫⁻ y in Ioi (0 : ℝ), φ y ∂volume) =
    ENNReal.ofReal (p / (ell * c ^ (1 + p / ell)) * Real.Gamma (p / ell)) from
    lintegral_inverse_tail hc hell hp₀] at hb
  filter_upwards [hb] with ω hω
  rwa [ENNReal.ofReal_add (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
    (by positivity : 0 ≤ p / (ell * c ^ (1 + p / ell)) * Real.Gamma (p / ell))]

-- Each grid cutoff has countably many values. On a history fiber the given
-- deterministic-cutoff estimate applies at the selected value.
private theorem condLExp_moving_tail_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {τ T U : Ω → ℝ} (hτ : Measurable[mΩ, borel ℝ] τ) (hU : Measurable[G, borel ℝ] U)
    {u : ℝ} {b : ℝ → ℝ≥0∞} (hb : MonotoneOn b (Ioi 0))
    (hpos : ∀ᵐ ω ∂P, 0 < τ ω)
    (hUle : ∀ᵐ ω ∂P, 0 ≤ U ω ∧ U ω ≤ T ω ∧ U ω ≤ u)
    (htail : ∀ q : ℝ, 0 < q → ∀ᵐ ω ∂P,
      q ≤ T ω → condLExp G P ({z | τ z < q}.indicator (1 : Ω → ℝ≥0∞)) ω ≤ b q) :
    condLExp G P ({z | τ z < U z}.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P] fun _ => b u := by
  let : MeasurableSpace Ω := mΩ
  let index (n : ℕ) (ω : Ω) : ℕ := ⌊((n : ℝ) + 1) * U ω⌋₊
  let level (n k : ℕ) : ℝ := (k : ℝ) / ((n : ℝ) + 1)
  let F (n : ℕ) : Ω → ℝ≥0∞ := {z | τ z < level n (index n z)}.indicator 1
  have hindex (n : ℕ) : Measurable[G] (index n) := by
    let : MeasurableSpace Ω := G
    exact (hU.const_mul _).nat_floor
  have hF (n : ℕ) : Measurable (F n) := measurable_const.indicator
    (measurableSet_lt hτ ((measurable_of_countable (level n)).comp
      ((hindex n).mono hG le_rfl)))
  have hfloor (n : ℕ) (ω : Ω) (hU₀ : 0 ≤ U ω) : level n (index n ω) ≤ U ω := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    simpa only [index, mul_comm] using
      (Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) hU₀))
  refine @condLExp_le_of_setLIntegral Ω mΩ P _ G hG _ _ measurable_const (fun s hs => ?_)
  have hgrid (n : ℕ) : ∫⁻ ω in s, F n ω ∂P ≤ ∫⁻ _ in s, b u ∂P := by
    let A (k : ℕ) : Set Ω := s ∩ {ω | index n ω = k}
    have hA (k : ℕ) : MeasurableSet[G] (A k) :=
      hs.inter (measurableSet_eq_fun (hindex n) measurable_const)
    have hdisj : Pairwise (Disjoint on A) := by
      intro i j hij
      refine disjoint_left.mpr fun ω hi hj => hij ?_
      exact hi.2.symm.trans hj.2
    have hcover : (⋃ k, A k) = s := by
      ext ω
      simp [A]
    rw [← hcover, lintegral_iUnion (fun k => hG _ (hA k)) hdisj,
      lintegral_iUnion (fun k => hG _ (hA k)) hdisj]
    refine tsum_le_tsum fun k => ?_
    have hmem := ae_restrict_mem (μ := P) (hG _ (hA k))
    let q := level n k
    have he : F n =ᵐ[P.restrict (A k)] {z | τ z < q}.indicator (1 : Ω → ℝ≥0∞) := by
      filter_upwards [hmem] with ω hω
      have hidx : index n ω = k := hω.2
      simp [F, q, hidx, indicator_apply]
    rw [lintegral_congr_ae he]
    by_cases hq : 0 < q
    · rw [← setLIntegral_condLExp hG P _ (hA k)]
      apply lintegral_mono_ae
      filter_upwards [hmem, ae_restrict_of_ae hUle,
        ae_restrict_of_ae (htail q hq)] with ω hω hUω htailω
      have hidx : index n ω = k := hω.2
      have hqU : q ≤ U ω := by simpa only [q, hidx] using hfloor n ω hUω.1
      exact (htailω (hqU.trans hUω.2.1)).trans
        (hb hq (hq.trans_le (hqU.trans hUω.2.2)) (hqU.trans hUω.2.2))
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hpos] with ω hω
      rw [indicator_of_notMem (show ω ∉ {z | τ z < q} from
        not_lt_of_ge ((le_of_not_gt hq).trans hω.le))]
      exact zero_le
  calc
    _ ≤ ∫⁻ ω in s, liminf (fun n => F n ω) atTop ∂P := by
      apply lintegral_mono
      intro ω
      by_cases hω : τ ω < U ω
      · rw [indicator_of_mem (show ω ∈ {z | τ z < U z} from hω), Pi.one_apply]
        refine le_liminf_of_le (h := ?_)
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hω)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hgap : 1 / ((n : ℝ) + 1) < U ω - τ ω :=
          (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
        have happrox : U ω < level n (index n ω) + 1 / ((n : ℝ) + 1) := by
          change U ω < (index n ω : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)
          rw [← add_div, lt_div_iff₀ (by positivity)]
          simpa only [index, mul_comm] using Nat.lt_floor_add_one (((n : ℝ) + 1) * U ω)
        have hlt : τ ω < level n (index n ω) := by linarith
        simp [F, hlt]
      · rw [indicator_of_notMem (show ω ∉ {z | τ z < U z} from hω)]
        exact zero_le
    _ ≤ liminf (fun n => ∫⁻ ω in s, F n ω ∂P) atTop := lintegral_liminf_le hF
    _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall hgrid).frequently

/-- Internal (#98; TeX L14335–14362). Conditional moment of a real function. -/
@[expose] noncomputable def condMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : MeasurableSpace Ω) (p : ℝ) (f : Ω → ℝ) : Ω → ℝ≥0∞ :=
  condLExp G P (fun x => ENNReal.ofReal (f x) ^ p)

/-- Internal (#98; TeX L14335–14362). Inverse moments, full and restricted to shortened steps. -/
theorem inverseTail_moments_internal (c l₁ p : ℝ) (hc : 0 < c) (hl : 0 < l₁) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (G : Set.Iic mΩ) (τ T : Ω → ℝ),
      AEMeasurable τ P → Measurable[G.val, borel ℝ] T →
      (∀ᵐ x ∂P, 0 < τ x ∧ τ x ≤ T x ∧ T x ≤ 1) →
      (∀ u : ℝ, 0 < u → ∀ᵐ x ∂P,
        u ≤ T x → condLExp G.val P ({y | τ y < u}.indicator (fun _ => 1)) x ≤
          ENNReal.ofReal (c⁻¹ * Real.exp (-c * u ^ (-l₁)))) →
        (∀ᵐ x ∂P, condMoment P G.val p (fun y => τ y ^ (-(1 : ℝ))) x ≤
            ENNReal.ofReal (T x ^ (-p) + C)) ∧
        (∀ᵐ x ∂P, condMoment P G.val p
            ({y | τ y < T y}.indicator (fun y => τ y ^ (-(1 : ℝ)))) x ≤ ENNReal.ofReal C) := by
  let C := p / (l₁ * c ^ (1 + p / l₁)) * Real.Gamma (p / l₁)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ G τ T hτ hT hpos htail
  have hG : G.val ≤ mΩ := G.property
  let τ' := hτ.mk τ
  have hτ' : Measurable τ' := hτ.measurable_mk
  have hpos' : ∀ᵐ ω ∂P, 0 < τ' ω ∧ τ' ω ≤ T ω := by
    filter_upwards [hτ.ae_eq_mk, hpos] with ω hω h
    change τ ω = τ' ω at hω
    rw [← hω]
    exact ⟨h.1, h.2.1⟩
  let X : Ω → ℝ := {z | τ' z < T z}.indicator (fun z => τ' z ^ (-p))
  have hX : Measurable X := (hτ'.pow_const _).indicator
    (measurableSet_lt hτ' (hT.mono hG le_rfl))
  let φ (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (c⁻¹ * Real.exp (-c * y ^ (l₁ / p)))
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  let b (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (c⁻¹ * Real.exp (-c * u ^ (-l₁)))
  have hb : MonotoneOn b (Ioi 0) := by
    intro u hu v _ huv
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (inv_nonneg.mpr hc.le)
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos hu huv (neg_nonpos.mpr hl.le))
      (neg_nonpos.mpr hc.le)
  have htail' (u : ℝ) (hu : 0 < u) : ∀ᵐ ω ∂P,
      u ≤ T ω → condLExp G.val P ({z | τ' z < u}.indicator (1 : Ω → ℝ≥0∞)) ω ≤ b u := by
    have he : {z | τ' z < u}.indicator (1 : Ω → ℝ≥0∞) =ᵐ[P]
        {z | τ z < u}.indicator (1 : Ω → ℝ≥0∞) := by
      filter_upwards [hτ.ae_eq_mk] with ω hω
      change τ ω = τ' ω at hω
      simp [indicator_apply, ← hω]
    filter_upwards [condLExp_congr_ae (mΩ := G.val) he, htail u hu] with ω hω h
    rwa [hω]
  have hlevels (y : ℝ) (hy : 0 < y) :
      condLExp G.val P ({z | y < X z}.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
        fun _ => φ y := by
    let u := y ^ (-p)⁻¹
    let U (ω : Ω) := min (T ω) u
    have hu : 0 < u := Real.rpow_pos_of_pos hy _
    have hU : Measurable[G.val, borel ℝ] U := hT.min measurable_const
    have hUle : ∀ᵐ ω ∂P, 0 ≤ U ω ∧ U ω ≤ T ω ∧ U ω ≤ u :=
      hpos'.mono fun ω hω => ⟨le_min (hω.1.le.trans hω.2) hu.le,
        min_le_left _ _, min_le_right _ _⟩
    have he : {z | y < X z}.indicator (1 : Ω → ℝ≥0∞) =ᵐ[P]
        {z | τ' z < U z}.indicator (1 : Ω → ℝ≥0∞) := by
      filter_upwards [hpos'] with ω hω
      have hpow : τ' ω < u ↔ y < τ' ω ^ (-p) :=
        Real.lt_rpow_inv_iff_of_neg hω.1 hy (neg_lt_zero.mpr hp)
      by_cases hs : τ' ω < T ω
      · simp [indicator_apply, X, U, lt_min_iff, hs, hpow]
      · simp [indicator_apply, X, U, lt_min_iff, hs, hy.not_gt]
    have h := @condLExp_moving_tail_le Ω mΩ P _ G.val hG τ' T U hτ' hU u b hb
      (hpos'.mono fun _ hx => hx.1) hUle htail'
    have hbu : b u = φ y := by
      dsimp only [b, u, φ]
      rw [← Real.rpow_mul hy.le, show (-p)⁻¹ * (-l₁) = l₁ / p by ring]
    exact (condLExp_congr_ae (mΩ := G.val) he).le.trans (h.trans_eq (ae_of_all _ fun _ => hbu))
  have hshort := @condLExp_layerCake_le Ω mΩ P _ G.val hG X (fun _ => 0)
    hX measurable_const φ hφ (fun y hy => by simpa [hy.not_gt] using hlevels y hy)
  have hshort' : condLExp G.val P (fun ω => ENNReal.ofReal (X ω)) ≤ᵐ[P]
      fun _ => ENNReal.ofReal C := by
    simpa only [ENNReal.ofReal_zero, zero_add, show
      (∫⁻ y in Ioi (0 : ℝ), φ y ∂volume) = ENNReal.ofReal C from lintegral_inverse_tail hc hl hp]
      using hshort
  have hpow (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal (x ^ (-(1 : ℝ))) ^ p =
      ENNReal.ofReal (x ^ (-p)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx (-(1 : ℝ))) hp.le,
      ← Real.rpow_mul hx, neg_one_mul]
  have hshortEq : (fun ω =>
      ENNReal.ofReal ({z | τ z < T z}.indicator (fun z => τ z ^ (-(1 : ℝ))) ω) ^ p)
      =ᵐ[P] fun ω => ENNReal.ofReal (X ω) := by
    filter_upwards [hτ.ae_eq_mk, hpos] with ω hω h
    change τ ω = τ' ω at hω
    by_cases hs : τ ω < T ω
    · simpa [X, indicator_apply, ← hω, hs] using hpow (τ ω) h.1.le
    · simp [X, ← hω, hs, ENNReal.zero_rpow_of_pos hp]
  let Y (ω : Ω) := ENNReal.ofReal (T ω ^ (-p))
  have hY : Measurable[G.val] Y := (hT.pow_const _).ennreal_ofReal
  have hfullLe : (fun ω => ENNReal.ofReal (τ ω ^ (-(1 : ℝ))) ^ p) ≤ᵐ[P]
      Y + (fun ω => ENNReal.ofReal (X ω)) := by
    filter_upwards [hτ.ae_eq_mk, hpos] with ω hω h
    change τ ω = τ' ω at hω
    rw [hpow (τ ω) h.1.le, Pi.add_apply]
    by_cases hs : τ ω < T ω
    · simp [X, ← hω, hs]
    · rw [le_antisymm h.2.1 (le_of_not_gt hs)]
      exact le_self_add
  have hfull := condLExp_mono (mΩ := G.val) hfullLe
  have hadd := condLExp_add_left (P := P) (mΩ := G.val) (fun ω => ENNReal.ofReal (X ω))
    (hY.mono hG le_rfl).aemeasurable
  constructor
  · filter_upwards [hfull, hadd, hshort', hpos] with ω h₁ h₂ h₃ hω
    rw [h₂, Pi.add_apply, condLExp_eq_self hG P hY] at h₁
    rw [condMoment, ENNReal.ofReal_add (Real.rpow_nonneg (hω.1.le.trans hω.2.1) _) hC]
    exact h₁.trans (add_le_add_right h₃ _)
  · exact (condLExp_congr_ae (mΩ := G.val) hshortEq).le.trans hshort'

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#98; TeX L14363–14393). The inverse ordinary cap is controlled by the energy, the
step bound, the time-scale parameter and the level. -/
theorem inverseCap_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∀ ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
    ∀ b : RestartState S ϰ a ε δ γ₀,
      (stateCap S ϰ a ε δ γ₀ b : ℝ)⁻¹ ≤
        2 / ε * (covEnergy S (rOf ϰ) γ₁ 3 b.val.1.Aplus b.val.1.Hplus).toReal + δ⁻¹ + ε⁻¹ +
          (b.val.2 : ℝ) := by
  filter_upwards [Ioo_mem_nhdsGT (show (2 : ℝ) < 3 by norm_num)] with γ₀ hγ₀
  filter_upwards [Ioo_mem_nhdsGT (show (4 : ℝ) < 5 by norm_num)] with γ₁ hγ₁
  refine Eventually.of_forall fun a => Eventually.of_forall fun ϰ ε hε => ?_
  refine ⟨1, zero_lt_one, fun δ hδ b => ?_⟩
  let A := b.val.1.Aplus
  let H := b.val.1.Hplus
  let L := (b.val.2 : ℝ)
  let r := rOf ϰ
  let N := eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume
  let H₄ := eLpNorm H 4 volume
  let Hᵣ := eLpNorm H (ENNReal.ofReal r) volume
  let K := N.toReal ^ (2 : ℕ)
  let E := (covEnergy S r γ₁ 3 A H).toReal
  let R := 2 / ε * E + δ⁻¹ + ε⁻¹ + L
  have hε₁ : ε ≤ 1 := hε.2.trans (by norm_num)
  have hεscale : 1 ≤ 2 / ε := (le_div_iff₀ hε.1).mpr (by linarith)
  have hL : 0 < L := by
    have hLnat : 1 ≤ b.val.2 := b.property.1
    exact Nat.cast_pos.mpr hLnat
  have hγ₀pos : 0 ≤ γ₀ := by linarith [hγ₀.1]
  have hγ₁pos : 0 ≤ γ₁ := by linarith [hγ₁.1]
  have hNfin : N ≠ ⊤ :=
    (eLpNorm_twoFormNorm_curvature_lt_top S (b.property.2.1.of_le (by simp))).ne
  have hH : Continuous H :=
    continuous_of_continuous_comp_torusProj b.property.2.2.1.continuous
  have hHfin (q : ℝ≥0∞) : eLpNorm H q volume ≠ ⊤ :=
    (hH.memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_ne_top
  have hN₂ : N ^ (2 : ℕ) ≠ ⊤ := ENNReal.pow_ne_top hNfin
  have hH₄ : H₄ ^ γ₁ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hγ₁pos (hHfin 4)
  have hHᵣ : Hᵣ ^ (3 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hHfin _)
  have hEform : E = K + H₄.toReal ^ γ₁ + Hᵣ.toReal ^ (3 : ℝ) + 10 := by
    change (N ^ (2 : ℕ) + H₄ ^ γ₁ + Hᵣ ^ (3 : ℝ) + 10).toReal = _
    have hf := ENNReal.add_ne_top.mpr ⟨hN₂, hH₄⟩
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf, hHᵣ⟩) (by simp),
      ENNReal.toReal_add hf hHᵣ, ENNReal.toReal_add hN₂ hH₄, ENNReal.toReal_pow,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
    norm_num [K]
  have hEcurv : K + 1 ≤ E := by
    rw [hEform]
    linarith [Real.rpow_nonneg (ENNReal.toReal_nonneg (a := H₄)) γ₁,
      Real.rpow_nonneg (ENNReal.toReal_nonneg (a := Hᵣ)) 3]
  have hEhiggs : Hᵣ.toReal ^ (3 : ℝ) + 1 ≤ E := by
    rw [hEform]
    linarith [sq_nonneg N.toReal, Real.rpow_nonneg (ENNReal.toReal_nonneg (a := H₄)) γ₁]
  have hEpos : 1 ≤ E := (le_add_of_nonneg_left (sq_nonneg N.toReal)).trans hEcurv
  have hscaled : 2 / ε * E ≤ R := by
    dsimp only [R]
    exact le_add_of_nonneg_right (inv_nonneg.mpr hδ.1.le) |>.trans
      (le_add_of_nonneg_right (inv_nonneg.mpr hε.1.le)) |>.trans
      (le_add_of_nonneg_right hL.le)
  have hR : 0 < R := (mul_pos (div_pos (by norm_num) hε.1) (zero_lt_one.trans_le hEpos)).trans_le
    hscaled
  have hthreshold (x : ℝ) (hx : 0 < x) (hle : x⁻¹ ≤ R) :
      ENNReal.ofReal R⁻¹ ≤ ENNReal.ofReal x :=
    ENNReal.ofReal_le_ofReal ((inv_le_comm₀ hR hx).mpr hle)
  have h₁ : ENNReal.ofReal R⁻¹ ≤ timeScale1 S ε δ r γ₀ A H := by
    unfold timeScale1
    refine le_min ?_ (le_min ?_ (le_min (hthreshold δ hδ.1 ?_) (hthreshold ε hε.1 ?_)))
    · change ENNReal.ofReal R⁻¹ ≤
        if N = 0 then ⊤ else ENNReal.ofReal (ε * N.toReal⁻¹ * Real.log (max N.toReal 2))
      split_ifs with hN₀
      · exact le_top
      · have hN := ENNReal.toReal_pos hN₀ hNfin
        let g := Real.log (max N.toReal 2)
        have hg : (1 : ℝ) / 2 ≤ g := by
          have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
          norm_num at hlog
          exact hlog.trans (Real.log_le_log (by norm_num) (le_max_right _ _))
        have hgpos : 0 < g := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hg
        refine hthreshold _ (mul_pos (mul_pos hε.1 (inv_pos.mpr hN)) hgpos) ?_
        have hNK : N.toReal ≤ K + 1 := by dsimp [K]; nlinarith [sq_nonneg (N.toReal - 1)]
        calc
          (ε * N.toReal⁻¹ * g)⁻¹ = N.toReal / (ε * g) := by
            field_simp [hε.1.ne', hN.ne', hgpos.ne']
          _ ≤ N.toReal / (ε * (1 / 2)) := div_le_div_of_nonneg_left hN.le
            (mul_pos hε.1 (by norm_num)) (mul_le_mul_of_nonneg_left hg hε.1.le)
          _ = 2 / ε * N.toReal := by field_simp
          _ ≤ 2 / ε * E := mul_le_mul_of_nonneg_left (hNK.trans hEcurv) (by positivity)
          _ ≤ R := hscaled
    · change ENNReal.ofReal R⁻¹ ≤ if Hᵣ = 0 then ⊤ else Hᵣ ^ (-γ₀)
      split_ifs with hH₀
      · exact le_top
      · have hHpos := ENNReal.toReal_pos hH₀ (hHfin _)
        rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_ne_zero hH₀ (hHfin _)),
          ← ENNReal.toReal_rpow]
        refine hthreshold _ (Real.rpow_pos_of_pos hHpos _) ?_
        rw [Real.rpow_neg hHpos.le, inv_inv]
        have hp : Hᵣ.toReal ^ γ₀ ≤ Hᵣ.toReal ^ (3 : ℝ) + 1 := by
          rcases le_or_gt Hᵣ.toReal 1 with h | h
          · exact (Real.rpow_le_one hHpos.le h hγ₀pos).trans
              (le_add_of_nonneg_left (Real.rpow_nonneg hHpos.le _))
          · exact (Real.rpow_le_rpow_of_exponent_le h.le hγ₀.2.le).trans
              (le_add_of_nonneg_right zero_le_one)
        exact (hp.trans hEhiggs).trans
          ((le_mul_of_one_le_left (by positivity) hεscale).trans hscaled)
    · dsimp only [R]
      linarith [mul_nonneg (show 0 ≤ 2 / ε by positivity) (zero_le_one.trans hEpos),
        inv_nonneg.mpr hε.1.le, hL.le]
    · dsimp only [R]
      linarith [mul_nonneg (show 0 ≤ 2 / ε by positivity) (zero_le_one.trans hEpos),
        inv_nonneg.mpr hδ.1.le, hL.le]
  have h₂ : ENNReal.ofReal R⁻¹ ≤ timeScale2 S ε A := by
    have hK : 0 ≤ K := sq_nonneg _
    have hNK : N ^ (2 : ℕ) ≤ ENNReal.ofReal K := by
      rw [show K = (N ^ (2 : ℕ)).toReal from (ENNReal.toReal_pow _ _).symm,
        ENNReal.ofReal_toReal hN₂]
    refine le_trans ?_ (le_timeScale2_of_energy_le S hε.1 hK hNK)
    rw [ENNReal.ofReal_min]
    refine le_min (hthreshold _ (by norm_num) ?_)
      (hthreshold _ (div_pos hε.1 (by positivity)) ?_)
    · norm_num
      have hlarge : 2 ≤ 2 / ε := (le_div_iff₀ hε.1).mpr (by linarith)
      exact hlarge.trans ((le_mul_of_one_le_right (by positivity) hEpos).trans hscaled)
    · rw [inv_div]
      calc
        2 * (K + 1) / ε = 2 / ε * (K + 1) := by ring
        _ ≤ 2 / ε * E := mul_le_mul_of_nonneg_left hEcurv (by positivity)
        _ ≤ R := hscaled
  let D := min (min (timeScale1 S ε δ r γ₀ A H) (timeScale2 S ε A)) (ENNReal.ofReal L⁻¹)
  have hDfin : D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have h₃ : ENNReal.ofReal R⁻¹ ≤ ENNReal.ofReal L⁻¹ := by
    refine hthreshold _ (inv_pos.mpr hL) ?_
    rw [inv_inv]
    dsimp only [R]
    linarith [mul_nonneg (show 0 ≤ 2 / ε by positivity) (zero_le_one.trans hEpos),
      inv_nonneg.mpr hδ.1.le, inv_nonneg.mpr hε.1.le]
  have hD : R⁻¹ ≤ D.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hDfin).mp (le_min (le_min h₁ h₂) h₃)
  change (Real.toNNReal D.toReal : ℝ)⁻¹ ≤ R
  rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  exact (inv_le_comm₀ hR ((inv_pos.mpr hR).trans_le hD)).mp hD

end YangMillsGlobal

end
