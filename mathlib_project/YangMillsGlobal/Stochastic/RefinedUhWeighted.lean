/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.RefinedUhBound
public import YangMillsGlobal.Frozen.Setting.CovD

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.ForcedCurvatureEnergy
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Heat.TransportParametrix
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The weighted-derivative part of le:uh_bound

Internal helpers for #107 on a slab without a jump, from `Yang-Mills_Global.tex`
L12528–12565.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem weighted_torusHeatKernel_le_diagonal {τ : ℝ} (hτ : 0 < τ) (x : Torus2) :
    torusHeatKernel τ x ≤ torusHeatKernel τ 0 := by
  rw [torusHeatKernel_eq_tsum_cos hτ x, torusHeatKernel_eq_tsum_cos hτ 0]
  have hcos (k : Fin 2 → ℤ) : (freqAngle k (0 : Torus2)).cos = 1 := by
    simp only [freqAngle, Pi.zero_apply, smul_zero, add_zero]
    exact Real.Angle.cos_zero
  simp only [hcos, mul_one]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hsum := summable_torusHeatFourierWeight hτ
  have hle (k : Fin 2 → ℤ) : |(freqAngle k x).cos| ≤ 1 := by
    obtain ⟨θ, hθ⟩ := Quotient.exists_rep (freqAngle k x)
    rw [← hθ]
    exact Real.abs_cos_le_one θ
  have hnorm (k : Fin 2 → ℤ) :
      ‖Real.exp (-τ * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) * (freqAngle k x).cos‖ ≤
        Real.exp (-τ * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) := by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (hle k)
  exact (hsum.of_norm_bounded hnorm).tsum_le_tsum
    (fun k => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hnorm k)) hsum

/-- Internal. The positive-lag torus heat kernel has the uniform pointwise bound
`C / τ` and the finite `Lʳ` bound `(C / τ) ^ (1 - 1 / r)` for `0 < τ ≤ 2`. -/
theorem exists_torusHeatKernel_sub_integral_rpow_le :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 2 → ∀ x : Torus2,
      (∀ y : Torus2, torusHeatKernel τ (x - y) ≤ C / τ) ∧
      ∀ r : ℝ, 1 ≤ r →
        (∫ y, torusHeatKernel τ (x - y) ^ r) ^ (1 / r) ≤ (C / τ) ^ (1 - 1 / r) := by
  obtain ⟨C, hC, hdiag⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  refine ⟨2 * C, by positivity, fun τ hτ hτ₂ x => ?_⟩
  let K := fun y : Torus2 => torusHeatKernel τ (x - y)
  have hK : Continuous K :=
    (continuous_torusHeatKernel hτ).comp (continuous_const.sub continuous_id)
  have hK₀ (y : Torus2) : 0 ≤ K y := (torusHeatKernel_pos hτ _).le
  have hKle (y : Torus2) : K y ≤ 2 * C / τ := by
    refine (weighted_torusHeatKernel_le_diagonal hτ _).trans ?_
    have h := hdiag (τ / 2) (by positivity) (by linarith)
    rw [show 2 * (τ / 2) = τ by ring] at h
    convert h using 1
    ring
  refine ⟨hKle, fun r hr => ?_⟩
  have hmass : (∫ y, K y) = 1 := by
    dsimp [K]
    have heq (y : Torus2) : torusHeatKernel τ (x - y) = torusHeatKernel τ (y - x) := by
      rw [← neg_sub y x, torusHeatKernel_neg hτ]
    simp_rw [heq]
    exact (integral_sub_right_eq_self (μ := volume) (torusHeatKernel τ) x).trans
      (integral_torusHeatKernel hτ)
  have hbound : (∫ y, K y ^ r) ≤ (2 * C / τ) ^ (r - 1) := by
    calc
      _ ≤ ∫ y, (2 * C / τ) ^ (r - 1) * K y := by
        apply integral_mono
          ((hK.rpow_const (fun _ => Or.inr (by linarith))).integrable_of_hasCompactSupport
            (.of_compactSpace _))
          ((continuous_const.mul hK).integrable_of_hasCompactSupport (.of_compactSpace _))
        intro y
        change K y ^ r ≤ (2 * C / τ) ^ (r - 1) * K y
        conv_lhs => rw [show r = (r - 1) + 1 by ring]
        rw [Real.rpow_add (show 0 < K y from torusHeatKernel_pos hτ _), Real.rpow_one]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hK₀ y) (hKle y) (sub_nonneg.mpr hr)) (hK₀ y)
      _ = _ := by rw [integral_const_mul, hmass, mul_one]
  change (∫ y, K y ^ r) ^ (1 / r) ≤ _
  refine (Real.rpow_le_rpow (integral_nonneg fun y => Real.rpow_nonneg (hK₀ y) _)
    hbound (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul (by positivity), show (r - 1) * (1 / r) = 1 - 1 / r by
    have : r ≠ 0 := by linarith
    field_simp]

private theorem weighted_integral_mul_le_Lp_mul_Lq {f g : Torus2 → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ y, 0 ≤ f y) (hg₀ : ∀ y, 0 ≤ g y) :
    (∫ y, f y * g y) ≤ (∫ y, f y ^ p) ^ (1 / p) * (∫ y, g y ^ q) ^ (1 / q) :=
  integral_mul_le_Lp_mul_Lq_of_nonneg hpq (Eventually.of_forall hf₀) (Eventually.of_forall hg₀)
    (hf.memLp_of_hasCompactSupport (.of_compactSpace _))
    (hg.memLp_of_hasCompactSupport (.of_compactSpace _))

private theorem weighted_rowIntegral_continuousOn {a b : ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun z : Icc a b × Torus2 => f z.1 z.2)) :
    ContinuousOn (fun s => ∫ y, f s y) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun s : Icc a b => ∫ y, f s y)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) (f := fun (s : Icc a b) y => f s y)
    hf isCompact_univ

private theorem weighted_torusPartial_reflect (f : Torus2 → ℝ) (j : Fin 2) (x y : Torus2) :
    torusPartial j (fun z => f (x - z)) y = -torusPartial j f (x - y) := by
  have heq : (fun r : ℝ => f (x - (y + Pi.single j (r : AddCircle (2 * Real.pi))))) =
      (fun r : ℝ => f (x - y + Pi.single j ((-r : ℝ) : AddCircle (2 * Real.pi)))) := by
    funext r
    simp only [AddCircle.coe_neg, Pi.single_neg]
    congr 1
    abel
  unfold torusPartial
  rw [heq]
  simpa only [neg_zero] using
    deriv_comp_neg (fun r : ℝ => f (x - y + Pi.single j (r : AddCircle (2 * Real.pi)))) 0

private theorem weighted_flatLap_reflect (f : Torus2 → ℝ) (x y : Torus2) :
    flatLap (fun z => f (x - z)) y = flatLap f (x - y) := by
  unfold flatLap
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [funext (weighted_torusPartial_reflect f j x)]
  rw [show torusPartial j (fun z => -torusPartial j f (x - z)) y =
      -torusPartial j (fun z => torusPartial j f (x - z)) y from by
    simp only [torusPartial, deriv.fun_neg]]
  rw [weighted_torusPartial_reflect, neg_neg]

private theorem weighted_backwardHeat_slab {a b t : ℝ} (hbt : b < t) (x : Torus2) :
    ContDiffOn ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => torusHeatKernel (t - z.1) (x - torusProj z.2))
      (Icc a b ×ˢ univ) ∧
    ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun r => torusHeatKernel (t - r) (x - y))
      (-flatLap (fun z => torusHeatKernel (t - s) (x - z)) y) s := by
  constructor
  · obtain ⟨ξ, hξ⟩ := torusProj_surjective x
    let P (z : ℝ × (Fin 2 → ℝ)) := (t - z.1, ξ - z.2)
    have hP : ContDiff ℝ 2 P :=
      (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)
    have heq : (fun z : ℝ × (Fin 2 → ℝ) =>
        torusHeatKernel (t - z.1) (x - torusProj z.2)) =
        (fun z : ℝ × (Fin 2 → ℝ) => torusHeatKernel z.1 (torusProj z.2)) ∘ P := by
      funext z
      rw [← hξ]
      apply congrArg (torusHeatKernel (t - z.1))
      funext i
      exact (AddCircle.coe_sub (2 * Real.pi) (ξ i) (z.2 i)).symm
    rw [heq]
    exact (contDiffOn_torusHeatKernel_lift.of_le (by simp)).comp hP.contDiffOn
      (fun z hz => ⟨sub_pos.mpr (hz.1.2.trans_lt hbt), mem_univ _⟩)
  · intro s hs y
    rw [weighted_flatLap_reflect]
    simpa only [mul_neg, mul_one, Function.comp_def] using
      (hasDerivAt_torusHeatKernel_eq_flatLap (sub_pos.mpr (hs.2.trans hbt)) (x - y)).comp s
        ((hasDerivAt_id s).const_sub t)

/-- Internal (weighted energy estimate).
The squared covariant gradient is continuous on a closed slab. -/
theorem weighted_continuous_covGradient_sq {a b : ℝ} (hab : a < b)
    (act : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤) {B u : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun z : Icc a b × Torus2 => ∑ i : Fin 2, ∑ j : Fin 2,
      ‖covD act (B z.1) j (fun y => u z.1 y i) z.2‖ ^ 2) := by
  let proj (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hBc := continuous_torusLift_slab (f := B) hB.continuousOn
  have huc := continuous_torusLift_slab (f := u) hu.continuousOn
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  have hUi : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2) i)
      (Icc a b ×ˢ univ) := (proj i).contDiff.comp_contDiffOn hu
  have hpartial := contDiffOn_torusPartial_lift (f := fun s y => u s y i) hab (m := 0)
    (by simpa only [zero_add] using hUi) j
  have hp := continuous_torusLift_slab (f := fun s => torusPartial j (fun y => u s y i))
    hpartial.continuousOn
  have ha := (act.toContinuousBilinearMap.continuous.comp ((proj j).continuous.comp hBc)).clm_apply
    ((proj i).continuous.comp huc)
  exact (hp.add ha).norm.pow 2


/-- Internal (weighted energy estimate).
Raise the spatial smoothing bound to the required power. -/
theorem weighted_root_smoothing {I M H d p k : ℝ} (hI : 0 ≤ I) (hM : 0 ≤ M)
    (hH : 0 ≤ H) (hd : 0 < d) (hp : 0 < p) (hk : 0 ≤ k)
    (h : I ≤ (M * d ^ (1 / p)) ^ p * H ^ (p / 2)) :
    I ^ (k / p) ≤ M ^ k * d ^ (k / p) * H ^ (k / 2) := by
  refine (Real.rpow_le_rpow hI h (div_nonneg hk hp.le)).trans_eq ?_
  rw [Real.mul_rpow (by positivity : 0 ≤ (M * d ^ (1 / p)) ^ p)
    (Real.rpow_nonneg hH _), ← Real.rpow_mul (by positivity : 0 ≤ M * d ^ (1 / p)),
    ← Real.rpow_mul hH, show p * (k / p) = k by field_simp,
    show p / 2 * (k / p) = k / 2 by field_simp,
    Real.mul_rpow hM (Real.rpow_nonneg hd.le _), ← Real.rpow_mul hd.le]
  congr 3
  ring

/-- Internal (D6; L12509–12517, `e:curl_square_expectation_smoothB_mid`, Hölder in `y` with
`(p, q) = (3, 3/2)` and `(2, 2)`). For Hölder conjugates `p, q` and continuous nonnegative `f, g`
on `𝕋²`, `‖f g‖_{L²} ≤ ‖f‖_{L^{2p}} ‖g‖_{L^{2q}}`. Route: unchanged (the private
`weighted_integral_mul_le_Lp_mul_Lq` on `f², g²`, then `Real.rpow_le_rpow` with exponent `1/2`).
Consumer: D3 (`CurlSquareDualityBound`, the two correction terms of
`curl_square_expectation_smoothB`). -/
theorem weighted_L2_mul_le_of_holder {f g : Torus2 → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ y, 0 ≤ f y) (hg₀ : ∀ y, 0 ≤ g y) :
    (∫ y, (f y * g y) ^ 2) ^ (1 / 2 : ℝ) ≤
      (∫ y, f y ^ (2 * p)) ^ (1 / (2 * p)) * (∫ y, g y ^ (2 * q)) ^ (1 / (2 * q)) := by
  have h := weighted_integral_mul_le_Lp_mul_Lq hpq (hf.pow 2) (hg.pow 2)
    (fun y => sq_nonneg (f y)) (fun y => sq_nonneg (g y))
  have h' : (∫ y, (f y * g y) ^ 2) ≤
      (∫ y, f y ^ (2 * p)) ^ (1 / p) * (∫ y, g y ^ (2 * q)) ^ (1 / q) := by
    have hp (y : Torus2) : (f y ^ (2 : ℕ)) ^ p = f y ^ (2 * p) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (hf₀ y)]
    have hq (y : Torus2) : (g y ^ (2 : ℕ)) ^ q = g y ^ (2 * q) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (hg₀ y)]
    change (∫ y, f y ^ (2 : ℕ) * g y ^ (2 : ℕ)) ≤
      (∫ y, (f y ^ (2 : ℕ)) ^ p) ^ (1 / p) *
        (∫ y, (g y ^ (2 : ℕ)) ^ q) ^ (1 / q) at h
    simpa only [← mul_pow, hp, hq] using h
  refine (Real.rpow_le_rpow (integral_nonneg fun y => sq_nonneg (f y * g y))
    h' (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  have hfI : 0 ≤ ∫ y, f y ^ (2 * p) := integral_nonneg fun y => Real.rpow_nonneg (hf₀ y) _
  have hgI : 0 ≤ ∫ y, g y ^ (2 * q) := integral_nonneg fun y => Real.rpow_nonneg (hg₀ y) _
  rw [Real.mul_rpow (Real.rpow_nonneg hfI _) (Real.rpow_nonneg hgI _),
    ← Real.rpow_mul hfI, ← Real.rpow_mul hgI]
  congr 1 <;> congr 1 <;> ring

private theorem weighted_div_rpow {C τ e : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) :
    (C / τ) ^ e = C ^ e * τ ^ (-e) := by
  rw [Real.div_rpow hC hτ.le, Real.rpow_neg hτ.le, div_eq_mul_inv]

private theorem weighted_time_rpow_integrable {a b e : ℝ} (he : -1 < e) :
    IntervalIntegrable (fun s => (s - a) ^ e) volume a b := by
  simpa only [zero_add, sub_add_cancel] using
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a) he).comp_sub_right a

private theorem weighted_energy_integral_le {a b t α β : ℝ} (hab : a < b) (hbt : b < t)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) {E D P Q : ℝ → ℝ}
    (hEc : ContinuousOn E (Icc a b)) (hDc : ContinuousOn D (Icc a b))
    (hPc : ContinuousOn P (Icc a b))
    (hEn : ∀ s ∈ Icc a b, 0 ≤ E s)
    (hDeriv : ∀ s ∈ Ioo a b, HasDerivAt E (2 * (P s - D s)) s)
    (hQ : IntervalIntegrable Q volume a b)
    (hPQ : ∀ s ∈ Ioo a b, (s - a) ^ (-α) * (t - s) ^ β * P s ≤ Q s)
    (hZero : Tendsto (fun s => (s - a) ^ (-α) * (t - s) ^ β * E s)
      (𝓝[Icc a b] a) (𝓝 0)) :
    IntegrableOn (fun s => (s - a) ^ (-α) * (t - s) ^ β * D s) (Ioc a b) ∧
      (∫ s in a..b, (s - a) ^ (-α) * (t - s) ^ β * D s) ≤ ∫ s in a..b, Q s := by
  let w (s : ℝ) := (s - a) ^ (-α) * (t - s) ^ β
  let w' (s : ℝ) :=
    (-α) * (s - a) ^ (-α - 1) * (t - s) ^ β -
      (s - a) ^ (-α) * (β * (t - s) ^ (β - 1))
  have hlag {s : ℝ} (hs : s ≤ b) : 0 < t - s := sub_pos.mpr (hs.trans_lt hbt)
  have hright (e : ℝ) : ContinuousOn (fun s => (t - s) ^ e) (Icc a b) :=
    (continuous_const.sub continuous_id).continuousOn.rpow_const
      (fun s hs => Or.inl (hlag hs.2).ne')
  have hD : IntervalIntegrable (fun s => w s * D s) volume a b := by
    have hc : ContinuousOn (fun s => (t - s) ^ β * D s) (uIcc a b) := by
      rw [uIcc_of_le hab.le]
      exact (hright β).mul hDc
    simpa only [w, mul_assoc] using
      (weighted_time_rpow_integrable (e := -α) (by linarith)).mul_continuousOn hc
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hD, ?_⟩
  have htrunc (r : ℝ) (hr : r ∈ Ioo a b) :
      (∫ s in r..b, w s * D s) + w b * E b / 2 ≤ (∫ s in r..b, Q s) + w r * E r / 2 := by
    have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1.le
    have hleft (e : ℝ) : ContinuousOn (fun s => (s - a) ^ e) (Icc r b) :=
      (continuous_id.sub continuous_const).continuousOn.rpow_const
        (fun s hs => Or.inl (sub_ne_zero.mpr (hr.1.trans_le hs.1).ne'))
    have hw : ContinuousOn w (Icc r b) := (hleft (-α)).mul ((hright β).mono hsub)
    have hw' : ContinuousOn w' (Icc r b) :=
      ((continuousOn_const.mul (hleft (-α - 1))).mul ((hright β).mono hsub)).sub
        ((hleft (-α)).mul (continuousOn_const.mul ((hright (β - 1)).mono hsub)))
    let F' (s : ℝ) := (w' s * E s + w s * (2 * (P s - D s))) / 2
    have hFc : ContinuousOn F' (Icc r b) :=
      ((hw'.mul (hEc.mono hsub)).add
        (hw.mul (continuousOn_const.mul ((hPc.sub hDc).mono hsub)))).div_const 2
    have hFi := hFc.intervalIntegrable_of_Icc (μ := volume) hr.2.le
    have hDi : IntervalIntegrable (fun s => w s * D s) volume r b :=
      (hw.mul (hDc.mono hsub)).intervalIntegrable_of_Icc hr.2.le
    have hQi : IntervalIntegrable Q volume r b := hQ.mono (by
      rw [uIcc_of_le hr.2.le, uIcc_of_le hab.le]
      exact hsub) le_rfl
    have hFTC : (∫ s in r..b, F' s) = w b * E b / 2 - w r * E r / 2 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2.le
        ((hw.mul (hEc.mono hsub)).div_const 2) _ hFi
      intro s hs
      have hs' : s ∈ Ioo a b := ⟨hr.1.trans hs.1, hs.2⟩
      have h1 := ((hasDerivAt_id s).sub_const a).rpow_const
        (p := -α) (Or.inl (sub_ne_zero.mpr hs'.1.ne'))
      have h2 := ((hasDerivAt_id s).const_sub t).rpow_const
        (p := β) (Or.inl (hlag hs.2.le).ne')
      have hwD : HasDerivAt w (w' s) s := by
        exact (h1.mul h2).congr_deriv (by dsimp [w']; ring)
      exact (hwD.mul (hDeriv s hs')).div_const 2
    have hcompare := intervalIntegral.integral_mono_on_of_le_Ioo hr.2.le (hDi.add hFi) hQi
      (fun s hs => show w s * D s + F' s ≤ Q s from by
        have hw'n : w' s ≤ 0 := by
          unfold w'
          have hd := sub_pos.mpr (hr.1.trans hs.1)
          have hτ := hlag hs.2.le
          exact sub_nonpos.mpr
            ((mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα₀.le)
                (Real.rpow_nonneg hd.le _)) (Real.rpow_nonneg hτ.le _)).trans
              (mul_nonneg (Real.rpow_nonneg hd.le _)
                (mul_nonneg hβ.le (Real.rpow_nonneg hτ.le _))))
        have hz := mul_nonpos_of_nonpos_of_nonneg hw'n
          (hEn s ⟨hr.1.le.trans hs.1.le, hs.2.le⟩)
        dsimp [F']
        linarith [hPQ s ⟨hr.1.trans hs.1, hs.2⟩])
    rw [intervalIntegral.integral_add hDi hFi, hFTC] at hcompare
    linarith only [hcompare]
  have hlim {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) :
      Tendsto (fun r => ∫ s in r..b, f s) (𝓝[Icc a b] a) (𝓝 (∫ s in a..b, f s)) := by
    have hfi : IntegrableOn f (Icc a b) :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hf)
    rw [← uIcc_of_le hab.le] at hfi
    have hc := intervalIntegral.continuousOn_primitive_interval_left hfi a left_mem_uIcc
    rwa [uIcc_of_le hab.le] at hc
  have hbound : (∫ s in a..b, w s * D s) + w b * E b / 2 ≤ (∫ s in a..b, Q s) + 0 := by
    have hne : NeBot (𝓝[Ioo a b] a) := by
      rw [nhdsWithin_Ioo_eq_nhdsGT hab]
      infer_instance
    have hmono := nhdsWithin_mono a (Ioo_subset_Icc_self (a := a) (b := b))
    refine le_of_tendsto_of_tendsto
      (((hlim hD).add_const _).mono_left hmono)
      (((hlim hQ).add (by simpa using hZero.div_const 2)).mono_left hmono) ?_
    exact (eventually_mem_nhdsWithin (s := Ioo a b)).mono fun r hr => htrunc r hr
  have hlast : 0 ≤ w b * E b / 2 := by
    have hEb := hEn b ⟨hab.le, le_rfl⟩
    dsimp [w]
    positivity
  linarith


/-- Internal (weighted energy estimate).
Apply Hölder to the heat-kernel weighted energy. -/
theorem weighted_torus_energy_le {K v : Torus2 → ℝ} {C τ l : ℝ}
    (hC : 0 < C) (hτ : 0 < τ) (hl₀ : 0 < l) (hl : l ≤ 1 / 2)
    (hK : Continuous K) (hv : Continuous v)
    (hK₀ : ∀ y, 0 ≤ K y) (hv₀ : ∀ y, 0 ≤ v y)
    (hLp : ∀ r : ℝ, 1 ≤ r → (∫ y, K y ^ r) ^ (1 / r) ≤ (C / τ) ^ (1 - 1 / r)) :
    (∫ y, K y * v y ^ 2) ≤ C ^ l * τ ^ (-l) * (∫ y, v y ^ (2 / l)) ^ l := by
  have h₁ : 0 < 1 - l := by linarith
  have hp : 1 < 1 / (1 - l) := (lt_div_iff₀ h₁).2 (by linarith)
  have hrec₁ : 1 / (1 / (1 - l)) = 1 - l := by simp
  have hrec₂ : 1 / (1 / l) = l := by simp
  have hconj : (1 / (1 - l)).HolderConjugate (1 / l) := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    simp only [one_div, inv_inv]
    ring
  have h := weighted_integral_mul_le_Lp_mul_Lq hconj hK (hv.pow 2) hK₀
    (fun y => sq_nonneg (v y))
  have hvpow (y : Torus2) : (v y ^ (2 : ℕ)) ^ (1 / l) = v y ^ (2 / l) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (hv₀ y)]
    congr 1
    ring
  change (∫ y, K y * v y ^ (2 : ℕ)) ≤
    (∫ y, K y ^ (1 / (1 - l))) ^ (1 / (1 / (1 - l))) *
      (∫ y, (v y ^ (2 : ℕ)) ^ (1 / l)) ^ (1 / (1 / l)) at h
  simp only [hvpow, hrec₁, hrec₂] at h
  have hI : 0 ≤ ∫ y, v y ^ (2 / l) := integral_nonneg fun y => Real.rpow_nonneg (hv₀ y) _
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hI _))
  have hb := hLp (1 / (1 - l)) hp.le
  rwa [hrec₁, show 1 - (1 - l) = l by ring, weighted_div_rpow hC.le hτ] at hb

/-- Internal (weighted energy estimate).
Apply Hölder to the heat-kernel weighted forcing factor. -/
theorem weighted_torus_L2_le {K v : Torus2 → ℝ} {C τ l : ℝ}
    (hC : 0 < C) (hτ : 0 < τ) (hl₀ : 0 < l) (hl : l ≤ 1 / 2)
    (hK : Continuous K) (hv : Continuous v)
    (hK₀ : ∀ y, 0 ≤ K y) (hv₀ : ∀ y, 0 ≤ v y)
    (hKle : ∀ y, K y ≤ C / τ)
    (hLp : ∀ r : ℝ, 1 ≤ r → (∫ y, K y ^ r) ^ (1 / r) ≤ (C / τ) ^ (1 - 1 / r)) :
    (∫ y, (K y * v y) ^ 2) ^ (1 / 2 : ℝ) ≤
      C ^ (1 / 2 + l) * τ ^ (-(1 / 2 + l)) * (∫ y, v y ^ (1 / l)) ^ l := by
  rcases hl.eq_or_lt with rfl | hlt
  · have hbound : (∫ y, (K y * v y) ^ 2) ≤ (C / τ) ^ 2 * ∫ y, v y ^ 2 := by
      rw [← integral_const_mul]
      apply integral_mono
        (((hK.mul hv).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
        ((continuous_const.mul (hv.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
      intro y
      change (K y * v y) ^ 2 ≤ (C / τ) ^ 2 * v y ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (hK₀ y) (hv₀ y))
        (mul_le_mul_of_nonneg_right (hKle y) (hv₀ y)) 2
    refine (Real.rpow_le_rpow (by positivity) hbound (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity)]
    norm_num [Real.rpow_two, Real.rpow_neg hτ.le, div_eq_mul_inv]
  · have hp₀ : 0 < 1 - 2 * l := by linarith
    have hq₀ : 0 < 2 * l := by positivity
    have hp : 1 < 1 / (1 - 2 * l) := (lt_div_iff₀ hp₀).2 (by linarith)
    have hconj : (1 / (1 - 2 * l)).HolderConjugate (1 / (2 * l)) := by
      refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
      simp only [one_div, inv_inv]
      ring
    have h := weighted_L2_mul_le_of_holder hconj hK hv hK₀ hv₀
    have hq : 2 * (1 / (2 * l)) = 1 / l := by field_simp
    rw [hq, show 1 / (1 / l) = l by simp] at h
    have hI : 0 ≤ ∫ y, v y ^ (1 / l) := integral_nonneg fun y => Real.rpow_nonneg (hv₀ y) _
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hI _))
    have hp' : 1 ≤ 2 * (1 / (1 - 2 * l)) := by linarith
    have hrec : 1 - 1 / (2 * (1 / (1 - 2 * l))) = 1 / 2 + l := by field_simp; ring
    simpa only [hrec, weighted_div_rpow hC.le hτ] using
      hLp (2 * (1 / (1 - 2 * l))) hp'

/-- Internal (L12528–12534, `e:uh_derivative_estimate1`, proof L12548–12564; no jump, Q4).
For `0 < α < 1`, `β > 0`, `λ ∈ (0, 1/2]` there is `C` such that for a Yang–Mills flow on
`[a, a + 2]`, `a < σ < t ≤ a + 2`, `h` smooth on the closed slab and
`u_h(s, ·) = ∫_a^s ∫ 𝔮_B(r, y; s, ·) h(r, y)` (`hu`), with the flat weight `K = 𝔭(·, ·; t, x)`:
`∫_a^σ (s − a)^{−α} (t − s)^β ‖K^{1/2} ∇_B u_h(s)‖²_{L²_y} ds` is finite and
`≤ C G² ∫_a^σ (s − a)^{−α+λ} (t − s)^{β−λ} (‖ad‖ ‖F_B(s)‖_∞ H + (t − s)^{−1/2} ‖h(s)‖_{L²} √H)`,
`G = exp(2‖ad‖ ∫_a^σ sup|F_B|)` (stand-in for `Gr_σ(C₀F_B)`; `G²` for `Gr_σ(2C₀F_B)`; no `𝓕`
factor arises at `k = 0`), `H = ‖h‖²_{L²((a,σ)×𝕋²)}` (homogeneous form of `‖h‖ = 1`).
Route: `isClassicalSolOn_duhamel_isCovHeatKernelCurv_shift`; on `[r, σ]`, `r > a`,
`Proofs.hasDerivAt_integral_weighted_oneForm_norm_sq_forced` with `R = curvatureHeatPotential`
(`norm_curvatureHeatPotential_bracket_le`) and the backward weight
(`hasDerivAt_torusHeatKernel_eq_flatLap`); the time weight has nonpositive derivative (`α, β > 0`);
`E(s) = ∫ K|u|² ≤ ‖K‖_{L^{1/(1−λ)}} ‖u‖²_{L^{2/λ}}` and
`‖K u‖_{L²} ≤ ‖K‖_{L^{2/(1−2λ)}} ‖u‖_{L^{1/λ}}` with U0 (`p = 2/λ`, `p = 1/λ`) and
`‖𝔭_τ‖_{Lʳ} ≲ τ^{−(1−1/r)}` (`τ ≤ 2`); the boundary term `(r − a)^{−α} E(r) ≲ (r − a)^{1−α} → 0`
(`α < 1`, U0 with `p = 2`). `α < 1` also makes the right side integrable.
Case `λ = 1/2`: the exponent `2/(1−2λ)` is a division by zero (junk `0` in Lean); there use
`‖K u‖_{L²} ≤ ‖K‖_∞ ‖u‖_{L²}` with `‖𝔭_τ‖_∞ ≲ τ^{−1}` directly.
Missing small lemma (not on main): `‖𝔭_τ‖_{Lʳ} ≤ C τ^{−(1−1/r)}` for `0 < τ ≤ 2`, `1 ≤ r < ∞`,
by interpolating `‖𝔭_τ‖_∞ ≲ τ^{−1}` (`exists_torusHeatKernel_two_mul_zero_le_div`, or a copy of
the private `torusHeatKernel_le_diagonal`) with `‖𝔭_τ‖_{L¹} = 1` (`integral_torusHeatKernel`). -/
theorem exists_integral_weighted_covGradient_duhamel_shift_le {α β l : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hβ : 0 < β) (hl₀ : 0 < l) (hl : l ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ t : ℝ}
      {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {h u : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Icc a (a + 2)) B →
      IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q →
      a < σ → σ < t → t ≤ a + 2 →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h z.1 (torusProj z.2))
        (Icc a (a + 2) ×ˢ univ) →
      (∀ s x', u s x' = ∫ r in a..s, ∫ y, q (r - a) y (s - a) x' (h r y)) →
      ∀ x : Torus2,
        IntegrableOn (fun s => (s - a) ^ (-α) * (t - s) ^ β *
            ∫ y, torusHeatKernel (t - s) (x - y) * ∑ i : Fin 2, ∑ j : Fin 2,
              ‖covD S.bracket (B s) j (fun z => u s z i) y‖ ^ 2) (Ioc a σ) ∧
          (∫ s in a..σ, (s - a) ^ (-α) * (t - s) ^ β *
            ∫ y, torusHeatKernel (t - s) (x - y) * ∑ i : Fin 2, ∑ j : Fin 2,
              ‖covD S.bracket (B s) j (fun z => u s z i) y‖ ^ 2) ≤
          C * Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2 *
            ∫ s in a..σ, (s - a) ^ (-α + l) * (t - s) ^ (β - l) *
              (‖S.bracket.toContinuousBilinearMap‖ *
                  (⨆ z : Torus2, ‖curvature S (B s) z 0 1‖) *
                  (∫ r in a..σ, ∫ y, ‖h r y‖ ^ 2) +
                (t - s) ^ (-(1 / 2 : ℝ)) * Real.sqrt (∫ y, ‖h s y‖ ^ 2) *
                  Real.sqrt (∫ r in a..σ, ∫ y, ‖h r y‖ ^ 2)) := by
  have hp₂ : 2 ≤ 2 / l := (le_div_iff₀ hl₀).2 (by linarith)
  have hp₁ : 2 ≤ 1 / l := (le_div_iff₀ hl₀).2 (by linarith)
  obtain ⟨C₂, hC₂, hU₂⟩ := exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_shift_le
    (n := n) (𝔤 := 𝔤) (V := V) (2 / l) hp₂
  obtain ⟨C₁, hC₁, hU₁⟩ := exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_shift_le
    (n := n) (𝔤 := 𝔤) (V := V) (1 / l) hp₁
  obtain ⟨C₀, hC₀, hU₀⟩ := exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_shift_le
    (n := n) (𝔤 := 𝔤) (V := V) 2 le_rfl
  obtain ⟨L, hL, hKernel⟩ := exists_torusHeatKernel_sub_integral_rpow_le
  let A := L ^ l * C₂ ^ 2
  let M := L ^ (1 / 2 + l) * C₁
  let C := max (2 * A) M
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 < C := hM.trans_le (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro S a σ t B q h u hB hq haσ hσt ht hh hu x
  let K (s : ℝ) (y : Torus2) := torusHeatKernel (t - s) (x - y)
  let R (s : ℝ) (y : Torus2) := Proofs.curvatureHeatPotential S S.bracket (B s) y
  let E (s : ℝ) := ∫ y, K s y * ‖u s y‖ ^ 2
  let D (s : ℝ) := ∫ y, K s y * ∑ i : Fin 2, ∑ j : Fin 2,
    ‖covD S.bracket (B s) j (fun z => u s z i) y‖ ^ 2
  let U (s : ℝ) := ∫ y, K s y * inner ℝ (u s y) (R s y (u s y))
  let J (s : ℝ) := ∫ y, K s y * inner ℝ (u s y) (h s y)
  let F (s : ℝ) := ⨆ y : Torus2, ‖curvature S (B s) y 0 1‖
  let N := ‖S.bracket.toContinuousBilinearMap‖
  let Hs (s : ℝ) := ∫ y, ‖h s y‖ ^ 2
  let H := ∫ s in a..σ, Hs s
  let G := Real.exp (2 * N * ∫ s in a..σ, F s)
  let rhs (s : ℝ) := (s - a) ^ (-α + l) * (t - s) ^ (β - l) *
    (N * F s * H + (t - s) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Hs s) * Real.sqrt H)
  have hσ₂ : σ ≤ a + 2 := hσt.le.trans ht
  have hsub : Icc a σ ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a (a + 2) ×ˢ univ :=
    prod_mono (Icc_subset_Icc_right hσ₂) Subset.rfl
  have hBs := (hB.1.mono hsub).of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hsol : IsClassicalSolOn (fun s f y => covLapCurv S S.bracket (B s) f y + h s y)
      (Icc a σ) u := by
    have hsol := isClassicalSolOn_duhamel_isCovHeatKernelCurv_shift S hB hq hh
    rw [← show u = _ from funext fun s => funext (hu s)] at hsol
    refine ⟨hsol.1.mono hsub, ?_⟩
    intro s hs
    apply hsol.2 s (interior_mono (Icc_subset_Icc_right hσ₂) hs)
  have hhC := continuous_torusLift_slab (f := h) ((hh.mono hsub).continuousOn)
  have huC := continuous_torusLift_slab (f := u) hsol.1.continuousOn
  have hhOn : ContinuousOn (fun z : ℝ × Torus2 => h z.1 z.2) (Icc a σ ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hhC.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun z => z.2.1)).prodMk (continuous_snd.comp continuous_subtype_val))
  have hcurv := continuous_curvature_on_torus_slab S haσ hBs
  obtain ⟨hFc, hFle⟩ := continuousOn_iSup_norm_torus_slab
    (F := fun s y => curvature S (B s) y 0 1)
    ((continuous_apply 1).comp ((continuous_apply 0).comp hcurv))
  have hFin : IntervalIntegrable F volume a σ := hFc.intervalIntegrable_of_Icc haσ.le
  have hF₀ (s : ℝ) (hs : s ∈ Icc a σ) : 0 ≤ F s :=
    (norm_nonneg _).trans (hFle s hs 0)
  have hHs : ContinuousOn Hs (Icc a σ) := weighted_rowIntegral_continuousOn (hhC.norm.pow 2)
  have hHs₀ (s : ℝ) : 0 ≤ Hs s := integral_nonneg fun _ => sq_nonneg _
  have hH₀ : 0 ≤ H := intervalIntegral.integral_nonneg_of_forall haσ.le hHs₀
  have hN : 0 ≤ N := norm_nonneg S.bracket.toContinuousBilinearMap
  have hG : 1 ≤ G := Real.one_le_exp_iff.mpr
    (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg haσ.le hF₀))
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hexp {s : ℝ} (hs : s ∈ Ioc a σ) :
      Real.exp (2 * N * ∫ r in a..s, F r) ≤ G := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl hs.1.le hs.2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hF₀ r (Ioc_subset_Icc_self hr))
        hFin) (by positivity)
  have hsmooth (s : ℝ) (hs : s ∈ Ioc a σ) (p c k : ℝ)
      (hp : 0 < p) (hc : 0 < c) (hk : 0 ≤ k)
      (hb : (∫ y, ‖∫ r in a..min s σ, ∫ z, q (r - a) z (s - a) y (h r z)‖ ^ p) ≤
        (c * Real.exp (2 * N * ∫ r in a..s, F r) * (min s σ - a) ^ (1 / p)) ^ p *
          H ^ (p / 2)) :
      (∫ y, ‖u s y‖ ^ p) ^ (k / p) ≤ (c * G) ^ k * (s - a) ^ (k / p) * H ^ (k / 2) := by
    rw [min_eq_left hs.2] at hb
    simp only [← hu] at hb
    have hd := sub_pos.mpr hs.1
    refine weighted_root_smoothing (integral_nonneg fun _ => by positivity) (by positivity) hH₀
      hd hp hk (hb.trans ?_)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp hs) hc.le)
        (Real.rpow_nonneg hd.le _)) hp.le) (Real.rpow_nonneg hH₀ _)
  have hlag {s : ℝ} (hs : s ≤ σ) : 0 < t - s := sub_pos.mpr (hs.trans_lt hσt)
  have hlag₂ {s : ℝ} (hs : a ≤ s) : t - s ≤ 2 := by linarith
  have hKn (s : ℝ) (hs : s ∈ Icc a σ) (y : Torus2) : 0 ≤ K s y :=
    (torusHeatKernel_pos (hlag hs.2) _).le
  obtain ⟨hK, hKb⟩ := weighted_backwardHeat_slab (a := a) hσt x
  have hKC := continuous_torusLift_slab (f := K) hK.continuousOn
  have hRC : Continuous (fun z : Icc a σ × Torus2 => R z.1 z.2) := by
    change Continuous (fun z : Icc a σ × Torus2 =>
      (2 : ℝ) • Proofs.curvatureHeatAction S.bracket (curvature S (B z.1) z.2))
    exact ((Proofs.curvatureHeatAction S.bracket).continuous.comp hcurv).const_smul (2 : ℝ)
  have hUC := hKC.mul (huC.inner (hRC.clm_apply huC))
  have hJC := hKC.mul (huC.inner hhC)
  have hEc : ContinuousOn E (Icc a σ) := weighted_rowIntegral_continuousOn
    (hKC.mul (huC.norm.pow 2))
  have hDc : ContinuousOn D (Icc a σ) := weighted_rowIntegral_continuousOn
    (hKC.mul (weighted_continuous_covGradient_sq haσ S.bracket hBs
      (hsol.1.of_le (by simp))))
  have hPc : ContinuousOn (fun s => U s + J s) (Icc a σ) :=
    (weighted_rowIntegral_continuousOn hUC).add (weighted_rowIntegral_continuousOn hJC)
  have hEn (s : ℝ) (hs : s ∈ Icc a σ) : 0 ≤ E s :=
    integral_nonneg fun y => mul_nonneg (hKn s hs y) (sq_nonneg _)
  have hEd (s : ℝ) (hs : s ∈ Ioo a σ) :
      HasDerivAt E (2 * (U s + J s - D s)) s := by
    have hsol' : IsClassicalSolOn
        (fun r f y => covLapOneForm S.bracket (B r) f y + R r y (f y) + h r y) (Icc a σ) u := by
      convert hsol using 3
      funext y
      simp only [R, Proofs.curvatureHeatPotential_apply, covLapCurv]
    have hder := Proofs.hasDerivAt_integral_weighted_oneForm_norm_sq_forced
      S.bracket S.inner_bracket_left haσ hBs hRC hhC hsol' hK hKb hs
    change HasDerivAt E (2 * U s + 2 * J s - 2 * D s) s at hder
    convert hder using 1
    ring
  have hright (e : ℝ) : ContinuousOn (fun s => (t - s) ^ e) (Icc a σ) :=
    (continuous_const.sub continuous_id).continuousOn.rpow_const
      (fun _ hs => Or.inl (hlag hs.2).ne')
  have hRin : IntervalIntegrable rhs volume a σ := by
    have hc : ContinuousOn (fun s => (t - s) ^ (β - l) *
        (N * F s * H + (t - s) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Hs s) * Real.sqrt H))
        (uIcc a σ) := by
      rw [uIcc_of_le haσ.le]
      exact (hright _).mul (((continuousOn_const.mul hFc).mul continuousOn_const).add
        ((((hright _).mul (Real.continuous_sqrt.comp_continuousOn hHs))).mul continuousOn_const))
    simpa only [rhs, mul_assoc] using
      (weighted_time_rpow_integrable (e := -α + l) (by linarith)).mul_continuousOn hc
  have hBoundary : Tendsto (fun s => (s - a) ^ (-α) * (t - s) ^ β * E s)
      (𝓝[Icc a σ] a) (𝓝 0) := by
    let f (s : ℝ) := L * (C₀ * G) ^ 2 * H * ((s - a) ^ (1 - α) * (t - s) ^ (β - 1))
    have hf : ContinuousOn f (Icc a σ) := continuousOn_const.mul
      (((continuous_id.sub continuous_const).continuousOn.rpow_const
        (fun _ _ => Or.inr (by linarith))).mul (hright _))
    have hlim : Tendsto f (𝓝[Icc a σ] a) (𝓝 0) := by
      have hc := hf a (left_mem_Icc.mpr haσ.le)
      simpa only [ContinuousWithinAt, f, sub_self, Real.zero_rpow (by linarith : 1 - α ≠ 0),
        zero_mul, mul_zero] using hc
    apply tendsto_const_nhds.squeeze' hlim
    · exact (eventually_mem_nhdsWithin (a := a) (s := Icc a σ)).mono fun s hs =>
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.1) _)
          (Real.rpow_nonneg (hlag hs.2).le _)) (hEn s hs)
    · filter_upwards [eventually_mem_nhdsWithin (a := a) (s := Icc a σ)] with s hs
      rcases hs.1.eq_or_lt with rfl | hsa
      · simp only [f, sub_self, Real.zero_rpow (neg_ne_zero.mpr hα₀.ne'),
          Real.zero_rpow (by linarith : 1 - α ≠ 0), zero_mul, mul_zero, le_refl]
      have hsi : s ∈ Ioc a σ := ⟨hsa, hs.2⟩
      have hd := sub_pos.mpr hsa
      have hτ := hlag hs.2
      have hLp := hsmooth s hsi 2 C₀ 2 (by norm_num) hC₀ (by norm_num)
        (hU₀ S hB hq haσ hsa (hs.2.trans hσ₂) hhOn)
      norm_num [Real.rpow_two] at hLp
      have hle : E s ≤ L / (t - s) * ∫ y, ‖u s y‖ ^ 2 := by
        rw [← integral_const_mul]
        have hrow := huC.comp (continuous_const (y := (⟨s, hs⟩ : Icc a σ)) |>.prodMk continuous_id)
        have hKrow := hKC.comp
          (continuous_const (y := (⟨s, hs⟩ : Icc a σ)) |>.prodMk continuous_id)
        apply integral_mono
          ((hKrow.mul (hrow.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((continuous_const.mul (hrow.norm.pow 2)).integrable_of_hasCompactSupport
            (.of_compactSpace _))
        intro y
        exact mul_le_mul_of_nonneg_right
          ((hKernel _ hτ (hlag₂ hs.1) x).1 y) (sq_nonneg _)
      calc
        _ ≤ (s - a) ^ (-α) * (t - s) ^ β * (L / (t - s) * ((C₀ * G) ^ 2 * (s - a) * H)) :=
          mul_le_mul_of_nonneg_left
            (hle.trans (mul_le_mul_of_nonneg_left hLp (by positivity))) (by positivity)
        _ = f s := by
          have hd' := Real.rpow_add hd (-α) 1
          have hτ' := Real.rpow_add hτ β (-1)
          rw [Real.rpow_one, show -α + 1 = 1 - α by ring] at hd'
          rw [Real.rpow_neg_one, ← sub_eq_add_neg] at hτ'
          dsimp [f]
          rw [hd', hτ', div_eq_mul_inv]
          ring
  change IntegrableOn (fun s => (s - a) ^ (-α) * (t - s) ^ β * D s) (Ioc a σ) ∧
    (∫ s in a..σ, (s - a) ^ (-α) * (t - s) ^ β * D s) ≤
      C * G ^ 2 * ∫ s in a..σ, rhs s
  rw [← intervalIntegral.integral_const_mul]
  refine weighted_energy_integral_le haσ hσt hα₀ hα₁ hβ hEc hDc hPc hEn hEd
    (hRin.const_mul (C * G ^ 2)) ?_ hBoundary
  intro s hs
  have hs' : s ∈ Icc a σ := Ioo_subset_Icc_self hs
  have hsi : s ∈ Ioc a σ := ⟨hs.1, hs.2.le⟩
  have hτ := hlag hs.2.le
  have hd := sub_pos.mpr hs.1
  let row (y : Torus2) : Icc a σ × Torus2 := (⟨s, hs'⟩, y)
  have hrow : Continuous row := continuous_const.prodMk continuous_id
  have hKn' := hKn s hs'
  have hKc : Continuous (K s) := hKC.comp hrow
  have huc : Continuous (u s) := huC.comp hrow
  have hhc : Continuous (h s) := hhC.comp hrow
  obtain ⟨hSup, hLp⟩ := hKernel _ hτ (hlag₂ hs.1.le) x
  have hSp₂ := hsmooth s hsi (2 / l) C₂ 2 (by linarith) hC₂ (by norm_num)
    (hU₂ S hB hq haσ hs.1 (hs.2.le.trans hσ₂) hhOn)
  have he₂ : 2 / (2 / l) = l := by field_simp
  rw [he₂] at hSp₂
  norm_num [Real.rpow_two] at hSp₂
  have hElp := (weighted_torus_energy_le hL hτ hl₀ hl hKc huc.norm hKn'
    (fun y => norm_nonneg (u s y)) hLp).trans
      (mul_le_mul_of_nonneg_left hSp₂ (by positivity))
  have hEbound : E s ≤ A * G ^ 2 * ((s - a) ^ l * (t - s) ^ (-l)) * H := by
    refine hElp.trans_eq ?_
    dsimp [A]
    ring
  have hPotential : U s ≤ (2 * N * F s) * E s := by
    dsimp only [U, E]
    rw [← integral_const_mul]
    apply integral_mono
      ((hUC.comp hrow).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_const.mul (hKc.mul (huc.norm.pow 2))).integrable_of_hasCompactSupport
        (.of_compactSpace _))
    intro y
    have hp := (Proofs.norm_curvatureHeatPotential_bracket_le S (B s) y).trans
      (mul_le_mul_of_nonneg_left (hFle s hs' y) (by positivity : 0 ≤ 2 * N))
    have hinner := (real_inner_le_norm (u s y) (R s y (u s y))).trans
      (mul_le_mul_of_nonneg_left
        (((R s y).le_opNorm (u s y)).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))
        (norm_nonneg _))
    calc
      K s y * inner ℝ (u s y) (R s y (u s y)) ≤
          K s y * (‖u s y‖ * (2 * N * F s * ‖u s y‖)) :=
        mul_le_mul_of_nonneg_left hinner (hKn' y)
      _ = _ := by dsimp; ring
  have hSp₁ := hsmooth s hsi (1 / l) C₁ 1 (by linarith) hC₁ (by norm_num)
    (hU₁ S hB hq haσ hs.1 (hs.2.le.trans hσ₂) hhOn)
  rw [show 1 / (1 / l) = l by simp, Real.rpow_one] at hSp₁
  have hKulp := (weighted_torus_L2_le hL hτ hl₀ hl hKc huc.norm hKn'
    (fun y => norm_nonneg (u s y)) hSup hLp).trans
      (mul_le_mul_of_nonneg_left hSp₁ (by positivity))
  have hForce : J s ≤ M * G * ((s - a) ^ l * (t - s) ^ (-(1 / 2 + l))) *
      Real.sqrt (Hs s) * Real.sqrt H := by
    have hcs := weighted_integral_mul_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (hKc.mul huc.norm) hhc.norm (fun y => mul_nonneg (hKn' y) (norm_nonneg _))
      (fun y => norm_nonneg (h s y))
    simp only [Real.rpow_two] at hcs
    have hinner : J s ≤ ∫ y, (K s y * ‖u s y‖) * ‖h s y‖ := by
      apply integral_mono ((hJC.comp hrow).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((hKc.mul huc.norm).mul hhc.norm).integrable_of_hasCompactSupport (.of_compactSpace _))
      intro y
      change K s y * inner ℝ (u s y) (h s y) ≤ (K s y * ‖u s y‖) * ‖h s y‖
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (real_inner_le_norm (u s y) (h s y)) (hKn' y)
    refine (hinner.trans (hcs.trans (mul_le_mul_of_nonneg_right hKulp ?_))).trans_eq ?_
    · exact Real.rpow_nonneg (hHs₀ s) _
    · dsimp [M, Hs]
      simp only [Real.sqrt_eq_rpow]
      ring
  let w := (s - a) ^ (-α) * (t - s) ^ β
  let T := (s - a) ^ (-α + l) * (t - s) ^ (β - l)
  let P := N * F s * H
  let Q := (t - s) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Hs s) * Real.sqrt H
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg hN (hF₀ s hs')) hH₀
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hupp := hPotential.trans (mul_le_mul_of_nonneg_left hEbound
    (by have := hF₀ s hs'; positivity))
  have hwT : w * ((s - a) ^ l * (t - s) ^ (-l)) = T := by
    dsimp [w, T]
    rw [show β - l = β + -l by ring, Real.rpow_add hd, Real.rpow_add hτ]
    ring
  change w * (U s + J s) ≤ C * G ^ 2 * (T * (P + Q))
  calc
    _ ≤ w * ((2 * N * F s) * (A * G ^ 2 * ((s - a) ^ l * (t - s) ^ (-l)) * H) +
        M * G * ((s - a) ^ l * (t - s) ^ (-(1 / 2 + l))) *
          Real.sqrt (Hs s) * Real.sqrt H) :=
      mul_le_mul_of_nonneg_left (add_le_add hupp hForce) hw
    _ = (2 * A) * G ^ 2 * (T * P) + M * G * (T * Q) := by
      rw [show -(1 / 2 + l) = -l + -(1 / 2 : ℝ) by ring, Real.rpow_add hτ, ← hwT]
      dsimp [P, Q]
      ring
    _ ≤ C * G ^ 2 * (T * P) + C * G ^ 2 * (T * Q) := by
      apply add_le_add
      · gcongr
        exact le_max_left _ _
      · gcongr
        · exact le_max_right _ _
        · exact le_self_pow₀ hG (by norm_num)
    _ = _ := by ring

/-- Internal (L12535–12540, `e:uh_derivative_estimate2`, proof L12565; no jump, Q4). The
previous lemma at `α = 1/4`, `β = 1/2`, `λ = 3/8`:
`‖(s − a)^{−1/8} (t − s)^{1/4} 𝔭^{1/2} ∇_B u_h‖²_{L²((a,σ)×𝕋²)}
≤ C G² (1 + ‖ad‖ ∫_a^σ ‖F_B‖_∞) (σ − a)^{1/8} (t − a)^{1/8} H`
(the source's `(1 + 𝓕_{σ,0})³` is replaced by the `L¹_t L^∞_x` part it dominates, a
strengthening since `‖F‖_{L¹L^∞} ≤ 𝓕_{σ,0}`; FINDINGS note; the jump case Q2 may need `𝓕`). The
`‖F‖_∞` term: `(s − a)^{1/8} (t − s)^{1/8} ≤ (σ − a)^{1/8} (t − a)^{1/8}`; the `h` term:
Cauchy–Schwarz in `s` and `∫_a^σ (s − a)^{1/4} (t − s)^{−3/4} ≤ 4 (σ − a)^{1/4} (t − a)^{1/4}`. -/
theorem exists_integral_weighted_covGradient_duhamel_shift_le_eighth :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ t : ℝ}
      {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {h u : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Icc a (a + 2)) B →
      IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q →
      a < σ → σ < t → t ≤ a + 2 →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h z.1 (torusProj z.2))
        (Icc a (a + 2) ×ˢ univ) →
      (∀ s x', u s x' = ∫ r in a..s, ∫ y, q (r - a) y (s - a) x' (h r y)) →
      ∀ x : Torus2,
        IntegrableOn (fun s => (s - a) ^ (-(1 / 4 : ℝ)) * (t - s) ^ (1 / 2 : ℝ) *
            ∫ y, torusHeatKernel (t - s) (x - y) * ∑ i : Fin 2, ∑ j : Fin 2,
              ‖covD S.bracket (B s) j (fun z => u s z i) y‖ ^ 2) (Ioc a σ) ∧
          (∫ s in a..σ, (s - a) ^ (-(1 / 4 : ℝ)) * (t - s) ^ (1 / 2 : ℝ) *
            ∫ y, torusHeatKernel (t - s) (x - y) * ∑ i : Fin 2, ∑ j : Fin 2,
              ‖covD S.bracket (B s) j (fun z => u s z i) y‖ ^ 2) ≤
          C * Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2 *
            (1 + ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) *
            (σ - a) ^ (1 / 8 : ℝ) * (t - a) ^ (1 / 8 : ℝ) *
            ∫ r in a..σ, ∫ y, ‖h r y‖ ^ 2 := by
  obtain ⟨C, hC, hEst⟩ := exists_integral_weighted_covGradient_duhamel_shift_le
    (n := n) (𝔤 := 𝔤) (V := V) (α := 1 / 4) (β := 1 / 2) (l := 3 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨2 * C, by positivity, ?_⟩
  intro S a σ t B q h u hB hq haσ hσt ht hh hu x
  obtain ⟨hI, hbound⟩ := hEst S hB hq haσ hσt ht hh hu x
  refine ⟨hI, hbound.trans ?_⟩
  rw [show -(1 / 4 : ℝ) + 3 / 8 = 1 / 8 by norm_num,
    show (1 / 2 : ℝ) - 3 / 8 = 1 / 8 by norm_num]
  let N := ‖S.bracket.toContinuousBilinearMap‖
  let F (s : ℝ) := ⨆ y : Torus2, ‖curvature S (B s) y 0 1‖
  let Hs (s : ℝ) := ∫ y, ‖h s y‖ ^ 2
  let H := ∫ s in a..σ, Hs s
  let G := Real.exp (2 * N * ∫ s in a..σ, F s)
  let W (s : ℝ) := (s - a) ^ (1 / 8 : ℝ) * (t - s) ^ (1 / 8 : ℝ)
  let w (s : ℝ) := (s - a) ^ (1 / 8 : ℝ) * (t - s) ^ (-(3 / 8 : ℝ))
  let M := (σ - a) ^ (1 / 8 : ℝ) * (t - a) ^ (1 / 8 : ℝ)
  have hsub : Icc a σ ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a (a + 2) ×ˢ univ :=
    prod_mono (Icc_subset_Icc_right (hσt.le.trans ht)) Subset.rfl
  have hcurv := continuous_curvature_on_torus_slab S haσ
    ((hB.1.mono hsub).of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
  obtain ⟨hFc, hFle⟩ := continuousOn_iSup_norm_torus_slab
    (F := fun s y => curvature S (B s) y 0 1)
    ((continuous_apply 1).comp ((continuous_apply 0).comp hcurv))
  have hF₀ (s : ℝ) (hs : s ∈ Icc a σ) : 0 ≤ F s :=
    (norm_nonneg _).trans (hFle s hs 0)
  have hFi : IntervalIntegrable F volume a σ := hFc.intervalIntegrable_of_Icc haσ.le
  have hhC := continuous_torusLift_slab (f := h) ((hh.mono hsub).continuousOn)
  have hHs : ContinuousOn Hs (Icc a σ) := weighted_rowIntegral_continuousOn (hhC.norm.pow 2)
  have hHs₀ (s : ℝ) : 0 ≤ Hs s := integral_nonneg fun _ => sq_nonneg _
  have hH₀ : 0 ≤ H := intervalIntegral.integral_nonneg_of_forall haσ.le hHs₀
  have hN : 0 ≤ N := norm_nonneg S.bracket.toContinuousBilinearMap
  have hX : 0 ≤ N * ∫ s in a..σ, F s :=
    mul_nonneg hN (intervalIntegral.integral_nonneg haσ.le hF₀)
  have haτ := haσ.trans hσt
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlag (s : ℝ) (hs : s ∈ Icc a σ) : 0 < t - s := sub_pos.mpr (hs.2.trans_lt hσt)
  have hcL : Continuous (fun s => (s - a) ^ (1 / 8 : ℝ)) :=
    (continuous_id.sub continuous_const).rpow_const (fun _ => Or.inr (by norm_num))
  have hcR (e : ℝ) : ContinuousOn (fun s => (t - s) ^ e) (Icc a σ) :=
    (continuous_const.sub continuous_id).continuousOn.rpow_const
      (fun s hs => Or.inl (hlag s hs).ne')
  have hWc : ContinuousOn W (Icc a σ) := hcL.continuousOn.mul (hcR _)
  have hwc : ContinuousOn w (Icc a σ) := hcL.continuousOn.mul (hcR _)
  have hgc := Real.continuous_sqrt.comp_continuousOn hHs
  have hWle (s : ℝ) (hs : s ∈ Icc a σ) : W s ≤ M := by
    apply mul_le_mul
    · exact Real.rpow_le_rpow (sub_nonneg.mpr hs.1) (by linarith [hs.2]) (by norm_num)
    · exact Real.rpow_le_rpow (hlag s hs).le (by linarith [hs.1]) (by norm_num)
    · exact Real.rpow_nonneg (hlag s hs).le _
    · exact Real.rpow_nonneg (sub_nonneg.mpr haσ.le) _
  have hCurv : (∫ s in a..σ, W s * (N * F s * H)) ≤ (N * ∫ s in a..σ, F s) * M * H := by
    calc
      _ ≤ ∫ s in a..σ, M * (N * F s * H) := by
        have hc : ContinuousOn (fun s => N * F s * H) (Icc a σ) :=
          (continuousOn_const.mul hFc).mul continuousOn_const
        exact intervalIntegral.integral_mono_on haσ.le
          ((hWc.mul hc).intervalIntegrable_of_Icc haσ.le)
          ((continuousOn_const.mul hc).intervalIntegrable_of_Icc haσ.le)
          (fun s hs => mul_le_mul_of_nonneg_right (hWle s hs)
            (mul_nonneg (mul_nonneg hN (hF₀ s hs)) hH₀))
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_const_mul]
        ring
  have hwSq : (∫ s in a..σ, w s ^ 2) ≤ (2 * M) ^ 2 := by
    calc
      _ ≤ ∫ s in a..σ, (σ - a) ^ (1 / 4 : ℝ) * (t - s) ^ (-(3 / 4 : ℝ)) := by
        apply intervalIntegral.integral_mono_on haσ.le
          ((hwc.pow 2).intervalIntegrable_of_Icc haσ.le)
          ((continuousOn_const.mul (hcR _)).intervalIntegrable_of_Icc haσ.le)
        intro s hs
        change ((s - a) ^ (1 / 8 : ℝ) * (t - s) ^ (-(3 / 8 : ℝ))) ^ 2 ≤ _
        rw [mul_pow, ← Real.rpow_mul_natCast (sub_nonneg.mpr hs.1),
          ← Real.rpow_mul_natCast (hlag s hs).le]
        norm_num
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (sub_nonneg.mpr hs.1) (by linarith [hs.2]) (by norm_num))
          (Real.rpow_nonneg (hlag s hs).le _)
      _ ≤ (2 * M) ^ 2 := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun z : ℝ => z ^ (-(3 / 4 : ℝ))) t,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ)))]
        dsimp [M]
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (sub_nonneg.mpr haσ.le),
          ← Real.rpow_mul_natCast (sub_nonneg.mpr haτ.le)]
        norm_num
        have hleft : 0 ≤ (σ - a) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (sub_nonneg.mpr haσ.le) _
        have hright : 0 ≤ (t - σ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (sub_nonneg.mpr hσt.le) _
        nlinarith only [mul_nonneg hleft hright]
  have hcs : (∫ s in a..σ, w s * Real.sqrt (Hs s)) ≤
      Real.sqrt (∫ s in a..σ, w s ^ 2) * Real.sqrt H := by
    let μ := volume.restrict (Ioc a σ)
    have haew : 0 ≤ᵐ[μ] w :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _)
          (Real.rpow_nonneg (hlag s (Ioc_subset_Icc_self hs)).le _)
    have haeg : 0 ≤ᵐ[μ] fun s => Real.sqrt (Hs s) :=
      Eventually.of_forall fun s => Real.sqrt_nonneg _
    have hwMem : MemLp w 2 μ :=
      (memLp_two_iff_integrable_sq ((hwc.mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc)).2 ((hwc.pow 2).intervalIntegrable_of_Icc haσ.le).1
    have hgMem : MemLp (fun s => Real.sqrt (Hs s)) 2 μ :=
      (memLp_two_iff_integrable_sq ((hgc.mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc)).2 ((hgc.pow 2).intervalIntegrable_of_Icc haσ.le).1
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two haew haeg
      (by simpa using hwMem) (by simpa using hgMem)
    simp only [Real.rpow_two, Real.sq_sqrt (hHs₀ _)] at h
    simpa only [H, intervalIntegral.integral_of_le haσ.le, Real.sqrt_eq_rpow] using h
  have hForce : (∫ s in a..σ, w s * Real.sqrt (Hs s) * Real.sqrt H) ≤ 2 * M * H := by
    rw [intervalIntegral.integral_mul_const]
    have hsqrt : Real.sqrt (∫ s in a..σ, w s ^ 2) ≤ 2 * M :=
      (Real.sqrt_le_iff).2 ⟨by positivity, hwSq⟩
    calc
      _ ≤ (2 * M * Real.sqrt H) * Real.sqrt H :=
        mul_le_mul_of_nonneg_right (hcs.trans (mul_le_mul_of_nonneg_right hsqrt (by positivity)))
          (by positivity)
      _ = _ := by rw [mul_assoc, ← sq, Real.sq_sqrt hH₀]
  change C * G ^ 2 * (∫ s in a..σ, W s *
      (N * F s * H + (t - s) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Hs s) * Real.sqrt H)) ≤
    2 * C * G ^ 2 * (1 + N * ∫ s in a..σ, F s) *
      (σ - a) ^ (1 / 8 : ℝ) * (t - a) ^ (1 / 8 : ℝ) * H
  have hSplit : (∫ s in a..σ, W s *
      (N * F s * H + (t - s) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Hs s) * Real.sqrt H)) =
      (∫ s in a..σ, W s * (N * F s * H)) +
        ∫ s in a..σ, w s * Real.sqrt (Hs s) * Real.sqrt H := by
    have hc₁ : ContinuousOn (fun s => W s * (N * F s * H)) (Icc a σ) :=
      hWc.mul ((continuousOn_const.mul hFc).mul continuousOn_const)
    have hc₂ : ContinuousOn (fun s => w s * Real.sqrt (Hs s) * Real.sqrt H) (Icc a σ) :=
      (hwc.mul hgc).mul continuousOn_const
    rw [← intervalIntegral.integral_add (hc₁.intervalIntegrable_of_Icc haσ.le)
      (hc₂.intervalIntegrable_of_Icc haσ.le)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le haσ.le] at hs
    have hpow := Real.rpow_add (hlag s hs) (1 / 8) (-(1 / 2))
    rw [show (1 / 8 : ℝ) + -(1 / 2) = -(3 / 8) by norm_num] at hpow
    dsimp [W, w]
    rw [hpow]
    ring
  rw [hSplit]
  have hsum := add_le_add hCurv hForce
  have hM' : 0 ≤ M * H := mul_nonneg hM hH₀
  have hcap : (N * ∫ s in a..σ, F s) * M * H + 2 * M * H ≤
      2 * (1 + N * ∫ s in a..σ, F s) * M * H := by
    nlinarith only [mul_nonneg hX hM']
  calc
    _ ≤ C * G ^ 2 * (2 * (1 + N * ∫ s in a..σ, F s) * M * H) :=
      mul_le_mul_of_nonneg_left (hsum.trans hcap) (by positivity)
    _ = _ := by dsimp [M]; ring

end YangMillsGlobal

end
