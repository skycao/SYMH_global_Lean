/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.LocalTheory.SchauderInterfaces

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.SchauderAndParaproduct
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.Bracket

/-! # Weighted Schauder assembly

TeX L8640–8700. The input and lag cutoffs restrict the contributing dyadic blocks.
The finite count of comparable input scales and the geometric tail control their sum.
The last part supplies the §8 trichotomy (L10178–10200) with the Lie and skew identities
of the combined action and the covariant heat kernel of the pair (L8213–8241).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem dyadicInputLagOverlap_iff_mem_timeWindow {M N t : ℝ}
    (hM : 0 < M) (hN : 0 < N) :
    dyadicInputLagOverlap M N t ↔
      t ∈ Icc ((1 / 16 : ℝ) / M ^ 2 + (1 / 16 : ℝ) / N ^ 2)
        (16 / M ^ 2 + 16 / N ^ 2) := by
  have scaledWindow {A u : ℝ} (hA : 0 < A) :
      A ^ 2 * u ∈ Icc (1 / 16 : ℝ) 16 ↔ u ∈ Icc ((1 / 16 : ℝ) / A ^ 2) (16 / A ^ 2) := by
    have hA2 := pow_pos hA 2
    simp only [mem_Icc, div_le_iff₀ hA2, le_div_iff₀ hA2, mul_comm u]
  simp only [dyadicInputLagOverlap, scaledWindow hM, scaledWindow hN, mem_Icc]
  constructor
  · rintro ⟨s, ⟨hslo, hshi⟩, hlaglo, hlaghi⟩
    exact ⟨by linarith only [hslo, hlaglo], by linarith only [hshi, hlaghi]⟩
  · intro ⟨htlo, hthi⟩
    have hMwindow : (1 / 16 : ℝ) / M ^ 2 ≤ 16 / M ^ 2 := by
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg M)
    have hNwindow : (1 / 16 : ℝ) / N ^ 2 ≤ 16 / N ^ 2 := by
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg N)
    refine ⟨max ((1 / 16 : ℝ) / M ^ 2) (t - 16 / N ^ 2),
      ⟨le_max_left _ _, max_le hMwindow (by linarith only [hthi])⟩, ?_, ?_⟩
    · have hmax : max ((1 / 16 : ℝ) / M ^ 2) (t - 16 / N ^ 2) ≤
          t - (1 / 16 : ℝ) / N ^ 2 :=
        max_le (by linarith only [htlo]) (by linarith only [hNwindow])
      linarith only [hmax]
    · linarith only [le_max_right ((1 / 16 : ℝ) / M ^ 2) (t - 16 / N ^ 2)]

omit [FiniteDimensional ℝ 𝔤] [CompleteSpace E] in
/-- TeX L8653–8667. The sum of the closed input and lag windows is closed.
Outside it the time-localised output vanishes on a neighbourhood, so every word vanishes. -/
theorem spaceTimeDerivativeWord_dyadicDuhamel_input_cutoff_eq_zero
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : SchauderCylinderField (OneFormVal 𝔤))
    (K : OperatorKernel E) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {T M N t : ℝ} (hM : 0 < M) (hN : 0 < N) (ht : t ∈ Ioc (0 : ℝ) T)
    (h : ¬ dyadicInputLagOverlap M N t) (f : SchauderCylinderField E)
    (w : List (Option (Fin 2))) (x : Torus2) :
    spaceTimeDerivativeWord act B T
      (dyadicDuhamel K χ N (fun s y => dyadicCutoffN χ M s • f s y)) w t x = 0 := by
  let U : Set ℝ := (Icc ((1 / 16 : ℝ) / M ^ 2 + (1 / 16 : ℝ) / N ^ 2)
    (16 / M ^ 2 + 16 / N ^ 2))ᶜ
  have hopen : IsOpen U := isClosed_Icc.isOpen_compl
  have htU : t ∈ U := fun htWindow =>
    h ((dyadicInputLagOverlap_iff_mem_timeWindow hM hN).2 htWindow)
  let φ := dyadicDuhamel K χ N (fun s y => dyadicCutoffN χ M s • f s y)
  have hφ (r : ℝ) (hr : r ∈ U) (z : Torus2) : φ r z = 0 := by
    have hno : ¬ dyadicInputLagOverlap M N r := fun hor =>
      hr ((dyadicInputLagOverlap_iff_mem_timeWindow hM hN).1 hor)
    have hzero (s : ℝ) (y : Torus2) :
        dyadicKernel K χ N r z s y (dyadicCutoffN χ M s • f s y) = 0 := by
      by_cases hin : χ (M ^ 2 * s) = 0
      · simp [dyadicCutoffN, hin]
      · have hlag : χ (N ^ 2 * (r - s)) = 0 := by
          by_contra hne
          exact hno ⟨s, hχ.2.2.1 (Function.mem_support.mpr hin),
            hχ.2.2.1 (Function.mem_support.mpr hne)⟩
        simp [dyadicKernel, dyadicCutoffN, hlag]
    unfold φ dyadicDuhamel
    simp only [hzero, integral_zero]
  have hword : ∀ r ∈ U, r ∈ Ioc 0 T → ∀ z,
      spaceTimeDerivativeWord act B T φ w r z = 0 := by
    induction w with
    | nil => exact fun r hr _ z => hφ r hr z
    | cons letter w ih =>
        intro r hr hrT z
        cases letter with
        | none =>
            have htime : (fun a => spaceTimeDerivativeWord act B T φ w a z)
                =ᶠ[𝓝[Ioc 0 T] r] (0 : ℝ → E) := by
              filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hr),
                eventually_mem_nhdsWithin] with a ha haT
              exact ih a ha haT z
            change derivWithin (fun a => spaceTimeDerivativeWord act B T φ w a z)
              (Ioc 0 T) r = 0
            simp only [htime.derivWithin_eq_of_mem hrT, derivWithin_zero, Pi.zero_apply]
        | some i =>
            have hslice : spaceTimeDerivativeWord act B T φ w r = fun _ => 0 :=
              funext (ih r hr hrT)
            simp [spaceTimeDerivativeWord, hslice, covD, torusPartial]
  exact hword t htU ht x

private theorem dyadicInputLagOverlap_scale_trichotomy {K M N t : ℝ}
    (hK : 0 < K) (hM : 0 < M) (hN : 0 < N) (ht : K ^ 2 * t ∈ Icc (1 / 16 : ℝ) 16)
    (hoverlap : dyadicInputLagOverlap M N t) :
    (K ≤ 32 * M ∧ M ≤ 32 * K ∧ M ≤ 32 * N) ∨
      (K ≤ 32 * N ∧ N ≤ 32 * K ∧ N ≤ 32 * M) := by
  classical
  obtain ⟨s, hs, hlag⟩ := hoverlap
  let χ : ℝ → ℝ := (Icc (1 / 16 : ℝ) 16).indicator (fun _ => 1)
  have hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 := by
    intro u hu
    by_contra hm
    exact Function.mem_support.mp hu (indicator_of_notMem hm _)
  have hnonzero {u : ℝ} (hu : u ∈ Icc (1 / 16 : ℝ) 16) : χ u ≠ 0 := by
    simpa only [χ, indicator_of_mem hu] using (one_ne_zero : (1 : ℝ) ≠ 0)
  exact lag_support_trichotomy hSupp hK hM hN (hnonzero ht) (hnonzero hlag) (hnonzero hs)

private theorem rpow_le_mul_of_dyadic_scale_comparable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ 32 * b) (hba : b ≤ 32 * a) (e : ℝ) :
    a ^ e ≤ max ((32 : ℝ) ^ e) ((1 / 32 : ℝ) ^ e) * b ^ e := by
  rcases le_total 0 e with he | he
  · calc
      a ^ e ≤ (32 * b) ^ e := Real.rpow_le_rpow ha.le hab he
      _ = (32 : ℝ) ^ e * b ^ e := Real.mul_rpow (by norm_num) hb.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hb.le _)
  · have hlo : (1 / 32 : ℝ) * b ≤ a := by linarith only [hba]
    calc
      a ^ e ≤ ((1 / 32 : ℝ) * b) ^ e := Real.rpow_le_rpow_of_nonpos (by positivity) hlo he
      _ = (1 / 32 : ℝ) ^ e * b ^ e := Real.mul_rpow (by norm_num) hb.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hb.le _)

open Classical in
/-- TeX L8667–8685. The nearby scales lie within a bounded dyadic ratio of the output
time scale. On the remaining scales use the geometric series with exponent
β' - β - η < 0, and compare the output weight to the maximum of the two endpoint powers. -/
theorem exists_weighted_dyadic_input_majorant_tsum_le
    {β β' η ν : ℝ} (hgap : β' < β + η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T t : ℝ} {j l : ℕ},
      0 < T → T ≤ 1 / 128 → t ∈ Ioc (0 : ℝ) T →
      lowDyadicScale T ≤ (2 : ℝ) ^ j → lowDyadicScale T ≤ (2 : ℝ) ^ l →
      ((2 : ℝ) ^ l) ^ 2 * t ∈ Icc (1 / 16 : ℝ) 16 →
      let N := (2 : ℝ) ^ j
      let K := (2 : ℝ) ^ l
      (∑' m : ℕ,
        if lowDyadicScale T ≤ (2 : ℝ) ^ m ∧ dyadicInputLagOverlap ((2 : ℝ) ^ m) N t
        then min
          (ENNReal.ofReal (((2 : ℝ) ^ m) ^ (-η)))
          (ENNReal.ofReal (N ^ (β - β') * ((2 : ℝ) ^ m) ^ (β' - β - η)))
        else (0 : ℝ≥0∞)) * ENNReal.ofReal (K ^ ν) ≤
        ENNReal.ofReal C * schauderWeightedScale T N η ν := by
  let gap := β + η - β'
  have hgapPos : 0 < gap := sub_pos.mpr hgap
  have hExp : -gap = β' - β - η := by dsimp [gap]; ring
  obtain ⟨A, hA, hMax⟩ := exists_rpow_le_mul_max_of_le_of_le_mul
    (e := ν - η) (c := 1024) (by norm_num)
  obtain ⟨G, hG, hTail⟩ := sum_dyadic_tail_rpow_neg_le hgapPos
  let P (e : ℝ) := max ((32 : ℝ) ^ e) ((1 / 32 : ℝ) ^ e)
  have hP (e : ℝ) : 0 < P e :=
    (Real.rpow_pos_of_pos (by norm_num) e).trans_le (le_max_left _ _)
  have hPnear := hP (-η)
  have hPfar := hP ν
  let Cnear := 11 * (P (-η) * A)
  let Cfar := P ν * (G * (1 / 32 : ℝ) ^ (-gap))
  have hCnear : 0 < Cnear := by dsimp only [Cnear]; positivity
  have hCfar : 0 < Cfar := by dsimp only [Cfar]; positivity
  refine ⟨Cnear + Cfar, add_pos hCnear hCfar, ?_⟩
  intro T t j l hT hTsmall _ht _hNlo hKlo htWindow
  let d (m : ℕ) := (2 : ℝ) ^ m
  let N := d j
  let K := d l
  let W := max (N ^ (ν - η)) (lowDyadicScale T ^ (ν - η))
  have hd (m : ℕ) : 0 < d m := by dsimp [d]; positivity
  have hKpos : 0 < K := hd l
  have hNpos : 0 < N := hd j
  have hloPos : 0 < lowDyadicScale T := by
    obtain ⟨k, hk⟩ := exists_lowDyadicScale_eq_two_pow hT hTsmall
    rw [hk]
    exact hd k
  have hW : 0 ≤ W := (Real.rpow_nonneg hNpos.le _).trans (le_max_left _ _)
  let active (m : ℕ) : Prop := lowDyadicScale T ≤ d m ∧ dyadicInputLagOverlap (d m) N t
  let near (m : ℕ) : Prop := K ≤ 32 * d m ∧ d m ≤ 32 * K ∧ d m ≤ 32 * N
  let term (m : ℕ) := min (d m ^ (-η)) (N ^ (β - β') * d m ^ (-gap)) * K ^ ν
  have hterm (m : ℕ) : 0 ≤ term m := by
    dsimp only [term]
    exact mul_nonneg (le_min (by positivity) (by positivity)) (by positivity)
  change (∑' m : ℕ, if active m then min (ENNReal.ofReal (d m ^ (-η)))
    (ENNReal.ofReal (N ^ (β - β') * d m ^ (β' - β - η))) else 0) * ENNReal.ofReal (K ^ ν) ≤
      ENNReal.ofReal (Cnear + Cfar) * ENNReal.ofReal W
  rw [← ENNReal.tsum_mul_right, ← ENNReal.ofReal_mul' hW]
  refine ENNReal.tsum_le_of_sum_range_le fun L => ?_
  simp only [ite_mul, zero_mul, ← Finset.sum_filter, ← hExp, ← ENNReal.ofReal_min,
    ← ENNReal.ofReal_mul' (Real.rpow_nonneg hKpos.le ν)]
  let S := (Finset.range L).filter active
  let Snear := S.filter near
  let Sfar := S.filter fun m => ¬ near m
  change (∑ m ∈ S, ENNReal.ofReal (term m)) ≤ ENNReal.ofReal ((Cnear + Cfar) * W)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => hterm m)]
  apply ENNReal.ofReal_le_ofReal
  have hnearSum : (∑ m ∈ Snear, term m) ≤ Cnear * W := by
    have hcard : Snear.card ≤ 11 := by
      refine (Finset.card_le_card ?_).trans (card_filter_dyadic_sim_le K L)
      intro m hm
      obtain ⟨hmS, hmNear⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmS).1, hmNear.1, hmNear.2.1⟩
    calc
      (∑ m ∈ Snear, term m) ≤ ∑ _m ∈ Snear, (P (-η) * A) * W := by
        apply Finset.sum_le_sum
        intro m hm
        have hmNear : near m := (Finset.mem_filter.mp hm).2
        have hKN : K ≤ 1024 * N := by linarith only [hmNear.1, hmNear.2.2]
        calc
          term m ≤ d m ^ (-η) * K ^ ν :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hKpos.le _)
          _ ≤ (P (-η) * K ^ (-η)) * K ^ ν :=
            mul_le_mul_of_nonneg_right
              (rpow_le_mul_of_dyadic_scale_comparable (hd m) hKpos hmNear.2.1 hmNear.1 (-η))
              (Real.rpow_nonneg hKpos.le _)
          _ = P (-η) * K ^ (ν - η) := by rw [sub_eq_add_neg, Real.rpow_add hKpos]; ring
          _ ≤ (P (-η) * A) * W := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hMax _ _ _ hloPos hKlo hKN) hPnear.le
      _ = (Snear.card : ℝ) * ((P (-η) * A) * W) := by simp
      _ ≤ 11 * ((P (-η) * A) * W) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = Cnear * W := by dsimp only [Cnear]; ring
  have hfarScales {m : ℕ} (hm : m ∈ Sfar) :
      K ≤ 32 * N ∧ N ≤ 32 * K ∧ N ≤ 32 * d m := by
    obtain ⟨hmS, hmNotNear⟩ := Finset.mem_filter.mp hm
    have hmOverlap : dyadicInputLagOverlap (d m) N t := (Finset.mem_filter.mp hmS).2.2
    exact (dyadicInputLagOverlap_scale_trichotomy hKpos (hd m) hNpos htWindow
      hmOverlap).resolve_left hmNotNear
  have hfarTail : (∑ m ∈ Sfar, d m ^ (-gap)) ≤ G * (N / 32) ^ (-gap) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ =>
      Real.rpow_nonneg (hd m).le _)).trans (hTail (N / 32) (by positivity) L)
    intro m hm
    have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmS).1, ?_⟩
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 32)).2 (by linarith only [(hfarScales hm).2.2])
  let F := P ν * (N ^ ν * N ^ (β - β'))
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hfarSum : (∑ m ∈ Sfar, term m) ≤ Cfar * W := by
    calc
      (∑ m ∈ Sfar, term m) ≤ ∑ m ∈ Sfar, F * d m ^ (-gap) := by
        apply Finset.sum_le_sum
        intro m hm
        obtain ⟨hKN, hNK, _⟩ := hfarScales hm
        calc
          term m ≤ (N ^ (β - β') * d m ^ (-gap)) * K ^ ν :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hKpos.le _)
          _ ≤ (N ^ (β - β') * d m ^ (-gap)) * (P ν * N ^ ν) :=
            mul_le_mul_of_nonneg_left
              (rpow_le_mul_of_dyadic_scale_comparable hKpos hNpos hKN hNK ν) (by positivity)
          _ = F * d m ^ (-gap) := by dsimp only [F]; ring
      _ ≤ F * (G * (N / 32) ^ (-gap)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hfarTail hF
      _ = Cfar * N ^ (ν - η) := by
        rw [show N / 32 = (1 / 32 : ℝ) * N by ring, Real.mul_rpow (by norm_num) hNpos.le,
          show ν - η = ν + (β - β') + -gap by dsimp [gap]; ring,
          Real.rpow_add hNpos, Real.rpow_add hNpos]
        dsimp only [F, Cfar]
        ring
      _ ≤ Cfar * W := mul_le_mul_of_nonneg_left (le_max_left _ _) hCfar.le
  rw [← Finset.sum_filter_add_sum_filter_not S near, add_mul]
  exact add_le_add hnearSum hfarSum

omit [FiniteDimensional ℝ 𝔤] in
/-- TeX L8627–8630 and L3567–3576. At negative order, a vanishing primitive in each
spatial Lᵖ gives a vanishing absolutely continuous primitive on almost every vertical
line by using a countable dense set of times. At zero order use Fubini directly. -/
theorem ae_eq_zero_of_weighted_timeRegLrENorm_zero
    {T β η : ℝ} (hT : 0 < T) (hβ : β ≤ 0) (hη : η ≤ 0)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {f : SchauderCylinderField E}
    (hf : Integrable (Function.uncurry f) (schauderCylinder T))
    (hzero : timeRegLrENorm T (β / 2) r (schauderWeightedField η f) = 0) :
    Function.uncurry f =ᵐ[schauderCylinder T] 0 := by
  let g := schauderWeightedField η f
  have ht : ∀ᵐ z ∂schauderCylinder T, z.1 ∈ Ioc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hp : 0 ≤ -η / 2 := by linarith
  have hg : Integrable (Function.uncurry g) (schauderCylinder T) := by
    apply hf.bdd_smul (T ^ (-η / 2))
      (((Real.continuous_rpow_const hp).comp continuous_fst).aestronglyMeasurable)
    filter_upwards [ht] with z hz
    change ‖z.1 ^ (-η / 2)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hz.1.le _)]
    exact Real.rpow_le_rpow hz.1.le hz.2 hp
  have hgzero : Function.uncurry g =ᵐ[schauderCylinder T] 0 := by
    by_cases ha : -1 < β / 2
    · exact schauderAeZero_of_timeReg_eq_zero hT ha (by linarith) hr hg hzero
    have ha' : β / 2 < 0 := (le_of_not_gt ha).trans_lt (by norm_num)
    let P := schauderPrimitive g
    have hguard : AEStronglyMeasurable (Function.uncurry g)
        ((volume.restrict (Ioc 0 T)).prod volume) ∧
        ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => g s x) (Ioc 0 T) :=
      ⟨hg.aestronglyMeasurable, hg.prod_left_ae⟩
    change timeRegLrENorm T (β / 2) r g = 0 at hzero
    rw [timeRegLrENorm, ite_eq_left ha', ite_eq_left hguard] at hzero
    change timeHolderLrENorm T (1 + β / 2) r P = 0 at hzero
    have hsup := (add_eq_zero.mp hzero).1
    have hslice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : P t =ᵐ[volume] 0 := by
      apply (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hr).ne').mp
      apply nonpos_iff_eq_zero.mp
      exact (le_iSup₂ (f := fun t _ => eLpNorm (P t) r volume) t ht).trans_eq hsup
    -- The primitive has zero slices, so it also has zero norm at order `-1 / 2`.
    apply schauderAeZero_of_timeReg_eq_zero hT (a := -(1 / 2)) (by norm_num) (by norm_num) hr hg
    rw [timeRegLrENorm, ite_eq_left (by norm_num), ite_eq_left hguard]
    change timeHolderLrENorm T (1 + -(1 / 2)) r P = 0
    unfold timeHolderLrENorm
    rw [hsup, zero_add]
    apply nonpos_iff_eq_zero.mp
    refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
    have heq := (hslice t ⟨hs.1.trans ht.1.le, ht.2⟩).sub (hslice s hs)
    rw [eLpNorm_congr_ae heq]
    simp
  filter_upwards [hgzero, ht] with z hz hzT
  exact (smul_eq_zero.mp (show z.1 ^ (-η / 2) • f z.1 z.2 = 0 from hz)).resolve_left
    (Real.rpow_pos_of_pos hzT.1 _).ne'

omit [CompleteSpace E] in
private theorem integrable_time_smul {T : ℝ} {c : ℝ → ℝ} {f : SchauderCylinderField E}
    (hf : Integrable (Function.uncurry f) (schauderCylinder T)) (hc : Measurable c)
    {C : ℝ} (hb : ∀ t ∈ Ioc 0 T, ‖c t‖ ≤ C) :
    Integrable (Function.uncurry (fun t x => c t • f t x)) (schauderCylinder T) := by
  apply hf.bdd_smul C (hc.comp measurable_fst).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc)] with z hz
  exact hb _ hz

omit [CompleteSpace E] in
private theorem timeRegLrENorm_tail_le {T a : ℝ} (hT : T ≤ 1) (ha : a < 0)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {f : SchauderCylinderField E}
    (hf : Integrable (Function.uncurry f) (schauderCylinder T)) (l : ℕ) :
    let c (i : ℕ) (t : ℝ) := dyadicCutoffN χ ((2 : ℝ) ^ i) t
    let g : SchauderCylinderField E := fun t x => (1 - ∑ i ∈ Finset.range l, c i t) • f t x
    Integrable (Function.uncurry g) (schauderCylinder T) ∧
      timeRegLrENorm T a r g ≤
        2 * ∑' i : ℕ, timeRegLrENorm T a r (fun t x => c (i + l) t • f t x) := by
  let c (i : ℕ) (t : ℝ) := dyadicCutoffN χ ((2 : ℝ) ^ i) t
  let d (n : ℕ) (t : ℝ) := ∑ i ∈ Finset.range n, c (i + l) t
  let b (t : ℝ) := 1 - ∑ i ∈ Finset.range l, c i t
  let F (n : ℕ) : SchauderCylinderField E := fun t x => d n t • f t x
  let G : SchauderCylinderField E := fun t x => b t • f t x
  let S := ∑' i : ℕ, timeRegLrENorm T a r (fun t x => c (i + l) t • f t x)
  have hc (i : ℕ) : Continuous (c i) := hχ.1.continuous.comp (continuous_const.mul continuous_id)
  have hnonneg {t : ℝ} (ht : 0 ≤ t) (i : ℕ) : 0 ≤ c i t :=
    (hχ.2.1 _ (mul_nonneg (sq_nonneg _) ht)).1
  have hsum {t : ℝ} (ht : t ∈ Ioc 0 T) : HasSum (fun i => c i t) 1 := by
    have htsum : (∑' i, c i t) = 1 := hχ.2.2.2 t ⟨ht.1, ht.2.trans hT⟩
    have hs : Summable (fun i => c i t) := by
      by_contra hn
      rw [tsum_eq_zero_of_not_summable hn] at htsum
      exact zero_ne_one htsum
    exact htsum ▸ hs.hasSum
  have hdlim {t : ℝ} (ht : t ∈ Ioc 0 T) : Tendsto (fun n => d n t) atTop (𝓝 (b t)) := by
    have hs := (hsum ht).summable
    have hh : (∑' i, c (i + l) t) = b t := by
      rw [eq_sub_iff_add_eq, add_comm, hs.sum_add_tsum_nat_add, (hsum ht).tsum_eq]
    rw [← hh]
    exact (hs.comp_injective (add_left_injective l)).hasSum.tendsto_sum_nat
  have hd (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 T) : d n t ∈ Icc 0 1 := by
    refine ⟨Finset.sum_nonneg fun i _ => hnonneg ht.1.le _, ?_⟩
    have hs := (hsum ht).summable
    have heq : d n t + ∑ i ∈ Finset.range l, c i t = ∑ i ∈ Finset.range (l + n), c i t := by
      rw [Finset.sum_range_add, add_comm]
      simp only [d, add_comm l]
    have hle := hs.sum_le_tsum (Finset.range (l + n)) (fun i _ => hnonneg ht.1.le i)
    rw [(hsum ht).tsum_eq, ← heq] at hle
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hnonneg ht.1.le i)) |>.trans hle
  have hFi (n : ℕ) : Integrable (Function.uncurry (F n)) (schauderCylinder T) :=
    integrable_time_smul hf (continuous_finsetSum _ fun i _ => hc (i + l)).measurable
      (fun t ht => by rw [Real.norm_of_nonneg (hd n ht).1]; exact (hd n ht).2)
  have hGi : Integrable (Function.uncurry G) (schauderCylinder T) := by
    apply integrable_time_smul hf
      (continuous_const.sub (continuous_finsetSum _ fun i _ => hc i)).measurable (C := 1)
    intro t ht
    have hm := isClosed_Icc.mem_of_tendsto (hdlim ht) (Eventually.of_forall fun n => hd n ht)
    change ‖b t‖ ≤ 1
    rw [Real.norm_of_nonneg hm.1]
    exact hm.2
  have hFnorm (n : ℕ) : timeRegLrENorm T a r (F n) ≤ S := by
    have hparts : timeRegLrENorm T a r (F n) ≤
        ∑ i ∈ Finset.range n, timeRegLrENorm T a r (fun t x => c (i + l) t • f t x) := by
      induction n with
      | zero =>
          have hz : F 0 = 0 := by funext t x; simp [F, d]
          have hm : AEStronglyMeasurable (Function.uncurry (0 : SchauderCylinderField E))
              (schauderCylinder T) := aestronglyMeasurable_zero
          rw [hz]
          simp [timeRegLrENorm, ha, hm, timeHolderLrENorm]
      | succ n ih =>
          have hsplit : F (n + 1) = F n + (fun t x => c (n + l) t • f t x) := by
            funext t x
            simp only [F, d, Finset.sum_range_succ, Pi.add_apply, add_smul]
          rw [hsplit, Finset.sum_range_succ]
          exact (timeRegLrENorm_add_le T a hr _ _).trans (add_le_add_left ih _)
    exact hparts.trans (sum_le_tsum (Finset.range n))
  have hprimitive : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Torus2),
      Tendsto (fun n => schauderPrimitive (F n) t x) atTop (𝓝 (schauderPrimitive G t x)) := by
    intro t ht
    filter_upwards [hf.prod_left_ae] with x hx
    have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have hxi : IntegrableOn (fun s => f s x) (Ioc (0 : ℝ) t) volume :=
      IntegrableOn.mono_set
        (show IntegrableOn (fun s => f s x) (Ioc (0 : ℝ) T) volume from hx) hsub
    simp only [schauderPrimitive, intervalIntegral.integral_of_le ht.1]
    apply tendsto_integral_of_dominated_convergence (fun s => ‖f s x‖)
    · exact fun n => ((continuous_finsetSum _ fun i _ => hc (i + l)).aestronglyMeasurable.smul
        hxi.aestronglyMeasurable)
    · exact hxi.norm
    · intro n
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) t) measurableSet_Ioc]
        with s hs
      exact (norm_smul _ _).le.trans (mul_le_of_le_one_left (norm_nonneg _)
        (by rw [Real.norm_of_nonneg (hd n (hsub hs)).1]; exact (hd n (hsub hs)).2))
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) t) measurableSet_Ioc]
        with s hs
      exact (hdlim (hsub hs)).smul tendsto_const_nhds
  have hmeas (g : SchauderCylinderField E)
      (hg : Integrable (Function.uncurry g) (schauderCylinder T))
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      AEStronglyMeasurable (schauderPrimitive g t) volume := by
    have hm := hg.aestronglyMeasurable.mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl)
    change AEStronglyMeasurable (fun x => ∫ s in (0 : ℝ)..t, g s x) volume
    simp only [intervalIntegral.integral_of_le ht.1]
    exact hm.prod_swap.integral_prod_right'
  have hReg (g : SchauderCylinderField E)
      (hg : Integrable (Function.uncurry g) (schauderCylinder T)) :
      timeRegLrENorm T a r g = timeHolderLrENorm T (1 + a) r (schauderPrimitive g) := by
    rw [timeRegLrENorm, ite_eq_left ha,
      ite_eq_left (show AEStronglyMeasurable (Function.uncurry g)
        ((volume.restrict (Ioc 0 T)).prod volume) ∧
        ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => g s x) (Ioc 0 T) volume from
        ⟨hg.aestronglyMeasurable, hg.prod_left_ae⟩)]
  have hbound (n : ℕ) : timeHolderLrENorm T (1 + a) r (schauderPrimitive (F n)) ≤ S :=
    (hReg (F n) (hFi n)) ▸ hFnorm n
  refine ⟨hGi, ?_⟩
  change timeRegLrENorm T a r G ≤ 2 * S
  rw [hReg G hGi, timeHolderLrENorm]
  simp only [two_mul]
  refine add_le_add (iSup₂_le fun t ht => ?_) (iSup₂_le fun s hs => iSup₂_le fun t ht => ?_)
  · refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall fun n : ℕ => ?_)
      (fun n => hmeas (F n) (hFi n) t ht) (hmeas G hGi t ht) (hprimitive t ht)
    exact (le_iSup₂ (f := fun t _ => eLpNorm (schauderPrimitive (F n) t) r volume) t ht).trans
      (le_add_right le_rfl |>.trans (hbound n))
  · have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
    let L := ENNReal.ofReal ((t - s) ^ (1 + a))
    have hL : L ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _)).ne'
    change eLpNorm (schauderPrimitive G t - schauderPrimitive G s) r volume / L ≤ S
    rw [ENNReal.div_le_iff_le_mul (Or.inl hL) (Or.inl ENNReal.ofReal_ne_top)]
    refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall fun n : ℕ => ?_)
      (fun n => (hmeas (F n) (hFi n) t ht').sub (hmeas (F n) (hFi n) s hs))
      ((hmeas G hGi t ht').sub (hmeas G hGi s hs)) ?_
    · rw [← ENNReal.div_le_iff_le_mul (Or.inl hL) (Or.inl ENNReal.ofReal_ne_top)]
      have hle : eLpNorm (schauderPrimitive (F n) t - schauderPrimitive (F n) s) r volume / L ≤
          ⨆ u ∈ Icc (0 : ℝ) T, ⨆ v ∈ Ioc u T,
            eLpNorm (schauderPrimitive (F n) v - schauderPrimitive (F n) u) r volume /
              ENNReal.ofReal ((v - u) ^ (1 + a)) :=
        le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le t (le_iSup_of_le ht le_rfl)))
      exact hle.trans (le_add_left le_rfl |>.trans (hbound n))
    · filter_upwards [hprimitive t ht', hprimitive s hs] with x hx hy
      exact hx.sub hy

private theorem dyadic_floor_sq_mul_le {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128) :
    lowDyadicScale T ^ 2 * T ≤ 1 / 32 := by
  have hfloor := isGreatest_lowDyadicScale hT hT'
  have hpos : 0 < lowDyadicScale T := by
    obtain ⟨j, hj⟩ := hfloor.1.1
    rw [← hj]
    positivity
  calc
    _ ≤ ((32 * T) ^ (-(1 / 2 : ℝ))) ^ 2 * T :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hfloor.1.2 2) hT.le
    _ = 1 / 32 := by
      rw [← Real.rpow_mul_natCast (by positivity),
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      field_simp

private theorem exists_dyadic_time_window {T t : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128)
    (ht : t ∈ Ioc (0 : ℝ) T) :
    ∃ l : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ l ∧ ((2 : ℝ) ^ l) ^ 2 * t ∈ Icc (4 : ℝ) 16 := by
  have hx : (1 : ℝ) ≤ 16 / t := (le_div_iff₀ ht.1).2 (by linarith [ht.2])
  obtain ⟨l, hlo, hhi⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 4)
  have heq : (4 : ℝ) ^ l = ((2 : ℝ) ^ l) ^ 2 := by rw [← pow_mul, mul_comm l, pow_mul]; norm_num
  have hlo' := (le_div_iff₀ ht.1).1 hlo
  have hhi' := (div_lt_iff₀ ht.1).1 hhi
  rw [pow_succ, heq] at hhi'
  rw [heq] at hlo'
  have h4 : (4 : ℝ) ≤ ((2 : ℝ) ^ l) ^ 2 * t := by linarith
  refine ⟨l, le_of_not_gt fun hn => ?_, h4, hlo'⟩
  have hle : ((2 : ℝ) ^ l) ^ 2 * t ≤ lowDyadicScale T ^ 2 * T :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hn.le 2) ht.2 ht.1.le (sq_nonneg _)
  linarith [dyadic_floor_sq_mul_le hT hT']

omit [FiniteDimensional ℝ 𝔤] in
/-- TeX L8652–8686. Use the unweighted estimates at β and at one strictly lower
exponent for each admissible input order. Sum the localized word bounds at fixed output
time and use the positivity of the real normalization factors. -/
theorem exists_weighted_temporal_estimate_of_unweighted_estimates
    {β η ν : ℝ} (hβ' : -2 < β) (hβ : β ≤ 0) (hη : η ≤ 0)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (B : SchauderCylinderField (OneFormVal 𝔤)) (K : OperatorKernel E) {T : ℝ}
      (j : ℕ) (A : ℝ≥0∞),
      0 < T → T ≤ 1 / 128 → lowDyadicScale T ≤ (2 : ℝ) ^ j → 1 ≤ A →
      (∀ t ∈ Ioc (0 : ℝ) T, ∃ D : ℝ, ∀ y : Torus2, ‖B t y‖ ≤ D) →
      (A < ⊤ → DyadicRowsPreserveL1 K χ T ((2 : ℝ) ^ j)) →
      UnweightedTemporalEstimate act B K χ T ((2 : ℝ) ^ j) β r A →
      (∀ m : SchauderInputDerivative, schauderInputOrder m < 2 + β + η →
        UnweightedTemporalEstimate act B K χ T ((2 : ℝ) ^ j)
          ((schauderInputOrder m - 2 + β + η) / 2) r A) →
      WeightedTemporalEstimate act B K χ T ((2 : ℝ) ^ j) β η ν r (ENNReal.ofReal C * A) := by
  classical
  let I := {m : SchauderInputDerivative // schauderInputOrder m < 2 + β + η}
  let b (m : I) := (schauderInputOrder m - 2 + β + η) / 2
  have horder (i : I) : schauderInputOrder i < 2 + b i := by
    dsimp [b]
    linarith [i.property]
  have hnonneg (m : SchauderInputDerivative) : 0 ≤ schauderInputOrder m := by
    cases m <;> simp [schauderInputOrder]
  have hmin (i : I) : -2 < b i := by linarith [horder i, hnonneg i]
  have hgap (i : I) : b i < β + η := by dsimp [b]; linarith [i.property]
  have hlt (i : I) : b i < β := by linarith [hgap i]
  obtain ⟨C₀, hC₀, hcut₀⟩ :=
    exists_timeRegLrENorm_weighted_input_cutoff_le (E := E) hβ' le_rfl hβ hη hr hχ
  have hCutExists (i : I) :=
    exists_timeRegLrENorm_weighted_input_cutoff_le (E := E) (hmin i) (hlt i).le hβ hη hr hχ
  choose C₁ hC₁ hcut₁ using hCutExists
  have hSumExists (i : I) :=
    exists_weighted_dyadic_input_majorant_tsum_le (ν := ν) (hgap i)
  choose C₂ hC₂ hsum₂ using hSumExists
  let D (i : I) := max C₀ (C₁ i)
  have hD (i : I) : 0 < D i := hC₀.trans_le (le_max_left _ _)
  let P := max ((32 : ℝ) ^ (-ν / 2)) ((1 / 32 : ℝ) ^ (-ν / 2))
  have hP : 0 < P := (Real.rpow_pos_of_pos (by norm_num) _).trans_le (le_max_left _ _)
  let J : ℕ := ∑ k : Fin 11, (spaceTimeWords k).length
  let C := 1 + (J : ℝ) * P * ∑ i : I, D i * C₂ i
  have hC : 1 ≤ C := le_add_of_nonneg_right
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (hD i).le (hC₂ i).le))
  refine ⟨C, hC, ?_⟩
  intro act B K T j A hT hT' hj hA _hB hrows hu₀ hu₁ α m f hm hf hmp
  let i : I := ⟨m, hm⟩
  let N := (2 : ℝ) ^ j
  have hN : 0 < N := by dsimp [N]; positivity
  let g := schauderDifferentiatedInput act B f m
  have hg : Integrable (Function.uncurry g) (schauderCylinder T) := by
    cases m
    · exact hf
    · exact hmp.2
  let W := timeRegLrENorm T (β / 2) r (schauderWeightedField η f)
  let V := schauderTemporalScale N β r
  let U := schauderWeightedScale T N η ν
  let R := A * V * W
  change inputNormalization N α m * nlBlockNorm act B K χ T α ν N g ≤
    ENNReal.ofReal C * A * U * V * W
  have hV : V ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hN _)
  have hU : U ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr
    ((Real.rpow_pos_of_pos hN _).trans_le (le_max_left _ _))
  have hCpos : ENNReal.ofReal C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans_le hC)
  by_cases hW₀ : W = 0
  · have hf₀ := ae_eq_zero_of_weighted_timeRegLrENorm_zero hT hβ hη hr hf hW₀
    have hg₀ : Function.uncurry g =ᵐ[schauderCylinder T] 0 := by
      cases m
      · exact hf₀
      · exact schauderAeZero_spatialInput act B hmp.1 hf₀ _
    have heq := nlBlockNorm_congr_ae_cylinder act B K χ α ν N
      (g := (0 : SchauderCylinderField E)) hg₀
    rw [heq, nlBlockNorm_zero, mul_zero]
    exact zero_le
  by_cases hA' : A = ⊤
  · simp [hA', hCpos, hU, hV, hW₀, ENNReal.mul_top, ENNReal.top_mul]
  by_cases hW' : W = ⊤
  · simp [hW', hCpos, hU, hV, (zero_lt_one.trans_le hA).ne', ENNReal.mul_top]
  have hrow := hrows (lt_top_iff_ne_top.mpr hA')
  have hT₁ : T ≤ 1 := hT'.trans (by norm_num)
  let c (p : ℕ) (t : ℝ) := dyadicCutoffN χ ((2 : ℝ) ^ p) t
  let rem (l : ℕ) (t : ℝ) := 1 - ∑ p ∈ Finset.range l, c p t
  let fc (p : ℕ) : SchauderCylinderField E := fun t x => c p t • f t x
  let gc (p : ℕ) : SchauderCylinderField E := fun t x => c p t • g t x
  let fr (l : ℕ) : SchauderCylinderField E := fun t x => rem l t • f t x
  let gr (l : ℕ) : SchauderCylinderField E := fun t x => rem l t • g t x
  have hmult (z : ℝ → ℝ) :
      schauderDifferentiatedInput act B (fun t x => z t • f t x) m =
        fun t x => z t • g t x := by
    cases m with
    | none => rfl
    | some d =>
        funext t x
        simp only [g, schauderDifferentiatedInput, covD, torusPartial,
          deriv_fun_const_smul_field, map_smul, smul_add]
  have hprem (z : ℝ → ℝ)
      (hz : Integrable (Function.uncurry (fun t x => z t • g t x)) (schauderCylinder T)) :
      schauderDerivativeInputPremises act B T (fun t x => z t • f t x) m := by
    cases m with
    | none => trivial
    | some d =>
        refine ⟨fun t ht => (hmp.1 t ht).const_smul (z t), ?_⟩
        rw [← hmult z] at hz
        exact hz
  have hcint (u : SchauderCylinderField E)
      (hu : Integrable (Function.uncurry u) (schauderCylinder T)) (p : ℕ) :
      Integrable (Function.uncurry (fun t x => c p t • u t x)) (schauderCylinder T) := by
    apply integrable_time_smul hu
      (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable (C := 1)
    intro t ht
    have hc := hχ.2.1 (((2 : ℝ) ^ p) ^ 2 * t) (mul_nonneg (sq_nonneg _) ht.1.le)
    change ‖χ (((2 : ℝ) ^ p) ^ 2 * t)‖ ≤ 1
    rw [Real.norm_of_nonneg hc.1]
    exact hc.2
  have ha : b i / 2 < 0 := by linarith [hlt i]
  have hfr (l : ℕ) := timeRegLrENorm_tail_le hT₁ ha hr hχ hf l
  have hgr (l : ℕ) : Integrable (Function.uncurry (gr l)) (schauderCylinder T) :=
    (timeRegLrENorm_tail_le hT₁ ha hr hχ hg l).1
  let L := inputNormalization N 0 m
  have hNormalization (s : ℝ) :
      inputNormalization N s m = ENNReal.ofReal (N ^ (-s - schauderInputOrder m)) := by
    cases m <;> simp [inputNormalization, schauderInputOrder]
  have hL : L = ENNReal.ofReal (N ^ (-schauderInputOrder m)) := by
    simpa only [neg_zero, zero_sub] using hNormalization 0
  have hL₀ : L ≠ 0 := hL ▸ ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hN _)
  let F (u : SchauderCylinderField E) := nlBlockNorm act B K χ T 0 0 N u
  let V' := schauderTemporalScale N (b i) r
  have hV' : V' = ENNReal.ofReal (N ^ (β - b i)) * V := by
    unfold V' V schauderTemporalScale
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hN]
    congr 2
    ring
  have hβord : schauderInputOrder m < 2 + β := by linarith
  have huC₀ (p : ℕ) : L * F (gc p) ≤
      ENNReal.ofReal C₀ * R * ENNReal.ofReal (((2 : ℝ) ^ p) ^ (-η)) := by
    have hu := hu₀ m (fc p) hβord (hcint f hf p) (hprem (c p) (hcint g hg p))
    rw [show schauderDifferentiatedInput act B (fc p) m = gc p from hmult (c p)] at hu
    refine hu.trans ((mul_le_mul_right (hcut₀ p f hT hT₁ hf) (A * V)).trans_eq ?_)
    rw [sub_self, zero_sub, ENNReal.ofReal_mul hC₀.le]
    dsimp only [R, W]
    ac_rfl
  let e := b i - β - η
  let a (p : ℕ) := timeRegLrENorm T (b i / 2) r (fc p)
  have ha₁ (p : ℕ) : a p ≤ ENNReal.ofReal (C₁ i * ((2 : ℝ) ^ p) ^ e) * W :=
    hcut₁ i p f hT hT₁ hf
  have huC₁ (p : ℕ) : L * F (gc p) ≤
      ENNReal.ofReal (C₁ i) * R * ENNReal.ofReal (N ^ (β - b i) * ((2 : ℝ) ^ p) ^ e) := by
    have hu := hu₁ m hm m (fc p) (horder i) (hcint f hf p) (hprem (c p) (hcint g hg p))
    rw [show schauderDifferentiatedInput act B (fc p) m = gc p from hmult (c p)] at hu
    refine hu.trans ((mul_le_mul_right (ha₁ p) (A * V')).trans_eq ?_)
    rw [hV', ENNReal.ofReal_mul (hC₁ i).le,
      ENNReal.ofReal_mul (by positivity : 0 ≤ N ^ (β - b i))]
    dsimp only [R]
    ac_rfl
  have haSum : (∑' p, a p) ≠ ⊤ := by
    let q := (2 : ℝ) ^ e
    have hq : Summable (fun p : ℕ => q ^ p) :=
      summable_geometric_of_lt_one (by dsimp [q]; positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by dsimp [e]; linarith [hgap i]))
    have ha₂ (p : ℕ) : a p ≤ ENNReal.ofReal (q ^ p) * (ENNReal.ofReal (C₁ i) * W) := by
      refine (ha₁ p).trans_eq ?_
      have heq : ((2 : ℝ) ^ p) ^ e = q ^ p := by
        dsimp [q]
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm (p : ℝ)]
      rw [ENNReal.ofReal_mul (hC₁ i).le, heq]
      ac_rfl
    apply ne_top_of_le_ne_top _ (tsum_le_tsum ha₂)
    rw [ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg (fun p => by dsimp [q]; positivity) hq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW')
  -- Estimate each remainder directly so finite sums suffice for the word identities.
  have hTail (l : ℕ) : L * F (gr l) ≤ A * V' * (2 * ∑' p : ℕ, a (p + l)) := by
    have hu := hu₁ m hm m (fr l) (horder i) (hfr l).1 (hprem (rem l) (hgr l))
    rw [show schauderDifferentiatedInput act B (fr l) m = gr l from hmult (rem l)] at hu
    exact hu.trans (mul_le_mul_right (hfr l).2 _)
  have hClass (u : SchauderCylinderField E) (hu : L * F u ≠ ⊤)
      (hui : Integrable (Function.uncurry u) (schauderCylinder T)) :
      IsParabolicC10On act B T (dyadicDuhamel K χ N u) := by
    rw [show F u = solBlockNorm act B T 2 0 N (dyadicDuhamel K χ N u) from
      (nlBlockNorm_eq_of_integrableOn K χ 0 0 N (hrow u hui)).trans (by norm_num)] at hu
    exact isParabolicC10On_of_solBlockNorm_ne_top fun ht =>
      hu (by rw [ht, ENNReal.mul_top hL₀])
  have hAV : A * V' ≠ ⊤ := ENNReal.mul_ne_top hA' ENNReal.ofReal_ne_top
  have hTailFinite (l : ℕ) : L * F (gr l) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hAV
      (ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top haSum
        (tsum_comp_le_tsum_of_injective (add_left_injective l) a)))) (hTail l)
  have hTc (l : ℕ) := hClass (gr l) (hTailFinite l) (hgr l)
  have hPc (p : ℕ) : IsParabolicC10On act B T (dyadicDuhamel K χ N (gc p)) := by
    refine hClass (gc p) (ne_top_of_le_ne_top ?_ (huC₁ p)) (hcint g hg p)
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA' ENNReal.ofReal_ne_top) hW'))
      ENNReal.ofReal_ne_top
  have hFull : IsParabolicC10On act B T (dyadicDuhamel K χ N g) := by
    simpa [gr, rem] using hTc 0
  let Q (k : Fin 11) := L * ENNReal.ofReal (N ^ ((2 : ℝ) - (k : ℕ)))
  have hPoint (u : SchauderCylinderField E)
      (hui : Integrable (Function.uncurry u) (schauderCylinder T))
      (k : Fin 11) (w : List (Option (Fin 2))) (hw : w ∈ spaceTimeWords k)
      (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      Q k * ‖spaceTimeDerivativeWord act B T (dyadicDuhamel K χ N u) w t x‖ₑ ≤ L * F u := by
    have hs : ‖spaceTimeDerivativeWord act B T (dyadicDuhamel K χ N u) w t x‖ₑ ≤
        weightedWordSup act B T 0 (dyadicDuhamel K χ N u) w := by
      unfold weightedWordSup
      simp only [neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le x le_rfl))
    dsimp only [Q]
    rw [show F u = solBlockNorm act B T 2 0 N (dyadicDuhamel K χ N u) from
      (nlBlockNorm_eq_of_integrableOn K χ 0 0 N (hrow u hui)).trans (by norm_num), mul_assoc]
    exact mul_le_mul_right ((mul_le_mul_right hs _).trans
      (weightedWordSup_le_solBlockNorm 2 0 N (dyadicDuhamel K χ N u) k hw)) _
  have hSplit (l : ℕ) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
      dyadicDuhamel K χ N g t =
        ((∑ p ∈ Finset.range l, dyadicDuhamel K χ N (gc p)) + dyadicDuhamel K χ N (gr l)) t := by
    induction l with
    | zero => simp [gr, rem]
    | succ l ih =>
        have hgSplit : gr l = gc l + gr (l + 1) := by
          funext s x
          simp only [gr, gc, rem, Finset.sum_range_succ, Pi.add_apply, ← add_smul]
          congr 1
          ring
        have hadd : dyadicDuhamel K χ N (gr l) t =
            (dyadicDuhamel K χ N (gc l) + dyadicDuhamel K χ N (gr (l + 1))) t := by
          rw [hgSplit]
          funext x
          exact dyadicDuhamel_add K χ N (hrow _ (hcint g hg l) t ht x)
            (hrow _ (hgr (l + 1)) t ht x)
        rw [ih, Finset.sum_range_succ]
        simp only [Pi.add_apply] at hadd ⊢
        rw [hadd, add_assoc]
  have hWord (k : Fin 11) (w : List (Option (Fin 2))) (hw : w ∈ spaceTimeWords k)
      (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      Q k * (ENNReal.ofReal (t ^ (-ν / 2)) *
        ‖spaceTimeDerivativeWord act B T (dyadicDuhamel K χ N g) w t x‖ₑ) ≤
        ENNReal.ofReal (P * D i * C₂ i) * R * U := by
    have hw₁₀ : parabolicOrder w ≤ 10 :=
      ((mem_spaceTimeWords_iff _ _).mp hw).le.trans (Nat.le_of_lt_succ k.isLt)
    obtain ⟨l, hl, htwin⟩ := exists_dyadic_time_window hT hT' ht
    let M := (2 : ℝ) ^ l
    have hM : 0 < M := by dsimp [M]; positivity
    have htw : ENNReal.ofReal (t ^ (-ν / 2)) ≤ ENNReal.ofReal P * ENNReal.ofReal (M ^ ν) := by
      rw [← ENNReal.ofReal_mul hP.le]
      apply ENNReal.ofReal_le_ofReal
      have heq : (M ^ 2 * t) ^ (-ν / 2) * M ^ ν = t ^ (-ν / 2) := by
        rw [Real.mul_rpow (sq_nonneg M) ht.1.le, ← Real.rpow_natCast_mul hM.le]
        rw [show (2 : ℕ) * (-ν / 2) = -ν by push_cast; ring]
        rw [mul_right_comm, ← Real.rpow_add hM, neg_add_cancel, Real.rpow_zero, one_mul]
      have hp := rpow_le_mul_of_dyadic_scale_comparable (a := M ^ 2 * t) (b := 1)
        (mul_pos (pow_pos hM _) ht.1) (by norm_num)
        (by dsimp [M]; linarith [htwin.2]) (by dsimp [M]; linarith [htwin.1]) (-ν / 2)
      rw [← heq]
      exact mul_le_mul_of_nonneg_right (by simpa only [P, Real.one_rpow, mul_one] using hp)
        (Real.rpow_nonneg hM.le _)
    let d (p : ℕ) : ℝ≥0∞ :=
      if lowDyadicScale T ≤ (2 : ℝ) ^ p ∧ dyadicInputLagOverlap ((2 : ℝ) ^ p) N t then
        min (ENNReal.ofReal (((2 : ℝ) ^ p) ^ (-η)))
          (ENNReal.ofReal (N ^ (β - b i) * ((2 : ℝ) ^ p) ^ e))
      else 0
    have hd (p : ℕ) :
        Q k * ‖spaceTimeDerivativeWord act B T (dyadicDuhamel K χ N (gc p)) w t x‖ₑ ≤
          (ENNReal.ofReal (D i) * R) * d p := by
      by_cases hp : lowDyadicScale T ≤ (2 : ℝ) ^ p ∧ dyadicInputLagOverlap ((2 : ℝ) ^ p) N t
      · rw [show d p = _ from ite_eq_left hp, mul_min]
        apply le_min
        · exact (hPoint _ (hcint g hg p) k w hw t ht x).trans ((huC₀ p).trans
            (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl) le_rfl))
        · exact (hPoint _ (hcint g hg p) k w hw t ht x).trans ((huC₁ p).trans
            (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl) le_rfl))
      · have hn : ¬ dyadicInputLagOverlap ((2 : ℝ) ^ p) N t := by
          intro hoverlap
          have hplo := lt_of_not_ge fun h => hp ⟨h, hoverlap⟩
          obtain ⟨s, hs, hlag⟩ := hoverlap
          have hst : s ≤ t := by
            by_contra! hst
            exact (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
              (hlag.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)))
          have hle : ((2 : ℝ) ^ p) ^ 2 * s ≤ lowDyadicScale T ^ 2 * T :=
            (mul_le_mul_of_nonneg_left (hst.trans ht.2) (sq_nonneg _)).trans
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hplo.le 2) hT.le)
          linarith [hs.1, dyadic_floor_sq_mul_le hT hT']
        rw [show gc p = _ from rfl,
          spaceTimeDerivativeWord_dyadicDuhamel_input_cutoff_eq_zero act B K hχ
            (by positivity) hN ht hn g w x, enorm_zero, mul_zero]
        exact zero_le
    let Wt (u : SchauderCylinderField E) :=
      spaceTimeDerivativeWord act B T (dyadicDuhamel K χ N u) w t x
    have hWordSplit (n : ℕ) : Wt g = (∑ p ∈ Finset.range n, Wt (gc p)) + Wt (gr n) := by
      let φ (p : ℕ) := dyadicDuhamel K χ N (gc p)
      rw [show Wt g = _ from congrFun (spaceTimeDerivativeWord_congr_Ioc
        (act := act) (B := B) (hSplit n) w t ht) x]
      rw [spaceTimeDerivativeWord_add
        (IsParabolicC10On.finset_sum (Finset.range n) (φ := φ) (fun p _ => hPc p))
        (hTc n) hw₁₀ t ht,
        spaceTimeDerivativeWord_finset_sum (Finset.range n) (fun p _ => hPc p) hw₁₀ t ht]
      simp [Wt, Finset.sum_apply]
    let wt := ENNReal.ofReal (t ^ (-ν / 2))
    let H := ENNReal.ofReal (P * D i * C₂ i) * R * U
    have hmajor := hsum₂ i (j := j) (l := l) hT hT' ht hj hl
      (Icc_subset_Icc_left (by norm_num : (1 / 16 : ℝ) ≤ 4) htwin)
    have hPartial (n : ℕ) : wt * (Q k * ‖∑ p ∈ Finset.range n, Wt (gc p)‖ₑ) ≤ H := calc
      _ ≤ wt * (Q k * ∑ p ∈ Finset.range n, ‖Wt (gc p)‖ₑ) :=
        mul_le_mul_right (mul_le_mul_right (enorm_sum_le _ _) _) _
      _ ≤ wt * ((ENNReal.ofReal (D i) * R) * ∑' p, d p) := by
        rw [Finset.mul_sum]
        apply mul_le_mul_right
        refine (Finset.sum_le_sum fun p _ => hd p).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_right (sum_le_tsum _) _
      _ ≤ H := calc
        _ ≤ ENNReal.ofReal P * (ENNReal.ofReal (D i) * R) *
            ((∑' p, d p) * ENNReal.ofReal (M ^ ν)) := by
          calc
            _ ≤ (ENNReal.ofReal P * ENNReal.ofReal (M ^ ν)) *
                ((ENNReal.ofReal (D i) * R) * ∑' p, d p) := mul_le_mul_left htw _
            _ = _ := by ac_rfl
        _ ≤ ENNReal.ofReal P * (ENNReal.ofReal (D i) * R) * (ENNReal.ofReal (C₂ i) * U) :=
          mul_le_mul_right hmajor _
        _ = H := by
          dsimp only [H]
          rw [ENNReal.ofReal_mul (mul_nonneg hP.le (hD i).le), ENNReal.ofReal_mul hP.le]
          ac_rfl
    let error (n : ℕ) : ℝ≥0∞ := wt * (A * V' * (2 * ∑' p : ℕ, a (p + n)))
    have herror : Tendsto error atTop (𝓝 0) := by
      have ht₀ := ENNReal.tendsto_sum_nat_add a haSum
      have hmul : Tendsto (fun n => 2 * ∑' p : ℕ, a (p + n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := 2) ht₀ (Or.inr (by norm_num))
      have hmul' : Tendsto (fun n => A * V' * (2 * ∑' p : ℕ, a (p + n))) atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hmul (Or.inr hAV)
      simpa only [error, mul_zero] using
        ENNReal.Tendsto.const_mul (a := wt) hmul' (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_left_comm]
    apply ge_of_tendsto (by simpa using tendsto_const_nhds.add herror :
      Tendsto (fun n => H + error n) atTop (𝓝 H))
    refine Eventually.of_forall fun n => ?_
    rw [show _ = ‖Wt g‖ₑ from rfl, hWordSplit n]
    refine (mul_le_mul_right (mul_le_mul_right (enorm_add_le _ _) _) _).trans ?_
    rw [mul_add, mul_add]
    exact add_le_add (hPartial n)
      (mul_le_mul_right ((hPoint _ (hgr n) k w hw t ht x).trans (hTail n)) _)
  rw [nlBlockNorm_eq_of_integrableOn K χ α ν N (hrow g hg),
    solBlockNorm, ite_eq_left hFull, ENNReal.mul_iSup]
  refine iSup_le fun k => ?_
  have hnorm : inputNormalization N α m * ENNReal.ofReal (N ^ (α + 2 - (k : ℕ))) = Q k := by
    dsimp only [Q]
    rw [hNormalization α, hL, ← ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _), ← Real.rpow_add hN, ← Real.rpow_add hN]
    congr 2
    ring
  rw [← mul_assoc, hnorm, weightedSpaceTimeSup, ← List.sum_map_mul_left]
  calc
    _ ≤ ((spaceTimeWords k).map fun _ => ENNReal.ofReal (P * D i * C₂ i) * R * U).sum := by
      apply List.sum_le_sum
      intro w hw
      simp only [weightedWordSup, ENNReal.mul_iSup]
      exact iSup₂_le fun t ht => iSup_le fun x => hWord k w hw t ht x
    _ = ((spaceTimeWords k).length : ℝ≥0∞) * (ENNReal.ofReal (P * D i * C₂ i) * R * U) := by
      simp
    _ ≤ ENNReal.ofReal C * A * U * V * W := by
      have hJ : (spaceTimeWords k).length ≤ J :=
        Finset.single_le_sum (f := fun k : Fin 11 => (spaceTimeWords k).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have hDC : D i * C₂ i ≤ ∑ i : I, D i * C₂ i :=
        Finset.single_le_sum (fun a _ => mul_nonneg (hD a).le (hC₂ a).le) (Finset.mem_univ i)
      have hcoef : ((spaceTimeWords k).length : ℝ) * (P * D i * C₂ i) ≤ C := calc
        _ ≤ (J : ℝ) * (P * D i * C₂ i) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hJ)
            (mul_nonneg (mul_nonneg hP.le (hD i).le) (hC₂ i).le)
        _ = (J : ℝ) * P * (D i * C₂ i) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hDC (by positivity)).trans
          (le_add_of_nonneg_left zero_le_one)
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) le_rfl) le_rfl).trans_eq
        (by dsimp only [R]; ac_rfl)

section Endpoint

variable {n : ℕ} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- TeX L8383–8384 and L8402–8404. Use a common constant for the two localized
kernel forms and apply schauderEndpointBound_of_localizedRows to each form. -/
theorem schauderBothKernels_endpoint (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, 0 ≤ C₀ ∧ ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, ∀ χ ∈ dyadicCutoffClass,
      ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
        {p : OperatorKernel V} {j : ℕ},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        IsCovHeatKernel (schauderHiggsAct S) T B p → lowDyadicScale T ≤ (2 : ℝ) ^ j →
        (∀ q, IsCovHeatKernelCurv S S.bracket T B q →
          endpointBounds (yAct S) B (yKernel q p) χ T α ((2 : ℝ) ^ j) (lossFactor S C₀ ϰ T B) C) ∧
        (∀ p', IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          endpointBounds (yAct S) B (yKernel p' p) χ T α ((2 : ℝ) ^ j)
            (lossFactor S C₀ ϰ T B) C) := by
  filter_upwards [schauderBothKernels_localizedRows S 0 (by decide)] with C₀ hC₀
  refine ⟨hC₀.1, ?_⟩
  filter_upwards [hC₀.2] with ϰ hϰ
  intro α χ hχ
  obtain ⟨D, c, hD, hc, hrows⟩ := hϰ χ hχ
  obtain ⟨C, hC, hbound⟩ := schauderEndpointBound_of_localizedRows S hχ α hD hc
  refine ⟨C, hC, ?_⟩
  intro T A₀ B p j hT hT' hB hp hj
  have hΛ := one_le_lossFactor S hC₀.1 ϰ T B
  have hN : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) _
  obtain ⟨hq, hp'⟩ := hrows hT hT' hB hp hj
  exact ⟨fun q h => hbound hT hN hB.2.1 hΛ (hq q h).1 (hq q h).2,
    fun p' h => hbound hT hN hB.2.1 hΛ (hp' p' h).1 (hp' p' h).2⟩

end Endpoint

end YangMillsGlobal.Proofs

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- TeX L8402–8404, L8440–8460 and L8535–8611. Use the uniform mixed-kernel threshold
and the unweighted second display at α = 0 for both kernels. -/
theorem eventually_section7_dyadic_unweighted_analytic_inputs (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
    ∀ β : ℝ, -2 < β → β ≤ 0 → ∀ r : ℝ≥0∞, 1 ≤ r → ∀ χ ∈ dyadicCutoffClass,
      ∃ C : ℝ, 1 ≤ C ∧
      ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : SchauderCylinderField (OneFormVal 𝔤)}
        {p : OperatorKernel V} {K : OperatorKernel Y} {j : ℕ},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        lowDyadicScale T ≤ (2 : ℝ) ^ j → SchauderKernelChoice S T B p K →
        UnweightedTemporalEstimate (yAct S) B K χ T ((2 : ℝ) ^ j) β r
          (ENNReal.ofReal C * lossFactor S C₀ ϰ T B) := by
  filter_upwards [schauderBothKernels_localizedRows S 0 (by decide),
    schauderBothKernels_localizedRows S 1 (by decide)] with C₀ h₀ h₁
  filter_upwards [h₀.2, h₁.2] with ϰ hrows₀ hrows₁
  intro β hβ hβ₀ r hr χ hχ
  obtain ⟨D₀, c₀, hD₀, hc₀, hK₀⟩ := hrows₀ χ hχ
  obtain ⟨D₁, c₁, hD₁, hc₁, hK₁⟩ := hrows₁ χ hχ
  obtain ⟨C, _, hBound⟩ := schauderTemporalBound_of_localizedRows S hχ 0 hβ hβ₀
    hr hD₀ hc₀ hD₁ hc₁
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  intro T A₀ B p K j hT hT' hB hp hj hK
  have hΛ := one_le_lossFactor S h₀.1 ϰ T B
  have hN : 0 < (2 : ℝ) ^ j := by positivity
  obtain ⟨hq₀, hp₀⟩ := hK₀ hT hT' hB hp hj
  obtain ⟨hq₁, hp₁⟩ := hK₁ hT hT' hB hp hj
  have hTemporal :
      temporalBounds (yAct S) B K χ T 0 ((2 : ℝ) ^ j) β r (lossFactor S C₀ ϰ T B) C := by
    rcases hK with ⟨q, hq, rfl⟩ | ⟨p', hp', rfl⟩
    · exact hBound hT hN hB.2.1 hΛ (hq₀ q hq).1 (hq₀ q hq).2 (fun _ => (hq₁ q hq).2)
    · exact hBound hT hN hB.2.1 hΛ (hp₀ p' hp').1 (hp₀ p' hp').2 (fun _ => (hp₁ p' hp').2)
  intro m f hm hf hdif
  calc
    _ ≤ ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
        schauderTemporalScale ((2 : ℝ) ^ j) β r * timeRegLrENorm T (β / 2) r f := by
      cases m with
      | none =>
          simpa only [schauderScaledBlockNorm, inputNormalization, schauderDifferentiatedInput,
            sub_zero] using (hTemporal f).1 hm hf
      | some i =>
          simpa only [schauderScaledBlockNorm, inputNormalization, schauderDifferentiatedInput]
            using (hTemporal f).2 hm hdif.1 hf i hdif.2
    _ ≤ _ := mul_le_mul_left (mul_le_mul_left
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left C 1)) _) _) _

/-- TeX L8652–8686. Choose the two strictly lower exponents before the data, use one
constant for β and both of those exponents, and apply weighted time localization. -/
theorem eventually_section7_dyadic_weighted_temporal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
    ∀ β η ν : ℝ, -2 < β → β ≤ 0 → -2 < η → η ≤ 0 → -2 < ν → ν ≤ 0 →
      ∀ r : ℝ≥0∞, 1 ≤ r → ∀ χ ∈ dyadicCutoffClass,
      ∃ C : ℝ, 1 ≤ C ∧
      ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : SchauderCylinderField (OneFormVal 𝔤)}
        {p : OperatorKernel V} {K : OperatorKernel Y} {j : ℕ},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        lowDyadicScale T ≤ (2 : ℝ) ^ j → SchauderKernelChoice S T B p K →
        WeightedTemporalEstimate (yAct S) B K χ T ((2 : ℝ) ^ j) β η ν r
          (ENNReal.ofReal C * lossFactor S C₀ ϰ T B) := by
  classical
  filter_upwards [eventually_section7_dyadic_unweighted_analytic_inputs S,
    section7_dyadic_rows_preserveL1_of_finite_loss S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hC₀ hRows hC₀pos
  filter_upwards [hC₀] with ϰ hϰ
  intro β η ν hβ hβ₀ _ hη₀ _ _ r hr χ hχ
  let lower (m : ℝ) := if m < 2 + β + η then (m - 2 + β + η) / 2 else β
  have hlower (m : ℝ) (hm : 0 ≤ m) : -2 < lower m ∧ lower m ≤ 0 := by
    dsimp [lower]
    split_ifs with ha
    · constructor <;> linarith
    · exact ⟨hβ, hβ₀⟩
  obtain ⟨C, hC, e⟩ := hϰ β hβ hβ₀ r hr χ hχ
  obtain ⟨C₁, _, e₁⟩ := hϰ (lower 0) (hlower 0 le_rfl).1 (hlower 0 le_rfl).2 r hr χ hχ
  obtain ⟨C₂, _, e₂⟩ := hϰ (lower 1) (hlower 1 zero_le_one).1 (hlower 1 zero_le_one).2 r hr χ hχ
  let M := max C (max C₁ C₂)
  have hCM : C ≤ M := le_max_left _ _
  have hC₁M : C₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂M : C₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 1 ≤ M := hC.trans hCM
  obtain ⟨D, hD, hLift⟩ := exists_weighted_temporal_estimate_of_unweighted_estimates
    (𝔤 := 𝔤) (E := Y) (ν := ν) hβ hβ₀ hη₀ hr hχ
  refine ⟨D * M, ?_, ?_⟩
  · simpa only [one_mul] using mul_le_mul hD hM zero_le_one (zero_le_one.trans hD)
  intro T A₀ B p K j hT hT' hB hp hj hK
  let L := lossFactor S C₀ ϰ T B
  have hBase := e hT hT' hB hp hj hK
  have hLow₀ := e₁ hT hT' hB hp hj hK
  have hLow₁ := e₂ hT hT' hB hp hj hK
  have enlarge (b d : ℝ) (hd : d ≤ M)
      (h : UnweightedTemporalEstimate (yAct S) B K χ T ((2 : ℝ) ^ j) b r (ENNReal.ofReal d * L)) :
      UnweightedTemporalEstimate (yAct S) B K χ T ((2 : ℝ) ^ j) b r (ENNReal.ofReal M * L) := by
    intro m f hm hf hdif
    exact (h m f hm hf hdif).trans
      (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hd) _) _) _)
  have hM' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hM
  have hA : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M * L := by
    simpa only [one_mul] using mul_le_mul' hM' (one_le_lossFactor S hC₀pos ϰ T B)
  have hL : L ≤ ENNReal.ofReal M * L := by
    simpa only [one_mul] using mul_le_mul_left hM' L
  have hrows' (hfinite : ENNReal.ofReal M * L < ⊤) :
      DyadicRowsPreserveL1 K χ T ((2 : ℝ) ^ j) :=
    hRows ϰ χ hχ hT hT' (by positivity) hB.2.1 hp hK (hL.trans_lt hfinite)
  have hLower (m : SchauderInputDerivative) (hm : schauderInputOrder m < 2 + β + η) :
      UnweightedTemporalEstimate (yAct S) B K χ T ((2 : ℝ) ^ j)
        ((schauderInputOrder m - 2 + β + η) / 2) r (ENNReal.ofReal M * L) := by
    cases m with
    | none =>
        change (0 : ℝ) < 2 + β + η at hm
        simpa only [lower, ite_eq_left hm, schauderInputOrder] using enlarge (lower 0) C₁ hC₁M hLow₀
    | some _ =>
        change (1 : ℝ) < 2 + β + η at hm
        simpa only [lower, ite_eq_left hm, schauderInputOrder] using enlarge (lower 1) C₂ hC₂M hLow₁
  simpa only [ENNReal.ofReal_mul (zero_le_one.trans hD), mul_assoc, L] using
    hLift (yAct S) B K j (ENNReal.ofReal M * L) hT hT' hj hA hB.2.1.exists_bound hrows'
      (enlarge β C hCM hBase) hLower

end YangMillsGlobal.Proofs

namespace YangMillsGlobal.Proofs

section JointEndpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- TeX L8625–8626 and L8648–8650. Keep whole spatial slices on a full-measure set of
positive times, put zero on the remaining slices, and integrate the power t^(η/2). -/
theorem exists_weighted_joint_endpoint_slice_representative
    {T η : ℝ} (hT : 0 < T) (hη : -2 < η) (f : SchauderCylinderField E)
    (hf : schauderWeightedJointENorm T η f < ⊤) :
    ∃ g : SchauderCylinderField E,
      (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), g t = f t) ∧
      (∀ t, g t = f t ∨ g t = 0) ∧
      Integrable (Function.uncurry g) (schauderCylinder T) ∧
      timeRegLrENorm T 0 ⊤ (schauderWeightedField η g) ≤ schauderWeightedJointENorm T η f := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let F := schauderWeightedField η f
  let W := schauderWeightedJointENorm T η f
  let good : Set ℝ := {t | t ∈ Ioc 0 T ∧ eLpNorm (F t) ⊤ volume ≤ W}
  have hgood : ∀ᵐ t ∂μ, t ∈ good := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc,
      schauderAeSliceSup_le_jointSup F hf] with t ht hslice
    exact ⟨ht, hslice⟩
  -- Take a measurable subset of good times by enlarging its null complement.
  let G := (toMeasurable μ goodᶜ)ᶜ
  have hGsub : G ⊆ good := compl_subset_comm.2 (subset_toMeasurable _ _)
  have hG : ∀ᵐ t ∂μ, t ∈ G := by
    have hnull : μ goodᶜ = 0 := ae_iff.mp hgood
    apply ae_iff.mpr
    change μ ((toMeasurable μ goodᶜ)ᶜᶜ) = 0
    rw [compl_compl, measure_toMeasurable]
    exact hnull
  let g : SchauderCylinderField E := G.indicator f
  have hgf : ∀ᵐ t ∂μ, g t = f t := hG.mono fun _ ht => indicator_of_mem ht f
  have hgfJoint : Function.uncurry g =ᵐ[schauderCylinder T] Function.uncurry f := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgf] with z hz
    exact congrFun hz z.2
  refine ⟨g, hgf, ?_, (integrable_of_weightedJointENorm_lt_top hT hη hf).congr hgfJoint.symm, ?_⟩
  · intro t
    by_cases ht : t ∈ G
    · exact Or.inl (indicator_of_mem ht f)
    · exact Or.inr (indicator_of_notMem ht f)
  · simp only [timeRegLrENorm, lt_self_iff_false, ite_false, ite_true]
    refine iSup₂_le fun t _ => ?_
    by_cases ht : t ∈ G
    · have heq : g t = f t := indicator_of_mem ht f
      change eLpNorm (fun x => t ^ (-η / 2) • g t x) ⊤ volume ≤ W
      rw [heq]
      exact (hGsub ht).2
    · have heq : g t = 0 := indicator_of_notMem ht f
      have hzero : schauderWeightedField η g t = 0 := by
        funext x
        simp [schauderWeightedField, heq]
      rw [hzero, eLpNorm_zero]
      exact zero_le

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

omit [CompleteSpace E] [FiniteDimensional ℝ 𝔤] in
/-- TeX L8625–8626 and L8648–8650. Use the whole-slice representative in the temporal
estimate at β = 0 and r = ∞, and transport the Duhamel guards and values by a.e. equality. -/
theorem weighted_joint_estimate_of_temporal_endpoint
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : SchauderCylinderField (OneFormVal 𝔤))
    (K : OperatorKernel E) (χ : ℝ → ℝ) {T N η ν : ℝ} {A : ℝ≥0∞}
    (hT : 0 < T) (hN : 0 < N) (hη : -2 < η) (hA : 1 ≤ A)
    (hweight : 0 < schauderWeightedScale T N η ν)
    (h : WeightedTemporalEstimate act B K χ T N 0 η ν ⊤ A) :
    WeightedJointEstimate act B K χ T N η ν A := by
  intro α m f hm hf
  by_cases hW : schauderWeightedJointENorm T η f = ⊤
  · rw [hW, ENNReal.mul_top (mul_ne_zero (zero_lt_one.trans_le hA).ne' hweight.ne')]
    exact le_top
  obtain ⟨g, hgf, hselect, hg, hnorm⟩ :=
    exists_weighted_joint_endpoint_slice_representative hT hη f (lt_top_iff_ne_top.mpr hW)
  have hinput : Function.uncurry (schauderDifferentiatedInput act B g m) =ᵐ[schauderCylinder T]
      Function.uncurry (schauderDifferentiatedInput act B f m) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgf] with z hz
    rcases z with ⟨t, x⟩
    cases m with
    | none => exact congrFun hz x
    | some i =>
        change covD act (B t) i (g t) x = covD act (B t) i (f t) x
        rw [hz]
  have hgPremises : schauderDerivativeInputPremises act B T g m := by
    cases m with
    | none => trivial
    | some i =>
        refine ⟨?_, hf.2.congr hinput.symm⟩
        intro t ht
        rcases hselect t with heq | hzero
        · simpa only [heq] using hf.1 t ht
        · rw [hzero]
          exact contDiff_const
  have hscale : schauderTemporalScale N 0 ⊤ = 1 := by
    simp [schauderTemporalScale, Real.rpow_def_of_pos hN]
  have hbound := h α m g (by simpa only [add_zero] using hm) hg hgPremises
  rw [zero_div, hscale, mul_one] at hbound
  rw [nlBlockNorm_congr_ae_cylinder act B K χ α ν N hinput.symm]
  exact hbound.trans (mul_le_mul_right hnorm _)

end JointEndpoint

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- TeX L8625–8626 and L8648–8650. Specialize the temporal bound to β = 0 and r = ∞
and use the estimate for the whole-slice representative. -/
theorem eventually_section7_dyadic_weighted_joint (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
    ∀ η ν : ℝ, -2 < η → η ≤ 0 → -2 < ν → ν ≤ 0 → ∀ χ ∈ dyadicCutoffClass,
      ∃ C : ℝ, 1 ≤ C ∧
      ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : SchauderCylinderField (OneFormVal 𝔤)}
        {p : OperatorKernel V} {K : OperatorKernel Y} {j : ℕ},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        lowDyadicScale T ≤ (2 : ℝ) ^ j → SchauderKernelChoice S T B p K →
        WeightedJointEstimate (yAct S) B K χ T ((2 : ℝ) ^ j) η ν
          (ENNReal.ofReal C * lossFactor S C₀ ϰ T B) := by
  filter_upwards [eventually_section7_dyadic_weighted_temporal S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hC₀ hC₀pos
  filter_upwards [hC₀] with ϰ hϰ
  intro η ν hη hη₀ hν hν₀ χ hχ
  obtain ⟨C, hC, e⟩ := hϰ 0 η ν (by norm_num) le_rfl hη hη₀ hν hν₀ ⊤ le_top χ hχ
  refine ⟨C, hC, ?_⟩
  intro T A₀ B p K j hT hT' hB hp hj hK
  have hN : 0 < (2 : ℝ) ^ j := by positivity
  have hweight : 0 < schauderWeightedScale T ((2 : ℝ) ^ j) η ν :=
    ENNReal.ofReal_pos.mpr ((Real.rpow_pos_of_pos hN _).trans_le (le_max_left _ _))
  have hC' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hC
  have hA : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C * lossFactor S C₀ ϰ T B := by
    simpa only [one_mul] using mul_le_mul' hC' (one_le_lossFactor S hC₀pos ϰ T B)
  exact weighted_joint_estimate_of_temporal_endpoint (yAct S) B K χ hT hN hη hA hweight
    (e hT hT' hB hp hj hK)

end YangMillsGlobal.Proofs

namespace YangMillsGlobal.Proofs

section TrichotomyKernel

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal, TeX L8213–8216 and L10182–10193. Combine the Lie and skew identities
of the one-form and Higgs actions for the commutator. -/
theorem yAct_bracket_and_skew (S : YMHSetting n 𝔤 V) :
    (∀ (X Z : 𝔤) (u : Y), yAct S (S.bracket X Z) u =
      yAct S X (yAct S Z u) - yAct S Z (yAct S X u)) ∧
    (∀ (X : 𝔤) (u v : Y), inner ℝ (yAct S X u) v = -inner ℝ u (yAct S X v)) := by
  constructor
  · intro X Z u
    apply WithLp.ofLp_injective 2
    exact Prod.ext (oneFormAct_bracket S S.bracket S.bracket_act X Z u.fst)
      (S.ρStar_act X Z u.snd)
  · intro X u v
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change inner ℝ (oneFormAct S.bracket X u.fst) v.fst + inner ℝ (S.ρStar X u.snd) v.snd =
      -(inner ℝ u.fst (oneFormAct S.bracket X v.fst) + inner ℝ u.snd (S.ρStar X v.snd))
    rw [oneFormAct_skew S.bracket S.inner_bracket_left, S.inner_rhoStar_left, neg_add]

end TrichotomyKernel

section TrichotomyHeatKernel

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem trichotomyKernel_covD_yAct_components (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) {u : Torus2 → NoiseSpace 𝔤 V}
    (hu : Differentiable ℝ (u ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    covD (yAct S) A j u x = WithLp.toLp 2
      (covD (oneFormAct S.bracket) A j (fun y => (u y).fst) x,
        covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A j (fun y => (u y).snd) x) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hline (r : ℝ) : torusProj (ξ + r • Pi.single j 1) =
      torusProj ξ + Pi.single j (r : AddCircle (2 * Real.pi)) := by
    ext i
    by_cases hi : i = j
    · subst i
      simp [torusProj]
    · simp [torusProj, hi]
  have hcurve : Differentiable ℝ (fun r : ℝ => ξ + r • Pi.single j (1 : ℝ)) := by
    fun_prop
  have hd : DifferentiableAt ℝ (fun r : ℝ => u (torusProj (ξ + r • Pi.single j 1))) 0 :=
    (hu.comp hcurve) 0
  rw [covD_yAct_eq S A j u _ (by simpa only [hline] using hd)]
  apply congrArg (WithLp.toLp 2)
  refine Prod.ext (PiLp.ext fun i => ?_) rfl
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V
  let fst := (ContinuousLinearMap.fst ℝ (OneFormVal 𝔤) V).comp P.toContinuousLinearMap
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hf : DifferentiableAt ℝ ((fun y => (u y).fst) ∘ torusProj) ξ :=
    fst.differentiable.comp hu ξ
  have h := proj.hasFDerivAt.comp ξ hf.hasFDerivAt
  change HasFDerivAt ((fun y => (u y).fst i) ∘ torusProj) _ ξ at h
  change torusPartial j (fun y => (u y).fst i) (torusProj ξ) + _ =
    torusPartial j (fun y => (u y).fst) (torusProj ξ) i + _
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hf, h.fderiv]
  rfl

private theorem trichotomyKernel_covLap_yAct_components (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} (hA : Differentiable ℝ (A ∘ torusProj))
    {u : Torus2 → NoiseSpace 𝔤 V} (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    covLap (yAct S) A u x = WithLp.toLp 2
      (covLap (oneFormAct S.bracket) A (fun y => (u y).fst) x,
        covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A (fun y => (u y).snd) x) := by
  let actV := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  have hud := hu.differentiable (by norm_num)
  have hterm (j : Fin 2) :
      covD (yAct S) A j (covD (yAct S) A j u) x = WithLp.toLp 2
        (covD (oneFormAct S.bracket) A j (covD (oneFormAct S.bracket) A j (fun y => (u y).fst)) x,
          covD actV A j (covD actV A j (fun y => (u y).snd)) x) := by
    have hAj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp hA
    have hAct := ((yAct S).toContinuousBilinearMap.differentiable.comp hAj).clm_apply hud
    have hcov : Differentiable ℝ (covD (yAct S) A j u ∘ torusProj) :=
      (differentiable_torusPartial_lift hu j).add hAct
    rw [trichotomyKernel_covD_yAct_components S A hcov j x]
    have hinner := funext (trichotomyKernel_covD_yAct_components S A hud j)
    rw [hinner]
    rfl
  simp only [covLap, hterm]
  let D := (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).symm.toContinuousLinearMap
  change (∑ j : Fin 2, D _) = D _
  rw [← map_sum]
  exact congrArg D (Prod.ext (by simp) (by simp [actV]))

private theorem trichotomyKernel_integrable_row
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : OperatorKernel F} {T s t : ℝ} (hK : IsPositiveGapSmooth K T)
    (hs : 0 < s) (ht : t ∈ Ioc s T) (x : Torus2)
    {f : Torus2 → F} (hf : Continuous f) :
    Integrable (fun y => K s y t x (f y)) volume := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hrow : Continuous (fun y => K s y t (torusProj ξ)) := by
    apply continuous_of_continuous_comp_torusProj
    exact continuousOn_univ.mp (hK.continuousOn.comp
      (continuous_const.prodMk (continuous_id.prodMk
        (continuous_const.prodMk continuous_const))).continuousOn
      (fun _ _ => ⟨hs, ht.1, ht.2⟩))
  exact (hrow.clm_apply hf).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Internal, TeX L8213–8241 and L10178–10200. Pair the component solutions and use
componentwise covariant differentiation and Bochner integration. -/
theorem isCovHeatKernel_yKernel (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ∀ t ∈ Ioo (0 : ℝ) T, Differentiable ℝ (fun ξ : Fin 2 → ℝ => B t (torusProj ξ)))
    {p' : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V}
    (hp' : IsCovHeatKernel (oneFormAct S.bracket) T B p')
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p) :
    IsCovHeatKernel (yAct S) T B (yKernel p' p) := by
  refine ⟨isPositiveGapSmooth_yKernel hp'.1 hp.1, ?_⟩
  intro s hs φs hφs
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V
  let D := P.symm.toContinuousLinearMap
  let f (y : Torus2) := (φs y).fst
  let g (y : Torus2) := (φs y).snd
  have hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) :=
    (ContinuousLinearMap.fst ℝ (OneFormVal 𝔤) V).contDiff.comp (P.contDiff.comp hφs)
  have hg : ContDiff ℝ (⊤ : ℕ∞) (g ∘ torusProj) :=
    (ContinuousLinearMap.snd ℝ (OneFormVal 𝔤) V).contDiff.comp (P.contDiff.comp hφs)
  obtain ⟨u, hu, hu₀, hurep⟩ := hp'.2 s hs f hf
  obtain ⟨v, hv, hv₀, hvrep⟩ := hp.2 s hs g hg
  let φ (t : ℝ) (y : Torus2) := D (u t y, v t y)
  have hφ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => φ q.1 (torusProj q.2)) (Icc s T ×ˢ univ) :=
    D.contDiff.comp_contDiffOn (hu.1.prodMk hv.1)
  refine ⟨φ, ⟨hφ, ?_⟩, ?_, ?_⟩
  · intro t ht x
    have ht' : t ∈ Ioo s T := by simpa only [interior_Icc] using ht
    have huv : ContDiff ℝ 2 (φ t ∘ torusProj) :=
      (hφ.comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun _ => ⟨interior_subset ht, mem_univ _⟩)).of_le (by simp)
    have hLap := trichotomyKernel_covLap_yAct_components S (hB t ⟨hs.1.trans ht'.1, ht'.2⟩) huv x
    have htime := D.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk (hu.2 t ht x) (hv.2 t ht x))
    change HasDerivAt (fun r => φ r x) (covLap (yAct S) (B t) (φ t) x) t
    rw [hLap]
    exact htime
  · funext y
    change D (u s y, v s y) = φs y
    rw [hu₀, hv₀]
    exact P.symm_apply_apply (φs y)
  · intro t ht x
    have hfi := trichotomyKernel_integrable_row hp'.1 hs.1 ht x
      (continuous_of_continuous_comp_torusProj hf.continuous)
    have hgi := trichotomyKernel_integrable_row hp.1 hs.1 ht x
      (continuous_of_continuous_comp_torusProj hg.continuous)
    change D (u t x, v t x) = ∫ y, D (p' s y t x (f y), p s y t x (g y))
    rw [D.integral_comp_comm (hfi.prodMk hgi), integral_pair hfi hgi, hurep t ht x, hvrep t ht x]

/-- Internal, TeX L9184–9189 and L10669. The Yang–Mills flow is smooth at positive times,
so each interior time slice has a differentiable spatial lift. -/
theorem differentiable_slice_of_isYMFlowOn (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B) :
    ∀ t ∈ Ioo (0 : ℝ) T, Differentiable ℝ (fun ξ : Fin 2 → ℝ => B t (torusProj ξ)) := by
  intro t ht ξ
  have hmem : (t, ξ) ∈ interior (Ioc (0 : ℝ) T ×ˢ (univ : Set (Fin 2 → ℝ))) := by
    rw [interior_prod_eq, interior_Ioc, interior_univ]
    exact ⟨ht, trivial⟩
  have h := (hB.1.contDiffAt (mem_interior_iff_mem_nhds.mp hmem)).differentiableAt (by simp)
  exact h.comp ξ ((differentiableAt_const t).prodMk differentiableAt_id)

end TrichotomyHeatKernel

end YangMillsGlobal.Proofs
