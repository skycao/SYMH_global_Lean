/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.YMFlow.FlowCalculus

/-!
# Time reflection of the terminal-weighted curvature norm

Internal transfer for `kernel:def-trep` (`Yang-Mills_Global.tex` L4792–4798) as it is used
in the proof of `prop:qB-mixed-derivatives-ptwise-bounds` (L4882–4920).

The internal `curvTrepNorm` uses the terminal lag `t₁ - t` and follows the
time integration and word summation order of the approved `curvNorm`.

* `lintegral_Icc_comp_const_sub` reflects lower Lebesgue integrals of arbitrary
  nonnegative functions across closed intervals.
* `curvTrepNorm_reflect`: for the reflected pair `B (c - ·)`, `G (c - ·)`, the terminal norm
  equals the forward norm `curvNormFrom` with weight origin `c - t₁`, on the reflected
  interval.
* `curvTrepNorm_reflect_le_curvNorm`: the comparison of L4915–4920, with reflection time
  `c = t₁`. It needs only `T ≤ c ≤ t₀`. The strict inequality `t₁ > t₀` of the source definition
  is not used here; it is needed only by the later endpoint estimate.

The section `StrongerCurvatureWeights` bounds the time-connection `L¹` term, the order-zero
curvature `L²` term and the curvature norm on a subslab by the stronger curvature norm
(L4306–4326), as used for the approximation without curvature on short lags.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `sup_x (t₁ - t)^e |∇_B^{w} G(t, x)|` with the two-form norm: the terminal analogue of
`weightedTwoFormSup` (L4795). Internal. -/
@[expose] noncomputable def terminalWeightedTwoFormSup (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (w : List (Fin 2))
    (e t₁ t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((t₁ - t) ^ e) * ⨆ x : Torus2,
    ENNReal.ofReal (twoFormNorm (twoFormDerivativeWord S B G w t x))

/-- The terminal-weighted curvature norm of `kernel:def-trep` (L4792–4798) on `[s₀, t₀]`
with terminal time `t₁`, in `[0, ∞]`. Weights, time integrals and word sums are ordered as in
`curvNorm`. Internal: not a frozen source anchor. -/
@[expose] noncomputable def curvTrepNorm (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤)
    (s₀ t₀ t₁ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), ((covariantDerivativeWords j).map fun w =>
    (∫⁻ t in Icc s₀ t₀, terminalWeightedTwoFormSup S B G w (((j : ℝ) + 1) / 2) t₁ t ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) +
      ∫⁻ t in Icc s₀ t₀, terminalWeightedTwoFormSup S B G w ((j : ℝ) / 2) t₁ t).sum

/-- `curvNorm` with its weight origin `β` separated from the interval `[s₀, t₀]`. Internal.
`curvNorm` is the case `β = s₀` (`curvNorm_eq_curvNormFrom`). -/
@[expose] noncomputable def curvNormFrom (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤)
    (β s₀ t₀ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), ((covariantDerivativeWords j).map fun w =>
    (∫⁻ t in Icc s₀ t₀, weightedTwoFormSup S B G w (((j : ℝ) + 1) / 2) β t ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) +
      ∫⁻ t in Icc s₀ t₀, weightedTwoFormSup S B G w ((j : ℝ) / 2) β t).sum

/-- Reflection `u = c - t` of a restricted lower Lebesgue integral over a closed interval.
No measurability of `f` is needed. -/
theorem lintegral_Icc_comp_const_sub (c a b : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Icc a b, f (c - t) = ∫⁻ u in Icc (c - b) (c - a), f u := by
  have hp : MeasurePreserving (fun t : ℝ => c - t) volume volume :=
    (volume : Measure ℝ).measurePreserving_sub_left c
  have he : MeasurableEmbedding (fun t : ℝ => c - t) :=
    (Homeomorph.subLeft c).measurableEmbedding
  have hpre : (fun t : ℝ => c - t) ⁻¹' Icc (c - b) (c - a) = Icc a b := by
    ext t
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [← hp.setLIntegral_comp_preimage_emb he f (Icc (c - b) (c - a)), hpre]

namespace Proofs

private theorem list_sum_map_congr_ennreal {ι : Type*} (l : List ι) {f g : ι → ℝ≥0∞}
    (h : ∀ i ∈ l, f i = g i) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih fun i hi => h i (by simp [hi])]

private theorem list_sum_map_le_ennreal {ι : Type*} (l : List ι) {f g : ι → ℝ≥0∞}
    (h : ∀ i ∈ l, f i ≤ g i) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

end Proofs

variable (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
  (G : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤)

/-- `curvNorm` is `curvNormFrom` with weight origin at the left endpoint. -/
theorem curvNorm_eq_curvNormFrom (s₀ t₀ : ℝ) (k : ℕ) :
    curvNorm S B G s₀ t₀ k = curvNormFrom S B G s₀ s₀ t₀ k := rfl

/-- Ordered spatial derivatives of a reflected pair are those of the original pair at the
reflected time. Only spatial derivatives occur, so there is no sign. -/
theorem twoFormDerivativeWord_reflect (c : ℝ) (w : List (Fin 2)) (t : ℝ) :
    twoFormDerivativeWord S (fun r => B (c - r)) (fun r => G (c - r)) w t =
      twoFormDerivativeWord S B G w (c - t) := rfl

/-- Pointwise weight shift: under `u = c - t` the terminal weight `t₁ - t` is the forward
weight `u - (c - t₁)`. -/
theorem terminalWeightedTwoFormSup_reflect (c : ℝ) (w : List (Fin 2)) (e t₁ t : ℝ) :
    terminalWeightedTwoFormSup S (fun r => B (c - r)) (fun r => G (c - r)) w e t₁ t =
      weightedTwoFormSup S B G w e (c - t₁) (c - t) := by
  have h : (c - t) - (c - t₁) = t₁ - t := by ring
  rw [weightedTwoFormSup, h]
  rfl

/-- One time integral of the terminal norm of a reflected pair, after any pointwise map
`φ` (the square of the `L²` term or the identity of the `L¹` term). -/
theorem lintegral_terminalWeightedTwoFormSup_reflect (φ : ℝ≥0∞ → ℝ≥0∞) (c a b : ℝ)
    (w : List (Fin 2)) (e t₁ : ℝ) :
    ∫⁻ t in Icc a b,
        φ (terminalWeightedTwoFormSup S (fun r => B (c - r)) (fun r => G (c - r)) w e t₁ t) =
      ∫⁻ u in Icc (c - b) (c - a), φ (weightedTwoFormSup S B G w e (c - t₁) u) := by
  refine Eq.trans ?_
    (lintegral_Icc_comp_const_sub c a b fun u => φ (weightedTwoFormSup S B G w e (c - t₁) u))
  refine lintegral_congr fun t => ?_
  rw [terminalWeightedTwoFormSup_reflect]

/-- Time-reflection identity for the terminal norm. Reflecting `B` and `G` at `c` turns the
terminal norm on `[s₀, t₀]` with terminal time `t₁` into the forward norm on `[c - t₀, c - s₀]`
with weight origin `c - t₁`. -/
theorem curvTrepNorm_reflect (c s₀ t₀ t₁ : ℝ) (k : ℕ) :
    curvTrepNorm S (fun r => B (c - r)) (fun r => G (c - r)) s₀ t₀ t₁ k =
      curvNormFrom S B G (c - t₁) (c - t₀) (c - s₀) k := by
  unfold curvTrepNorm curvNormFrom
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Proofs.list_sum_map_congr_ennreal _ fun w _ => ?_
  exact congrArg₂ (fun x y : ℝ≥0∞ => x ^ (1 / 2 : ℝ) + y)
    (lintegral_terminalWeightedTwoFormSup_reflect S B G (fun x => x ^ (2 : ℝ)) c s₀ t₀ w
      (((j : ℝ) + 1) / 2) t₁)
    (lintegral_terminalWeightedTwoFormSup_reflect S B G (fun x => x) c s₀ t₀ w
      ((j : ℝ) / 2) t₁)

/-- The forward norm with a fixed weight origin is monotone in the interval. -/
theorem curvNormFrom_mono_interval {β s₀ t₀ s₁ t₁ : ℝ} (hs : s₁ ≤ s₀) (ht : t₀ ≤ t₁)
    (k : ℕ) : curvNormFrom S B G β s₀ t₀ k ≤ curvNormFrom S B G β s₁ t₁ k := by
  unfold curvNormFrom
  have hI : Icc s₀ t₀ ⊆ Icc s₁ t₁ := Icc_subset_Icc hs ht
  refine Finset.sum_le_sum fun j _ => Proofs.list_sum_map_le_ennreal _ fun w _ => ?_
  exact add_le_add (ENNReal.rpow_le_rpow (lintegral_mono_set hI) (by norm_num))
    (lintegral_mono_set hI)

/-- The comparison of L4911–4920: the terminal norm of the pair reflected at `c` on `[0, T]`,
with terminal time `c`, is at most the forward norm `𝓕_{t₀,k}` of the original pair whenever
`T ≤ c ≤ t₀`. Internal; the strict inequality `T < c` is used only by the endpoint estimate. -/
theorem curvTrepNorm_reflect_le_curvNorm {T c t₀ : ℝ} (hTc : T ≤ c) (hct : c ≤ t₀) (k : ℕ) :
    curvTrepNorm S (fun r => B (c - r)) (fun r => G (c - r)) 0 T c k ≤
      curvNorm S B G 0 t₀ k :=
  calc curvTrepNorm S (fun r => B (c - r)) (fun r => G (c - r)) 0 T c k
      = curvNormFrom S B G (c - c) (c - T) (c - 0) k := curvTrepNorm_reflect S B G c 0 T c k
    _ = curvNormFrom S B G 0 (c - T) c k := by rw [sub_self, sub_zero]
    _ ≤ curvNormFrom S B G 0 0 t₀ k :=
        curvNormFrom_mono_interval S B G (sub_nonneg.mpr hTc) hct k
    _ = curvNorm S B G 0 t₀ k := (curvNorm_eq_curvNormFrom S B G 0 t₀ k).symm

namespace Proofs

section StrongerCurvatureWeights

open scoped ContDiff

private noncomputable abbrev curvSlabL1 (w : List (Fin 2)) (c a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Icc a b, weightedTwoFormSup S B G w c a r

private noncomputable abbrev curvSlabL2 (w : List (Fin 2)) (c a b : ℝ) : ℝ≥0∞ :=
  (∫⁻ r in Icc a b, weightedTwoFormSup S B G w c a r ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

private theorem curvNorm_one_eq_slabSummands (a b : ℝ) :
    curvNorm S B G a b 1 =
      (curvSlabL2 S B G [] (1 / 2) a b + curvSlabL1 S B G [] 0 a b) +
      ((curvSlabL2 S B G [0] 1 a b + curvSlabL1 S B G [0] (1 / 2) a b) +
        (curvSlabL2 S B G [1] 1 a b + curvSlabL1 S B G [1] (1 / 2) a b)) := by
  unfold curvNorm curvSlabL1 curvSlabL2
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [covariantDerivativeWords]

private theorem weightedTwoFormSup_timeScale (w : List (Fin 2)) (c β r : ℝ) (hr : 0 < r) :
    weightedTwoFormSup S B (fun t x i j => t ^ (-β) • G t x i j) w c 0 r =
      ENNReal.ofReal (r ^ (c - β)) * weightedTwoFormSup S B G w 0 0 r := by
  have hword (i j : Fin 2) :
      covariantDerivativeWord S.bracket (B r) (fun x => r ^ (-β) • G r x i j) w =
        fun x => r ^ (-β) • covariantDerivativeWord S.bracket (B r) (fun x => G r x i j) w x := by
    induction w with
    | nil => rfl
    | cons d w ih =>
      funext x
      simp only [covariantDerivativeWord, ih, covD, torusPartial,
        deriv_fun_const_smul_field, map_smul, smul_add]
  have hc := Real.rpow_nonneg hr.le (-β)
  have hnorm (x : Torus2) :
      twoFormNorm (twoFormDerivativeWord S B (fun t x i j => t ^ (-β) • G t x i j) w r x) =
        r ^ (-β) * twoFormNorm (twoFormDerivativeWord S B G w r x) := by
    unfold twoFormNorm twoFormDerivativeWord
    simp_rw [hword, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow,
      ← Finset.mul_sum]
    rw [mul_left_comm (1 / 2 : ℝ), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  simp only [weightedTwoFormSup, sub_zero, hnorm, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  simp_rw [ENNReal.ofReal_mul hc]
  rw [← ENNReal.mul_iSup, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le c),
    ← Real.rpow_add hr, sub_eq_add_neg]

private theorem slab_lintegral_scale_le {f g : ℝ → ℝ≥0∞} {s t T : ℝ} {K : ℝ≥0∞}
    (hs : 0 ≤ s) (ht : t ≤ T) (hK : K ≠ ⊤)
    (h : ∀ r ∈ Ioc s t, f r ≤ K * g r) :
    (∫⁻ r in Icc s t, f r) ≤ K * ∫⁻ r in Icc 0 T, g r := by
  rw [← restrict_Ioc_eq_restrict_Icc, ← lintegral_const_mul' _ _ hK]
  exact (setLIntegral_mono' measurableSet_Ioc h).trans
    (lintegral_mono_set fun _ hr => ⟨hs.trans hr.1.le, hr.2.trans ht⟩)

private theorem slab_lintegral_L2_scale_le {f g : ℝ → ℝ≥0∞} {s t T : ℝ} {K : ℝ≥0∞}
    (hs : 0 ≤ s) (ht : t ≤ T) (hK : K ≠ ⊤)
    (h : ∀ r ∈ Ioc s t, f r ≤ K * g r) :
    (∫⁻ r in Icc s t, f r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      K * (∫⁻ r in Icc 0 T, g r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h₂ (r : ℝ) (hr : r ∈ Ioc s t) : f r ^ (2 : ℝ) ≤ K ^ (2 : ℝ) * g r ^ (2 : ℝ) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow (h r hr) (by norm_num)
  have hi := slab_lintegral_scale_le hs ht
    (K := K ^ (2 : ℝ)) (by simpa using hK) h₂
  refine (ENNReal.rpow_le_rpow hi (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  norm_num

private theorem inverse_half_weight_le {s r α : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hα : 0 ≤ α) :
    1 ≤ s ^ (-α / 2) * r ^ ((1 / 2 : ℝ) - (1 - α) / 2) := by
  rw [show (1 / 2 : ℝ) - (1 - α) / 2 = α / 2 by ring]
  calc
    1 = s ^ (-α / 2) * s ^ (α / 2) := by
      rw [← Real.rpow_add hs, show -α / 2 + α / 2 = 0 by ring, Real.rpow_zero]
    _ ≤ s ^ (-α / 2) * r ^ (α / 2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hsr (by positivity))
        (Real.rpow_nonneg hs.le _)

private theorem unweighted_word_le_stronger (w : List (Fin 2)) {s r α : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (hα : 0 ≤ α) :
    weightedTwoFormSup S B G w 0 s r ≤
      ENNReal.ofReal (s ^ (-α / 2)) *
        weightedTwoFormSup S B (fun t x i j => t ^ (-((1 - α) / 2)) • G t x i j)
          w (1 / 2) 0 r := by
  rw [weightedTwoFormSup_timeScale _ _ _ _ _ _ _ (hs.trans_le hsr), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
  simp only [weightedTwoFormSup, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  simpa only [one_mul] using
    mul_le_mul_left (ENNReal.one_le_ofReal.mpr (inverse_half_weight_le hs hsr hα)) _

private theorem twoFormNorm_curvature_word_singleton (d : Fin 2) (r : ℝ) (x : Torus2) :
    twoFormNorm (twoFormDerivativeWord S B (fun t => curvature S (B t)) [d] r x) =
      ‖covD S.bracket (B r) d (fun y => curvature S (B r) y 0 1) x‖ := by
  have hzero : covD S.bracket (B r) d (fun _ => 0) x = 0 := by
    simp [covD, torusPartial]
  have hneg :
      covD S.bracket (B r) d (fun y => -curvature S (B r) y 0 1) x =
        -covD S.bracket (B r) d (fun y => curvature S (B r) y 0 1) x := by
    simp [covD, torusPartial, deriv.fun_neg, add_comm]
  simp only [twoFormNorm, Fin.sum_univ_two, twoFormDerivativeWord, covariantDerivativeWord]
  simp_rw [curvature_self, curvature_swap S (B r) _ 0 1, hzero, hneg, norm_zero, norm_neg]
  rw [show (1 / 2 : ℝ) * ((0 ^ 2 + ‖covD S.bracket (B r) d
        (fun y => curvature S (B r) y 0 1) x‖ ^ 2) +
      (‖covD S.bracket (B r) d (fun y => curvature S (B r) y 0 1) x‖ ^ 2 + 0 ^ 2)) =
      ‖covD S.bracket (B r) d (fun y => curvature S (B r) y 0 1) x‖ ^ 2 by ring]
  exact Real.sqrt_sq (norm_nonneg _)

private theorem aemeasurable_unweighted_curvature_word_singleton {s t T : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (d : Fin 2) :
    AEMeasurable (fun r => weightedTwoFormSup S B (fun u => curvature S (B u)) [d] 0 s r)
      (volume.restrict (Icc s t)) := by
  let F (r : ℝ) (x : Torus2) := curvature S (B r) x 0 1
  let D (r : ℝ) := covD S.bracket (B r) d (F r)
  have hBs := hB.1.mono (prod_mono (fun r (hr : r ∈ Icc s t) =>
    show r ∈ Ioc 0 T from ⟨hs.trans_le hr.1, hr.2.trans ht⟩) Subset.rfl)
  have hF : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => F q.1 (torusProj q.2))
      (Icc s t ×ˢ univ) :=
    contDiffOn_curvature S hst (hBs.of_le (by simp))
  have hpart := contDiffOn_torusPartial (f := F) hst (m := 0) (by simpa using hF) d
  have hBd := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) d).contDiff.comp_contDiffOn hBs
  have hbr := (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn
    (hBd.of_le (by simp))).clm_apply (hF.of_le (by simp : (0 : ℕ∞ω) ≤ 1))
  have hD : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => D q.1 (torusProj q.2))
      (Icc s t ×ˢ univ) := (hpart.add hbr).continuousOn
  let p (r : ℝ) : ℝ := projIcc s t hst.le r
  have hp : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hcont (x : Torus2) : Continuous (fun r => ENNReal.ofReal ‖D (p r) x‖) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    exact ENNReal.continuous_ofReal.comp
      (hD.comp_continuous (hp.prodMk continuous_const)
        (fun r => ⟨(projIcc s t hst.le r).2, mem_univ ξ⟩)).norm
  have hm : Measurable (fun r => ⨆ x : Torus2, ENNReal.ofReal ‖D (p r) x‖) :=
    (lowerSemicontinuous_iSup fun x => (hcont x).lowerSemicontinuous).measurable
  refine hm.aemeasurable.congr (ae_restrict_of_forall_mem measurableSet_Icc fun r hr => ?_)
  simp only [p, projIcc_of_mem hst.le hr, weightedTwoFormSup, Real.rpow_zero, ENNReal.ofReal_one,
    one_mul, twoFormNorm_curvature_word_singleton, D, F]

/-- TeX L4307–4310. The integrand is the covariant divergence of the curvature,
the velocity of the Yang–Mills flow. Bound it by the two first-order words,
project those words from the stronger curvature norm, and remove the time weight
on the positive subinterval. -/
theorem exists_timeConnection_L1_le_strongerCurvNorm_internal
    (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s t T α : ℝ}, 0 < s → s ≤ t → t ≤ T →
      α ∈ Icc (0 : ℝ) 1 → ∀ {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      (∫⁻ r in Icc s t, ⨆ x : Torus2, ENNReal.ofReal ‖covDivCurvature S (B r) x‖) ≤
        ENNReal.ofReal (C * s ^ (-α / 2)) *
          curvNorm S B (fun r x i j => r ^ (-(1 - α) / 2) • curvature S (B r) x i j)
            0 T 1 := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro s t T α hs hst ht hα B hB
  rcases hst.lt_or_eq with hst | rfl
  swap
  · rw [← restrict_Ioc_eq_restrict_Icc, Ioc_self, Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  simp only [one_mul, show -(1 - α) / 2 = -((1 - α) / 2) by rw [neg_div]]
  let F := fun r => curvature S (B r)
  let F' := fun r x i j => r ^ (-((1 - α) / 2)) • F r x i j
  let W (d : Fin 2) := fun r => weightedTwoFormSup S B F [d] 0 s r
  let K := ENNReal.ofReal (s ^ (-α / 2))
  have hpoint (r : ℝ) :
      (⨆ x : Torus2, ENNReal.ofReal ‖covDivCurvature S (B r) x‖) ≤ W 0 r + W 1 r := by
    simp only [W, F, weightedTwoFormSup, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      twoFormNorm_curvature_word_singleton]
    refine iSup_le fun x => le_trans ?_ (add_le_add (le_iSup _ x) (le_iSup _ x))
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, covDivCurvature_apply_zero,
      covDivCurvature_apply_one, norm_neg]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg
      (norm_nonneg (covD S.bracket (B r) 0 (fun y => F r y 0 1) x))
      (norm_nonneg (covD S.bracket (B r) 1 (fun y => F r y 0 1) x))]
  have hword (d : Fin 2) : (∫⁻ r in Icc s t, W d r) ≤
      K * curvSlabL1 S B F' [d] (1 / 2) 0 T :=
    slab_lintegral_scale_le hs.le ht ENNReal.ofReal_ne_top fun _ hr =>
      unweighted_word_le_stronger S B F [d] hs hr.1.le hα.1
  calc
    _ ≤ ∫⁻ r in Icc s t, W 0 r + W 1 r := lintegral_mono hpoint
    _ = (∫⁻ r in Icc s t, W 0 r) + ∫⁻ r in Icc s t, W 1 r :=
      lintegral_add_left' (aemeasurable_unweighted_curvature_word_singleton S B hs hst ht hB 0) _
    _ ≤ K * (curvSlabL1 S B F' [0] (1 / 2) 0 T + curvSlabL1 S B F' [1] (1 / 2) 0 T) := by
      rw [mul_add]
      exact add_le_add (hword 0) (hword 1)
    _ ≤ K * curvNorm S B F' 0 T 1 := by
      rw [curvNorm_one_eq_slabSummands]
      exact mul_le_mul_of_nonneg_left
        ((add_le_add le_add_self le_add_self).trans le_add_self) zero_le

/-- TeX L4311–4312. Project the order-zero L² summand and use monotonicity of
the negative inverse weight on the subinterval. -/
theorem curvature_L2_le_strongerCurvNorm_internal
    (S : YMHSetting n 𝔤 V) {s t T α : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ T)
    (hα : α ∈ Icc (0 : ℝ) 1) (B : ℝ → Torus2 → OneFormVal 𝔤) :
    (∫⁻ r in Icc s t, (⨆ x : Torus2,
      ENNReal.ofReal (twoFormNorm (curvature S (B r) x))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (s ^ (-α / 2)) *
        curvNorm S B (fun r x i j => r ^ (-(1 - α) / 2) • curvature S (B r) x i j)
          0 T 1 := by
  rcases hst.lt_or_eq with _ | rfl
  swap
  · rw [← restrict_Ioc_eq_restrict_Icc, Ioc_self, Measure.restrict_empty, lintegral_zero_measure,
      ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le
  let F := fun r => curvature S (B r)
  let F' := fun r x i j => r ^ (-((1 - α) / 2)) • F r x i j
  have hscale : ∀ r ∈ Ioc s t, weightedTwoFormSup S B F [] 0 s r ≤
      ENNReal.ofReal (s ^ (-α / 2)) * weightedTwoFormSup S B F' [] (1 / 2) 0 r := by
    intro r hr
    exact unweighted_word_le_stronger S B F [] hs hr.1.le hα.1
  have h := slab_lintegral_L2_scale_le hs.le ht ENNReal.ofReal_ne_top hscale
  simp only [show -(1 - α) / 2 = -((1 - α) / 2) by rw [neg_div]]
  have hzero (r : ℝ) : weightedTwoFormSup S B F [] 0 s r =
      ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (F r x)) := by
    simp only [weightedTwoFormSup, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    rfl
  calc
    _ ≤ ENNReal.ofReal (s ^ (-α / 2)) * curvSlabL2 S B F' [] (1 / 2) 0 T := by
      simpa only [hzero] using h
    _ ≤ _ := by
      rw [curvNorm_one_eq_slabSummands]
      exact mul_le_mul_of_nonneg_left (le_self_add.trans le_self_add) zero_le

private theorem slab_lintegral_L1_le_L2 (f : ℝ → ℝ≥0∞) (s t : ℝ) :
    (∫⁻ r in Icc s t, f r) ≤ ENNReal.ofReal (t - s) ^ (1 / 2 : ℝ) *
      (∫⁻ r in Icc s t, f r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  -- Apply Hölder to measurable minorants from the definition of the lower integral.
  rw [← iSup_lintegral_measurable_le_eq_lintegral f]
  refine iSup_le fun g => iSup_le fun hg => iSup_le fun hgf => ?_
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc s t))
    Real.HolderConjugate.two_two (f := fun _ => 1) measurable_const.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Icc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (ENNReal.rpow_le_rpow (lintegral_mono fun r =>
      ENNReal.rpow_le_rpow (hgf r) (by norm_num)) (by norm_num)) zero_le)

/-- TeX L4313–4325. Compare the word weights on the subinterval and split
the unweighted L¹ term at the half-time threshold. -/
theorem exists_curvNorm_subslab_le_strongerCurvNorm_internal
    (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s t T α : ℝ}, 0 ≤ s → s < t → t ≤ T →
      α ∈ Icc (0 : ℝ) 1 → ∀ {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      curvNorm S B (fun r => curvature S (B r)) s t 1 ≤
        ENNReal.ofReal (C * (t - s) ^ ((1 - α) / 2)) *
          curvNorm S B (fun r x i j => r ^ (-(1 - α) / 2) • curvature S (B r) x i j)
            0 T 1 := by
  refine ⟨3, by norm_num, ?_⟩
  intro s t T α hs hst ht hα B _hB
  let β : ℝ := (1 - α) / 2
  let δ := t - s
  let F := fun r => curvature S (B r)
  let F' := fun r x i j => r ^ (-β) • F r x i j
  let M := curvNorm S B F' 0 T 1
  have hβ : 0 ≤ β := by dsimp [β]; linarith [hα.2]
  have hβ' : β ≤ 1 / 2 := by dsimp [β]; linarith [hα.1]
  have hδ : 0 < δ := sub_pos.mpr hst
  have hδβ : 0 ≤ δ ^ β := Real.rpow_nonneg hδ.le _
  have hweight (w : List (Fin 2)) (c K r : ℝ) (hr : 0 < r) (hK : 0 ≤ K)
      (h : (r - s) ^ c ≤ K * r ^ (c - β)) :
      weightedTwoFormSup S B F w c s r ≤ ENNReal.ofReal K *
        weightedTwoFormSup S B F' w c 0 r := by
    rw [weightedTwoFormSup_timeScale _ _ _ _ _ _ _ hr, ← mul_assoc, ← ENNReal.ofReal_mul hK]
    simp only [weightedTwoFormSup, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h) zero_le
  have hshort (w : List (Fin 2)) (c : ℝ) (hc : 1 / 2 ≤ c) (r : ℝ) (hr : r ∈ Ioc s t) :
      weightedTwoFormSup S B F w c s r ≤ ENNReal.ofReal (δ ^ β) *
        weightedTwoFormSup S B F' w c 0 r := by
    have hr' : 0 < r - s := sub_pos.mpr hr.1
    have hr0 := hs.trans_lt hr.1
    refine hweight w c _ r hr0 hδβ ?_
    calc
      (r - s) ^ c = (r - s) ^ β * (r - s) ^ (c - β) := by
        rw [← Real.rpow_add hr', show β + (c - β) = c by ring]
      _ ≤ δ ^ β * r ^ (c - β) :=
        mul_le_mul (Real.rpow_le_rpow hr'.le (sub_le_sub_right hr.2 s) hβ)
          (Real.rpow_le_rpow hr'.le (sub_le_self r hs) (sub_nonneg.mpr (hβ'.trans hc)))
          (Real.rpow_nonneg hr'.le _) hδβ
  have hL1 (w : List (Fin 2)) (c : ℝ) (hc : 1 / 2 ≤ c) :
      curvSlabL1 S B F w c s t ≤ ENNReal.ofReal (δ ^ β) * curvSlabL1 S B F' w c 0 T :=
    slab_lintegral_scale_le hs ht ENNReal.ofReal_ne_top (hshort w c hc)
  have hL2 (w : List (Fin 2)) (c : ℝ) (hc : 1 / 2 ≤ c) :
      curvSlabL2 S B F w c s t ≤ ENNReal.ofReal (δ ^ β) * curvSlabL2 S B F' w c 0 T :=
    slab_lintegral_L2_scale_le hs ht ENNReal.ofReal_ne_top (hshort w c hc)
  let A := curvSlabL2 S B F [] (1 / 2) s t +
    ((curvSlabL2 S B F [0] 1 s t + curvSlabL1 S B F [0] (1 / 2) s t) +
      (curvSlabL2 S B F [1] 1 s t + curvSlabL1 S B F [1] (1 / 2) s t))
  have hA : A ≤ ENNReal.ofReal (δ ^ β) * M := by
    dsimp only [A, M]
    rw [curvNorm_one_eq_slabSummands]
    simp only [mul_add]
    exact add_le_add ((hL2 [] _ le_rfl).trans le_self_add)
      (add_le_add (add_le_add (hL2 [0] _ (by norm_num)) (hL1 [0] _ le_rfl))
        (add_le_add (hL2 [1] _ (by norm_num)) (hL1 [1] _ le_rfl)))
  have hL1zero : curvSlabL1 S B F [] 0 s t ≤ ENNReal.ofReal (2 * δ ^ β) * M := by
    by_cases hearly : s ≤ t / 2
    · have hpt (r : ℝ) (hr : r ∈ Ioc s t) :
          weightedTwoFormSup S B F [] 0 s r ≤ ENNReal.ofReal (2 * δ ^ β) *
            weightedTwoFormSup S B F' [] 0 0 r := by
        have hr0 := hs.trans_lt hr.1
        refine hweight [] 0 _ r hr0 (by positivity) ?_
        rw [Real.rpow_zero, zero_sub]
        calc
          1 = r ^ β * r ^ (-β) := by rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
          _ ≤ (2 * δ ^ β) * r ^ (-β) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0.le _)
            calc
              r ^ β ≤ (2 * δ) ^ β := Real.rpow_le_rpow hr0.le (by dsimp [δ]; linarith [hr.2]) hβ
              _ = (2 : ℝ) ^ β * δ ^ β := Real.mul_rpow zero_le_two hδ.le
              _ ≤ 2 * δ ^ β := by
                apply mul_le_mul_of_nonneg_right _ hδβ
                simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two
                  (hβ'.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
      refine (slab_lintegral_scale_le hs ht ENNReal.ofReal_ne_top hpt).trans
        (mul_le_mul_of_nonneg_left ?_ zero_le)
      change _ ≤ curvNorm S B F' 0 T 1
      rw [curvNorm_one_eq_slabSummands]
      exact le_add_self.trans le_self_add
    · have hs' : 0 < s := by linarith
      have hδs : δ ≤ s := by dsimp [δ]; linarith
      let f (r : ℝ) := ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (F r x))
      have hF2 : (∫⁻ r in Icc s t, f r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (s ^ (-α / 2)) * M := by
        simpa only [neg_div, f, F, M, F', β] using
          curvature_L2_le_strongerCurvNorm_internal S hs' hst.le ht hα B
      have hp : δ ^ (1 / 2 : ℝ) * s ^ (-α / 2) ≤ 2 * δ ^ β := calc
        _ ≤ δ ^ (1 / 2 : ℝ) * δ ^ (-α / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ hδs (by linarith [hα.1]))
            (Real.rpow_nonneg hδ.le _)
        _ = δ ^ β := by rw [← Real.rpow_add hδ, show 1 / 2 + -α / 2 = β by dsimp [β]; ring]
        _ ≤ 2 * δ ^ β := by linarith
      calc
        curvSlabL1 S B F [] 0 s t = ∫⁻ r in Icc s t, f r := by
          simp only [curvSlabL1, weightedTwoFormSup, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
          rfl
        _ ≤ ENNReal.ofReal δ ^ (1 / 2 : ℝ) *
            (∫⁻ r in Icc s t, f r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := slab_lintegral_L1_le_L2 f s t
        _ ≤ ENNReal.ofReal δ ^ (1 / 2 : ℝ) * (ENNReal.ofReal (s ^ (-α / 2)) * M) :=
          mul_le_mul_of_nonneg_left hF2 zero_le
        _ ≤ ENNReal.ofReal (2 * δ ^ β) * M := by
          rw [ENNReal.ofReal_rpow_of_pos hδ, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _)]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hp) zero_le
  simp only [show -(1 - α) / 2 = -((1 - α) / 2) by rw [neg_div]]
  calc
    curvNorm S B F s t 1 = A + curvSlabL1 S B F [] 0 s t := by
      rw [curvNorm_one_eq_slabSummands]
      dsimp only [A]
      ac_rfl
    _ ≤ ENNReal.ofReal (δ ^ β) * M + ENNReal.ofReal (2 * δ ^ β) * M :=
      add_le_add hA hL1zero
    _ = ENNReal.ofReal (3 * δ ^ β) * M := by
      rw [← add_mul, ← ENNReal.ofReal_add hδβ (by positivity)]
      congr 2
      ring

end StrongerCurvatureWeights

end Proofs

end YangMillsGlobal

end
