module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.Unique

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

end YangMillsGlobal

end
