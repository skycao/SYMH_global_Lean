module

public import YangMillsGlobal.Frozen.Gauge.IsSmoothGauge
public import YangMillsGlobal.YMFlow.Gauge.ForwardGaugeComparison
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.DenselyOrdered

/-! # The relative gauge equations and their initial trace -/

public section

open Set
open scoped ContDiff Matrix.Norms.Elementwise

namespace YangMillsGlobal

noncomputable local instance {n : ℕ} : TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Vanishing right-logarithmic velocity makes the relative gauge constant on the
whole time interval. Smoothness of one positive-time slice then gives a smooth
initial relative gauge. -/
theorem isSmoothGauge_and_eqOn_of_zero_rightLogDerivative
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {g : ℝ → Torus2 → S.G} {D : ℝ → Torus2 → Matrix (Fin n) (Fin n) ℝ}
    (hcont : ∀ x : Torus2, ContinuousOn (fun t => gaugeMatrix S (g t) x) (Icc 0 T))
    (hD : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => gaugeMatrix S (g r) x) (D t x) t)
    (hlog : ∀ t ∈ Ioo 0 T, ∀ x, D t x * gaugeMatrix S (g t)⁻¹ x = 0)
    (hSmooth : ∃ t ∈ Ioo 0 T, IsSmoothGauge S (g t)) :
    IsSmoothGauge S (g 0) ∧ EqOn g (fun _ => g 0) (Icc 0 T) := by
  obtain ⟨t₀, ht₀, hSmooth₀⟩ := hSmooth
  have hzero (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Torus2) : D t x = 0 := by
    have hInv : gaugeMatrix S (g t)⁻¹ x * gaugeMatrix S (g t) x = 1 :=
      congrArg Subtype.val (inv_mul_cancel (g t x).1)
    calc
      D t x = (D t x * gaugeMatrix S (g t)⁻¹ x) * gaugeMatrix S (g t) x := by
        rw [mul_assoc, hInv, mul_one]
      _ = 0 := by rw [hlog t ht x, zero_mul]
  have hgc (x : Torus2) :
      EqOn (fun t => gaugeMatrix S (g t) x)
        (fun _ => gaugeMatrix S (g t₀) x) (Icc 0 T) := by
    have hInterior : EqOn (fun t => gaugeMatrix S (g t) x)
        (fun _ => gaugeMatrix S (g t₀) x) (Ioo 0 T) := by
      have hd : EqOn (deriv (fun t => gaugeMatrix S (g t) x)) 0 (Ioo 0 T) := by
        intro t ht
        change deriv (fun r => gaugeMatrix S (g r) x) t = 0
        exact (hD t ht x).deriv.trans (hzero t ht x)
      intro t ht
      exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 T).isPreconnected
        (fun r hr => (hD r hr x).differentiableAt.differentiableWithinAt)
        hd ht ht₀
    rw [← closure_Ioo hT.ne]
    apply ContinuousWithinAt.eqOn_const_closure ?_ hInterior
    intro t ht
    exact (hcont x t (by simpa only [closure_Ioo hT.ne] using ht)).mono Ioo_subset_Icc_self
  have hg (t : ℝ) (ht : t ∈ Icc 0 T) : g t = g t₀ := by
    funext x
    exact Subtype.val_injective (Subtype.val_injective (hgc x ht))
  have h0 := hg 0 ⟨le_rfl, hT.le⟩
  refine ⟨h0.symm ▸ hSmooth₀, fun t ht => (hg t ht).trans h0.symm⟩


/-- The two gauge equations and the relative temporal equation fix the relative gauge
as the product of the first gauge, the initial relative gauge, and the inverse of
the second gauge. These are the temporal identities in TeX L6635–6643. -/
theorem eqOn_relativeGauge_of_temporalEquations
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {g₁ g₂ h : ℝ → Torus2 → S.G} {A₁ A₂ : ℝ → Torus2 → GaugeMatrixSpace n}
    (hc₁ : ∀ x, ContinuousOn (fun t => gaugeMatrix S (g₁ t) x) (Icc 0 T))
    (hc₂ : ∀ x, ContinuousOn (fun t => gaugeMatrix S (g₂ t) x) (Icc 0 T))
    (hc : ∀ x, ContinuousOn (fun t => gaugeMatrix S (h t) x) (Icc 0 T))
    (h₁₀ : ∀ x, g₁ 0 x = 1) (h₂₀ : ∀ x, g₂ 0 x = 1)
    (h₁ : ∀ t ∈ Ioo 0 T, ∀ x,
      HasDerivAt (fun r => gaugeMatrix S (g₁ r) x) (A₁ t x * gaugeMatrix S (g₁ t) x) t)
    (h₂ : ∀ t ∈ Ioo 0 T, ∀ x,
      HasDerivAt (fun r => gaugeMatrix S (g₂ r) x) (A₂ t x * gaugeMatrix S (g₂ t) x) t)
    (hh : ∀ t ∈ Ioo 0 T, ∀ x,
      HasDerivAt (fun r => gaugeMatrix S (h r) x)
        (A₁ t x * gaugeMatrix S (h t) x - gaugeMatrix S (h t) x * A₂ t x) t) :
    EqOn h (fun t x => g₁ t x * h 0 x * (g₂ t x)⁻¹) (Icc 0 T) := by
  intro t ht
  funext x
  let G (s : ℝ) := h s x * g₂ s x
  let H (s : ℝ) := g₁ s x * h 0 x
  have hMul {f g : ℝ → GaugeMatrixSpace n} {f' g' : GaugeMatrixSpace n} {r : ℝ}
      (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r) :
      HasDerivAt (fun s => f s * g s) (f' * g r + f r * g') r := by
    simpa only [gaugeMatrixMulCLM_apply, Function.comp_def] using
      ((gaugeMatrixMulCLM (n := n)).hasFDerivAt.comp_hasDerivAt r hf).clm_apply hg
  have hG : ContinuousOn (fun s => ((G s).1 : GaugeMatrixSpace n)) (Icc 0 T) :=
    ((gaugeMatrixMulCLM (n := n)).continuous.comp_continuousOn (hc x)).clm_apply (hc₂ x)
  have hH : ContinuousOn (fun s => ((H s).1 : GaugeMatrixSpace n)) (Icc 0 T) :=
    ((gaugeMatrixMulCLM (n := n)).continuous.comp_continuousOn (hc₁ x)).clm_apply
      continuousOn_const
  have hD₁ (r : ℝ) (hr : r ∈ Ioo 0 T) :
      HasDerivAt (fun s => ((G s).1 : GaugeMatrixSpace n)) (A₁ r x * (G r).1) r := by
    have hD := hMul (hh r hr x) (h₂ r hr x)
    apply hD.congr_deriv
    change (A₁ r x * gaugeMatrix S (h r) x - gaugeMatrix S (h r) x * A₂ r x) *
        gaugeMatrix S (g₂ r) x + gaugeMatrix S (h r) x *
        (A₂ r x * gaugeMatrix S (g₂ r) x) =
      A₁ r x * (gaugeMatrix S (h r) x * gaugeMatrix S (g₂ r) x)
    simp only [sub_mul, mul_assoc, sub_add_cancel]
  have hD₂ (r : ℝ) (hr : r ∈ Ioo 0 T) :
      HasDerivAt (fun s => ((H s).1 : GaugeMatrixSpace n)) (A₁ r x * (H r).1) r := by
    have hD := hMul (h₁ r hr x) (hasDerivAt_const r (gaugeMatrix S (h 0) x))
    apply hD.congr_deriv
    change (A₁ r x * gaugeMatrix S (g₁ r) x) * gaugeMatrix S (h 0) x +
        gaugeMatrix S (g₁ r) x * 0 = A₁ r x * (gaugeMatrix S (g₁ r) x * gaugeMatrix S (h 0) x)
    simp only [mul_zero, add_zero, mul_assoc]
  have h₀ : G 0 = H 0 := by simp [G, H, h₁₀, h₂₀]
  have hEq := eqOn_of_forwardGauge_hasDerivAt S hT (W := fun r => A₁ r x) hG hH h₀ hD₁ hD₂ ht
  have hcanc := congrArg (fun k : S.G => k * (g₂ t x)⁻¹) hEq
  simpa [G, H, mul_assoc] using hcanc

end YangMillsGlobal
