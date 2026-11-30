/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Gauge.IsSmoothGauge
public import YangMillsGlobal.YMFlow.Gauge.ForwardGaugeComparison
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import YangMillsGlobal.Gauge.MatrixGaugeAction
public import YangMillsGlobal.YMFlow.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.DenselyOrdered
import YangMillsGlobal.Gauge.MatrixRepresentation
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck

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

namespace YMHSetting

variable (S : YMHSetting n 𝔤 V)

private theorem eqOn_forwardGauge_of_leftEndpoint
    {a b : ℝ} (hab : a < b) {g h : ℝ → S.G} {A : ℝ → GaugeMatrixSpace n}
    (hg : ContinuousOn (fun r => ((g r).1 : GaugeMatrixSpace n)) (Icc a b))
    (hh : ContinuousOn (fun r => ((h r).1 : GaugeMatrixSpace n)) (Icc a b))
    (h0 : g a = h a)
    (hg' : ∀ r ∈ Ioo a b,
      HasDerivAt (fun s => ((g s).1 : GaugeMatrixSpace n)) (A r * (g r).1) r)
    (hh' : ∀ r ∈ Ioo a b,
      HasDerivAt (fun s => ((h s).1 : GaugeMatrixSpace n)) (A r * (h r).1) r) :
    EqOn g h (Icc a b) := by
  have hClosed : MapsTo (fun r : ℝ => a + r) (Icc 0 (b - a)) (Icc a b) := by
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hOpen : MapsTo (fun r : ℝ => a + r) (Ioo 0 (b - a)) (Ioo a b) := by
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hcont : Continuous (fun r : ℝ => a + r) := continuous_const.add continuous_id
  have hShift (u : ℝ → S.G)
      (hu : ∀ r ∈ Ioo a b,
        HasDerivAt (fun s => ((u s).1 : GaugeMatrixSpace n)) (A r * (u r).1) r)
      (r : ℝ) (hr : r ∈ Ioo 0 (b - a)) :
      HasDerivAt (fun s => ((u (a + s)).1 : GaugeMatrixSpace n))
        (A (a + r) * (u (a + r)).1) r := by
    simpa only [Function.comp_def, one_smul] using
      (hu (a + r) (hOpen hr)).scomp r ((hasDerivAt_id r).const_add a)
  have hEq := eqOn_of_forwardGauge_hasDerivAt S (sub_pos.2 hab)
    (g := fun r => g (a + r)) (h := fun r => h (a + r)) (W := fun r => A (a + r))
    (hg.comp hcont.continuousOn hClosed) (hh.comp hcont.continuousOn hClosed)
    (by simpa only [add_zero] using h0) (hShift g hg') (hShift h hh')
  intro t ht
  have ht' : t - a ∈ Icc (0 : ℝ) (b - a) :=
    ⟨sub_nonneg.2 ht.1, sub_le_sub_right ht.2 a⟩
  have htAdd : a + (t - a) = t := (add_comm _ _).trans (sub_add_cancel _ _)
  simpa only [htAdd] using hEq ht'

private theorem matrixGaugeActionConn_one_internal (A : Torus2 → OneFormVal 𝔤) :
    S.matrixGaugeActionConn (1 : Torus2 → S.G) A = A := by
  funext x
  apply PiLp.ext
  intro j
  change S.matrixAdjointOperator (1 : S.G) (A x j) -
    S.gaugeRightMaurerCartan (1 : Torus2 → S.G) j x = A x j
  have hAd : S.matrixAdjointOperator (1 : S.G) (A x j) = A x j := by
    apply S.ι_injective
    rw [S.iota_matrixAdjointOperator]
    change S.matrixOf 1 * S.ι (A x j) * S.matrixOf ((1 : S.G)⁻¹) = _
    simp only [inv_one, S.matrixOf_one, one_mul, mul_one]
  have hTor : gaugeMatrix S (1 : Torus2 → S.G) = fun _ => (1 : GaugeMatrixSpace n) :=
    funext fun _ => S.matrixOf_one
  rw [hAd, gaugeRightMaurerCartan, hTor]
  simp [torusPartial]

/-- Applying the inverse smooth gauge recovers the original connection. -/
theorem matrixGaugeActionConn_inv {g : Torus2 → S.G} (hg : IsSmoothGauge S g)
    (A : Torus2 → OneFormVal 𝔤) :
    S.matrixGaugeActionConn g⁻¹ (S.matrixGaugeActionConn g A) = A := by
  rw [← S.matrixGaugeActionConn_mul (S.isSmoothGauge_inv hg) hg, inv_mul_cancel,
    S.matrixGaugeActionConn_one_internal]

/-- The three temporal equations yield one fixed smooth gauge connecting
the underlying connections on their common positive-time slab. -/
theorem exists_fixed_smoothGauge_of_actualRelativeDeTurck
    {τ : ℝ} (hτ : 0 < τ)
    {g₁ g₂ h : ℝ → Torus2 → S.G} {U₁ U₂ B₁ B₂ : ℝ → Torus2 → OneFormVal 𝔤}
    (hg₁ : ∀ t ∈ Ioc (0 : ℝ) τ, IsSmoothGauge S (g₁ t))
    (hg₂ : ∀ t ∈ Ioc (0 : ℝ) τ, IsSmoothGauge S (g₂ t))
    (hh : ∀ t ∈ Ioc (0 : ℝ) τ, IsSmoothGauge S (h t))
    (hg₁' : ∀ t ∈ Ioc (0 : ℝ) τ, ∀ x, HasDerivAt (fun r => gaugeMatrix S (g₁ r) x)
      (S.ι (-divFlat (U₁ t) x) * gaugeMatrix S (g₁ t) x) t)
    (hg₂' : ∀ t ∈ Ioc (0 : ℝ) τ, ∀ x, HasDerivAt (fun r => gaugeMatrix S (g₂ r) x)
      (S.ι (-divFlat (U₂ t) x) * gaugeMatrix S (g₂ t) x) t)
    (hU₁ : ∀ t ∈ Ioc (0 : ℝ) τ, U₁ t = S.matrixGaugeActionConn (g₁ t) (B₁ t))
    (hU₂ : ∀ t ∈ Ioc (0 : ℝ) τ, U₂ t = S.matrixGaugeActionConn (g₂ t) (B₂ t))
    (hh' : ∀ t ∈ Ioc (0 : ℝ) τ, ∀ x, HasDerivAt (fun s => gaugeMatrix S (h s) x)
      (S.ι (S.matrixAdjointOperator (h t x) (divFlat (U₂ t) x) -
        divFlat (S.matrixGaugeActionConn (h t) (U₂ t)) x) * gaugeMatrix S (h t) x) t)
    (hspat : EqOn (fun t => S.matrixGaugeActionConn (h t) (U₂ t)) U₁ (Ioc 0 τ)) :
    ∃ k : Torus2 → S.G, IsSmoothGauge S k ∧
      EqOn (fun t => (g₁ t)⁻¹ * h t * g₂ t) (fun _ => k) (Ioc 0 τ) ∧
      EqOn (fun t => S.matrixGaugeActionConn k (B₂ t)) B₁ (Ioc 0 τ) := by
  let K (t : ℝ) : Torus2 → S.G := (g₁ t)⁻¹ * h t * g₂ t
  have hτI : τ ∈ Ioc (0 : ℝ) τ := ⟨hτ, le_rfl⟩
  have hk : IsSmoothGauge S (K τ) := S.isSmoothGauge_mul
    (S.isSmoothGauge_mul (S.isSmoothGauge_inv (hg₁ τ hτI)) (hh τ hτI)) (hg₂ τ hτI)
  have hMul {f g : ℝ → GaugeMatrixSpace n} {f' g' : GaugeMatrixSpace n} {r : ℝ}
      (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r) :
      HasDerivAt (fun s => f s * g s) (f' * g r + f r * g') r := by
    simpa only [gaugeMatrixMulCLM_apply, Function.comp_def] using
      ((gaugeMatrixMulCLM (n := n)).hasFDerivAt.comp_hasDerivAt r hf).clm_apply hg
  have hConst (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) τ) : K t = K τ := by
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · funext x
      let G (r : ℝ) : S.G := h r x * g₂ r x
      let H (r : ℝ) : S.G := g₁ r x * K t x
      let A (r : ℝ) := S.ι (-divFlat (U₁ r) x)
      have hDg (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) τ) :
          HasDerivAt (fun s => ((G s).1 : GaugeMatrixSpace n)) (A r * (G r).1) r := by
        have hR := S.hasDerivAt_relativeGauge_of_relativeDeTurck (hh' r hr x) (hspat hr)
        have hD := hMul hR (hg₂' r hr x)
        apply hD.congr_deriv
        change (A r * gaugeMatrix S (h r) x - gaugeMatrix S (h r) x *
              S.ι (-divFlat (U₂ r) x)) * gaugeMatrix S (g₂ r) x +
            gaugeMatrix S (h r) x * (S.ι (-divFlat (U₂ r) x) * gaugeMatrix S (g₂ r) x) =
          A r * (gaugeMatrix S (h r) x * gaugeMatrix S (g₂ r) x)
        simp only [sub_mul, mul_assoc, sub_add_cancel]
      have hDh (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) τ) :
          HasDerivAt (fun s => ((H s).1 : GaugeMatrixSpace n)) (A r * (H r).1) r := by
        have hD := hMul (hg₁' r hr x)
          (hasDerivAt_const r ((K t x).1 : GaugeMatrixSpace n))
        apply hD.congr_deriv
        change (A r * gaugeMatrix S (g₁ r) x) * (K t x).1 + gaugeMatrix S (g₁ r) x * 0 =
          A r * (gaugeMatrix S (g₁ r) x * (K t x).1)
        simp only [mul_zero, add_zero, mul_assoc]
      have htSub : Icc t τ ⊆ Ioc (0 : ℝ) τ := fun _ hr => ⟨ht.1.trans_le hr.1, hr.2⟩
      have hG : ContinuousOn (fun s => ((G s).1 : GaugeMatrixSpace n)) (Icc t τ) :=
        fun r hr => (hDg r (htSub hr)).continuousAt.continuousWithinAt
      have hH : ContinuousOn (fun s => ((H s).1 : GaugeMatrixSpace n)) (Icc t τ) :=
        fun r hr => (hDh r (htSub hr)).continuousAt.continuousWithinAt
      have h0 : G t = H t := by
        simp [G, H, K, mul_assoc]
      have hEq := S.eqOn_forwardGauge_of_leftEndpoint hlt hG hH h0
        (fun r hr => hDg r (htSub (Ioo_subset_Icc_self hr)))
        (fun r hr => hDh r (htSub (Ioo_subset_Icc_self hr))) ⟨hlt.le, le_rfl⟩
      have hResult := congrArg (fun k : S.G => (g₁ τ x)⁻¹ * k) hEq
      simpa [G, H, K, mul_assoc] using hResult.symm
    · rw [heq]
  refine ⟨K τ, hk, hConst, fun t ht => ?_⟩
  rw [← hConst t ht]
  change S.matrixGaugeActionConn ((g₁ t)⁻¹ * h t * g₂ t) (B₂ t) = B₁ t
  have hspat' : S.matrixGaugeActionConn (h t) (U₂ t) = U₁ t := hspat ht
  rw [S.matrixGaugeActionConn_mul
      (S.isSmoothGauge_mul (S.isSmoothGauge_inv (hg₁ t ht)) (hh t ht)) (hg₂ t ht),
    ← hU₂ t ht,
    S.matrixGaugeActionConn_mul (S.isSmoothGauge_inv (hg₁ t ht)) (hh t ht),
    hspat', hU₁ t ht,
    ← S.matrixGaugeActionConn_mul (S.isSmoothGauge_inv (hg₁ t ht)) (hg₁ t ht),
    inv_mul_cancel, S.matrixGaugeActionConn_one_internal]

end YMHSetting

end YangMillsGlobal
