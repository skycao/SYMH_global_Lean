/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Gauge.MatrixGaugeAction
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Forward gauge comparison

The relative gauge is constant when the right logarithmic derivatives agree.
This is used in the final comparison in TeX L6615–6617.
-/

public section

open Set
open scoped Matrix.Norms.Elementwise

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance {n : ℕ} : TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem hasDerivAt_gaugeMatrix_mul
    {u v : ℝ → GaugeMatrixSpace n} {du dv : GaugeMatrixSpace n} {t : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s => u s * v s) (du * v t + u t * dv) t := by
  simpa only [gaugeMatrixMulCLM_apply, Function.comp_def] using
    ((gaugeMatrixMulCLM (n := n)).hasFDerivAt.comp_hasDerivAt t hu).clm_apply hv

/-- Two continuous gauges with the same initial value and the same right logarithmic
derivative on the open time interval agree on the closed interval. -/
theorem eqOn_of_forwardGauge_hasDerivAt (S : YMHSetting n 𝔤 V) {T : ℝ}
    (hT : 0 < T) {g h : ℝ → S.G} {W : ℝ → GaugeMatrixSpace n}
    (hg : ContinuousOn (fun s => ((g s).1 : GaugeMatrixSpace n)) (Icc 0 T))
    (hh : ContinuousOn (fun s => ((h s).1 : GaugeMatrixSpace n)) (Icc 0 T))
    (h0 : g 0 = h 0)
    (hg' : ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun r => ((g r).1 : GaugeMatrixSpace n)) (W s * (g s).1) s)
    (hh' : ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun r => ((h r).1 : GaugeMatrixSpace n)) (W s * (h s).1) s) :
    EqOn g h (Icc 0 T) := by
  let G (s : ℝ) : GaugeMatrixSpace n := (g s).1
  let H (s : ℝ) : GaugeMatrixSpace n := (h s).1
  let tr : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  let R (s : ℝ) : GaugeMatrixSpace n := (G s).transpose * H s
  have hInv (s : ℝ) : (((g s)⁻¹).1 : GaugeMatrixSpace n) = (G s).transpose := by
    exact S.gaugeMatrix_inv_eq_transpose (fun _ => g s) 0
  have hInvL (s : ℝ) : (G s).transpose * G s = 1 := by
    rw [← hInv]
    exact congrArg (fun k : S.G => (k.1 : GaugeMatrixSpace n)) (inv_mul_cancel (g s))
  have hInvR (s : ℝ) : G s * (G s).transpose = 1 := by
    rw [← hInv]
    exact congrArg (fun k : S.G => (k.1 : GaugeMatrixSpace n)) (mul_inv_cancel (g s))
  have hR (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt R 0 s := by
    have ht : HasDerivAt (fun r => (G r).transpose) (W s * G s).transpose s :=
      tr.hasFDerivAt.comp_hasDerivAt s (hg' s hs)
    have hmul := hasDerivAt_gaugeMatrix_mul ht (hg' s hs)
    rw [show (fun r => (G r).transpose * G r) = fun _ => 1 from funext hInvL] at hmul
    have hz := hmul.unique (hasDerivAt_const s (1 : GaugeMatrixSpace n))
    have hf : ((W s * G s).transpose + (G s).transpose * W s) * G s = 0 := by
      simpa only [add_mul, mul_assoc] using hz
    have hc : (W s * G s).transpose + (G s).transpose * W s = 0 := by
      have he := congrArg (fun v => v * (G s).transpose) hf
      simpa only [mul_assoc, hInvR, mul_one, zero_mul] using he
    have hd := hasDerivAt_gaugeMatrix_mul ht (hh' s hs)
    rw [show (W s * G s).transpose * H s + (G s).transpose * (W s * H s) =
        ((W s * G s).transpose + (G s).transpose * W s) * H s by
      rw [add_mul, mul_assoc], hc, zero_mul] at hd
    exact hd
  have hRc : ContinuousOn R (Icc 0 T) :=
    ((gaugeMatrixMulCLM (n := n)).continuous.comp_continuousOn
      (tr.continuous.comp_continuousOn hg)).clm_apply hh
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0 : ℝ) T).isPreconnected
    (fun s hs => (hR s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hR s hs).deriv)
  have hCIcc : EqOn R (fun _ => C) (Icc 0 T) :=
    (show EqOn R (fun _ => C) (Ioo 0 T) from hC).of_subset_closure hRc continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])
  have hId : C = 1 := by
    have hGH : H 0 = G 0 := congrArg (fun k : S.G => (k.1 : GaugeMatrixSpace n)) h0.symm
    calc
      C = R 0 := (hCIcc (left_mem_Icc.mpr hT.le)).symm
      _ = 1 := by
        change (G 0).transpose * H 0 = 1
        rw [hGH, hInvL]
  intro s hs
  have heq : R s = 1 := (hCIcc hs).trans hId
  unfold R at heq
  have hGH := congrArg (fun v => G s * v) heq
  rw [← mul_assoc, hInvR, one_mul, mul_one] at hGH
  exact Subtype.ext (Subtype.ext hGH.symm)

end YangMillsGlobal
