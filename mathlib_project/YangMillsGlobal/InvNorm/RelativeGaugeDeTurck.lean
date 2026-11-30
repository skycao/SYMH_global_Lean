/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.InvNorm.GaugeInvariance
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.MatrixRepresentation
import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.Gauge.ChartDeTurckPath
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-! # Differential identities for a relative DeTurck gauge -/

public section

open Filter Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance relativeDeTurckMatrixTopology {n : ℕ} :
    TopologicalSpace (GaugeMatrixSpace n) :=
  let m : MetricSpace (GaugeMatrixSpace n) := inferInstance
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

namespace YMHSetting

variable (S : YMHSetting n 𝔤 V)

/-- Right Maurer–Cartan coefficient ι⁻¹((∂_j g) g⁻¹). -/
@[expose] noncomputable def gaugeRightMaurerCartan (g : Torus2 →
  S.G) (j : Fin 2) (x : Torus2) : 𝔤 :=
  S.matrixRightLieOperator (gaugeMatrix S g⁻¹ x) (torusPartial j (gaugeMatrix S g) x)

theorem gaugeMatrix_mul (h g : Torus2 → S.G) (x : Torus2) :
    gaugeMatrix S (h * g) x = gaugeMatrix S h x * gaugeMatrix S g x := by
  change S.matrixOf (h x * g x) = S.matrixOf (h x) * S.matrixOf (g x)
  exact S.matrixOf_mul (h x) (g x)

/-- The pointwise product of smooth gauge maps is smooth. -/
theorem isSmoothGauge_mul {h g : Torus2 → S.G} (hh : IsSmoothGauge S h)
    (hg : IsSmoothGauge S g) : IsSmoothGauge S (h * g) := by
  change ContDiff ℝ _ (gaugeMatrix S (h * g) ∘ torusProj)
  simp only [Function.comp_def, S.gaugeMatrix_mul]
  have h := ((gaugeMatrixMulCLM (n := n)).contDiff.comp hh).clm_apply hg
  simpa only [Function.comp_def, gaugeMatrixMulCLM_apply] using h

/-- The ordinary matrix product rule on a torus coordinate line. -/
theorem torusPartial_gaugeMatrix_mul {h g : Torus2 → S.G} (hh : IsSmoothGauge S h)
    (hg : IsSmoothGauge S g) (j : Fin 2) (x : Torus2) :
    torusPartial j (gaugeMatrix S (h * g)) x =
      torusPartial j (gaugeMatrix S h) x * gaugeMatrix S g x +
        gaugeMatrix S h x * torusPartial j (gaugeMatrix S g) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let line (t : ℝ) := torusProj (y + t • Pi.single j (1 : ℝ))
  have hF := hasDerivAt_torusLine ((S.differentiable_gaugeMatrix_comp h hh) y) j
  have hG := hasDerivAt_torusLine ((S.differentiable_gaugeMatrix_comp g hg) y) j
  have hProd : HasDerivAt
      (fun t : ℝ => (gaugeMatrix S h (line t) * gaugeMatrix S g (line t) : GaugeMatrixSpace n))
      (torusPartial j (gaugeMatrix S h) (torusProj y) * gaugeMatrix S g (line 0) +
        gaugeMatrix S h (line 0) * torusPartial j (gaugeMatrix S g) (torusProj y)) 0 := by
    simpa only [line, Function.comp_def, gaugeMatrixMulCLM_apply] using
      ((gaugeMatrixMulCLM (n := n)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF).clm_apply hG
  have hLine : HasDerivAt (fun t : ℝ => (gaugeMatrix S (h * g) (line t) : GaugeMatrixSpace n))
      (torusPartial j (gaugeMatrix S (h * g)) (torusProj y)) 0 :=
    hasDerivAt_torusLine
      ((S.differentiable_gaugeMatrix_comp (h * g) (S.isSmoothGauge_mul hh hg)) y) j
  simp only [S.gaugeMatrix_mul] at hLine
  simpa only [line, zero_smul, add_zero] using hLine.unique hProd

theorem matrixAdjointOperator_mul (h g : S.G) (X : 𝔤) :
    S.matrixAdjointOperator (h * g) X =
      S.matrixAdjointOperator h (S.matrixAdjointOperator g X) := by
  apply S.ι_injective
  rw [S.iota_matrixAdjointOperator, S.iota_matrixAdjointOperator, S.iota_matrixAdjointOperator]
  change S.matrixOf (h * g) * S.ι X * S.matrixOf ((h * g)⁻¹) =
    S.matrixOf h * (S.matrixOf g * S.ι X * S.matrixOf g⁻¹) * S.matrixOf h⁻¹
  simp only [mul_inv_rev, S.matrixOf_mul, mul_assoc]

/-- The embedded right Maurer–Cartan term of a smooth gauge. -/
theorem iota_gaugeRightMaurerCartan (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (j : Fin 2) (x : Torus2) :
    S.ι (S.gaugeRightMaurerCartan g j x) =
      torusPartial j (gaugeMatrix S g) x * gaugeMatrix S g⁻¹ x := by
  rw [gaugeRightMaurerCartan, matrixRightLieOperator_apply]
  exact S.iota_iotaLeftInverse_of_mem_range (S.torusPartial_gaugeMatrix_mul_inv_mem_range g hg x j)

/-- The right Maurer–Cartan term of a product of smooth gauges. -/
theorem gaugeRightMaurerCartan_mul {h g : Torus2 → S.G} (hh : IsSmoothGauge S h)
    (hg : IsSmoothGauge S g) (j : Fin 2) (x : Torus2) :
    S.gaugeRightMaurerCartan (h * g) j x = S.gaugeRightMaurerCartan h j x +
      S.matrixAdjointOperator (h x) (S.gaugeRightMaurerCartan g j x) := by
  apply S.ι_injective
  have hInv : gaugeMatrix S (h * g)⁻¹ x = gaugeMatrix S g⁻¹ x * gaugeMatrix S h⁻¹ x := by
    change S.matrixOf ((h x * g x)⁻¹) = S.matrixOf ((g x)⁻¹) * S.matrixOf ((h x)⁻¹)
    rw [mul_inv_rev, S.matrixOf_mul]
  have hCancel : gaugeMatrix S g x * gaugeMatrix S g⁻¹ x = 1 := by
    change S.matrixOf (g x) * S.matrixOf ((g x)⁻¹) = 1
    rw [← S.matrixOf_mul, mul_inv_cancel, S.matrixOf_one]
  rw [S.iota_gaugeRightMaurerCartan (h * g) (S.isSmoothGauge_mul hh hg),
    S.torusPartial_gaugeMatrix_mul hh hg, hInv, map_add,
    S.iota_gaugeRightMaurerCartan h hh, S.iota_matrixAdjointOperator,
    S.iota_gaugeRightMaurerCartan g hg]
  calc
    _ = torusPartial j (gaugeMatrix S h) x * (gaugeMatrix S g x * gaugeMatrix S g⁻¹ x) *
          gaugeMatrix S h⁻¹ x +
        gaugeMatrix S h x * (torusPartial j (gaugeMatrix S g) x * gaugeMatrix S g⁻¹ x) *
          gaugeMatrix S h⁻¹ x := by noncomm_ring
    _ = _ := by
      rw [hCancel, mul_one]
      rfl

/-- The actual connection action of a product of smooth gauges is their successive action. -/
theorem matrixGaugeActionConn_mul {h g : Torus2 → S.G} (hh : IsSmoothGauge S h)
    (hg : IsSmoothGauge S g) (A : Torus2 → OneFormVal 𝔤) :
    S.matrixGaugeActionConn (h * g) A =
      S.matrixGaugeActionConn h (S.matrixGaugeActionConn g A) := by
  funext x
  apply PiLp.ext
  intro j
  change S.matrixAdjointOperator (h x * g x) (A x j) -
      S.gaugeRightMaurerCartan (h * g) j x =
    S.matrixAdjointOperator (h x)
        (S.matrixAdjointOperator (g x) (A x j) - S.gaugeRightMaurerCartan g j x) -
      S.gaugeRightMaurerCartan h j x
  rw [S.matrixAdjointOperator_mul, S.gaugeRightMaurerCartan_mul hh hg, map_sub]
  abel

/-- Smooth inverse gauges are obtained by transposing the matrix field. -/
theorem isSmoothGauge_inv {g : Torus2 → S.G} (hg : IsSmoothGauge S g) :
    IsSmoothGauge S g⁻¹ := by
  change ContDiff ℝ _ (gaugeMatrix S g⁻¹ ∘ torusProj)
  have hT : gaugeMatrix S g⁻¹ ∘ torusProj =
      fun y => (gaugeMatrix S g (torusProj y)).transpose :=
    funext fun y => S.gaugeMatrix_inv_eq_transpose g (torusProj y)
  rw [hT]
  let tr : GaugeMatrixSpace n →L[ℝ] GaugeMatrixSpace n :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  exact tr.contDiff.comp hg

/-- The relative gauge transports the actual first transformed connection to
the second, with the same underlying connection in both actions. -/
theorem matrixGaugeActionConn_relative {g g' : Torus2 → S.G}
    (hg : IsSmoothGauge S g) (hg' : IsSmoothGauge S g') (A : Torus2 → OneFormVal 𝔤) :
    S.matrixGaugeActionConn (g' * g⁻¹) (S.matrixGaugeActionConn g A) =
      S.matrixGaugeActionConn g' A := by
  rw [← S.matrixGaugeActionConn_mul (S.isSmoothGauge_mul hg' (S.isSmoothGauge_inv hg)) hg,
    mul_assoc, inv_mul_cancel, mul_one]

private theorem torusPartial_sub_of_differentiable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : Torus2 → E} (hu : Differentiable ℝ (u ∘ torusProj))
    (hv : Differentiable ℝ (v ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    torusPartial i (fun y => u y - v y) x = torusPartial i u x - torusPartial i v x := by
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  have hd := (hu z).hasFDerivAt.sub (hv z).hasFDerivAt
  rw [torusPartial_torusProj (h := fun y => u y - v y) hd.differentiableAt,
    torusPartial_torusProj (hu z), torusPartial_torusProj (hv z)]
  exact congrArg (fun D : (Fin 2 → ℝ) →L[ℝ] E => D (Pi.single i 1)) hd.fderiv

theorem differentiable_gaugeRightMaurerCartan_comp (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    (j : Fin 2) : Differentiable ℝ (S.gaugeRightMaurerCartan g j ∘ torusProj) := by
  have hN := S.differentiable_gaugeMatrix_inv_comp g hg
  have h2 : ContDiff ℝ 2 (gaugeMatrix S g ∘ torusProj) := hg.of_le (by simp)
  have hD : Differentiable ℝ (torusPartial j (gaugeMatrix S g) ∘ torusProj) := by
    rw [show torusPartial j (gaugeMatrix S g) ∘ torusProj =
        (ContinuousLinearMap.apply ℝ (GaugeMatrixSpace n) (Pi.single j 1)) ∘
          fderiv ℝ (gaugeMatrix S g ∘ torusProj) from
      funext fun y => torusPartial_torusProj (h2.differentiable (by simp) y) j]
    exact (ContinuousLinearMap.apply ℝ _ _).differentiable.comp
      ((h2.fderiv_right (m := 1) (by norm_num)).differentiable (by simp))
  exact fun y => (S.matrixRightLieOperatorCLM.differentiableAt.comp y (hN y)).clm_apply (hD y)

/-- ∂_j(Ad_g v) = Ad_g ∂_j v + [X_j, Ad_g v]; the case A = 0 of `covD_matrixGaugeActionConn`. -/
theorem torusPartial_matrixAdjointOperator_apply (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    {v : Torus2 → 𝔤} (hv : Differentiable ℝ (v ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => S.matrixAdjointOperator (g y) (v y)) x =
      S.matrixAdjointOperator (g x) (torusPartial j v x) +
        S.bracket (S.gaugeRightMaurerCartan g j x) (S.matrixAdjointOperator (g x) (v x)) := by
  have h : torusPartial j (fun y => S.matrixAdjointOperator (g y) (v y)) x +
      S.bracket (S.matrixAdjointOperator (g x) ((0 : Torus2 → OneFormVal 𝔤) x j) -
        S.gaugeRightMaurerCartan g j x) (S.matrixAdjointOperator (g x) (v x)) =
      S.matrixAdjointOperator (g x)
        (torusPartial j v x + S.bracket ((0 : Torus2 → OneFormVal 𝔤) x j) (v x)) :=
    S.covD_matrixGaugeActionConn g hg 0 hv j x
  simp only [Pi.zero_apply, PiLp.zero_apply, map_zero, LinearMap.zero_apply, zero_sub,
    map_neg, LinearMap.neg_apply, add_zero] at h
  rw [← h]; abel

/-- Relative DeTurck identity: the background divergence cancels. -/
theorem matrixAdjointOperator_divFlat_sub_divFlat_matrixGaugeActionConn
    (g : Torus2 → S.G) (hg : IsSmoothGauge S g) (A : Torus2 → OneFormVal 𝔤)
    (hA : Differentiable ℝ (A ∘ torusProj)) (x : Torus2) :
    S.matrixAdjointOperator (g x) (divFlat A x) - divFlat (S.matrixGaugeActionConn g A) x =
      ∑ j : Fin 2, (torusPartial j (S.gaugeRightMaurerCartan g j) x -
        S.bracket (S.gaugeRightMaurerCartan g j x) (S.matrixAdjointOperator (g x) (A x j))) := by
  have hAj (j : Fin 2) : Differentiable ℝ ((fun y => A y j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp hA
  have hcomp (j : Fin 2) : torusPartial j (fun y => S.matrixGaugeActionConn g A y j) x =
      S.matrixAdjointOperator (g x) (torusPartial j (fun y => A y j) x) +
        S.bracket (S.gaugeRightMaurerCartan g j x) (S.matrixAdjointOperator (g x) (A x j)) -
        torusPartial j (S.gaugeRightMaurerCartan g j) x := by
    rw [← S.torusPartial_matrixAdjointOperator_apply g hg (hAj j) j x]
    have hAdA : Differentiable ℝ
        ((fun y => S.matrixAdjointOperator (g y) (A y j)) ∘ torusProj) :=
      fun y => ((S.differentiable_matrixAdjointOperator_comp g hg) y).clm_apply (hAj j y)
    exact torusPartial_sub_of_differentiable
      hAdA (S.differentiable_gaugeRightMaurerCartan_comp g hg j) j x
  simp only [divFlat, hcomp, map_sum]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by abel

theorem iota_matrixAdjointOperator_mul (k : S.G) (X : 𝔤) :
    S.ι (S.matrixAdjointOperator k X) * (k.1 : GaugeMatrixSpace n) =
      (k.1 : GaugeMatrixSpace n) * S.ι X := by
  have h1 : ((k⁻¹).1 : GaugeMatrixSpace n) * (k.1 : GaugeMatrixSpace n) = 1 :=
    congrArg Subtype.val (inv_mul_cancel k.1)
  rw [S.iota_matrixAdjointOperator, mul_assoc, h1, mul_one]

/-- The relative DeTurck equation gives the time derivative of the matrix gauge relating the two
connections. -/
theorem hasDerivAt_relativeGauge_of_relativeDeTurck {h : ℝ → Torus2 → S.G}
    {U₁ U₂ : ℝ → Torus2 → OneFormVal 𝔤} {t : ℝ} {x : Torus2}
    (hrel : HasDerivAt (fun r => gaugeMatrix S (h r) x)
      (S.ι (S.matrixAdjointOperator (h t x) (divFlat (U₂ t) x) -
        divFlat (S.matrixGaugeActionConn (h t) (U₂ t)) x) * gaugeMatrix S (h t) x) t)
    (hspat : S.matrixGaugeActionConn (h t) (U₂ t) = U₁ t) :
    HasDerivAt (fun r => gaugeMatrix S (h r) x)
      (S.ι (-divFlat (U₁ t) x) * gaugeMatrix S (h t) x -
        gaugeMatrix S (h t) x * S.ι (-divFlat (U₂ t) x)) t := by
  have hk : S.ι (S.matrixAdjointOperator (h t x) (divFlat (U₂ t) x)) * gaugeMatrix S (h t) x =
      gaugeMatrix S (h t) x * S.ι (divFlat (U₂ t) x) :=
    S.iota_matrixAdjointOperator_mul (h t x) _
  apply hrel.congr_deriv
  rw [hspat, map_sub, sub_mul, hk, map_neg, map_neg, neg_mul, mul_neg, sub_neg_eq_add]
  abel

end YMHSetting
end YangMillsGlobal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Trace bridge for a positive-time smooth gauge path converging to a rough gauge `k`
in `𝒞^{1−κ}`: the gauged connections `h(t)•B(t)` converge in `𝒞^{−κ}` to the rough
action `k • W(0)`. -/
theorem tendsto_negHolderNorm_gaugePath_trace
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} {k : Torus2 → S.G}
    {h : ℝ → Torus2 → S.G} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {W Z : ℝ → TestDual (OneFormVal 𝔤)} {Y : TestDual (OneFormVal 𝔤)}
    (hAct : IsGaugeActionConn S κ k (W 0) Y)
    (hh : ∀ t ∈ Ioc 0 T, IsSmoothGauge S (h t))
    (hB : ∀ t ∈ Ioc 0 T, ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj))
    (hRepW : ∀ t ∈ Ioc 0 T, IsRepresentedBy (W t) (B t))
    (hRepZ : ∀ t ∈ Ioc 0 T, IsRepresentedBy (Z t) (S.matrixGaugeActionConn (h t) (B t)))
    (hW : Tendsto (fun t => negHolderNorm (-κ) (W t - W 0)) (𝓝[Ioc 0 T] 0) (𝓝 0))
    (hk : Tendsto (fun t => holderNormLtOne (1 - κ) (gaugeMatrix S k - gaugeMatrix S (h t)))
      (𝓝[Ioc 0 T] 0) (𝓝 0)) :
    Tendsto (fun t => negHolderNorm (-κ) (Y - Z t)) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
  rw [tendsto_iff_seq_tendsto]
  intro x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hx).2
  let y (m : ℕ) : ℝ := x (m + N)
  have hy (m : ℕ) : y m ∈ Ioc 0 T := hN (m + N) (Nat.le_add_left N m)
  have hyl : Tendsto y atTop (𝓝[Ioc 0 T] 0) := hx.comp (tendsto_add_atTop_nat N)
  have hneg (t : ℝ) : negHolderNorm (-κ) (W t - W 0) = negHolderNorm (-κ) (W 0 - W t) := by
    rw [← negHolderNorm_neg (-κ) (W 0 - W t), neg_sub]
  have hA : Tendsto (fun m => negHolderNorm (-κ) (W 0 - W (y m))) atTop (𝓝 0) :=
    (hW.comp hyl).congr fun m => hneg (y m)
  have hG : Tendsto (fun m => holderNormLtOne (1 - κ)
      (gaugeMatrix S k - gaugeMatrix S (h (y m)))) atTop (𝓝 0) := hk.comp hyl
  have hlim := hAct.2.2 (fun m => h (y m)) (fun m => B (y m))
    (fun m => S.matrixGaugeActionConn (h (y m)) (B (y m))) (fun m => W (y m))
    (fun m => Z (y m))
    (fun m => ⟨hh _ (hy m), hB _ (hy m),
      S.isSmoothGaugeActionConn_matrixGaugeActionConn _ (hh _ (hy m)) _,
      hRepW _ (hy m), hRepZ _ (hy m)⟩) hG hA
  exact (tendsto_add_atTop_iff_nat
    (f := (fun t => negHolderNorm (-κ) (Y - Z t)) ∘ x) N).mp hlim

end YangMillsGlobal

section

namespace YangMillsGlobal.YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

private theorem torusPartial_sub_of_differentiable_rel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : Torus2 → E} (hu : Differentiable ℝ (u ∘ torusProj))
    (hv : Differentiable ℝ (v ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    torusPartial i (fun y => u y - v y) x = torusPartial i u x - torusPartial i v x := by
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  have hd := (hu z).hasFDerivAt.sub (hv z).hasFDerivAt
  rw [torusPartial_torusProj (h := fun y => u y - v y) hd.differentiableAt,
    torusPartial_torusProj (hu z), torusPartial_torusProj (hv z)]
  exact congrArg (fun D : (Fin 2 → ℝ) →L[ℝ] E => D (Pi.single i 1)) hd.fderiv

private theorem covD_sub_fun_rel (A : Torus2 → OneFormVal 𝔤) {f g : Torus2 → 𝔤}
    (hf : Differentiable ℝ (f ∘ torusProj)) (hg : Differentiable ℝ (g ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD S.bracket A j (fun y => f y - g y) x =
      covD S.bracket A j f x - covD S.bracket A j g x := by
  simp only [covD]
  rw [torusPartial_sub_of_differentiable_rel hf hg j x, map_sub]
  abel

omit [FiniteDimensional ℝ 𝔤] in
private theorem contDiff_divFlat_of_contDiff_two_rel {B : Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ 2 (B ∘ torusProj)) : ContDiff ℝ 1 (divFlat B ∘ torusProj) := by
  have hPart (j : Fin 2) :
      ContDiff ℝ 1 (torusPartial j (fun y => B y j) ∘ torusProj) := by
    have hBj : ContDiff ℝ 2 ((fun y => B y j) ∘ torusProj) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hB
    have hDer : ContDiff ℝ 1 (fderiv ℝ ((fun y => B y j) ∘ torusProj)) :=
      hBj.fderiv_right (by norm_num)
    have hExact : torusPartial j (fun y => B y j) ∘ torusProj =
        fun z => fderiv ℝ ((fun y => B y j) ∘ torusProj) z (Pi.single j 1) :=
      funext fun z => torusPartial_torusProj (hBj.differentiable (by norm_num) z) j
    rw [hExact]
    exact hDer.clm_apply contDiff_const
  simpa only [divFlat, Function.comp_def, Fin.sum_univ_two] using (hPart 0).add (hPart 1)

omit [FiniteDimensional ℝ 𝔤] in
private theorem hasDerivAt_oneForm_of_components_rel
    {f : ℝ → OneFormVal 𝔤} {f' : OneFormVal 𝔤} {r : ℝ}
    (hf : ∀ i : Fin 2, HasDerivAt (fun t => f t i) (f' i) r) : HasDerivAt f f' r := by
  have h : HasDerivAt (fun t i => f t i) (fun i => f' i) r := hasDerivAt_pi.mpr hf
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt r h

/-- Relative DeTurck covariance under a jointly smooth gauge with the
prescribed right time Maurer–Cartan field. -/
theorem isDeTurckOn_matrixGaugeActionConn_of_relativeTime
    {I : Set ℝ} {k : ℝ → Torus2 → S.G} {U : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsDeTurckOn S I U)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      gaugeMatrix S (k z.1) (torusProj z.2)) (I ×ˢ univ))
    (hkU : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      S.matrixGaugeActionConn (k z.1) (U z.1) (torusProj z.2)) (I ×ˢ univ))
    (hTime : ∀ t ∈ interior I, ∀ x : Torus2, HasDerivAt (fun s => gaugeMatrix S (k s) x)
      (S.ι (S.matrixAdjointOperator (k t x) (divFlat (U t) x) -
        divFlat (S.matrixGaugeActionConn (k t) (U t)) x) * gaugeMatrix S (k t) x) t) :
    IsDeTurckOn S I (fun t => S.matrixGaugeActionConn (k t) (U t)) := by
  refine ⟨hkU, fun t ht x => ?_⟩
  have htI : t ∈ I := interior_subset ht
  have hgs : IsSmoothGauge S (k t) :=
    contDiff_torus_slice (f := fun s => gaugeMatrix S (k s)) hk htI
  have hUs : ContDiff ℝ 2 (U t ∘ torusProj) :=
    (contDiff_torus_slice (f := U) hU.1 htI).of_le (by simp)
  have hAs : ContDiff ℝ 2 (S.matrixGaugeActionConn (k t) (U t) ∘ torusProj) :=
    (contDiff_torus_slice (f := fun s => S.matrixGaugeActionConn (k s) (U s)) hkU htI).of_le
      (by simp)
  have hdU : Differentiable ℝ (divFlat (U t) ∘ torusProj) :=
    (contDiff_divFlat_of_contDiff_two_rel hUs).differentiable (by simp)
  have hdA : Differentiable ℝ (divFlat (S.matrixGaugeActionConn (k t) (U t)) ∘ torusProj) :=
    (contDiff_divFlat_of_contDiff_two_rel hAs).differentiable (by simp)
  have hAdU : Differentiable ℝ
      ((fun y => S.matrixAdjointOperator (k t y) (divFlat (U t) y)) ∘ torusProj) :=
    fun z => ((S.differentiable_matrixAdjointOperator_comp (k t) hgs) z).clm_apply (hdU z)
  have hW : S.gaugeTimeRightMaurerCartan k t = fun y =>
      S.matrixAdjointOperator (k t y) (divFlat (U t) y) -
        divFlat (S.matrixGaugeActionConn (k t) (U t)) y := by
    funext y
    exact S.gaugeTimeRightMaurerCartan_eq_of_hasDerivAt (hTime t ht y)
  have hComponents (j : Fin 2) :
      HasDerivAt (fun s => S.matrixGaugeActionConn (k s) (U s) x j)
        (deturckRhs S (S.matrixGaugeActionConn (k t) (U t)) x j) t := by
    have h := S.hasDerivAt_matrixGaugeActionConn_time ht k (hk.of_le (by simp)) U
      (hU.2 t ht x) j
    have hDiv := S.covDivCurvature_matrixGaugeActionConn (k t) hgs (U t) hUs x j
    have hCov := S.covD_matrixGaugeActionConn (k t) hgs (U t) hdU j x
    rw [hW, covD_sub_fun_rel S _ hAdU hdA j x, hCov] at h
    refine h.congr_deriv ?_
    simp only [deturckRhs, PiLp.add_apply, PiLp.neg_apply, map_add, map_neg]
    rw [hDiv]
    abel
  exact hasDerivAt_oneForm_of_components_rel hComponents

end YangMillsGlobal.YMHSetting

end

end
