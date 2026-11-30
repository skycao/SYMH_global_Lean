/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Defs
public import YangMillsGlobal.YMFlow.Gauge.ExpChart
import YangMillsGlobal.Gauge.MatrixRepresentation
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.FlowCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # The logarithmic time equation in the exponential gauge chart -/

public section

open Set
open scoped ContDiff

namespace YangMillsGlobal.YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- Connection coefficients in the exponential gauge chart. -/
@[expose] noncomputable def gaugeExpChartConnection (u : Torus2 → 𝔤)
    (B : Torus2 → OneFormVal 𝔤) (x : Torus2) : OneFormVal 𝔤 :=
  WithLp.toLp 2 fun j =>
    S.gaugeExpAdjoint (u x) (B x j) -
      S.gaugeExpRightLogDifferential (u x) (torusPartial j u x)

/-- The sum of the quadratic jet term and the term linear in the background
and its divergence in the exponential gauge equation. -/
@[expose] noncomputable def gaugeExpChartForcing (u : Torus2 → 𝔤)
    (B : Torus2 → OneFormVal 𝔤) (x : Torus2) : 𝔤 :=
  (S.gaugeExpRightLogDifferential (u x)).inverse
      (∑ j : Fin 2, fderiv ℝ S.gaugeExpRightLogDifferential (u x)
        (torusPartial j u x) (torusPartial j u x)) -
    (S.gaugeExpRightLogDifferential (u x)).inverse
      ((∑ j : Fin 2, fderiv ℝ S.gaugeExpAdjoint (u x)
        (torusPartial j u x) (B x j)) + S.gaugeExpAdjoint (u x) (divFlat B x))

private theorem torusPartial_gaugeExpChartConnection_component
    {u : Torus2 → 𝔤} {B : Torus2 → OneFormVal 𝔤}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (i j : Fin 2) (x : Torus2) :
    torusPartial i (fun y => S.gaugeExpChartConnection u B y j) x =
      (S.gaugeExpAdjoint (u x) (torusPartial i (fun y => B y j) x) +
        fderiv ℝ S.gaugeExpAdjoint (u x) (torusPartial i u x) (B x j)) -
      (S.gaugeExpRightLogDifferential (u x) (torusPartial i (torusPartial j u) x) +
        fderiv ℝ S.gaugeExpRightLogDifferential (u x)
          (torusPartial i u x) (torusPartial j u x)) := by
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hU := hu.differentiable (by simp) z
  have hB' : DifferentiableAt ℝ ((fun y => B y j) ∘ torusProj) z :=
    p.differentiableAt.comp z (hB.differentiable (by simp) z)
  have hJ := differentiable_torusPartial_lift hu j z
  have hE' := (S.contDiff_gaugeExpAdjoint.differentiable (by simp)
    (u (torusProj z))).hasFDerivAt.comp z hU.hasFDerivAt
  have hK' := (S.contDiff_gaugeExpRightLogDifferential.differentiable (by simp)
    (u (torusProj z))).hasFDerivAt.comp z hU.hasFDerivAt
  have hd := (hE'.clm_apply hB'.hasFDerivAt).sub (hK'.clm_apply hJ.hasFDerivAt)
  change HasFDerivAt ((fun y => S.gaugeExpChartConnection u B y j) ∘ torusProj) _ z at hd
  rw [torusPartial_torusProj hd.differentiableAt, hd.fderiv, torusPartial_torusProj hU,
    torusPartial_torusProj hB', torusPartial_torusProj hJ]
  rfl

/-- The divergence of the actual chart connection gives the logarithmic
time field of the chart equation. -/
theorem gaugeExpRightLogDifferential_chartHeat_eq_neg_divFlat
    {u : Torus2 → 𝔤} {B : Torus2 → OneFormVal 𝔤}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (x : Torus2) (hInv : (S.gaugeExpRightLogDifferential (u x)).IsInvertible) :
    S.gaugeExpRightLogDifferential (u x) (flatLap u x + S.gaugeExpChartForcing u B x) =
      -divFlat (S.gaugeExpChartConnection u B) x := by
  let K := S.gaugeExpRightLogDifferential (u x)
  have hK (v : 𝔤) : K (K.inverse v) = v :=
    DFunLike.congr_fun hInv.self_comp_inverse v
  have hF : K (S.gaugeExpChartForcing u B x) =
      (∑ j : Fin 2, fderiv ℝ S.gaugeExpRightLogDifferential (u x)
        (torusPartial j u x) (torusPartial j u x)) -
      ((∑ j : Fin 2, fderiv ℝ S.gaugeExpAdjoint (u x)
        (torusPartial j u x) (B x j)) + S.gaugeExpAdjoint (u x) (divFlat B x)) := by
    unfold gaugeExpChartForcing
    rw [map_sub]
    exact congrArg₂ Sub.sub (hK _) (hK _)
  change K (flatLap u x + S.gaugeExpChartForcing u B x) = _
  rw [map_add, hF]
  dsimp only [K]
  simp only [divFlat, flatLap, torusPartial_gaugeExpChartConnection_component S hu hB,
    map_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- Smooth chart and background fields give a smooth transformed connection
up to both time faces of the slab. -/
theorem contDiffOn_gaugeExpChartConnection
    {a b : ℝ} (hab : a < b)
    {u : ℝ → Torus2 → 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      u z.1 (torusProj z.2)) (Icc a b ×ˢ univ))
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      B z.1 (torusProj z.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      S.gaugeExpChartConnection (u z.1) (B z.1) (torusProj z.2)) (Icc a b ×ˢ univ) := by
  apply (contDiffOn_piLp 2).2
  intro j
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hJ := contDiffOn_torusPartial (f := u) hab (m := (⊤ : ℕ∞))
    (by simpa only [ENat.coe_top_add_one] using hu) j
  exact ((S.contDiff_gaugeExpAdjoint.comp_contDiffOn hu).clm_apply
    (p.contDiff.comp_contDiffOn hB)).sub
    ((S.contDiff_gaugeExpRightLogDifferential.comp_contDiffOn hu).clm_apply hJ)

/-- A smooth solution of the exponential chart heat equation on a positive
slab has right logarithmic time field minus the transformed divergence. -/
theorem gaugeExpRightLogDifferential_chartHeat_on
    {a b : ℝ} {u : ℝ → Torus2 → 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      u z.1 (torusProj z.2)) (Icc a b ×ˢ univ))
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      B z.1 (torusProj z.2)) (Icc a b ×ˢ univ))
    (hInv : ∀ t ∈ Ioo a b, ∀ x, (S.gaugeExpRightLogDifferential (u t x)).IsInvertible)
    (hHeat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (flatLap (u t) x + S.gaugeExpChartForcing (u t) (B t) x) t) :
    ∀ t ∈ Ioo a b, ∀ x,
      S.gaugeExpRightLogDifferential (u t x) (deriv (fun s => u s x) t) =
        -divFlat (S.gaugeExpChartConnection (u t) (B t)) x := by
  intro t ht x
  rw [(hHeat t ht x).deriv]
  have hUs := contDiff_torus_slice (f := u) hu (Ioo_subset_Icc_self ht)
  have hBs := contDiff_torus_slice (f := B) hB (Ioo_subset_Icc_self ht)
  exact S.gaugeExpRightLogDifferential_chartHeat_eq_neg_divFlat
    (hUs.of_le (by simp)) (hBs.of_le (by simp)) x (hInv t ht x)

open scoped Matrix.Norms.Operator in
private theorem contDiff_gaugeExpMatrix_entry (i j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun Z : 𝔤 => S.gaugeExpMatrix Z i j) :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp
    S.contDiff_gaugeExpMatrix

private theorem gaugeExpMatrix_transpose_mul (Z : 𝔤) :
    (S.gaugeExpMatrix Z).transpose * S.gaugeExpMatrix Z = 1 := by
  rw [← S.coe_gaugeExpElement]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (S.gaugeExpElement Z).1.2

open scoped Matrix.Norms.Operator in
private theorem hasDerivAt_gaugeExpMatrix_entry {u : ℝ → 𝔤} {t : ℝ} {v : 𝔤}
    (hu : HasDerivAt u v t) (i j : Fin n) :
    HasDerivAt (fun s => S.gaugeExpMatrix (u s) i j)
      ((S.ι (S.gaugeExpRightLogDifferential (u t) v) * S.gaugeExpMatrix (u t)) i j) t := by
  let p := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hG := (S.contDiff_gaugeExpMatrix.differentiable (by simp) (u t)).hasFDerivAt
  have hd := p.hasFDerivAt.comp_hasDerivAt t (hG.comp_hasDerivAt t hu)
  change HasDerivAt (fun s => S.gaugeExpMatrix (u s) i j)
    ((fderiv ℝ S.gaugeExpMatrix (u t) v) i j) t at hd
  have hlog : S.ι (S.gaugeExpRightLogDifferential (u t) v) * S.gaugeExpMatrix (u t) =
      fderiv ℝ S.gaugeExpMatrix (u t) v := by
    rw [S.iota_gaugeExpRightLogDifferential, mul_assoc, S.gaugeExpMatrix_transpose_mul, mul_one]
    rfl
  rwa [hlog]

section Elementwise

open scoped Matrix.Norms.Elementwise

/-- The matrix of a chart path differentiates by left multiplication by
its right logarithmic derivative, in the entrywise gauge norm. -/
theorem hasDerivAt_gaugeExpElement_matrix {u : ℝ → 𝔤} {t : ℝ} {v : 𝔤}
    (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => ((S.gaugeExpElement (u s)).1 : GaugeMatrixSpace n))
      (S.ι (S.gaugeExpRightLogDifferential (u t) v) *
        ((S.gaugeExpElement (u t)).1 : GaugeMatrixSpace n)) t := by
  simp only [S.coe_gaugeExpElement]
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    S.hasDerivAt_gaugeExpMatrix_entry hu i j

/-- A smooth Lie-algebra chart slice exponentiates to a smooth group-valued gauge. -/
theorem isSmoothGauge_gaugeExpElement {u : Torus2 → 𝔤}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) :
    IsSmoothGauge S (fun x => S.gaugeExpElement (u x)) := by
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun z => ((S.gaugeExpElement (u (torusProj z))).1 : GaugeMatrixSpace n))
  simp only [S.coe_gaugeExpElement]
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    (S.contDiff_gaugeExpMatrix_entry i j).comp hu

private theorem torusPartial_gaugeMatrix_gaugeExpElement {u : Torus2 → 𝔤}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    let g := fun y => S.gaugeExpElement (u y)
    torusPartial j (gaugeMatrix S g) x =
      S.ι (S.gaugeExpRightLogDifferential (u x) (torusPartial j u x)) * gaugeMatrix S g x := by
  intro g
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  let e : Fin 2 → ℝ := Pi.single j 1
  have hLine : HasDerivAt (fun s : ℝ => z + s • e) e 0 := by
    simpa only [id, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have hLine₀ : z + (0 : ℝ) • e = z := by simp
  have huD := hu.differentiable (by simp) z
  have huLine : HasDerivAt (fun s : ℝ => u (torusProj (z + s • e)))
      (torusPartial j u (torusProj z)) 0 := by
    rw [torusPartial_torusProj huD]
    have h : HasFDerivAt (u ∘ torusProj) (fderiv ℝ (u ∘ torusProj) z) (z + (0 : ℝ) • e) :=
      hLine₀.symm ▸ huD.hasFDerivAt
    exact h.comp_hasDerivAt 0 hLine
  have hG : IsSmoothGauge S g := S.isSmoothGauge_gaugeExpElement hu
  have hGD := hG.differentiable (by simp) z
  have hgLine : HasDerivAt (fun s : ℝ => gaugeMatrix S g (torusProj (z + s • e)))
      (torusPartial j (gaugeMatrix S g) (torusProj z)) 0 := by
    rw [torusPartial_torusProj hGD]
    have h : HasFDerivAt (gaugeMatrix S g ∘ torusProj)
        (fderiv ℝ (gaugeMatrix S g ∘ torusProj) z) (z + (0 : ℝ) • e) :=
      hLine₀.symm ▸ hGD.hasFDerivAt
    exact h.comp_hasDerivAt 0 hLine
  have h := S.hasDerivAt_gaugeExpElement_matrix huLine
  simpa only [zero_smul, add_zero, gaugeMatrix, g] using hgLine.unique h

/-- The chart connection is the actual smooth action of the exponential
gauge element. Its components are the adjoint term minus the spatial right
logarithmic derivatives. -/
theorem matrixGaugeActionConn_gaugeExpElement_eq_chartConnection {u : Torus2 → 𝔤}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (B : Torus2 → OneFormVal 𝔤) :
    S.matrixGaugeActionConn (fun x => S.gaugeExpElement (u x)) B =
      S.gaugeExpChartConnection u B := by
  let g := fun x => S.gaugeExpElement (u x)
  funext x
  apply PiLp.ext
  intro j
  change S.matrixAdjointOperator (g x) (B x j) -
      S.matrixRightLieOperator (gaugeMatrix S g⁻¹ x) (torusPartial j (gaugeMatrix S g) x) =
    S.matrixAdjointOperator (g x) (B x j) -
      S.gaugeExpRightLogDifferential (u x) (torusPartial j u x)
  have hg : gaugeMatrix S g x * gaugeMatrix S g⁻¹ x = 1 := by
    change S.matrixOf (g x) * S.matrixOf ((g x)⁻¹) = 1
    rw [← S.matrixOf_mul, mul_inv_cancel, S.matrixOf_one]
  rw [S.torusPartial_gaugeMatrix_gaugeExpElement hu j x, matrixRightLieOperator_apply,
    mul_assoc, hg, mul_one, S.iotaLeftInverse_iota]

/-- The chart connection satisfies the smooth gauge-action predicate for the
actual exponential gauge map. -/
theorem isSmoothGaugeActionConn_gaugeExpChartConnection {u : Torus2 → 𝔤}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (B : Torus2 → OneFormVal 𝔤) :
    IsSmoothGaugeActionConn S (fun x => S.gaugeExpElement (u x)) B
      (S.gaugeExpChartConnection u B) := by
  rw [← S.matrixGaugeActionConn_gaugeExpElement_eq_chartConnection hu B]
  exact S.isSmoothGaugeActionConn_matrixGaugeActionConn _ (S.isSmoothGauge_gaugeExpElement hu) B

/-- The exponential chart equation gives the actual forward matrix gauge
equation with the negative divergence of the transformed connection. -/
theorem hasDerivAt_gaugeExpElement_chartHeat_on
    {a b : ℝ} {u : ℝ → Torus2 → 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      u z.1 (torusProj z.2)) (Icc a b ×ˢ univ))
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      B z.1 (torusProj z.2)) (Icc a b ×ˢ univ))
    (hInv : ∀ t ∈ Ioo a b, ∀ x, (S.gaugeExpRightLogDifferential (u t x)).IsInvertible)
    (hHeat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (flatLap (u t) x + S.gaugeExpChartForcing (u t) (B t) x) t) (t : ℝ) (ht : t ∈ Ioo a b)
    (x : Torus2) :
    HasDerivAt (fun s => ((S.gaugeExpElement (u s x)).1 : GaugeMatrixSpace n))
      (S.ι (-divFlat (S.matrixGaugeActionConn (fun y => S.gaugeExpElement (u t y)) (B t)) x) *
        ((S.gaugeExpElement (u t x)).1 : GaugeMatrixSpace n)) t := by
  have hTime := S.hasDerivAt_gaugeExpElement_matrix (hHeat t ht x)
  have hLog := S.gaugeExpRightLogDifferential_chartHeat_on hu hB hInv hHeat t ht x
  rw [(hHeat t ht x).deriv] at hLog
  rw [hLog] at hTime
  rwa [S.matrixGaugeActionConn_gaugeExpElement_eq_chartConnection
    (contDiff_torus_slice (f := u) hu (Ioo_subset_Icc_self ht))]

end Elementwise

end YangMillsGlobal.YMHSetting
