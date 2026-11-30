/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleGeneral
public import YangMillsGlobal.YMFlow.RoughBackgroundAdjointCovariance
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Section5.HiggsAct

import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.HolderMultiplierExtension
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Heat.StationaryComparison
import YangMillsGlobal.InvNorm.HolderGaugeOperations
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.InvNorm.RelativeGaugeTemporal
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Gauge.ChartUniqueness
import YangMillsGlobal.YMFlow.RoughBackgroundAdjointActionHolder
import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleCurvatureNorm
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundHeatLpBounds
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothHeatComparison
import YangMillsGlobal.YMFlow.RoughComparison
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Same-gauge comparison for curvature-free heat propagations

The adjoint one-form and Higgs comparisons of `Yang-Mills_Global.tex` L6343–6355
follow from the divergence-form equation and midpoint smoothing in L6645–6698.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval NNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable abbrev sameGaugeTwo_lift {E : Type*} (f : ℝ → Torus2 → E)
    (z : ℝ × (Fin 2 → ℝ)) : E := f z.1 (torusProj z.2)

private theorem sameGaugeTwo_slice {E : Type*} [TopologicalSpace E]
    {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => f z.1 z.2))
    {t : ℝ} (ht : t ∈ Ioc 0 T) : Continuous (f t) :=
  hf.comp ((continuous_const (y := (⟨t, ht⟩ : Ioc 0 T))).prodMk continuous_id)

private theorem sameGaugeTwo_unweight {t e A M : ℝ} (ht : 0 < t) (h : t ^ e * M ≤ A) :
    M ≤ A * t ^ (-e) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht e)).2 (by simpa only [mul_comm] using h)

private theorem sameGaugeTwo_perturbation_le (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : T ∈ Ioc 0 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
    {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hDatum : covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K)
    (hSmall : gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤ 1) :
    ∀ t ∈ Ioc 0 T, ∀ x,
      ‖U t x‖ ≤ ((1 + C) * K) * t ^ (-(κ / 2)) ∧
      ∀ i j : Fin 2,
        ‖covD S.bracket (Bs t) i (fun y => U t y j) x‖ ≤
          ((1 + C) * K) * t ^ (-((1 + κ) / 2)) := by
  obtain ⟨_, _, _, _, _, _, hU, _, hL, hR, _⟩ := hA
  obtain ⟨W, hW, rfl, _⟩ := hL.2.1
  have hW₀ := hW.1 0 ⟨le_rfl, hT.1.le⟩
  rw [covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv
    S hκ hκ' hT.1 hT.2 hBs hW₀ hL] at hDatum
  have hLjets := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le
    S hκ.le hT.2 hK hDatum
  have hRjets := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S hκ.le hT.2
    (mul_nonneg hC hK) ((hR T ⟨hT.1, le_rfl⟩).trans ?_)
  · intro t ht x
    have hcombine {a : ℝ} {r l u : ℝ} (hu : u ≤ r + l)
        (hr : t ^ a * r ≤ C * K) (hl : t ^ a * l ≤ K) :
        u ≤ ((1 + C) * K) * t ^ (-a) := by
      apply sameGaugeTwo_unweight ht.1
      calc
        _ ≤ t ^ a * (r + l) := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg ht.1.le _)
        _ ≤ (1 + C) * K := by rw [mul_add, add_mul, one_mul]; linarith only [hr, hl]
    have hEntry (f : Torus2 → OneFormVal 𝔤) (i j : Fin 2) :
        ‖covD S.bracket (Bs t) i (fun y => f y j) x‖ ≤
          ‖covariantGradientOneForm S.bracket (Bs t) f x‖ :=
      (PiLp.norm_apply_le (covariantGradientOneForm S.bracket (Bs t) f x j) i).trans
        (PiLp.norm_apply_le (covariantGradientOneForm S.bracket (Bs t) f x) j)
    refine ⟨hcombine ?_ (hRjets t ht x).1 (hLjets t ht x).1, fun i j => ?_⟩
    · simpa only [Pi.sub_apply, sub_add_cancel] using norm_add_le (U t x - L t x) (L t x)
    · let Q := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
      have hu : ContDiff ℝ 1 ((fun y => U t y j) ∘ torusProj) :=
        Q.contDiff.comp ((contDiff_torusLift_slice hU ht).of_le (by simp))
      have hl : ContDiff ℝ 1 ((fun y => L t y j) ∘ torusProj) :=
        Q.contDiff.comp ((contDiff_torusLift_slice hL.1.1 ht).of_le (by simp))
      have hsub := congrFun (covD_sub_of_contDiff S.bracket (Bs t) hu hl i) x
      have hsum : ‖covD S.bracket (Bs t) i (fun y => U t y j) x‖ ≤
          ‖covD S.bracket (Bs t) i (fun y => (U - L) t y j) x‖ +
            ‖covD S.bracket (Bs t) i (fun y => L t y j) x‖ := by
        change covD S.bracket (Bs t) i (fun y => (U - L) t y j) x = _ at hsub
        rw [hsub]
        exact le_trans (le_of_eq (congrArg norm (sub_add_cancel _ _).symm)) (norm_add_le _ _)
      apply hcombine (hsum.trans (add_le_add (hEntry ((U - L) t) i j) (hEntry (L t) i j)))
        (hRjets t ht x).2.1 (hLjets t ht x).2.1
  · calc
      _ = ENNReal.ofReal (C * K) *
          (gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K)) := by
        rw [show C * K ^ 2 * T ^ ((1 - κ) / 2) = (C * K) * (T ^ ((1 - κ) / 2) * K) by ring,
          ENNReal.ofReal_mul (mul_nonneg hC hK)]
        rw [← mul_assoc]
        exact mul_right_comm _ _ _
      _ ≤ _ := mul_le_of_le_one_right' hSmall
omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem sameGaugeTwo_mixed_le_iff (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {b e : ℝ} (hb : 0 < b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : ℝ → Torus2 → E) (hf : Continuous (fun z : Ioc (0 : ℝ) b × Torus2 => f z.1 z.2))
    {M : ℝ≥0∞} :
    weightedDerivativeMixedNorm act B b ⊤ p (fun t => t ^ e) f 0 ≤ M ↔
      ∀ t ∈ Ioc 0 b, ENNReal.ofReal (t ^ e) * eLpNorm (f t) p volume ≤ M := by
  have hw : Continuous (fun z : Ioc (0 : ℝ) b × Torus2 => (z.1 : ℝ) ^ e) := by
    apply (continuous_subtype_val.comp continuous_fst).rpow_const
    exact fun z => Or.inl z.1.property.1.ne'
  simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  refine (roughHeatLp_weightedWordMixedNorm_le_iff act B hb hp []
    (fun t => t ^ e) f (hw.smul hf)).trans ?_
  apply forall_congr' fun t => forall_congr' fun ht => ?_
  change eLpNorm (t ^ e • f t) p volume ≤ M ↔ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (Real.rpow_nonneg ht.1.le _)]

omit [FiniteDimensional ℝ E] in
private theorem sameGaugeTwo_eLpNorm_le_of_scaled {f u : Torus2 → E} {p : ℝ≥0∞}
    (hf : Continuous f) {a : ℝ} (ha : 0 ≤ a) (h : ∀ x, ‖f x‖ ≤ a * ‖u x‖) :
    eLpNorm f p volume ≤ ENNReal.ofReal a * eLpNorm u p volume := by
  calc
    _ ≤ eLpNorm (a • u) p volume := eLpNorm_mono hf.aestronglyMeasurable fun x => by
      simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha] using h x
    _ = _ := by rw [eLpNorm_const_smul, Real.enorm_of_nonneg ha]

private theorem sameGaugeTwo_eLpNorm_unweight {t e M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    {X : ℝ≥0∞} (h : ENNReal.ofReal (t ^ e) * X ≤ ENNReal.ofReal M) :
    X ≤ ENNReal.ofReal (M * t ^ (-e)) := by
  have he : 0 < t ^ e := Real.rpow_pos_of_pos ht _
  have hinv : ENNReal.ofReal (t ^ (-e)) * ENNReal.ofReal (t ^ e) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  calc
    X = ENNReal.ofReal (t ^ (-e)) * (ENNReal.ofReal (t ^ e) * X) := by
      rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (t ^ (-e)) * ENNReal.ofReal M := mul_le_mul' le_rfl h
    _ = _ := by rw [mul_comm, ← ENNReal.ofReal_mul hM]
private theorem sameGaugeTwo_absorb {X Y A : ℝ≥0∞} (hX : X ≠ ⊤) (hY : Y ≠ ⊤)
    (hA : A ≤ ENNReal.ofReal (1 / 2)) (h : X ≤ A * (X + Y)) : X ≤ 2 * A * Y := by
  have hAfin : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA
  have hprod := ENNReal.mul_ne_top hAfin (ENNReal.add_ne_top.2 ⟨hX, hY⟩)
  have hx := ENNReal.toReal_mono hprod h
  have ha := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hX hY] at hx
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ha
  apply (ENNReal.toReal_le_toReal hX (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by simp) hAfin) hY)).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using
    (show X.toReal ≤ 2 * A.toReal * Y.toReal by
      have hs := mul_le_mul_of_nonneg_right ha (ENNReal.toReal_nonneg (a := X))
      nlinarith only [hx, hs])

omit [FiniteDimensional ℝ E] in
private theorem sameGaugeTwo_exists_weighted_slice_bound {T e : ℝ} {p : ℝ≥0∞}
    {u : ℝ → Torus2 → E} (hu : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => u z.1 z.2))
    {W : ℝ} (hW : ∀ t ∈ Ioc 0 T, ∀ x, t ^ e * ‖u t x‖ ≤ W) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 T,
      ENNReal.ofReal (t ^ e) * eLpNorm (u t) p volume ≤ ENNReal.ofReal M := by
  let μp := (volume (univ : Set Torus2)) ^ p.toReal⁻¹
  have hμp : μp ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  refine ⟨μp.toReal * max W 0, mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _), ?_⟩
  intro t ht
  have hc : Continuous (u t) :=
    hu.comp ((continuous_const (y := (⟨t, ht⟩ : Ioc 0 T))).prodMk continuous_id)
  rw [← Real.enorm_of_nonneg (Real.rpow_nonneg ht.1.le _), ← eLpNorm_const_smul]
  have hWeighted : Continuous (t ^ e • u t) := hc.const_smul (t ^ e)
  refine (eLpNorm_le_of_ae_bound (p := p) (C := max W 0) hWeighted.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)).trans_eq ?_
  · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact (hW t ht x).trans (le_max_left _ _)
  · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hμp]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem sameGaugeTwo_mixed_seed (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T e a κ : ℝ} (hT : T ∈ Ioc 0 1)
    (he : 0 ≤ e) (ha : κ / 2 ≤ a) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ψ : ℝ → Torus2 → E} (hψ : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => ψ z.1 z.2))
    {P : ℝ≥0∞} (hP : P ≠ ⊤) (hSlice : ∀ t ∈ Ioc 0 T,
      ENNReal.ofReal (t ^ (κ / 2)) * eLpNorm (ψ t) p volume ≤ P * ENNReal.ofReal (t ^ a)) :
    weightedDerivativeMixedNorm act B T ⊤ p (fun t => t ^ e) ψ 0 ≠ ⊤ := by
  refine ne_top_of_le_ne_top hP ((sameGaugeTwo_mixed_le_iff act B hT.1 hp ψ hψ).mpr ?_)
  intro t ht
  have ht₁ := ht.2.trans hT.2
  have ha₀ : 0 ≤ P.toReal * t ^ a := mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ht.1.le _)
  have h := hSlice t ht
  rw [← ENNReal.ofReal_toReal hP, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
  have hUnweighted := sameGaugeTwo_eLpNorm_unweight ht.1 ha₀ h
  rw [mul_assoc, ← Real.rpow_add ht.1] at hUnweighted
  refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr
    (Real.rpow_le_one ht.1.le ht₁ he))).trans (hUnweighted.trans ?_)
  have hPower : t ^ (a + -(κ / 2)) ≤ 1 := Real.rpow_le_one ht.1.le ht₁ (by linarith only [ha])
  exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right ENNReal.toReal_nonneg hPower)).trans
    (ENNReal.ofReal_toReal hP).le

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem sameGaugeTwo_mixed_absorb (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T e : ℝ} (hT : 0 < T) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u v : ℝ → Torus2 → E}
    (hψ : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => (u - v) z.1 z.2))
    (hv : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => v z.1 z.2))
    {R : ℝ≥0∞} (hR : R ≤ ENNReal.ofReal (1 / 2))
    (hSlice : ∀ t ∈ Ioc 0 T, ∀ {M : ℝ}, 0 ≤ M →
      (∀ s ∈ Ioo 0 t, ENNReal.ofReal (s ^ e) * eLpNorm (u s) p volume ≤ ENNReal.ofReal M) →
      ENNReal.ofReal (t ^ e) * eLpNorm ((u - v) t) p volume ≤ R * ENNReal.ofReal M) :
    let N := fun f => weightedDerivativeMixedNorm act B T ⊤ p (fun t => t ^ e) f 0
    N (u - v) ≠ ⊤ → N v ≠ ⊤ → N (u - v) ≤ 2 * R * N v := by
  intro N hDiffFin hVFin
  apply sameGaugeTwo_absorb hDiffFin hVFin hR
  apply (sameGaugeTwo_mixed_le_iff act B hT hp (u - v) hψ).mpr
  intro t ht
  let M := (N (u - v) + N v).toReal
  have hM : ENNReal.ofReal M = N (u - v) + N v :=
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨hDiffFin, hVFin⟩)
  rw [← hM]
  apply hSlice t ht ENNReal.toReal_nonneg
  intro s hs
  have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
  have hD := (sameGaugeTwo_mixed_le_iff act B (e := e) hT hp (u - v) hψ).mp le_rfl s hsT
  have hV := (sameGaugeTwo_mixed_le_iff act B (e := e) hT hp v hv).mp le_rfl s hsT
  rw [hM, show u s = (u - v) s + v s by funext x; exact (sub_add_cancel _ _).symm]
  refine (mul_le_mul' le_rfl (eLpNorm_add_le hp)).trans ?_
  rw [mul_add]
  exact add_le_add hD hV


private noncomputable def sameGaugeTwo_flux (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (U : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (j : Fin 2) (x : Torus2) : E :=
  (2 : ℝ) • act (U x j) (u x)

private noncomputable def sameGaugeTwo_lower (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A U : Torus2 → OneFormVal 𝔤) (u : Torus2 → E)
    (x : Torus2) : E :=
  -((2 : ℝ) • act (backgroundCovDivergence S A U x) (u x)) +
    ∑ j : Fin 2, act (U x j) (act (U x j) (u x))

private noncomputable def sameGaugeTwo_force (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A U : Torus2 → OneFormVal 𝔤) (u : Torus2 → E)
    (x : Torus2) : E :=
  (∑ j : Fin 2, covD act A j (sameGaugeTwo_flux act U u j) x) +
    sameGaugeTwo_lower S act A U u x

private theorem sameGaugeTwo_covD_flux (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A U : Torus2 → OneFormVal 𝔤} {u : Torus2 → E}
    (hU : ContDiff ℝ 1 (U ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD act A j (sameGaugeTwo_flux act U u j) x =
      (2 : ℝ) • covD act A j (fun y => act (U y j) (u y)) x := by
  have hUj : ContDiff ℝ 1 ((fun y => U y j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hU
  have hLu : ContDiff ℝ 1 ((fun y => act (U y j) (u y)) ∘ torusProj) :=
    (act.toContinuousBilinearMap.contDiff.comp hUj).clm_apply hu
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hd := (hLu.differentiable (by simp) y).hasFDerivAt
  have hs := hd.const_smul (2 : ℝ)
  change HasFDerivAt (sameGaugeTwo_flux act U u j ∘ torusProj) _ y at hs
  unfold covD
  rw [torusPartial_torusProj hs.differentiableAt, torusPartial_torusProj hd.differentiableAt,
    hs.fderiv, hd.fderiv]
  simp [sameGaugeTwo_flux, smul_add]

private theorem sameGaugeTwo_force_eq (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {A U : Torus2 → OneFormVal 𝔤} {u : Torus2 → E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hU : ContDiff ℝ 1 (U ∘ torusProj))
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    covLap act (A + U) u x - act (backgroundCovDivergence S A U x) (u x) =
      covLap act A u x + sameGaugeTwo_force S act A U u x := by
  rw [S.covLap_add_sub_backgroundCovDivergence_eq_divergenceForm act hLie hA hU hu]
  simp only [sameGaugeTwo_force, sameGaugeTwo_lower,
    sameGaugeTwo_covD_flux act hU (hu.of_le (by simp)), ← Finset.smul_sum]
  abel

private theorem sameGaugeTwo_covD_lift {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u : ℝ → Torus2 → E} (hB : ContDiffOn ℝ ∞ (sameGaugeTwo_lift B) (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (sameGaugeTwo_lift u) (Ioc 0 T ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ ∞ (sameGaugeTwo_lift fun s => covD act (B s) j (u s)) (Ioc 0 T ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨t, y⟩ ⟨ht, -⟩
  have ha : t / 2 < T := (half_lt_self ht.1).trans_le ht.2
  have hSub : Icc (t / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    fun _ hz => ⟨⟨(half_pos ht.1).trans_le hz.1.1, hz.1.2⟩, hz.2⟩
  have hD := contDiffOn_covD_torusLift act ha (m := (⊤ : ℕ∞))
    (hB.mono hSub) (by simpa using hu.mono hSub) j
  refine ⟨Ioi (t / 2) ×ˢ univ, isOpen_Ioi.prod isOpen_univ,
    ⟨half_lt_self ht.1, mem_univ _⟩, hD.mono ?_⟩
  exact fun _ hz => ⟨⟨hz.2.1.le, hz.1.1.2⟩, mem_univ _⟩

private theorem sameGaugeTwo_force_regular (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T : ℝ}
    {A U : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hA : ContDiffOn ℝ ∞ (sameGaugeTwo_lift A) (Ioc 0 T ×ˢ univ))
    (hU : ContDiffOn ℝ ∞ (sameGaugeTwo_lift U) (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (sameGaugeTwo_lift u) (Ioc 0 T ×ˢ univ)) :
    (∀ j, ContDiffOn ℝ ∞
      (sameGaugeTwo_lift fun s => sameGaugeTwo_flux act (U s) (u s) j) (Ioc 0 T ×ˢ univ)) ∧
    ContDiffOn ℝ ∞
      (sameGaugeTwo_lift fun s => sameGaugeTwo_lower S act (A s) (U s) (u s))
      (Ioc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞
      (sameGaugeTwo_lift fun s => sameGaugeTwo_force S act (A s) (U s) (u s))
      (Ioc 0 T ×ˢ univ) := by
  let P (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hUj (j : Fin 2) : ContDiffOn ℝ ∞ (sameGaugeTwo_lift fun s x => U s x j)
      (Ioc 0 T ×ˢ univ) := (P j).contDiff.comp_contDiffOn hU
  have hAct {f : (ℝ × (Fin 2 → ℝ)) → 𝔤} {v : (ℝ × (Fin 2 → ℝ)) → E}
      (hf : ContDiffOn ℝ ∞ f (Ioc 0 T ×ˢ univ))
      (hv : ContDiffOn ℝ ∞ v (Ioc 0 T ×ˢ univ)) :
      ContDiffOn ℝ ∞ (fun z => act (f z) (v z)) (Ioc 0 T ×ˢ univ) :=
    (act.toContinuousBilinearMap.contDiff.comp_contDiffOn hf).clm_apply hv
  have hFlux (j : Fin 2) : ContDiffOn ℝ ∞
      (sameGaugeTwo_lift fun s => sameGaugeTwo_flux act (U s) (u s) j) (Ioc 0 T ×ˢ univ) :=
    (hAct (hUj j) hu).const_smul _
  have hDiv : ContDiffOn ℝ ∞
      (sameGaugeTwo_lift fun s => backgroundCovDivergence S (A s) (U s)) (Ioc 0 T ×ˢ univ) := by
    unfold sameGaugeTwo_lift backgroundCovDivergence
    simp only [Fin.sum_univ_two]
    exact (sameGaugeTwo_covD_lift S.bracket hA (hUj 0) 0).add
      (sameGaugeTwo_covD_lift S.bracket hA (hUj 1) 1)
  have hLow : ContDiffOn ℝ ∞
      (sameGaugeTwo_lift fun s => sameGaugeTwo_lower S act (A s) (U s) (u s))
      (Ioc 0 T ×ˢ univ) := by
    unfold sameGaugeTwo_lift sameGaugeTwo_lower
    simp only [Fin.sum_univ_two]
    exact ((hAct hDiv hu).const_smul (2 : ℝ)).neg.add
      ((hAct (hUj 0) (hAct (hUj 0) hu)).add (hAct (hUj 1) (hAct (hUj 1) hu)))
  refine ⟨hFlux, hLow, ?_⟩
  unfold sameGaugeTwo_lift sameGaugeTwo_force
  simp only [Fin.sum_univ_two]
  exact ((sameGaugeTwo_covD_lift act hA (hFlux 0) 0).add
    (sameGaugeTwo_covD_lift act hA (hFlux 1) 1)).add hLow

private theorem sameGaugeTwo_power_square {κ H K s : ℝ} (hs : 0 < s)
    (hK : 0 ≤ K) (hsK : s ^ ((1 - κ) / 2) * K ≤ 1) :
    (H * K * s ^ (-(κ / 2))) ^ 2 ≤ H ^ 2 * K * s ^ (-((1 + κ) / 2)) := by
  calc
    _ = H ^ 2 * K * s ^ (-((1 + κ) / 2)) * (s ^ ((1 - κ) / 2) * K) := by
      rw [mul_pow, mul_pow, pow_two (s ^ (-(κ / 2))), ← Real.rpow_add hs]
      rw [show -(κ / 2) + -(κ / 2) = -((1 + κ) / 2) + (1 - κ) / 2 by ring,
        Real.rpow_add hs]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hsK

private theorem sameGaugeTwo_curvature (S : YMHSetting n 𝔤 V)
    {κ b K H : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hb : 0 < b) (hK : 0 ≤ K) (hH : 0 ≤ H)
    {A B U : ℝ → Torus2 → OneFormVal 𝔤} (hA : IsYMFlowOn S (Icc 0 b) A)
    (hU : ContDiffOn ℝ ∞ (sameGaugeTwo_lift U) (Ioc 0 b ×ˢ univ))
    (hB : IsYMFlowOn S (Ioc 0 b) B) {g : ℝ → Torus2 → S.G}
    (hg : ∀ s ∈ Ioc 0 b, IsSmoothGaugeActionConn S (g s)⁻¹ (B s) (A s + U s))
    (hz : ∀ s ∈ Ioc 0 b, s ^ ((1 - κ) / 2) * K ≤ 1)
    (hJet : ∀ s ∈ Ioc 0 b, ∀ x,
      ‖U s x‖ ≤ H * K * s ^ (-(κ / 2)) ∧ ∀ i j : Fin 2,
      ‖covD S.bracket (A s) i (fun y => U s y j) x‖ ≤ H * K * s ^ (-((1 + κ) / 2))) :
    curvNorm S B (fun s => curvature S (B s)) 0 b 0 ≤
      curvNorm S A (fun s => curvature S (A s)) 0 b 0 +
        ENNReal.ofReal (6 * (2 * H + ‖S.bracket.toContinuousBilinearMap‖ * H ^ 2)) := by
  let R := ‖S.bracket.toContinuousBilinearMap‖
  have hR : 0 ≤ R := norm_nonneg S.bracket.toContinuousBilinearMap
  let J := 2 * H + R * H ^ 2
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine (curvNorm_curvature_zero_le_add_of_pointwise_le S hκ hκ' hb hJ hK hA ?_).trans ?_
  · intro s hs x
    have hAd (i : Fin 2) : Differentiable ℝ (fun y => A s (torusProj y) i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).differentiable.comp
        ((contDiff_torusLift_slice hA.1 (Ioc_subset_Icc_self hs)).differentiable (by simp))
    have hUd (i : Fin 2) : Differentiable ℝ (fun y => U s (torusProj y) i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).differentiable.comp
        ((contDiff_torusLift_slice hU hs).differentiable (by simp))
    have hBg : A s + U s = S.matrixGaugeActionConn (g s)⁻¹ (B s) := by
      funext y
      refine PiLp.ext fun i => S.ι_injective ?_
      exact ((hg s hs).2 y i).trans
        ((S.isSmoothGaugeActionConn_matrixGaugeActionConn _ (hg s hs).1 (B s)).2 y i).symm
    have hInv := S.twoFormNorm_curvature_matrixGaugeActionConn (g s)⁻¹ (hg s hs).1
      ((contDiff_torusLift_slice hB.1 hs).differentiable (by simp)) (x := x)
    rw [← hBg] at hInv
    rw [← twoFormNorm_curvature_eq_norm, ← twoFormNorm_curvature_eq_norm, ← hInv]
    refine (twoFormNorm_curvature_add_le S hAd hUd (hJet s hs x).1 (hJet s hs x).2).trans ?_
    have hh := mul_le_mul_of_nonneg_left (sameGaugeTwo_power_square hs.1 hK (hz s hs)
      (H := H)) hR
    dsimp only [J]
    calc
      _ ≤ twoFormNorm (curvature S (A s) x) + 2 * (H * K * s ^ (-((1 + κ) / 2))) +
        R * (H ^ 2 * K * s ^ (-((1 + κ) / 2))) := add_le_add le_rfl hh
      _ = _ := by ring
  · refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    rw [show 6 * J * K * b ^ ((1 - κ) / 2) = (6 * J) * (b ^ ((1 - κ) / 2) * K) by ring]
    exact mul_le_of_le_one_right (by positivity) (hz b ⟨hb, le_rfl⟩)

private theorem sameGaugeTwo_source_bounds (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A U : Torus2 → OneFormVal 𝔤} {u : Torus2 → E}
    {κ H K s : ℝ} (hs : 0 < s) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hsK : s ^ ((1 - κ) / 2) * K ≤ 1)
    (hU : ∀ x, ‖U x‖ ≤ H * K * s ^ (-(κ / 2)))
    (hD : ∀ x (j : Fin 2), ‖covD S.bracket A j (fun y => U y j) x‖ ≤
      H * K * s ^ (-((1 + κ) / 2))) :
    let R := ‖act.toContinuousBilinearMap‖ * H
    (∀ j x, ‖sameGaugeTwo_flux act U u j x‖ ≤
      (2 * R * K * s ^ (-(κ / 2))) * ‖u x‖) ∧
    ∀ x, ‖sameGaugeTwo_lower S act A U u x‖ ≤
      ((4 * R + 2 * R ^ 2) * K * s ^ (-((1 + κ) / 2))) * ‖u x‖ := by
  intro R
  let M := act.toContinuousBilinearMap
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hAct (X : 𝔤) (y : E) : ‖act X y‖ ≤ (‖M‖ * ‖X‖) * ‖y‖ :=
    ((M X).le_opNorm y).trans (mul_le_mul_of_nonneg_right (M.le_opNorm X) (norm_nonneg _))
  have hUAct (x : Torus2) (j : Fin 2) (y : E) :
      ‖act (U x j) y‖ ≤ (R * K * s ^ (-(κ / 2))) * ‖y‖ := by
    refine (hAct _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (U x) j).trans (hU x))
      (norm_nonneg M)).trans_eq (by dsimp only [R, M]; ring)
  refine ⟨fun j x => ?_, fun x => ?_⟩
  · rw [sameGaugeTwo_flux, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact (mul_le_mul_of_nonneg_left (hUAct x j _) (by norm_num)).trans_eq (by ring)
  · have hDiv : ‖backgroundCovDivergence S A U x‖ ≤
        2 * (H * K * s ^ (-((1 + κ) / 2))) := by
      rw [backgroundCovDivergence, Fin.sum_univ_two, two_mul]
      exact (norm_add_le _ _).trans (add_le_add (hD x 0) (hD x 1))
    have hSmall : (R * K * s ^ (-(κ / 2))) ^ 2 ≤ R ^ 2 * K * s ^ (-((1 + κ) / 2)) :=
      sameGaugeTwo_power_square hs hK hsK
    have hQuad (j : Fin 2) : ‖act (U x j) (act (U x j) (u x))‖ ≤
        (R ^ 2 * K * s ^ (-((1 + κ) / 2))) * ‖u x‖ := by
      refine (hUAct x j _).trans ((mul_le_mul_of_nonneg_left (hUAct x j _)
        (by positivity)).trans ?_)
      rw [← mul_assoc, ← pow_two]
      exact mul_le_mul_of_nonneg_right hSmall (norm_nonneg _)
    have hLin : ‖-((2 : ℝ) • act (backgroundCovDivergence S A U x) (u x))‖ ≤
        (4 * R * K * s ^ (-((1 + κ) / 2))) * ‖u x‖ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      exact (mul_le_mul_of_nonneg_left ((hAct _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDiv (norm_nonneg M)) (norm_nonneg _)))
        (by norm_num)).trans_eq (by dsimp only [R, M]; ring)
    rw [sameGaugeTwo_lower, Fin.sum_univ_two]
    exact ((norm_add_le _ _).trans (add_le_add hLin ((norm_add_le _ _).trans
      (add_le_add (hQuad 0) (hQuad 1))))).trans_eq (by ring)

omit [FiniteDimensional ℝ E] in
private theorem sameGaugeTwo_scaled_source {f u : Torus2 → E} {p : ℝ≥0∞} {s a b c M : ℝ}
    (hs : 0 < s) (hc : 0 ≤ c) (hM : 0 ≤ M) (hf : Continuous f)
    (h : ∀ x, ‖f x‖ ≤ (c * s ^ (-b)) * ‖u x‖)
    (hu : ENNReal.ofReal (s ^ a) * eLpNorm u p volume ≤ ENNReal.ofReal M) :
    eLpNorm f p volume ≤ ENNReal.ofReal ((c * M) * s ^ (-(a + b))) := by
  have hp := mul_nonneg hc (Real.rpow_nonneg hs.le (-b))
  refine (sameGaugeTwo_eLpNorm_le_of_scaled hf hp h).trans
    ((mul_le_mul' le_rfl (sameGaugeTwo_eLpNorm_unweight hs hM hu)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hp]
  congr 1
  rw [show c * s ^ (-b) * (M * s ^ (-a)) = c * M * (s ^ (-b) * s ^ (-a)) by ring,
    ← Real.rpow_add hs, show -b + -a = -(a + b) by ring]


omit [FiniteDimensional ℝ 𝔤] in
private theorem sameGaugeTwo_row_add (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {T s t : ℝ} {A : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hq : IsCovHeatKernel act T A q)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (x : Torus2)
    {f g : Torus2 → E} (hf : Continuous f) (hg : Continuous g) :
    (∫ y, q s y t x (f y + g y)) = (∫ y, q s y t x (f y)) + ∫ y, q s y t x (g y) := by
  have hC : Continuous (fun y => q s y t x) :=
    (continuous_fundamentalSol_spatial_pair_lp (show IsFundamentalSolOn _ _ _ from hq)
      hs hst ht).comp (continuous_id.prodMk continuous_const)
  simp_rw [map_add]
  exact integral_add (integrable_of_continuous_torus (hC.clm_apply hf))
    (integrable_of_continuous_torus (hC.clm_apply hg))

omit [FiniteDimensional ℝ 𝔤] in
private theorem sameGaugeTwo_join_rows (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {T t : ℝ} {A : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hq : IsCovHeatKernel act T A q)
    (ht : 0 < t) (htT : t ≤ T) {F g : ℝ → Torus2 → E}
    (hF : ∀ s ∈ Ioo 0 t, Continuous (F s)) (hg : ∀ s ∈ Ioo 0 t, Continuous (g s))
    (hI₁ : ∀ᵐ x ∂(volume : Measure Torus2),
      IntervalIntegrable (fun s => ∫ y, q s y t x (F s y)) volume 0 t)
    (hI₂ : ∀ᵐ x ∂(volume : Measure Torus2),
      IntervalIntegrable (fun s => ∫ y, q s y t x (g s y)) volume 0 t) :
    let row (f : ℝ → Torus2 → E) s x := ∫ y, q s y t x (f s y)
    (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => row (F + g) s x) volume 0 t) ∧
    (fun x => ∫ s in 0..t, row (F + g) s x) =ᵐ[(volume : Measure Torus2)]
      (fun x => ∫ s in 0..t, row F s x) + (fun x => ∫ s in 0..t, row g s x) := by
  intro row
  have hRow s (hs : s ∈ Ioo 0 t) x : row (F + g) s x = row F s x + row g s x :=
    sameGaugeTwo_row_add act hq hs.1 hs.2 htT x (hF s hs) (hg s hs)
  constructor
  · filter_upwards [hI₁, hI₂] with x h₁ h₂
    apply (h₁.add h₂).congr_uIoo
    rw [uIoo_of_le ht.le]
    exact fun s hs => (hRow s hs x).symm
  · filter_upwards [hI₁, hI₂] with x h₁ h₂
    change (∫ s in 0..t, row (F + g) s x) = (∫ s in 0..t, row F s x) + ∫ s in 0..t, row g s x
    rw [← intervalIntegral.integral_add h₁ h₂]
    exact intervalIntegral.integral_congr_Ioo_of_le ht.le fun s hs => hRow s hs x

private theorem sameGaugeTwo_collect {Q : ℝ≥0∞} (hQ : 1 ≤ Q)
    {a b c d K M r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hK : 0 ≤ K) (hr : 0 ≤ r) :
    ENNReal.ofReal (a * r) * Q * ENNReal.ofReal (c * K * M) +
      ENNReal.ofReal (b * r) * ENNReal.ofReal (d * K * M) ≤
        ENNReal.ofReal (1 + a * c + b * d) * Q * ENNReal.ofReal (r * K) * ENNReal.ofReal M := by
  have hAdd : ENNReal.ofReal (b * r) * ENNReal.ofReal (d * K * M) ≤
      ENNReal.ofReal (b * r) * Q * ENNReal.ofReal (d * K * M) :=
    mul_le_mul' (le_mul_of_one_le_right' hQ) le_rfl
  refine (add_le_add le_rfl hAdd).trans ?_
  have hCollect (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      ENNReal.ofReal (x * r) * Q * ENNReal.ofReal (y * K * M) =
        ENNReal.ofReal (x * y) * Q * ENNReal.ofReal (r * K) * ENNReal.ofReal M := by
    rw [ENNReal.ofReal_mul hx, ENNReal.ofReal_mul (mul_nonneg hy hK),
      ENNReal.ofReal_mul hy, ENNReal.ofReal_mul hx, ENNReal.ofReal_mul hr]
    ring
  rw [hCollect a c ha hc, hCollect b d hb hd, ← add_mul, ← add_mul, ← add_mul,
    ← ENNReal.ofReal_add (mul_nonneg ha hc) (mul_nonneg hb hd)]
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
    le_rfl) le_rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem sameGaugeTwo_slice_flux (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {U : Torus2 → OneFormVal 𝔤} {u : Torus2 → E} {s γ κ c K M : ℝ}
    {p : ℝ≥0∞} (hs : 0 < s) (hc : 0 ≤ c) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hCont : ∀ j, Continuous (sameGaugeTwo_flux act U u j))
    (hFor : ∀ j x, ‖sameGaugeTwo_flux act U u j x‖ ≤
      (c * K * s ^ (-(κ / 2))) * ‖u x‖)
    (hBound : ENNReal.ofReal (s ^ (γ / 2)) * eLpNorm u p volume ≤ ENNReal.ofReal M) :
    ∑ j, eLpNorm (sameGaugeTwo_flux act U u j) p volume ≤
      ENNReal.ofReal (s ^ (-((γ + κ) / 2))) * ENNReal.ofReal ((c + c) * K * M) := by
  have hj (j : Fin 2) := sameGaugeTwo_scaled_source hs (mul_nonneg hc hK) hM
    (hCont j) (hFor j) hBound
  simp_rw [show γ / 2 + κ / 2 = (γ + κ) / 2 by ring,
    ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc hK) hM)] at hj
  calc
    _ ≤ (ENNReal.ofReal (c * K * M) * ENNReal.ofReal (s ^ (-((γ + κ) / 2)))) +
      (ENNReal.ofReal (c * K * M) * ENNReal.ofReal (s ^ (-((γ + κ) / 2)))) := by
      rw [Fin.sum_univ_two]
      exact add_le_add (hj 0) (hj 1)
    _ = _ := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), mul_comm]
      congr 2
      ring

omit [FiniteDimensional ℝ E] in
private theorem sameGaugeTwo_slice_lower (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A U : Torus2 → OneFormVal 𝔤} {u : Torus2 → E} {s γ κ d K M : ℝ}
    {p : ℝ≥0∞} (hs : 0 < s) (hd : 0 ≤ d) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hCont : Continuous (sameGaugeTwo_lower S act A U u))
    (hFor : ∀ x, ‖sameGaugeTwo_lower S act A U u x‖ ≤
      (d * K * s ^ (-((1 + κ) / 2))) * ‖u x‖)
    (hBound : ENNReal.ofReal (s ^ (γ / 2)) * eLpNorm u p volume ≤ ENNReal.ofReal M) :
    eLpNorm (sameGaugeTwo_lower S act A U u) p volume ≤
      ENNReal.ofReal (s ^ (-(γ / 2 + (1 + κ) / 2))) * ENNReal.ofReal (d * K * M) := by
  have h := sameGaugeTwo_scaled_source hs (mul_nonneg hd hK) hM hCont hFor hBound
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hd hK) hM)] at h
  exact h.trans_eq (mul_comm _ _)

private theorem sameGaugeTwo_rows (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {κ H : ℝ} (hκ : κ < 1 / 2) (hH : 0 ≤ H) :
    ∃ D : ℝ, 0 < D ∧ ∀ {b K : ℝ}, b ∈ Ioc (0 : ℝ) 1 → 0 ≤ K →
      ∀ {A U : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 b) A →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act b A q →
      curvNorm S A (fun s => curvature S (A s)) 0 b 1 ≠ ⊤ →
      ∀ {u : ℝ → Torus2 → E},
      ContDiffOn ℝ ∞ (sameGaugeTwo_lift U) (Ioc 0 b ×ˢ univ) →
      ContDiffOn ℝ ∞ (sameGaugeTwo_lift u) (Ioc 0 b ×ˢ univ) →
      (∀ s ∈ Ioc 0 b, s ^ ((1 - κ) / 2) * K ≤ 1) →
      (∀ s ∈ Ioc 0 b, ∀ x,
        ‖U s x‖ ≤ H * K * s ^ (-(κ / 2)) ∧ ∀ i j : Fin 2,
        ‖covD S.bracket (A s) i (fun y => U s y j) x‖ ≤ H * K * s ^ (-((1 + κ) / 2))) →
      ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) b → ∀ {γ : ℝ}, γ ∈ Icc (0 : ℝ) (1 / 2) →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {M : ℝ}, 0 ≤ M →
      (∀ s ∈ Ioo 0 t, ENNReal.ofReal (s ^ (γ / 2)) * eLpNorm (u s) p volume ≤
        ENNReal.ofReal M) →
      let Q := 1 + curvNorm S A (fun s => curvature S (A s)) 0 b 1
      let row (s : ℝ) (x : Torus2) := ∫ y, q s y t x (sameGaugeTwo_force S act (A s) (U s) (u s) y)
      (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => row s x) volume 0 t) ∧
      ENNReal.ofReal (t ^ (γ / 2)) * eLpNorm (fun x => ∫ s in 0..t, row s x) p volume ≤
        ENNReal.ofReal D * Q * ENNReal.ofReal (t ^ ((1 - κ) / 2) * K) * ENNReal.ofReal M := by
  obtain ⟨C₁, hC₁, hSrc⟩ := exists_roughHeatLp_sourceDivergenceDuhamel_le hκ S act hLie hskew
  obtain ⟨C₂, hC₂, hLow⟩ := exists_roughHeatLp_lowerOrderDuhamel_le (E := E) (𝔤 := 𝔤) (V := V) hκ
  let R := ‖act.toContinuousBilinearMap‖ * H
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let c := 2 * R
  let d := 4 * R + 2 * R ^ 2
  let D := 1 + C₁ * (c + c) + C₂ * d
  refine ⟨D, by dsimp only [D, c, d]; positivity, ?_⟩
  intro b K hb hK A U hA q hq hFin u hU hu hz hJet t ht γ hγ p hp M hM hBound Q row
  let f (j : Fin 2) (s : ℝ) := sameGaugeTwo_flux act (U s) (u s) j
  let g (s : ℝ) := sameGaugeTwo_lower S act (A s) (U s) (u s)
  let F (s : ℝ) (y : Torus2) := ∑ j : Fin 2, covD act (A s) j (f j s) y
  have hSub : Ioc (0 : ℝ) t ⊆ Ioc 0 b := Ioc_subset_Ioc_right ht.2
  have hSub' : Ioo (0 : ℝ) t ⊆ Ioc 0 b := Ioo_subset_Ioc_self.trans hSub
  obtain ⟨hf, hg, _⟩ := sameGaugeTwo_force_regular S act hA.1 hU hu
  have hf₁ (j : Fin 2) : ContDiffOn ℝ 1 (sameGaugeTwo_lift (f j)) (Ioc 0 t ×ˢ univ) :=
    ((hf j).of_le (by simp)).mono (prod_mono_left hSub)
  have hgc := continuous_torusLift_slab (f := g) hg.continuousOn
  have hfc (j : Fin 2) := continuous_torusLift_slab (f := f j) (hf j).continuousOn
  have hgc' : Continuous (fun z : Ioo (0 : ℝ) t × Torus2 => g z.1 z.2) :=
    continuous_torusLift_slab (f := g) (hg.continuousOn.mono (prod_mono_left hSub'))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hFor (s : ℝ) (hs : s ∈ Ioo 0 t) :=
    sameGaugeTwo_source_bounds S act (u := u s) hs.1 hH hK (hz s (hSub' hs))
      (fun x => (hJet s (hSub' hs) x).1) (fun x j => (hJet s (hSub' hs) x).2 j j)
  have hF s (hs : s ∈ Ioo 0 t) :
      ∑ j, eLpNorm (f j s) p volume ≤
        ENNReal.ofReal (s ^ (-((γ + κ) / 2))) * ENNReal.ofReal ((c + c) * K * M) :=
    sameGaugeTwo_slice_flux act hs.1 hc hK hM (fun j => sameGaugeTwo_slice (hfc j) (hSub' hs))
      (hFor s hs).1 (hBound s hs)
  have hG s (hs : s ∈ Ioo 0 t) :
      eLpNorm (g s) p volume ≤ ENNReal.ofReal (s ^ (-(γ / 2 + (1 + κ) / 2))) *
        ENNReal.ofReal (d * K * M) :=
    sameGaugeTwo_slice_lower S act hs.1 hd hK hM (sameGaugeTwo_slice hgc (hSub' hs))
      (hFor s hs).2 (hBound s hs)
  obtain ⟨hJi, hJ⟩ := hSrc hA hq ht.1 ht.2 (ht.2.trans hb.2) hFin hγ hp
    (M := ENNReal.ofReal ((c + c) * K * M)) ENNReal.ofReal_ne_top (f := f) hf₁ hF
  obtain ⟨hGi, hG⟩ := hLow S act hskew hA hq ht.1 ht.2 hγ (β := (1 + κ) / 2) le_rfl hp
    (M := ENNReal.ofReal (d * K * M)) ENNReal.ofReal_ne_top (f := g) hgc' hG
  have hCont (j : Fin 2) :=
    continuous_torusLift_slab (f := fun s => covD act (A s) j (f j s))
      (sameGaugeTwo_covD_lift act hA.1 (hf j) j).continuousOn
  have hFc (s : ℝ) (hs : s ∈ Ioo 0 t) : Continuous (F s) := by
    have hj (j : Fin 2) : Continuous (covD act (A s) j (f j s)) :=
      sameGaugeTwo_slice (f := fun r => covD act (A r) j (f j r)) (hCont j) (hSub' hs)
    refine ((hj 0).add (hj 1)).congr ?_
    intro y
    simp only [F, Fin.sum_univ_two, Pi.add_apply]
  obtain ⟨hInt, hEq⟩ := sameGaugeTwo_join_rows act hq ht.1 ht.2 hFc
    (fun s hs => sameGaugeTwo_slice hgc (hSub' hs)) hJi hGi
  refine ⟨hInt, ?_⟩
  change ENNReal.ofReal (t ^ (γ / 2)) * eLpNorm (fun x => ∫ s in 0..t,
    ∫ y, q s y t x ((F + g) s y)) p volume ≤ _
  rw [eLpNorm_congr_ae hEq]
  refine (mul_le_mul' le_rfl (eLpNorm_add_le hp)).trans ?_
  rw [mul_add]
  refine (add_le_add hJ hG).trans ?_
  rw [show 1 - (1 + κ) / 2 = (1 - κ) / 2 by ring]
  exact sameGaugeTwo_collect (le_add_of_nonneg_right zero_le) hC₁.le hC₂.le
    (add_nonneg hc hc) hd hK (Real.rpow_nonneg ht.1.le _)

private theorem sameGaugeTwo_compare (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {κ H : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hH : 0 ≤ H) :
    ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ C' : ℝ, 0 < C' ∧
      ∀ {b K : ℝ}, b ∈ Ioc (0 : ℝ) 1 → 0 < K →
      ∀ {A B U : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 b) A →
      IsYMFlowOn S (Ioc 0 b) B → ∀ {g : ℝ → Torus2 → S.G},
      (∀ s ∈ Ioc 0 b, IsSmoothGaugeActionConn S (g s)⁻¹ (B s) (A s + U s)) →
      ContDiffOn ℝ ∞ (sameGaugeTwo_lift U) (Ioc 0 b ×ˢ univ) →
      (∀ s ∈ Ioc 0 b, ∀ x,
        ‖U s x‖ ≤ H * K * s ^ (-(κ / 2)) ∧ ∀ i j : Fin 2,
        ‖covD S.bracket (A s) i (fun y => U s y j) x‖ ≤ H * K * s ^ (-((1 + κ) / 2))) →
      ∀ {u v w : ℝ → Torus2 → E} {w₀ : TestDual E},
      IsCovHeatPropagation act κ b B w₀ w →
      IsClassicalSolOn (fun s => covLap act (A s)) (Ioc 0 b) v →
      ContDiffOn ℝ ∞ (sameGaugeTwo_lift u) (Ioc 0 b ×ˢ univ) →
      (∀ s ∈ interior (Ioc 0 b), ∀ x, HasDerivAt (fun r => u r x)
        (covLap act (A s + U s) (u s) x -
          act (backgroundCovDivergence S (A s) (U s) x) (u s x)) s) →
      (∀ s ∈ Ioc 0 b, ∀ x, ‖u s x‖ = ‖w s x‖) →
      (∃ W : ℝ → TestDual E,
        (∀ s ∈ Ioc 0 b, IsRepresentedBy (W s) ((u - v) s)) ∧
        Tendsto (fun s => negHolderNorm (-κ) (W s)) (𝓝[>] 0) (𝓝 0)) →
      ∀ {α : ℝ}, α ∈ Icc (0 : ℝ) (1 / 2) → ∀ {p : ℝ≥0∞}, 1 ≤ p →
      let z := ENNReal.ofReal (b ^ ((1 - κ) / 2) * K)
      let Q := 1 + curvNorm S A (fun s => curvature S (A s)) 0 b 1
      let N := fun f (j : ℕ) => weightedDerivativeMixedNorm act B b ⊤ p
        (fun s => s ^ (((j : ℝ) + α) / 2)) f j
      Q * z ≤ ENNReal.ofReal c₀ →
      N (u - v) 0 ≤ ENNReal.ofReal C' * Q * z * N v 0 ∧
      N w 0 + N w 1 ≤ ENNReal.ofReal C' * Q ^ 2 * (1 + z) * N v 0 := by
  obtain ⟨D, hD, hRows⟩ := sameGaugeTwo_rows S act hLie hskew hκ' hH
  obtain ⟨J, hJ, hMid⟩ := exists_roughHeatLp_midpoint_mixedNorm_le S act hLie hskew
  let F := 6 * (2 * H + ‖S.bracket.toContinuousBilinearMap‖ * H ^ 2)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let C' := max (2 * D) (2 * (1 + J * (1 + F)))
  have hC' : 0 < C' := (mul_pos two_pos hD).trans_le (le_max_left _ _)
  let c₀ := (2 * (1 + D))⁻¹
  have hc₀ : 0 < c₀ := inv_pos.mpr (by positivity)
  have hc₁ : c₀ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨c₀, ⟨hc₀, hc₁⟩, C', hC', ?_⟩
  intro b K hb hK A B U hA hB g hg hU hJet u v w w₀ hw hv hu hCov hIso hTrace α hα p hp
    z Q N hSmall
  have hQ : 1 ≤ Q := le_add_of_nonneg_right zero_le
  have hz₀ : 0 < z := ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos hb.1 _) hK)
  by_cases hI : N v 0 = ⊤
  · have hCne : ENNReal.ofReal C' ≠ 0 := (ENNReal.ofReal_pos.mpr hC').ne'
    have hQne : Q ≠ 0 := (zero_lt_one.trans_le hQ).ne'
    rw [hI, ENNReal.mul_top (mul_ne_zero (mul_ne_zero hCne hQne) hz₀.ne'),
      ENNReal.mul_top (mul_ne_zero (mul_ne_zero hCne (pow_ne_zero _ hQne)) (by positivity))]
    exact ⟨le_top, le_top⟩
  let a := (1 - κ) / 2
  let Z (t : ℝ) := ENNReal.ofReal (t ^ a * K)
  have ha : 0 < a := by dsimp [a]; linarith
  have hZ (t : ℝ) (ht : t ∈ Ioc 0 b) : Z t ≤ z :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ht.1.le ht.2 ha.le) hK.le)
  have hz t (ht : t ∈ Ioc 0 b) : t ^ a * K ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    rw [ENNReal.ofReal_one]
    exact (hZ t ht).trans ((le_mul_of_one_le_left' hQ).trans
      (hSmall.trans (by simpa using ENNReal.ofReal_le_ofReal hc₁)))
  have hAp := S.isYMFlowOn_mono_chart hA Ioc_subset_Icc_self
  have hFin := curvNorm_ne_top_of_isYMFlowOn S hb.1 hA
  have hFin₁ := ne_top_of_le_ne_top hFin
    (curvNorm_mono_k S A (fun t => curvature S (A t)) 0 b (by decide : (1 : ℕ) ≤ 2))
  have hQfin : Q ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hFin₁⟩
  obtain ⟨q, hq⟩ := (exists_isCovHeatKernel_and_unique_on_of_smooth_skewAction act hskew hAp.1).1
  obtain ⟨qB, hqB⟩ := (exists_isCovHeatKernel_and_unique_on_of_smooth_skewAction act hskew hB.1).1
  let ψ := u - v
  let G := fun s => sameGaugeTwo_force S act (A s) (U s) (u s)
  have hGs := (sameGaugeTwo_force_regular S act hAp.1 hU hu).2.2
  have hClass : IsClassicalSolOn (fun s f x => covLap act (A s) f x + G s x) (Ioc 0 b) ψ := by
    refine ⟨hu.sub hv.1, fun t ht x => ?_⟩
    have ht' := interior_subset ht
    have hA₁ : ContDiff ℝ 1 (A t ∘ torusProj) :=
      (contDiff_torusLift_slice hAp.1 ht').of_le (by simp)
    have hU₁ : ContDiff ℝ 1 (U t ∘ torusProj) :=
      (contDiff_torusLift_slice hU ht').of_le (by simp)
    have hu₂ : ContDiff ℝ 2 (u t ∘ torusProj) :=
      (contDiff_torusLift_slice hu ht').of_le (by simp)
    have hv₂ : ContDiff ℝ 2 (v t ∘ torusProj) :=
      (contDiff_torusLift_slice hv.1 ht').of_le (by simp)
    refine ((hCov t ht x).sub (hv.2 t ht x)).congr_deriv ?_
    change _ = covLap act (A t) (u t - v t) x + G t x
    rw [sameGaugeTwo_force_eq S act hLie hA₁ hU₁ hu₂,
      congrFun (covLap_sub_of_contDiff act hA₁ hu₂ hv₂) x]
    simp only [G, Pi.sub_apply]
    abel
  have hψc := continuous_torusLift_slab (f := ψ) hClass.1.continuousOn
  have hvc := continuous_torusLift_slab (f := v) hv.1.continuousOn
  have huc := continuous_torusLift_slab (f := u) hu.continuousOn
  have hwc := continuous_torusLift_slab (f := w) hw.1.1.continuousOn
  obtain ⟨W, hRep, hLim⟩ := hTrace
  let Uc (s : ℝ) : C(Torus2, E) :=
    if hs : s ∈ Ioc 0 b then ⟨ψ s, sameGaugeTwo_slice hψc hs⟩ else 0
  have hUc s (hs : s ∈ Ioc 0 b) : ⇑(Uc s) = ψ s := by
    simp only [Uc, dite_eq_left hs, ContinuousMap.coe_mk]
  have hLp (t : ℝ) (ht : t ∈ Ioc 0 b) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) (1 / 2))
      {M : ℝ} (hM : 0 ≤ M)
      (hBound : ∀ s ∈ Ioo 0 t, ENNReal.ofReal (s ^ (γ / 2)) * eLpNorm (u s) p volume ≤
        ENNReal.ofReal M) :
      ENNReal.ofReal (t ^ (γ / 2)) * eLpNorm (ψ t) p volume ≤
        ENNReal.ofReal D * Q * Z t * ENNReal.ofReal M := by
    -- Integrability concerns the original kernel row, with the divergence still on the flux.
    obtain ⟨hInt, hNorm⟩ := hRows hb hK.le hAp hq hFin₁ hU hu hz hJet ht hγ hp hM hBound
    have hSub : Ioc (0 : ℝ) t ⊆ Ioc 0 b := Ioc_subset_Ioc_right ht.2
    have hEq : EqOn (fun s x => Uc s x) ψ (Ioc 0 t) := fun s hs => hUc s (hSub hs)
    have hCls : IsClassicalSolOn (fun s f x => covLap act (A s) f x + G s x) (Ioc 0 t)
        (fun s x => Uc s x) := by
      refine ⟨(hClass.1.mono (prod_mono_left hSub)).congr (fun q hq => ?_), ?_⟩
      · exact congrFun (hEq hq.1) _
      · intro s hs x
        have h := hClass.2 s (interior_mono hSub hs) x
        change HasDerivAt (fun r => ψ r x) (covLap act (A s) (ψ s) x + G s x) s at h
        rw [← hEq (interior_subset hs)] at h
        apply h.congr_of_eventuallyEq
        filter_upwards [mem_interior_iff_mem_nhds.mp hs] with r hr
        exact congrFun (hEq hr) _
    have hDu : ψ t =ᵐ[(volume : Measure Torus2)]
        fun x => ∫ s in 0..t, ∫ y, q s y t x (G s y) := by
      filter_upwards [hInt] with x hi
      rw [← hUc t ht]
      exact eq_scalarDuhamel_of_zero_negHolderTrace S act hskew hκ (by linarith) ht.1 ht.2
        hA hq hCls (hGs.continuousOn.mono (prod_mono_left hSub)) W
        (fun s hs => by rw [hUc s (hSub hs)]; exact hRep s (hSub hs)) hLim x hi
    rw [eLpNorm_congr_ae hDu]
    exact hNorm
  obtain ⟨M, hM⟩ := hw.2.2
  obtain ⟨P, hP, hPbd⟩ := sameGaugeTwo_exists_weighted_slice_bound (p := p) huc
    (fun s hs x => by rw [hIso s hs x]; exact hM s hs x)
  -- The κ-weighted estimate gives an unweighted positive power at the initial time.
  have hSeed : N ψ 0 ≠ ⊤ := by
    let L := ENNReal.ofReal D * Q * ENNReal.ofReal K * ENNReal.ofReal P
    have hL : L ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQfin) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    apply sameGaugeTwo_mixed_seed act B hb (by linarith [hα.1])
      (show κ / 2 ≤ a by dsimp [a]; linarith) hp hψc hL
    intro t ht
    refine (hLp t ht ⟨hκ.le, hκ'.le⟩ hP (fun s hs => hPbd s ⟨hs.1, hs.2.le.trans ht.2⟩)
      ).trans_eq ?_
    dsimp only [L, Z]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le a)]
    ac_rfl
  let R := ENNReal.ofReal D * Q * z
  have hR : R ≤ ENNReal.ofReal (1 / 2) := calc
    _ ≤ ENNReal.ofReal D * ENNReal.ofReal c₀ := by
      dsimp [R]
      rw [mul_assoc]
      exact mul_le_mul' le_rfl hSmall
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul hD.le]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [c₀]
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ (by positivity : 0 < 2 * (1 + D))).mpr (by linarith)
  have hAbs : N ψ 0 ≤ 2 * R * N v 0 := by
    simp only [N, Nat.cast_zero, zero_add] at hSeed hI ⊢
    apply sameGaugeTwo_mixed_absorb act B hb.1 hp hψc hvc hR ?_ hSeed hI
    intro t ht M hM hBound
    exact (hLp t ht hα hM hBound).trans
      (mul_le_mul' (mul_le_mul' le_rfl (hZ t ht)) le_rfl)
  have hR₁ : 2 * R ≤ 1 := by
    refine (mul_le_mul' le_rfl hR).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hW : N w 0 ≤ 2 * N v 0 := by
    simp only [N, Nat.cast_zero, zero_add]
    apply (sameGaugeTwo_mixed_le_iff act B hb.1 hp w hwc).mpr
    intro t ht
    have hLpIso := eLpNorm_congr_norm_ae (sameGaugeTwo_slice huc ht).aestronglyMeasurable
      (sameGaugeTwo_slice hwc ht).aestronglyMeasurable (Eventually.of_forall (hIso t ht))
      (p := p) (μ := volume)
    rw [← hLpIso, show u t = ψ t + v t by funext x; exact (sub_add_cancel _ _).symm]
    have hψ := (sameGaugeTwo_mixed_le_iff act B (e := α / 2) hb.1 hp ψ hψc).mp le_rfl t ht
    have hv' := (sameGaugeTwo_mixed_le_iff act B (e := α / 2) hb.1 hp v hvc).mp le_rfl t ht
    refine (mul_le_mul' le_rfl (eLpNorm_add_le hp)).trans ?_
    rw [mul_add]
    have hψv : N ψ 0 ≤ N v 0 :=
      hAbs.trans ((mul_le_mul' hR₁ (le_refl (N v 0))).trans_eq (one_mul _))
    simp only [N, Nat.cast_zero, zero_add] at hψv
    simpa only [two_mul, N, Nat.cast_zero, zero_add] using add_le_add (hψ.trans hψv) hv'
  have hCurv := sameGaugeTwo_curvature S hκ hκ' hb.1 hK.le hH hA hU hB hg hz hJet
  have hFinB := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hFin₁
      (curvNorm_mono_k S A _ 0 b (by decide : (0 : ℕ) ≤ 1)), ENNReal.ofReal_ne_top⟩) hCurv
  have hQb : 1 + curvNorm S B (fun s => curvature S (B s)) 0 b 0 ≤
      (1 + ENNReal.ofReal F) * Q := by
    refine (add_le_add (le_refl 1) hCurv).trans ?_
    rw [← add_assoc, add_mul, one_mul]
    exact add_le_add (add_le_add le_rfl (curvNorm_mono_k S A _ 0 b (by decide)))
      (le_mul_of_one_le_right' hQ)
  have hGrad : N w 1 ≤ ENNReal.ofReal J * ((1 + ENNReal.ofReal F) * Q) * N w 0 := by
    simpa only [N, Nat.cast_one, Nat.cast_zero, zero_add] using
      (hMid hB hqB hb.1 hb.2 hFinB hw.1 hα hp).trans (mul_le_mul'
        (mul_le_mul' le_rfl hQb) le_rfl)
  constructor
  · refine hAbs.trans ?_
    dsimp only [R]
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    gcongr
    exact le_max_left _ _
  · calc
      _ ≤ N w 0 + ENNReal.ofReal J * ((1 + ENNReal.ofReal F) * Q) * N w 0 :=
        add_le_add le_rfl hGrad
      _ ≤ (1 + ENNReal.ofReal J * ((1 + ENNReal.ofReal F) * Q)) * (2 * N v 0) := by
        simpa only [add_mul, one_mul] using add_le_add hW
          (mul_le_mul' (le_refl (ENNReal.ofReal J * ((1 + ENNReal.ofReal F) * Q))) hW)
      _ ≤ (1 + ENNReal.ofReal J * (1 + ENNReal.ofReal F)) * Q * (2 * N v 0) := by
        refine mul_le_mul' ?_ le_rfl
        calc
          _ ≤ Q + ENNReal.ofReal J * ((1 + ENNReal.ofReal F) * Q) := add_le_add hQ le_rfl
          _ = _ := by ring
      _ = ENNReal.ofReal (2 * (1 + J * (1 + F))) * Q * N v 0 := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul hJ.le,
          ENNReal.ofReal_add zero_le_one hF, ENNReal.ofReal_one]
        ring
      _ ≤ _ := by
        have hQ₂ : Q ≤ Q ^ 2 := by simpa only [pow_two] using le_mul_of_one_le_right' hQ
        have hC : ENNReal.ofReal (2 * (1 + J * (1 + F))) * Q ≤ ENNReal.ofReal C' * Q ^ 2 :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hQ₂
        exact mul_le_mul' (hC.trans (le_mul_of_one_le_right'
          (le_add_of_nonneg_right (show 0 ≤ z from zero_le)))) le_rfl

private theorem sameGaugeTwo_prefix_small (S : YMHSetting n 𝔤 V)
    {κ C₀ T K b c₀ : ℝ} (hκ : κ < 1 / 2) (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (hb : b ∈ Ioc 0 T) (A : ℝ → Torus2 → OneFormVal 𝔤)
    (hSmall : gronwallPertLoss S C₀ T A 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤
      ENNReal.ofReal c₀) :
    (1 + curvNorm S A (fun s => curvature S (A s)) 0 b 1) *
      ENNReal.ofReal (b ^ ((1 - κ) / 2) * K) ≤ ENNReal.ofReal c₀ := by
  apply le_trans _ hSmall
  apply mul_le_mul'
  · let F := fun s => curvature S (A s)
    have h0 : 1 + curvNorm S A F 0 b 1 ≤ 1 + curvNorm S A F 0 T 2 :=
      add_le_add le_rfl ((curvNorm_mono_interval S A F le_rfl hb.2 1).trans
        (curvNorm_mono_k S A F 0 T (by decide)))
    refine h0.trans ?_
    unfold gronwallPertLoss
    apply le_trans _ (le_mul_of_one_le_left' (one_le_gronwallFactor hC₀ F 0 T))
    rw [pow_two]
    exact le_mul_of_one_le_right' (le_add_of_nonneg_right zero_le)
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hb.1.le hb.2 (by linarith)) hK)

private theorem sameGaugeTwo_holder_limit (S : YMHSetting n 𝔤 V)
    {κ T b : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hbT : b ≤ T)
    {g : ℝ → Torus2 → S.G}
    (h : Tendsto (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g 0)))
      (𝓝[Icc 0 T] 0) (𝓝 0)) :
    Tendsto (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g 0) - gaugeMatrix S (g s)))
      (𝓝[Icc 0 b] 0) (𝓝 0) := by
  refine (h.mono_left (nhdsWithin_mono _ (Icc_subset_Icc_right hbT))).congr fun s => ?_
  have hRegular : 0 < 1 - κ ∧ 1 - κ < 1 := ⟨by linarith, by linarith⟩
  calc
    _ = holderNormLtOne (1 - κ) (-(gaugeMatrix S (g s) - gaugeMatrix S (g 0))) :=
      (holderNormLtOne_neg hRegular _).symm
    _ = _ := by rw [neg_sub]

private theorem sameGaugeTwo_adj_trace (S : YMHSetting n 𝔤 V)
    {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b) {g : ℝ → Torus2 → S.G}
    (hg : ∀ s ∈ Icc 0 b, IsHolderGauge S (1 - κ) (g s))
    (hG : Tendsto (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g 0) - gaugeMatrix S (g s)))
      (𝓝[Icc 0 b] 0) (𝓝 0))
    {v₀ w₀ : TestDual (OneFormVal 𝔤)} (hAct : IsRoughAdjointOneFormAction S κ (g 0) v₀ w₀)
    {A B : ℝ → Torus2 → OneFormVal 𝔤} {v w : ℝ → Torus2 → OneFormVal 𝔤}
    (hv : IsCovHeatPropagation (oneFormAct S.bracket) κ b A v₀ v)
    (hw : IsCovHeatPropagation (oneFormAct S.bracket) κ b B w₀ w)
    (hu : ContDiffOn ℝ ∞ (sameGaugeTwo_lift (fun s x => adjointOneFormOperator S (g s x)⁻¹ (w s x)))
      (Ioc 0 b ×ˢ univ)) :
    ∃ W : ℝ → TestDual (OneFormVal 𝔤),
      (∀ s ∈ Ioc 0 b, IsRepresentedBy (W s)
        ((fun x => adjointOneFormOperator S (g s x)⁻¹ (w s x)) - v s)) ∧
      Tendsto (fun s => negHolderNorm (-κ) (W s)) (𝓝[>] 0) (𝓝 0) := by
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  let u (s : ℝ) (x : Torus2) := adjointOneFormOperator S (g s x)⁻¹ (w s x)
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hNear : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc 0 b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with s hs hs'
    exact ⟨hs, hs'.le⟩
  have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 b] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hNear.mono fun _ ht => Ioc_subset_Icc_self ht))
  obtain ⟨V₁, hV₁, hV₁₀, hRep₁⟩ := hw.2.1
  obtain ⟨V₂, hV₂, hV₂₀, hRep₂⟩ := hv.2.1
  have hW₀ : w₀ ∈ negHolderSpace (-κ) := hV₁₀ ▸ hV₁.1 0 h0
  have hInv := isRoughAdjointOneFormAction_inv_of_holder S (hg 0 h0) hAct hW₀
  let k (s : ℝ) := if s ∈ Ioc 0 b then (g s)⁻¹ else (g 0)⁻¹
  have hk (s : ℝ) : IsHolderGauge S (1 - κ) (k s) := by
    by_cases hs : s ∈ Ioc 0 b
    · simpa only [k, ite_eq_left hs] using S.isHolderGauge_inv (hg s (Ioc_subset_Icc_self hs))
    · simpa only [k, ite_eq_right hs] using S.isHolderGauge_inv (hg 0 h0)
  have hkLim : Tendsto (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g 0)⁻¹ -
      gaugeMatrix S (k s))) (𝓝[>] 0) (𝓝 0) := by
    refine (hG.mono_left hFilter).congr' ?_
    filter_upwards [hNear] with s hs
    have hkEq : k s = (g s)⁻¹ := by simp only [k, ite_eq_left hs]
    have hTrans : gaugeMatrix S (g 0)⁻¹ - gaugeMatrix S (g s)⁻¹ =
        (fun x => ((gaugeMatrix S (g 0) - gaugeMatrix S (g s)) x).transpose) := by
      funext x
      simp only [Pi.sub_apply, S.gaugeMatrix_inv_eq_transpose, Matrix.transpose_sub]
    rw [hkEq, hTrans]
    exact (holderNormLtOne_matrix_transpose _).symm
  let f (z : ℝ → Torus2 → OneFormVal 𝔤)
      (hc : ContDiffOn ℝ ∞ (sameGaugeTwo_lift z) (Ioc 0 b ×ˢ univ)) (s : ℝ) :
      C(Torus2, OneFormVal 𝔤) :=
    if hs : s ∈ Ioc 0 b then
      ⟨z s, continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hc hs).continuous⟩
    else 0
  let wC := f w hw.1.1
  let uC := f u hu
  let wD (s : ℝ) := torusContinuousTestDual (wC s)
  let uD (s : ℝ) := torusContinuousTestDual (uC s)
  have hWrep s (hs : s ∈ Ioc 0 b) : ⇑(wC s) = w s := by
    simp only [wC, f, dite_eq_left hs, ContinuousMap.coe_mk]
  have hUrep s (hs : s ∈ Ioc 0 b) : ⇑(uC s) = u s := by
    simp only [uC, f, dite_eq_left hs, ContinuousMap.coe_mk]
  have hWlim : Tendsto (fun s => negHolderNorm (-κ) (w₀ - wD s)) (𝓝[>] 0) (𝓝 0) := by
    have h := (hV₁.2 0 h0).mono_left hFilter
    rw [hV₁₀] at h
    refine h.congr' ?_
    filter_upwards [hNear] with s hs
    have hRep : IsRepresentedBy (V₁ s) (wC s) := hWrep s hs ▸ hRep₁ s hs
    rw [hRep.testDual_eq (isRepresentedBy_torusContinuousTestDual _), ← neg_sub w₀,
      negHolderNorm_neg]
  have hAction s : IsRepresentedBy (uD s) (fun x => WithLp.toLp 2
      (fun i => S.matrixAdjointOperator (k s x) (wC s x i))) := by
    convert isRepresentedBy_torusContinuousTestDual (uC s) using 1
    funext x
    by_cases hs : s ∈ Ioc 0 b
    · rw [congrFun (hUrep s hs) x, congrFun (hWrep s hs) x]
      simp only [k, ite_eq_left hs]
      apply PiLp.ext
      intro i
      rfl
    · simp only [uC, wC, f, dite_eq_right hs, ContinuousMap.zero_apply, PiLp.zero_apply, map_zero]
      rfl
  have hUlim := tendsto_negHolderNorm_of_holder_adjointOneFormAction S
    (S.isHolderGauge_inv (hg 0 h0)) hInv hAct.2.1 k hk hkLim wC wD uD
    (fun _ => isRepresentedBy_torusContinuousTestDual _) hAction hWlim
  have hVlim := (hV₂.2 0 h0).mono_left hFilter
  rw [hV₂₀] at hVlim
  refine ⟨fun s => uD s - V₂ s, ?_, ?_⟩
  · intro s hs
    have hu' : IsRepresentedBy (uD s) (u s) :=
      hUrep s hs ▸ isRepresentedBy_torusContinuousTestDual (uC s)
    exact hu'.sub (hRep₂ s hs)
      (hUrep s hs ▸ integrable_of_continuous_torus (uC s).continuous)
      (integrable_of_continuous_torus (continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice hv.1.1 hs).continuous))
  have hSum := hUlim.add hVlim
  rw [zero_add] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hNear] with s hs
  rw [← neg_sub (uD s) v₀, negHolderNorm_neg, ← neg_sub v₀ (V₂ s), negHolderNorm_neg]
  exact negHolderNorm_sub_triangle (neg_lt_zero.mpr hκ)
    (isDistribution_torusContinuousTestDual (uC s))
    ((hRep₂ s hs).isDistribution (integrable_of_continuous_torus
      (continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hv.1.1 hs).continuous)))
    hAct.2.1.1

/-- Internal. The curvature-free adjoint one-form comparison in the construction gauge,
including the first derivative on every positive prefix (TeX L6343–6355). -/
theorem eventually_exists_roughAdjointSameGaugeComparison (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, 0 < κ → κ < 1 / 2 → ∀ {C : ℝ}, 0 ≤ C →
    ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ C' : ℝ, 0 < C' ∧
      ∀ {T : ℝ}, T ∈ Ioc (0 : ℝ) 1 →
      ∀ {Bs : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) Bs →
      ∀ {K : ℝ}, 1 ≤ K →
      gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤
        ENNReal.ofReal c₀ →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)},
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K →
      ∀ {B U L : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G},
      RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀ →
      ∀ t₀ ∈ Ioc (0 : ℝ) T, ∀ α ∈ Icc (0 : ℝ) (1 / 2), ∀ p : ℝ≥0∞, 1 ≤ p →
      ∀ {v₀ w₀ : TestDual (OneFormVal 𝔤)} {v w : ℝ → Torus2 → OneFormVal 𝔤},
      IsRoughAdjointOneFormAction S κ g₀ v₀ w₀ →
      IsCovHeatPropagation (oneFormAct S.bracket) κ t₀ Bs v₀ v →
      IsCovHeatPropagation (oneFormAct S.bracket) κ t₀ B w₀ w →
      let act := oneFormAct S.bracket
      let pull := fun s x => adjointOneFormOperator S (g s x)⁻¹ (w s x)
      let z := ENNReal.ofReal (t₀ ^ ((1 - κ) / 2) * K)
      let Q := 1 + curvNorm S Bs (fun t => curvature S (Bs t)) 0 t₀ 1
      let N := fun f (j : ℕ) => weightedDerivativeMixedNorm act B t₀ ⊤ p
        (fun s => s ^ (((j : ℝ) + α) / 2)) f j
      N (pull - v) 0 ≤ ENNReal.ofReal C' * Q * z * N v 0 ∧
      N w 0 + N w 1 ≤ ENNReal.ofReal C' * Q ^ 2 * (1 + z) * N v 0 := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with C₀ hC₀
  intro κ hκ hκ' C hC
  obtain ⟨c₀, hc₀, C', hC', hCompare⟩ := sameGaugeTwo_compare S (oneFormAct S.bracket)
    (oneFormAct_bracket S S.bracket S.bracket_act) (oneFormAct_skew S.bracket S.inner_bracket_left)
    hκ hκ' (H := 1 + C) (by positivity)
  refine ⟨c₀, hc₀, C', hC', ?_⟩
  intro T hT Bs hBs K hK hSmall u₀ hDatum B U L g g₀ hWitness t₀ ht₀ α hα p hp
    v₀ w₀ v w hAct hv hw act pull z Q N
  have hK₀ := zero_lt_one.trans_le hK
  have hJ := sameGaugeTwo_perturbation_le S hκ hκ' hT hK₀.le hC hBs hWitness hDatum
    (hSmall.trans (by simpa using ENNReal.ofReal_le_ofReal hc₀.2))
  obtain ⟨hg₀, hg, hgLim, hgSmooth, hODE, ⟨_, _, _, _, hFlow⟩, hU, hGauge, _⟩ := hWitness
  have hSub : Ioc (0 : ℝ) t₀ ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht₀.2
  have hSub₀ : Icc (0 : ℝ) t₀ ⊆ Icc 0 T := Icc_subset_Icc_right ht₀.2
  have hAs := S.isYMFlowOn_mono_chart hBs hSub₀
  have hB := S.isYMFlowOn_mono_chart hFlow.2.1 hSub
  have hGp : ∀ s ∈ Ioc 0 t₀, IsSmoothGaugeActionConn S (g s)⁻¹ (B s) (Bs s + U s) :=
    fun s hs => hGauge s (hSub hs)
  have hUs := hU.mono (prod_mono_left hSub)
  have hgInv : ContDiffOn ℝ ∞ (sameGaugeTwo_lift fun s => gaugeMatrix S (g s)⁻¹)
      (Ioc 0 t₀ ×ˢ univ) := by
    unfold sameGaugeTwo_lift
    simp only [S.gaugeMatrix_inv_eq_transpose]
    exact (Matrix.transposeLinearEquiv ℝ ℝ (m := Fin n) (n := Fin n)).toLinearMap
      |>.toContinuousLinearMap.contDiff.comp_contDiffOn (hgSmooth.mono (prod_mono_left hSub))
  have hPull := contDiffOn_adjointOneForm_lift S (g := fun s => (g s)⁻¹) hgInv hw.1.1
  have hCov s (hs : s ∈ interior (Ioc 0 t₀)) x : HasDerivAt (fun r => pull r x)
      (covLap act (Bs s + U s) (pull s) x -
        act (backgroundCovDivergence S (Bs s) (U s) x) (pull s x)) s := by
    have hs' := interior_subset hs
    have h := hasDerivAt_adjointOneForm_gaugeInv_covLap S
      (mem_interior_iff_mem_nhds.mp (interior_mono hSub hs)) (hGp s hs')
      ((contDiff_torusLift_slice hB.1 hs').of_le (by simp))
      ((contDiff_torusLift_slice hw.1.1 hs').of_le (by simp)) x
      (hODE s (hSub hs') x) (hw.1.2 s hs x)
    simpa only [sub_self, map_zero, add_zero] using h
  have hLim := sameGaugeTwo_holder_limit S hκ hκ' ht₀.2 (hgLim 0 ⟨le_rfl, hT.1.le⟩)
  have hTrace := sameGaugeTwo_adj_trace S hκ ht₀.1 (fun s hs => hg s (hSub₀ hs))
    hLim (hg₀.symm ▸ hAct) hv hw hPull
  exact hCompare ⟨ht₀.1, ht₀.2.trans hT.2⟩ hK₀ hAs hB hGp hUs
    (fun s hs => hJ s (hSub hs)) hw hv.1 hPull hCov
    (fun s _ x => adjointOneFormOperator_norm_eq S _ _) hTrace hα hp
    (sameGaugeTwo_prefix_small S hκ' hC₀ hK₀.le ht₀ Bs hSmall)

/-- Internal. The Higgs heat comparison in the construction gauge,
including the first derivative on every positive prefix (TeX L6343–6355). -/
theorem eventually_exists_roughHiggsSameGaugeComparison (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, 0 < κ → κ < 1 / 2 → ∀ {C : ℝ}, 0 ≤ C →
    ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ C' : ℝ, 0 < C' ∧
      ∀ {T : ℝ}, T ∈ Ioc (0 : ℝ) 1 →
      ∀ {Bs : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) Bs →
      ∀ {K : ℝ}, 1 ≤ K →
      gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤
        ENNReal.ofReal c₀ →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)},
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K →
      ∀ {B U L : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G},
      RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀ →
      ∀ t₀ ∈ Ioc (0 : ℝ) T, ∀ α ∈ Icc (0 : ℝ) (1 / 2), ∀ p : ℝ≥0∞, 1 ≤ p →
      ∀ {v₀ w₀ : TestDual V} {v w : ℝ → Torus2 → V},
      IsGaugeActionHiggs S κ g₀ v₀ w₀ →
      IsCovHeatPropagation (higgsAct S) κ t₀ Bs v₀ v →
      IsCovHeatPropagation (higgsAct S) κ t₀ B w₀ w →
      let act := higgsAct S
      let pull := fun s x => S.ρ (g s x)⁻¹ (w s x)
      let z := ENNReal.ofReal (t₀ ^ ((1 - κ) / 2) * K)
      let Q := 1 + curvNorm S Bs (fun t => curvature S (Bs t)) 0 t₀ 1
      let N := fun f (j : ℕ) => weightedDerivativeMixedNorm act B t₀ ⊤ p
        (fun s => s ^ (((j : ℝ) + α) / 2)) f j
      N (pull - v) 0 ≤ ENNReal.ofReal C' * Q * z * N v 0 ∧
      N w 0 + N w 1 ≤ ENNReal.ofReal C' * Q ^ 2 * (1 + z) * N v 0 := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with C₀ hC₀
  intro κ hκ hκ' C hC
  obtain ⟨c₀, hc₀, C', hC', hCompare⟩ := sameGaugeTwo_compare S (higgsAct S)
    S.ρStar_act S.inner_rhoStar_left hκ hκ' (H := 1 + C) (by positivity)
  refine ⟨c₀, hc₀, C', hC', ?_⟩
  intro T hT Bs hBs K hK hSmall u₀ hDatum B U L g g₀ hWitness t₀ ht₀ α hα p hp
    v₀ w₀ v w hAct hv hw act pull z Q N
  have hK₀ := zero_lt_one.trans_le hK
  have hJ := sameGaugeTwo_perturbation_le S hκ hκ' hT hK₀.le hC hBs hWitness hDatum
    (hSmall.trans (by simpa using ENNReal.ofReal_le_ofReal hc₀.2))
  obtain ⟨hg₀, hg, hgLim, hgSmooth, hODE, ⟨_, _, _, _, hFlow⟩, hU, hGauge, _⟩ := hWitness
  have hSub : Ioc (0 : ℝ) t₀ ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht₀.2
  have hSub₀ : Icc (0 : ℝ) t₀ ⊆ Icc 0 T := Icc_subset_Icc_right ht₀.2
  have hAs := S.isYMFlowOn_mono_chart hBs hSub₀
  have hB := S.isYMFlowOn_mono_chart hFlow.2.1 hSub
  have hGp : ∀ s ∈ Ioc 0 t₀, IsSmoothGaugeActionConn S (g s)⁻¹ (B s) (Bs s + U s) :=
    fun s hs => hGauge s (hSub hs)
  have hUs := hU.mono (prod_mono_left hSub)
  have hPull := S.contDiffOn_ρ_gaugeInv_apply_lift
    (hgSmooth.mono (prod_mono_left hSub)) hw.1.1
  have hgS s (hs : s ∈ Ioc 0 t₀) : IsSmoothGauge S (g s) :=
    contDiff_torusLift_slice (f := fun r => gaugeMatrix S (g r)) hgSmooth (hSub hs)
  have hBA s (hs : s ∈ Ioc 0 t₀) : S.matrixGaugeActionConn (g s) (Bs s + U s) = B s := by
    have heq : Bs s + U s = S.matrixGaugeActionConn (g s)⁻¹ (B s) := by
      funext y
      refine PiLp.ext fun i => S.ι_injective ?_
      exact ((hGp s hs).2 y i).trans
        ((S.isSmoothGaugeActionConn_matrixGaugeActionConn _ (hGp s hs).1 (B s)).2 y i).symm
    rw [heq]
    exact S.matrixGaugeActionConn_inv (S.isSmoothGauge_inv (hgS s hs)) (B s)
  have hW : IsClassicalSolOn
      (fun s => covLap act (S.matrixGaugeActionConn (g s) (Bs s + U s))) (Ioc 0 t₀) w :=
    ⟨hw.1.1, fun s hs x => by
      change HasDerivAt _ (covLap act (S.matrixGaugeActionConn (g s) (Bs s + U s)) (w s) x) s
      rw [hBA s (interior_subset hs)]
      exact hw.1.2 s hs x⟩
  have hCov s (hs : s ∈ interior (Ioc 0 t₀)) x : HasDerivAt (fun r => pull r x)
      (covLap act (Bs s + U s) (pull s) x -
        act (backgroundCovDivergence S (Bs s) (U s) x) (pull s x)) s :=
    S.hasDerivAt_gaugeInv_covHeat hW hs
      (mem_interior_iff_mem_nhds.mp (interior_mono hSub hs)) (hgS s (interior_subset hs))
      ((contDiff_torusLift_slice hBs.1 (hSub₀ (Ioc_subset_Icc_self (interior_subset hs)))).of_le
        (by simp)) ((contDiff_torusLift_slice hUs (interior_subset hs)).of_le (by simp))
      (hODE s (hSub (interior_subset hs))) x
  have hLim := sameGaugeTwo_holder_limit S hκ hκ' ht₀.2 (hgLim 0 ⟨le_rfl, hT.1.le⟩)
  obtain ⟨f, W, hEq, hRep, hTrace⟩ := S.exists_gaugeInv_higgs_difference_zeroTrace ht₀.1
    (hg₀.symm ▸ hAct) (fun s hs => hg s (hSub₀ hs)) hLim hw hv
  have hRep' s (hs : s ∈ Ioc 0 t₀) : IsRepresentedBy (W s) ((pull - v) s) := by
    have he : ⇑(f s) = (pull - v) s := funext (hEq s hs)
    rw [← he]
    exact hRep s hs
  exact hCompare ⟨ht₀.1, ht₀.2.trans hT.2⟩ hK₀ hAs hB hGp hUs
    (fun s hs => hJ s (hSub hs)) hw hv.1 hPull hCov (fun s _ x => (S.ρ (g s x)⁻¹).norm_map _)
    ⟨W, hRep', hTrace⟩ hα hp
    (sameGaugeTwo_prefix_small S hκ' hC₀ hK₀.le ht₀ Bs hSmall)

end YangMillsGlobal.Proofs

end
