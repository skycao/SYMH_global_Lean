/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.SystemShortTimeRegularity
public import YangMillsGlobal.YMFlow.RoughBackgroundMild

import YangMillsGlobal.Deterministic.ConnectionCorrectionJets
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Deterministic.SystemShortTime
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap

/-! # The short-time deterministic system

Control the differentiated forcing on positive half-windows in §5 of
`Yang-Mills_Global.tex` (L6856–6872, L6890–6921). The resulting terminal second-jet
bounds give finite continuity norms for the short-time solution at the rough face.
-/

public section

open Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance shortTimeForcingEndNorm :
    NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance shortTimeForcingEndSpace :
    NormedSpace ℝ (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

private theorem shortTime_forcing_projection_le
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (p : E →L[ℝ] W) (hp : ∀ z, ‖p z‖ ≤ ‖z‖)
    {v : Torus2 → E} (hv : ContDiff ℝ 1 (v ∘ torusProj)) (x : Torus2) (i : Fin 2) :
    ‖torusPartial i (fun y => p (v y)) x‖ ≤ max ‖v x‖ (⨆ j : Fin 2, ‖torusPartial j v x‖) := by
  rw [torusPartial_clm_comp p hv]
  have hi := le_ciSup (Finite.bddAbove_range (fun j : Fin 2 => ‖torusPartial j v x‖)) i
  exact (hp _).trans (hi.trans (le_max_right _ _))

omit [FiniteDimensional ℝ 𝔤] in
private theorem shortTime_forcing_secondWord_le {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (act : 𝔤 →L[ℝ] W →L[ℝ] W)
    {B : Torus2 → OneFormVal 𝔤} {u : Torus2 → W}
    {q R M P Q J : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R) (hqR : R * q = 1)
    (hM : 1 ≤ M) (hP : 0 ≤ P) (hPQ : P ≤ Q) (hJ : 0 ≤ J)
    (hAct : ‖act‖ ≤ M) (x : Torus2) (i j : Fin 2) (hB : ‖B x‖ ≤ M * P) :
    let ρ := (ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap
    let w := covD ρ B j u
    let v := fun y => q • w y
    ContDiff ℝ 1 (w ∘ torusProj) → ‖v x‖ ≤ M → ‖torusPartial i v x‖ ≤ J →
      ‖covD ρ B i w x‖ ≤ M ^ 3 * R * (J + Q) := by
  intro ρ w v hw hv hD
  have hM₀ := zero_le_one.trans hM
  have hM₃ : 1 ≤ M ^ 3 := one_le_pow₀ hM
  have hOp : ‖act (B x i)‖ ≤ M * (M * P) := by
    refine (act.le_opNorm _).trans ?_
    exact mul_le_mul hAct ((PiLp.norm_apply_le (B x) i).trans hB) (norm_nonneg _) hM₀
  have hScale : torusPartial i v x + act (B x i) (v x) = q • covD ρ B i w x := by
    have hd : torusPartial i v x = q • torusPartial i w x :=
      torusPartial_clm_comp (q • ContinuousLinearMap.id ℝ W) hw i x
    rw [hd]
    change _ + act (B x i) (q • w x) = q • (torusPartial i w x + act (B x i) (w x))
    rw [map_smul, smul_add]
  calc
    _ = R * ‖q • covD ρ B i w x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hq, ← mul_assoc, hqR, one_mul]
    _ ≤ R * (J + (M * (M * P)) * M) := by
      rw [← hScale]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hD ?_)) hR
      exact ((act (B x i)).le_opNorm _).trans
        (mul_le_mul hOp hv (norm_nonneg _) (by positivity))
    _ = R * (J + M ^ 3 * P) := by ring
    _ ≤ R * (M ^ 3 * J + M ^ 3 * Q) := by
      gcongr
      exact le_mul_of_one_le_left hJ hM₃
    _ = _ := by ring

omit [FiniteDimensional ℝ 𝔤] in
private theorem shortTime_forcing_jets_le {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W) (B : Torus2 → OneFormVal 𝔤)
    (u : Torus2 → W) (x : Torus2) {a₀ a₁ a₂ : ℝ}
    (h₀ : ‖u x‖ ≤ a₀) (h₁ : ∀ i, ‖covD ρ B i u x‖ ≤ a₁)
    (h₂ : ∀ i j, ‖covD ρ B i (covD ρ B j u) x‖ ≤ a₂) :
    deterministicForceJetSize ρ B u x 0 ≤ a₀ ∧
      deterministicForceJetSize ρ B u x 1 ≤ 2 * a₁ ∧
      deterministicForceJetSize ρ B u x 2 ≤ 4 * a₂ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using h₀
  · simp only [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, two_mul]
    exact add_le_add (h₁ 0) (h₁ 1)
  · have hWords : covariantDerivativeWords 2 = [[0, 0], [1, 0], [0, 1], [1, 1]] := rfl
    simp only [deterministicForceJetSize, hWords, covariantDerivativeWord, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    calc
      _ ≤ a₂ + (a₂ + (a₂ + a₂)) :=
        add_le_add (h₂ 0 0) (add_le_add (h₂ 1 0) (add_le_add (h₂ 0 1) (h₂ 1 1)))
      _ = _ := by ring

omit [FiniteDimensional ℝ 𝔤] in
private theorem shortTime_forcing_norm_covD_le {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W) (B : Torus2 → OneFormVal 𝔤) (F : Torus2 → W)
    (x : Torus2) (j : Fin 2) : ‖covD ρ B j F x‖ ≤ deterministicForceJetSize ρ B F x 1 := by
  simp only [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  fin_cases j
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

private theorem exists_shortTime_forcing_nonlinear_le (S : YMHSetting n 𝔤 V) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {B C : Torus2 → OneFormVal 𝔤} {H : Torus2 → V} {M P Q J : ℝ},
        1 ≤ M → 1 ≤ P → P ^ 2 ≤ Q → 0 ≤ J →
        ContDiff ℝ 1 (B ∘ torusProj) → ContDiff ℝ 2 (C ∘ torusProj) →
        ContDiff ℝ 2 (H ∘ torusProj) → ∀ x : Torus2,
      let ρC := oneFormAct S.bracket
      let ρH := higgsAct S
      let b := deterministicForceJetSize ρC B C x
      let h := deterministicForceJetSize ρH B H x
      b 0 ≤ M → b 1 ≤ M * Q → b 2 ≤ M * Q * (J + Q) →
      h 0 ≤ M * P → h 1 ≤ M * P * Q → h 2 ≤ M * P * Q * (J + Q) →
      ∀ j : Fin 2,
        ‖covD ρC B j (deterministicConnectionForce S B C H) x‖ ≤
          (K * M ^ 3) * Q * (P ^ 2 * J + Q ^ 2) ∧
        ‖covD ρH B j (deterministicHiggsForce S B C H) x‖ ≤
          (K * M ^ 3) * (P * Q) * (P ^ 2 * J + Q ^ 2) := by
  obtain ⟨k, hk, hForce⟩ := exists_deterministicForces_jetSize_le S
  refine ⟨7 * k, mul_nonneg (by norm_num) hk.le, ?_⟩
  intro B C H M P Q J hM hP hPQ hJ hB hC hH x ρC ρH b h hb₀ hb₁ hb₂ hh₀ hh₁ hh₂ j
  have hb (i : Fin 3) : 0 ≤ b i := List.sum_nonneg (by
    intro z hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    exact norm_nonneg _)
  have hh (i : Fin 3) : 0 ≤ h i := List.sum_nonneg (by
    intro z hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    exact norm_nonneg _)
  have hPoly := shortTime_forcePolynomials_first_le hM hP hPQ hJ hb hh
    hb₀ hb₁ hb₂ hh₀ hh₁ hh₂
  rcases hForce hB hC hH x with ⟨_, hCForce, _, hHForce⟩
  constructor
  · calc
      _ ≤ _ := shortTime_forcing_norm_covD_le ρC B _ x j
      _ ≤ _ := hCForce
      _ ≤ _ := mul_le_mul_of_nonneg_left hPoly.1 hk.le
      _ = _ := by ring
  · have hQ : 0 ≤ Q := zero_le_one.trans ((one_le_pow₀ hP : 1 ≤ P ^ 2).trans hPQ)
    calc
      _ ≤ _ := shortTime_forcing_norm_covD_le ρH B _ x j
      _ ≤ _ := hHForce
      _ ≤ k * (5 * M ^ 3 * (P * Q) * (P ^ 2 * J + Q ^ 2)) :=
        mul_le_mul_of_nonneg_left hPoly.2 hk.le
      _ = (5 * k * M ^ 3) * (P * Q) * (P ^ 2 * J + Q ^ 2) := by ring
      _ ≤ _ := by gcongr; norm_num

private theorem shortTime_forcing_curvature_le (S : YMHSetting n 𝔤 V)
    {B C : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ (⊤ : ℕ∞) (B ∘ torusProj))
    (hC : ContDiff ℝ (⊤ : ℕ∞) (C ∘ torusProj)) (x : Torus2) (j : Fin 2)
    {M P Q : ℝ} (hM : 0 ≤ M) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hC₀ : ‖C x‖ ≤ M) (hC₁ : ∀ i, ‖covD (oneFormAct S.bracket) B i C x‖ ≤ M * Q)
    (hF₀ : ‖curvature S B x 0 1‖ ≤ M * P * Q)
    (hF₁ : ∀ i, ‖covD S.bracket B i (fun y => curvature S B y 0 1) x‖ ≤ M * P * Q ^ 2) :
    ‖covD (oneFormAct S.bracket) B j
      (fun y => curvatureHeatPotential S S.bracket B y (C y)) x‖ ≤
      (32 * ‖S.bracket.toContinuousBilinearMap‖ * M ^ 2) * (P * Q ^ 2) := by
  refine (shortTime_norm_covD_curvaturePotential_le S hB hC j x).trans ?_
  dsimp only
  calc
    _ ≤ 8 * ‖S.bracket.toContinuousBilinearMap‖ *
          ((M * P * Q) * (M * Q + M * Q) + (M * P * Q ^ 2 + M * P * Q ^ 2) * M) := by
      gcongr <;> first | exact hC₁ _ | exact hF₁ _
    _ = _ := by ring

private theorem shortTime_forcing_covD_connection_eq (S : YMHSetting n 𝔤 V)
    {B C : Torus2 → OneFormVal 𝔤} {H : Torus2 → V}
    (hB : ContDiff ℝ 2 (B ∘ torusProj)) (hC : ContDiff ℝ 1 (C ∘ torusProj))
    (x : Torus2) (j : Fin 2) :
    let ρ := oneFormAct S.bracket
    let N := deterministicConnectionForce S B C H
    let P := fun y => curvatureHeatPotential S S.bracket B y (C y)
    let G := fun y => N y + P y
    Differentiable ℝ (G ∘ torusProj) →
      covD ρ B j G x = covD ρ B j N x + covD ρ B j P x := by
  intro ρ N P G hG
  have hF : ContDiff ℝ 1 ((fun y => curvature S B y) ∘ torusProj) := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun k => ?_
    exact contDiff_curvature S (by simpa only [one_add_one_eq_two] using hB) i k
  have hP : ContDiff ℝ 1 (P ∘ torusProj) :=
    (((curvatureHeatAction S.bracket).contDiff.comp hF).clm_apply hC).const_smul (2 : ℝ)
  have hN : Differentiable ℝ (N ∘ torusProj) := by
    have heq : N ∘ torusProj = G ∘ torusProj - P ∘ torusProj := by
      funext y
      change N (torusProj y) = N (torusProj y) + P (torusProj y) - P (torusProj y)
      exact (add_sub_cancel_right _ _).symm
    rw [heq]
    exact hG.sub (hP.differentiable one_ne_zero)
  exact covD_add_of_differentiable ρ B hN (hP.differentiable one_ne_zero) j x

private theorem shortTime_forcing_normalized_norm_le {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (w : W) {M R q : ℝ} (hq : 0 ≤ q) (hqR : R * q = 1)
    (hw : ‖w‖ ≤ M * R) : ‖q • w‖ ≤ M := by
  rw [norm_smul, Real.norm_of_nonneg hq]
  exact (mul_le_mul_of_nonneg_left hw hq).trans_eq
    (by rw [mul_left_comm, mul_comm q R, hqR, mul_one])

private theorem exists_shortTime_forcing_pointwise_le (S : YMHSetting n 𝔤 V)
    {M : ℝ} (hM : 1 ≤ M)
    (hActC : ‖(oneFormAct S.bracket).toContinuousBilinearMap‖ ≤ M)
    (hActH : ‖S.ρStar.toContinuousLinearMap‖ ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {κ t s P Q : ℝ}, 0 < t → 1 ≤ P → P ^ 2 ≤ Q →
        Q * t ^ (1 / 2 : ℝ) = 1 → (P * Q) * t ^ ((1 + κ) / 2) = 1 →
        ∀ (B C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V) (x : Torus2),
        ContDiff ℝ (⊤ : ℕ∞) (B s ∘ torusProj) →
        ContDiff ℝ (⊤ : ℕ∞) (C s ∘ torusProj) →
        ContDiff ℝ (⊤ : ℕ∞) (H s ∘ torusProj) →
        Differentiable ℝ ((fun y => deterministicConnectionForce S (B s) (C s) (H s) y +
          curvatureHeatPotential S S.bracket (B s) y (C s y)) ∘ torusProj) →
        ‖B s x‖ ≤ M * P → ‖divFlat (B s) x‖ ≤ M * P ^ 2 →
        (∀ i j, ‖curvature S (B s) x i j‖ ≤ M * P * Q) →
        (∀ i, ‖covD S.bracket (B s) i (fun y => curvature S (B s) y 0 1) x‖ ≤ M * P * Q ^ 2) →
        ‖C s x‖ ≤ M → ‖H s x‖ ≤ M * P →
        (∀ i, ‖covD (oneFormAct S.bracket) (B s) i (C s) x‖ ≤ M * Q) →
        (∀ i, ‖covD (higgsAct S) (B s) i (H s) x‖ ≤ M * (P * Q)) →
        let v := shortTime_systemGradient S κ t B C H s
        let J := max ‖v x‖ (⨆ i : Fin 2, ‖torusPartial i v x‖)
        ‖shortTime_systemGradientForce S κ t B C H s x‖ ≤ K * (P ^ 2 * J + Q ^ 2) := by
  obtain ⟨k, hk, hPoly⟩ := exists_shortTime_forcing_nonlinear_le S
  let N := 4 * M ^ 3
  let K₁ := k * N ^ 3
  let K₂ := 32 * ‖S.bracket.toContinuousBilinearMap‖ * M ^ 2
  have hM₀ := zero_le_one.trans hM
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁, N]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  refine ⟨4 * M ^ 2 + M ^ 3 + 2 * M ^ 5 + 4 * M ^ 3 + (K₁ + K₂), by positivity, ?_⟩
  intro κ t s P Q ht hP hPQ hPC hPH B C H x hB hC hH hG hBt hDiv hF₀ hF₁ hC₀ hH₀ hC₁ hH₁ v J
  let ρC := oneFormAct S.bracket
  let ρH := higgsAct S
  let actC := ρC.toContinuousBilinearMap
  let actH := S.ρStar.toContinuousLinearMap
  let qC := t ^ (1 / 2 : ℝ)
  let qH := t ^ ((1 + κ) / 2)
  let wC := fun j y => (v y j).1
  let wH := fun j y => (v y j).2
  let A := P ^ 2 * J + Q ^ 2
  have hP₀ := zero_le_one.trans hP
  have hP₂ : P ≤ P ^ 2 := by nlinarith [mul_nonneg hP₀ (sub_nonneg.mpr hP)]
  have hP_le_Q := hP₂.trans hPQ
  have hQ₀ := hP₀.trans hP_le_Q
  have hJ : 0 ≤ J := (norm_nonneg (v x)).trans (le_max_left _ _)
  have hA : 0 ≤ A := add_nonneg (mul_nonneg (sq_nonneg P) hJ) (sq_nonneg Q)
  have hqC : 0 ≤ qC := Real.rpow_nonneg ht.le _
  have hqH : 0 ≤ qH := Real.rpow_nonneg ht.le _
  have hρC : (ContinuousLinearMap.coeLM ℝ).comp actC.toLinearMap = ρC := by
    apply LinearMap.ext; intro X; apply LinearMap.ext; intro u; rfl
  have hρH : (ContinuousLinearMap.coeLM ℝ).comp actH.toLinearMap = ρH := by
    apply LinearMap.ext; intro X; apply LinearMap.ext; intro u; rfl
  have hB₁ := hB.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))
  have hB₂ := hB.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))
  have hC₂ := hC.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))
  have hH₂ := hH.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))
  have hCd (j : Fin 2) : ContDiff ℝ 1 (covD ρC (B s) j (C s) ∘ torusProj) :=
    contDiff_covD_comp_torusProj ρC (m := 1) hB₁
      (by simpa only [one_add_one_eq_two] using hC₂) j
  have hHd (j : Fin 2) : ContDiff ℝ 1 (covD ρH (B s) j (H s) ∘ torusProj) :=
    contDiff_covD_comp_torusProj ρH (m := 1) hB₁
      (by simpa only [one_add_one_eq_two] using hH₂) j
  have hv : ContDiff ℝ 1 (v ∘ torusProj) := contDiff_pi.mpr fun j =>
    ((hCd j).const_smul qC).prodMk ((hHd j).const_smul qH)
  have hVC (j : Fin 2) : ‖wC j x‖ ≤ M :=
    shortTime_forcing_normalized_norm_le _ hqC hPC (hC₁ j)
  have hVH (j : Fin 2) : ‖wH j x‖ ≤ M :=
    shortTime_forcing_normalized_norm_le _ hqH hPH (hH₁ j)
  let eval (j : Fin 2) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => OneFormVal 𝔤 × V) j
  have hDC (j i : Fin 2) : ‖torusPartial i (wC j) x‖ ≤ J :=
    shortTime_forcing_projection_le ((ContinuousLinearMap.fst ℝ (OneFormVal 𝔤) V).comp (eval j))
      (fun z => (norm_fst_le (z j)).trans (norm_le_pi_norm z j)) hv x i
  have hDH (j i : Fin 2) : ‖torusPartial i (wH j) x‖ ≤ J :=
    shortTime_forcing_projection_le ((ContinuousLinearMap.snd ℝ (OneFormVal 𝔤) V).comp (eval j))
      (fun z => (norm_snd_le (z j)).trans (norm_le_pi_norm z j)) hv x i
  have hCdd (i j : Fin 2) : ‖covD ρC (B s) i (covD ρC (B s) j (C s)) x‖ ≤
      M ^ 3 * Q * (J + Q) := by
    have h := shortTime_forcing_secondWord_le actC (u := C s)
      hqC hQ₀ hPC hM hP₀ hP_le_Q hJ hActC x i j hBt
    rw [hρC] at h
    exact h (hCd j) (hVC j) (hDC j i)
  have hHdd (i j : Fin 2) : ‖covD ρH (B s) i (covD ρH (B s) j (H s)) x‖ ≤
      M ^ 3 * (P * Q) * (J + Q) := by
    have h := shortTime_forcing_secondWord_le actH (u := H s)
      hqH (mul_nonneg hP₀ hQ₀) hPH hM hP₀ hP_le_Q hJ hActH x i j hBt
    rw [hρH] at h
    exact h (hHd j) (hVH j) (hDH j i)
  have hCjet := shortTime_forcing_jets_le ρC (B s) (C s) x hC₀ hC₁ hCdd
  have hHjet := shortTime_forcing_jets_le ρH (B s) (H s) x hH₀ hH₁ hHdd
  have hM₃ : M ≤ M ^ 3 := by
    simpa only [← pow_succ', mul_one] using
      mul_le_mul_of_nonneg_left (one_le_pow₀ hM : 1 ≤ M ^ 2) hM₀
  have h₂M : 2 * M ≤ N := by dsimp only [N]; linarith
  have hMN : M ≤ N := by linarith
  have hN : 1 ≤ N := hM.trans hMN
  have hPoly' := hPoly (M := N) (P := P) (Q := Q) (J := J) hN hP hPQ hJ hB₁ hC₂ hH₂ x
    (hCjet.1.trans hMN) (hCjet.2.1.trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₂M hQ₀))
    (hCjet.2.2.trans_eq (by dsimp only [N]; ring))
    (hHjet.1.trans (mul_le_mul_of_nonneg_right hMN hP₀))
    (hHjet.2.1.trans (by rw [← mul_assoc, mul_assoc N]; gcongr))
    (hHjet.2.2.trans_eq (by dsimp only [N]; ring))
  let G := fun y => deterministicConnectionForce S (B s) (C s) (H s) y +
    curvatureHeatPotential S S.bracket (B s) y (C s y)
  let F := deterministicHiggsForce S (B s) (C s) (H s)
  have hzC (j : Fin 2) : ‖qC • covD ρC (B s) j G x‖ ≤ (K₁ + K₂) * A := by
    rw [norm_smul, Real.norm_of_nonneg hqC, shortTime_forcing_covD_connection_eq S hB₂
      (hC.of_le (by simp)) x j hG]
    calc
      _ ≤ qC * (K₁ * Q * A + K₂ * (P * Q ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hPoly' j).1 ?_)) hqC
        exact shortTime_forcing_curvature_le S hB hC x j hM₀ hP₀ hQ₀ hC₀ hC₁ (hF₀ 0 1) hF₁
      _ = K₁ * A + K₂ * (P * Q) := by
        rw [show qC * (K₁ * Q * A + K₂ * (P * Q ^ 2)) =
          (Q * qC) * (K₁ * A + K₂ * (P * Q)) by ring, hPC, one_mul]
      _ ≤ K₁ * A + K₂ * A := by
        have hPQ' : P * Q ≤ A :=
          (mul_le_mul_of_nonneg_right hP_le_Q hQ₀).trans_eq (by ring) |>.trans
            (le_add_of_nonneg_left (mul_nonneg (sq_nonneg P) hJ))
        gcongr
      _ = _ := by ring
  have hzH (j : Fin 2) : ‖qH • covD ρH (B s) j F x‖ ≤ (K₁ + K₂) * A := by
    rw [norm_smul, Real.norm_of_nonneg hqH]
    calc
      _ ≤ qH * (K₁ * (P * Q) * A) := mul_le_mul_of_nonneg_left (hPoly' j).2 hqH
      _ = K₁ * A := by
        rw [show qH * (K₁ * (P * Q) * A) = (P * Q * qH) * (K₁ * A) by ring, hPH, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK₂) hA
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro j
  rw [norm_prod_le_iff]
  constructor
  · have h := shortTime_normalizedFlatForce_le actC (B s) wC
      (fun i => curvature S (B s) x j i) (qC • covD ρC (B s) j G x) x j
      hM hActC hP hPQ hJ hBt hDiv (hF₀ j) hVC (hDC j) (hzC j)
    rw [hρC] at h
    exact h
  · have h := shortTime_normalizedFlatForce_le actH (B s) wH
      (fun i => curvature S (B s) x j i) (qH • covD ρH (B s) j F x) x j
      hM hActH hP hPQ hJ hBt hDiv (hF₀ j) hVH (hDH j) (hzH j)
    rw [hρH] at h
    exact h

/-- Internal (L6856–6872, L6890–6921). On each positive half-window the
normalized coupled forcing has drift of order `t ^ (-κ)` and a remainder of order `t⁻¹`. -/
theorem exists_shortTime_systemGradientForce_le
    (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {H : ℝ → Torus2 → V} {H₀ : TestDual V}
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hSol : IsDeterministicSystemSol S T B C H H₀)
    {M : ℝ} (hM : 0 ≤ M)
    (hFirst : ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      ‖C t x‖ ≤ M ∧ t ^ (κ / 2) * ‖H t x‖ ≤ M ∧ ∀ j : Fin 2,
        ‖shortTime_systemGradient S κ t B C H t x j‖ ≤ M) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧
      ∀ t ∈ Ioc 0 T, ∀ s ∈ Icc (t / 2) t, ∀ x,
        let v := shortTime_systemGradient S κ t B C H s
        ‖shortTime_systemGradientForce S κ t B C H s x‖ ≤
          D * t ^ (-κ) * max ‖v x‖ (⨆ i : Fin 2, ‖torusPartial i v x‖) + A / t := by
  obtain ⟨L, hL, hBg⟩ := exists_shortTime_backgroundProfiles S hκ hT hB
  let actC := (oneFormAct S.bracket).toContinuousBilinearMap
  let actH := S.ρStar.toContinuousLinearMap
  let N := 1 + 4 * (L + M) + ‖actC‖ + ‖actH‖
  have hNC : 0 ≤ ‖actC‖ := ContinuousLinearMap.opNorm_nonneg actC
  have hNH : 0 ≤ ‖actH‖ := norm_nonneg actH
  have hN : 1 ≤ N := by dsimp only [N]; linarith
  have hL₄ : 4 * L ≤ N := by dsimp only [N]; linarith
  have hM₄ : 4 * M ≤ N := by dsimp only [N]; linarith
  have hActC : ‖actC‖ ≤ N := by dsimp only [N]; linarith
  have hActH : ‖actH‖ ≤ N := by dsimp only [N]; linarith
  obtain ⟨K, hK, hPt⟩ := exists_shortTime_forcing_pointwise_le S hN hActC hActH
  refine ⟨K, K, hK, hK, ?_⟩
  intro t ht s hs x v
  have ht₁ := ht.2.trans hT₁
  have hsT : s ∈ Ioc 0 T := ⟨(half_pos ht.1).trans_le hs.1, hs.2.trans ht.2⟩
  let P := t ^ (-(κ / 2))
  let Q := t ^ (-(1 / 2 : ℝ))
  have hP : 1 ≤ P := by
    change 1 ≤ t ^ (-(κ / 2))
    rw [← Real.rpow_zero t]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ (by linarith)
  have hP₂ : P ^ 2 = t ^ (-κ) := by
    dsimp only [P]
    rw [pow_two, ← Real.rpow_add ht.1, show -(κ / 2) + -(κ / 2) = -κ by ring]
  have hPQ : P ^ 2 ≤ Q := by
    rw [hP₂]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ (by linarith)
  have hQ₂ : Q ^ 2 = t ^ (-(1 : ℝ)) := by
    dsimp only [Q]
    rw [pow_two, ← Real.rpow_add ht.1]
    norm_num
  have hPQ' : P * Q = t ^ (-((1 + κ) / 2)) := by
    dsimp only [P, Q]
    rw [← Real.rpow_add ht.1, show -(κ / 2) + -(1 / 2) = -((1 + κ) / 2) by ring]
  have hPQ₂ : P * Q ^ 2 = t ^ (-(1 + κ / 2)) := by
    rw [hQ₂]
    dsimp only [P]
    rw [← Real.rpow_add ht.1, show -(κ / 2) + -1 = -(1 + κ / 2) by ring]
  have hPC : Q * t ^ (1 / 2 : ℝ) = 1 := by
    dsimp only [Q]
    rw [← Real.rpow_add ht.1, neg_add_cancel, Real.rpow_zero]
  have hPH : (P * Q) * t ^ ((1 + κ) / 2) = 1 := by
    rw [hPQ', ← Real.rpow_add ht.1, neg_add_cancel, Real.rpow_zero]
  have hRaw {d y M' : ℝ} (hd₀ : 0 ≤ d) (hd₂ : d ≤ 2) (hM' : 0 ≤ M')
      (hMN : 4 * M' ≤ N) (hy : s ^ d * y ≤ M') : y ≤ N * t ^ (-d) :=
    (shortTime_le_terminal_inverseScale ht.1 hs hd₀ hd₂ hM' hy).trans
      (mul_le_mul_of_nonneg_right hMN (Real.rpow_nonneg ht.1.le _))
  obtain ⟨hBs, hDiv, hF₀, hF₁⟩ := hBg s hsT x
  obtain ⟨hC₀, hH₀, hFirstₛ⟩ := hFirst s hsT x
  have hC₁ (j : Fin 2) :
      s ^ (1 / 2 : ℝ) * ‖covD (oneFormAct S.bracket) (B s) j (C s) x‖ ≤ M := by
    simpa only [shortTime_systemGradient, norm_smul, Real.norm_of_nonneg
      (Real.rpow_nonneg hsT.1.le _)] using (norm_fst_le _).trans (hFirstₛ j)
  have hH₁ (j : Fin 2) :
      s ^ ((1 + κ) / 2) * ‖covD (higgsAct S) (B s) j (H s) x‖ ≤ M := by
    simpa only [shortTime_systemGradient, norm_smul, Real.norm_of_nonneg
      (Real.rpow_nonneg hsT.1.le _)] using (norm_snd_le _).trans (hFirstₛ j)
  have hBg₀ : ‖B s x‖ ≤ N * P := hRaw (by linarith) (by linarith) hL hL₄ hBs
  have hBg₁ : ‖divFlat (B s) x‖ ≤ N * P ^ 2 := by
    rw [hP₂]
    exact hRaw hκ.le (by linarith) hL hL₄ hDiv
  have hCurv₀ (i j : Fin 2) : ‖curvature S (B s) x i j‖ ≤ N * P * Q := by
    rw [mul_assoc, hPQ']
    exact hRaw (by linarith) (by linarith) hL hL₄ (hF₀ i j)
  have hCurv₁ (i : Fin 2) :
      ‖covD S.bracket (B s) i (fun y => curvature S (B s) y 0 1) x‖ ≤ N * P * Q ^ 2 := by
    rw [mul_assoc, hPQ₂]
    exact hRaw (by linarith) (by linarith) hL hL₄ (hF₁ i)
  have hCs₀ : ‖C s x‖ ≤ N := hC₀.trans (by linarith)
  have hHs₀ : ‖H s x‖ ≤ N * P := hRaw (by linarith) (by linarith) hM hM₄ hH₀
  have hCs₁ (j : Fin 2) : ‖covD (oneFormAct S.bracket) (B s) j (C s) x‖ ≤ N * Q :=
    hRaw (by norm_num) (by norm_num) hM hM₄ (hC₁ j)
  have hHs₁ (j : Fin 2) : ‖covD (higgsAct S) (B s) j (H s) x‖ ≤ N * (P * Q) := by
    rw [hPQ']
    exact hRaw (by linarith) (by linarith) hM hM₄ (hH₁ j)
  have hFlow := hB.1.2.1
  let G (r : ℝ) (y : Torus2) := deterministicConnectionForce S (B r) (C r) (H r) y +
    curvatureHeatPotential S S.bracket (B r) y (C r y)
  have hG := (shortTime_covariantSystem_slab S (half_pos ht.1) (half_lt_self ht.1)
    ht.2 hFlow hSol).1
  have hGd := (contDiff_torusLift_slice (f := G)
    (hG.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))) hs).differentiable one_ne_zero
  have hBound := hPt (κ := κ) (s := s) ht.1 hP hPQ hPC hPH B C H x
    (contDiff_torusLift_slice hFlow.1 hsT)
    (contDiff_torusLift_slice hSol.2.1.1 hsT) (contDiff_torusLift_slice hSol.2.2.1.1 hsT)
    hGd hBg₀ hBg₁ hCurv₀ hCurv₁ hCs₀ hHs₀ hCs₁ hHs₁
  refine hBound.trans_eq ?_
  rw [hP₂, hQ₂, Real.rpow_neg ht.1.le (1 : ℝ), Real.rpow_one]
  ring

/-- Internal (L6921). The two fixed-point corrections have finite deterministic
continuity norms on a common short positive prefix. -/
theorem exists_shortTime_deterministicFiniteJets (S : YMHSetting n 𝔤 V)
    {κ U b : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {L Lreg : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hU : 0 < U) (hU₁ : U ≤ 1)
    (hB : IsDeterministicBackground S κ U B₀ B)
    (hL : IsCovHeatPropagation (higgsAct S) κ U B Hrough₀ L)
    (hLreg : IsCovHeatPropagation (higgsAct S) κ U B (H₀ - Hrough₀) Lreg)
    (hLfin : deterministicContinuityNorm (higgsAct S) B U κ L < ⊤)
    (hLregfin : deterministicContinuityNorm (higgsAct S) B U κ Lreg < ⊤)
    (f : C(Icc 0 U, C(Torus2, OneFormVal 𝔤))) (g : C(Icc 0 U, C(Torus2, V)))
    (hFirst : ∀ t ∈ Ioc 0 U,
      ‖(roughJetWeight 0 t (roughFlatJetDuhamel hU.le b f t),
        roughJetWeight (κ / 2) t (roughFlatJetDuhamel hU.le b g t))‖ ≤ 1)
    (hSol :
      let C (t : ℝ) : Torus2 → OneFormVal 𝔤 := (roughFlatJetDuhamel hU.le b f t).1.1
      let R (t : ℝ) : Torus2 → V := (roughFlatJetDuhamel hU.le b g t).1.1
      IsDeterministicSystemSol S U B C (L + Lreg + R) H₀) :
    let C (t : ℝ) : Torus2 → OneFormVal 𝔤 := (roughFlatJetDuhamel hU.le b f t).1.1
    let R (t : ℝ) : Torus2 → V := (roughFlatJetDuhamel hU.le b g t).1.1
    ∃ W ∈ Ioc 0 U,
      deterministicContinuityNorm (oneFormAct S.bracket) B W 0 C < ⊤ ∧
      deterministicContinuityNorm (higgsAct S) B W κ (L + Lreg + R) < ⊤ := by
  intro C R
  let JC := fun t => roughFlatJetDuhamel hU.le b f t
  let JR := fun t => roughFlatJetDuhamel hU.le b g t
  obtain ⟨M, hM, hFirst'⟩ :=
    exists_shortTime_systemGradient_first_le S hκ hκ' hU hU₁ hB hL hLreg hLfin hLregfin JC JR hFirst
  obtain ⟨A, D, hA, hD, hForce⟩ :=
    exists_shortTime_systemGradientForce_le S hκ hκ' hU hU₁ hB hSol hM hFirst'
  exact exists_shortTime_finiteJets_of_systemGradientForce S hκ hκ' hU hU₁
    hB hSol hM hA hD hFirst' hForce

/-- OPTIONAL simplification of `exists_deterministicSystemSol_short_of_linearHiggs`. The
provider consumes only finite continuity norms on the short prefix (`hstart` of
`exists_deterministicSystemSol_of_prefix_jet_bound`); the little Hölder trace is obtained for
the final branch from `exists_deterministicForcedHiggs_uniformDecay_of_weakZero`. The rate
clause of the draft is true but not consumed. -/
theorem exists_deterministicSystemSol_short_of_linearHiggs_finite (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {L Lreg : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hL : IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L)
    (hLreg : IsCovHeatPropagation (higgsAct S) κ T B (H₀ - Hrough₀) Lreg)
    (hLfin : deterministicContinuityNorm (higgsAct S) B T κ L < ⊤)
    (hLregfin : deterministicContinuityNorm (higgsAct S) B T κ Lreg < ⊤) :
    ∃ U ∈ Ioc 0 T, ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
      IsDeterministicSystemSol S U B C H H₀ ∧ C 0 = 0 ∧
      deterministicContinuityNorm (oneFormAct S.bracket) B U 0 C < ⊤ ∧
      deterministicContinuityNorm (higgsAct S) B U κ H < ⊤ := by
  obtain ⟨b, hb, U, f, g, hC, hR, hFirst⟩ :=
    exists_shortTime_deterministicFlatCorrections S hκ hκ' hT hT₁ hB hL hLreg hLfin hLregfin
  let C (t : ℝ) : Torus2 → OneFormVal 𝔤 := (roughFlatJetDuhamel U.2.1.le b f t).1.1
  let R (t : ℝ) : Torus2 → V := (roughFlatJetDuhamel U.2.1.le b g t).1.1
  have hU₁ := U.2.2.trans hT₁
  have hTC := roughFlatJetDuhamel_shortTime_zeroTraces U.2.1.le hU₁ hb.2 f
  have hTR := roughFlatJetDuhamel_shortTime_zeroTraces U.2.1.le hU₁ hb.2 g
  have hBU := isDeterministicBackground_mono_horizon hB U.2.1 U.2.2
  have hLU := isCovHeatPropagation_mono_horizon U.2.1 U.2.2 hL
  have hLregU := isCovHeatPropagation_mono_horizon U.2.1 U.2.2 hLreg
  have hLC := (deterministicContinuityNorm_mono_horizon (higgsAct S) B κ L U.2.2).trans_lt hLfin
  have hLregC :=
    (deterministicContinuityNorm_mono_horizon (higgsAct S) B κ Lreg U.2.2).trans_lt hLregfin
  have hSol : IsDeterministicSystemSol S U B C (L + Lreg + R) H₀ :=
    isDeterministicSystemSol_shortTime_of_flat S hκ (by linarith) U.2.1 hBU.1.2.1
      hLU hLregU hC hR hTC.2.1 hTR.2.2
  obtain ⟨W, hW, hWC, hWH⟩ :=
    exists_shortTime_deterministicFiniteJets S hκ hκ' U.2.1 hU₁ hBU hLU hLregU hLC hLregC
      f g hFirst hSol
  exact ⟨W, ⟨hW.1, hW.2.trans U.2.2⟩, C, L + Lreg + R,
    isDeterministicSystemSol_mono_horizon hSol hW.1 hW.2, hTC.1, hWC, hWH⟩

end YangMillsGlobal.Proofs

end
