/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelCovariantRowBounds
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.FlowCalculus

/-! # Uniform terminal variation of the restart kernel

At a fixed regulator scale, the flat heat mass transports the operator bounds
from a compact positive-gap slab to source times arbitrarily close to zero.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace YangMillsGlobal

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private abbrev KernelCoordinates := ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)

private theorem exists_terminal_bounds_on_positive_slab
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : ℝ → (Torus2 → E) → Torus2 → E} {T m δ : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : IsFundamentalSolOn A T K) (hm : 0 < m) (hδ : 0 < δ) :
    ∃ C D : ℝ≥0,
      (∀ s b, m ≤ s → s + δ ≤ b → b ≤ T → ∀ y x, ‖K s y b x‖ ≤ (C : ℝ)) ∧
      ∀ s b b', m ≤ s → s + δ ≤ b → s + δ ≤ b' → b ≤ T → b' ≤ T → ∀ y x,
        ‖K s y b x - K s y b' x‖ ≤ (D : ℝ) * |b - b'| := by
  let cell : Set (Fin 2 → ℝ) := Icc 0 (fun _ => 2 * Real.pi)
  let lag : KernelCoordinates →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp
      ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _).comp (ContinuousLinearMap.snd ℝ ℝ _)) -
      ContinuousLinearMap.fst ℝ ℝ _
  let slab : Set KernelCoordinates :=
    (Icc m T ×ˢ (cell ×ˢ (Icc m T ×ˢ cell))) ∩ lag ⁻¹' Ici δ
  let f (z : KernelCoordinates) := K z.1 (torusProj z.2.1) z.2.2.1 (torusProj z.2.2.2)
  have hc : IsCompact slab :=
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).inter_right
      (isClosed_Ici.preimage lag.continuous)
  have hconv : Convex ℝ slab :=
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))).inter
      ((convex_Ici δ).linear_preimage lag.toLinearMap)
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f slab := by
    refine hK.1.mono fun z hz => ⟨hm.trans_le hz.1.1.1, ?_, hz.1.2.2.1.2⟩
    have hlag : δ ≤ z.2.2.1 - z.1 := hz.2
    exact sub_pos.mp (hδ.trans_le hlag)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨D, hD⟩ := hf.exists_lipschitzOnWith (by simp) hconv hc
  let lift (y : Torus2) (j : Fin 2) : ℝ := AddCircle.equivIco (2 * Real.pi) 0 (y j)
  have hlift (y : Torus2) : lift y ∈ cell := by
    refine ⟨fun j => (AddCircle.equivIco _ _ (y j)).2.1, fun j => ?_⟩
    have h : lift y j < (0 : ℝ) + 2 * Real.pi := (AddCircle.equivIco _ _ (y j)).2.2
    simpa only [zero_add] using h.le
  have hproj (y : Torus2) : torusProj (lift y) = y := funext fun _ => AddCircle.coe_equivIco
  let point (s b : ℝ) (y x : Torus2) : KernelCoordinates := (s, lift y, b, lift x)
  have hpoint (s b : ℝ) (hs : m ≤ s) (hsb : s + δ ≤ b) (hb : b ≤ T) (y x : Torus2) :
      point s b y x ∈ slab := by
    refine ⟨⟨⟨hs, by linarith only [hsb, hb, hδ]⟩, hlift y,
      ⟨by linarith only [hs, hsb, hδ], hb⟩, hlift x⟩, ?_⟩
    change δ ≤ b - s
    linarith only [hsb]
  have hrepr (s b : ℝ) (y x : Torus2) : f (point s b y x) = K s y b x := by
    simp only [f, point, hproj]
  refine ⟨C.toNNReal, D, ?_, ?_⟩
  · intro s b hs hsb hb y x
    rw [← hrepr]
    exact (hC _ (hpoint _ _ hs hsb hb _ _)).trans (Real.le_coe_toNNReal _)
  · intro s b b' hs hsb hsb' hb hb' y x
    have h := hD.dist_le_mul (point s b y x) (hpoint _ _ hs hsb hb _ _)
      (point s b' y x) (hpoint _ _ hs hsb' hb' _ _)
    have hd : dist (point s b y x) (point s b' y x) = |b - b'| := by
      simp [point, Prod.dist_eq, Real.dist_eq]
    rw [hd] at h
    simpa only [dist_eq_norm, hrepr, Real.norm_eq_abs] using h

private theorem norm_integral_comp_le_of_heat_mass
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A B : Torus2 → E →L[ℝ] E} {r C G : ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) (y : Torus2)
    (hA : ∀ z, ‖A z‖ ≤ C) (hB : ∀ z, ‖B z‖ ≤ G * torusHeatKernel r (z - y)) :
    ‖∫ z, (A z).comp (B z)‖ ≤ C * G := by
  have hheat : Continuous (fun z => torusHeatKernel r (z - y)) :=
    (continuous_torusHeatKernel hr).comp (continuous_id.sub continuous_const)
  have hI : Integrable (fun z => (C * G) * torusHeatKernel r (z - y)) volume :=
    (hheat.const_mul (C * G)).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ z, (C * G) * torusHeatKernel r (z - y) := by
      apply norm_integral_le_of_norm_le hI
      exact Filter.Eventually.of_forall fun z => calc
        ‖(A z).comp (B z)‖ ≤ ‖A z‖ * ‖B z‖ := (A z).opNorm_comp_le (B z)
        _ ≤ C * (G * torusHeatKernel r (z - y)) :=
          mul_le_mul (hA z) (hB z) (norm_nonneg _) hC
        _ = _ := by rw [mul_assoc]
    _ = C * G := by
      rw [integral_const_mul, integral_sub_right_eq_self (torusHeatKernel r) y,
        integral_torusHeatKernel hr, mul_one]

private theorem exists_terminal_bounds_of_kernel_composition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : ℝ → (Torus2 → E) → Torus2 → E} {T δ : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hK : IsFundamentalSolOn A T K) (hδ : 0 < δ)
    (G : ℝ≥0) (henv : ∀ s m, 0 < s → s < m → m ≤ T → ∀ y z,
      ‖K s y m z‖ ≤ (G : ℝ) * torusHeatKernel (m - s) (z - y))
    (hcomp : ∀ s m b, 0 < s → s < m → m < b → b ≤ T → ∀ y x,
      K s y b x = ∫ z, (K m z b x).comp (K s y m z)) :
    ∃ C D : ℝ≥0,
      (∀ s b, 0 < s → s + δ ≤ b → b ≤ T → ∀ y x, ‖K s y b x‖ ≤ (C : ℝ)) ∧
      ∀ s b b', 0 < s → s + δ ≤ b → s + δ ≤ b' → b ≤ T → b' ≤ T → ∀ y x,
        ‖K s y b x - K s y b' x‖ ≤ (D : ℝ) * |b - b'| := by
  let m := δ / 4
  have hm : 0 < m := by dsimp only [m]; positivity
  obtain ⟨C, D, hC, hD⟩ :=
    exists_terminal_bounds_on_positive_slab hK hm (show 0 < δ / 2 by positivity)
  let M : ℝ≥0 := max 1 G
  have hCM (a : ℝ≥0) : (a : ℝ) ≤ ((a * M : ℝ≥0) : ℝ) := by
    have hM : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_left (1 : ℝ≥0) G)
    exact le_mul_of_one_le_right a.coe_nonneg hM
  have hGM : (G : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_right (1 : ℝ≥0) G)
  have hgap (s b : ℝ) (hs : 0 < s) (hsb : s + δ ≤ b) : m + δ / 2 ≤ b := by
    dsimp only [m]
    linarith only [hδ, hs, hsb]
  refine ⟨C * M, D * M, ?_, ?_⟩
  · intro s b hs hsb hb y x
    by_cases hsm : m ≤ s
    · exact (hC s b hsm (by linarith only [hδ, hsb]) hb y x).trans (hCM C)
    · have hmb : m < b := lt_of_lt_of_le (lt_add_of_pos_right _ (half_pos hδ)) (hgap s b hs hsb)
      rw [hcomp s m b hs (lt_of_not_ge hsm) hmb hb y x]
      exact (norm_integral_comp_le_of_heat_mass (sub_pos.mpr (lt_of_not_ge hsm))
        C.coe_nonneg y (fun z => hC m b le_rfl (hgap s b hs hsb) hb z x)
        (henv s m hs (lt_of_not_ge hsm) (hmb.le.trans hb) y)).trans
          (mul_le_mul_of_nonneg_left hGM C.coe_nonneg)
  · intro s b b' hs hsb hsb' hb hb' y x
    by_cases hsm : m ≤ s
    · exact (hD s b b' hsm (by linarith only [hδ, hsb])
        (by linarith only [hδ, hsb']) hb hb' y x).trans
          (mul_le_mul_of_nonneg_right (hCM D) (abs_nonneg _))
    have hsm' : s < m := lt_of_not_ge hsm
    have hmb : m < b := lt_of_lt_of_le (lt_add_of_pos_right _ (half_pos hδ)) (hgap s b hs hsb)
    have hmb' : m < b' := lt_of_lt_of_le (lt_add_of_pos_right _ (half_pos hδ)) (hgap s b' hs hsb')
    have hcol : Continuous (fun z => K s y m z) :=
      (Proofs.continuous_fundamentalSol_spatial_pair_lp hK hs hsm' (hmb.le.trans hb)).comp
        (continuous_const.prodMk continuous_id)
    have hrow (t : ℝ) (hmt : m < t) (ht : t ≤ T) : Continuous (fun z => K m z t x) :=
      (Proofs.continuous_fundamentalSol_spatial_pair_lp hK hm hmt ht).comp
        (continuous_id.prodMk continuous_const)
    have hI (t : ℝ) (hmt : m < t) (ht : t ≤ T) :
        Integrable (fun z => (K m z t x).comp (K s y m z)) volume :=
      ((hrow t hmt ht).clm_comp hcol).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hcomp s m b hs hsm' hmb hb y x, hcomp s m b' hs hsm' hmb' hb' y x,
      ← integral_sub (hI b hmb hb) (hI b' hmb' hb')]
    simp_rw [← ContinuousLinearMap.sub_comp]
    calc
      _ ≤ ((D : ℝ) * |b - b'|) * (G : ℝ) :=
        norm_integral_comp_le_of_heat_mass (sub_pos.mpr hsm')
          (mul_nonneg D.coe_nonneg (abs_nonneg _)) y
          (fun z => hD m b b' le_rfl (hgap s b hs hsb) (hgap s b' hs hsb') hb hb' z x)
          (henv s m hs hsm' (hmb.le.trans hb) y)
      _ ≤ _ := by
        push_cast
        rw [mul_right_comm (D : ℝ) |b - b'|]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGM D.coe_nonneg) (abs_nonneg _)

private theorem exists_zeroExtended_regularized_terminal_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (C D : ℝ≥0)
    (hC : ∀ s b, 0 < s → s + ε ^ 2 ≤ b → b ≤ T → ∀ y x, ‖K s y b x‖ ≤ (C : ℝ))
    (hD : ∀ s b b', 0 < s → s + ε ^ 2 ≤ b → s + ε ^ 2 ≤ b' → b ≤ T → b' ≤ T → ∀ y x,
      ‖K s y b x - K s y b' x‖ ≤ (D : ℝ) * |b - b'|) :
    let R (s : ℝ) (x y : Torus2) (b : ℝ) :=
      if s < b then regularizedCovariantHeatKernel K ρ ε b x s y else 0
    ∃ C' D' : ℝ≥0,
      (∀ s, 0 < s → ∀ b ∈ Icc 0 T, ∀ x y, ‖R s x y b‖ ≤ (C' : ℝ)) ∧
      ∀ s, 0 < s → ∀ x y, LipschitzOnWith D' (R s x y) (Icc 0 T) := by
  intro R
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_deriv_rhoEps_joint
    (ε₁ := ε) (a := 0) (b := T) hρ hε
  let w := deriv (rhoEps ρ ε)
  have hε₂ : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hwε : w (ε ^ 2) = 0 :=
    deriv_rhoEps_eq_zero_of_mem_Icc hρ hε ⟨hε₂.le, le_rfl⟩
  have hw (a a' : ℝ) (ha : a ∈ Icc 0 T) (ha' : a' ∈ Icc 0 T) :
      |w a - w a'| ≤ (L : ℝ) * |a - a'| := by
    have h := hL.dist_le_mul (ε, a) ⟨⟨le_rfl, le_rfl⟩, ha⟩
      (ε, a') ⟨⟨le_rfl, le_rfl⟩, ha'⟩
    simpa only [w, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg (a - a'))]
      using h
  have hsize (a : ℝ) (ha : ε ^ 2 ≤ a) (haT : a ≤ T) : |w a| ≤ (L : ℝ) * T := by
    have h := hw a (ε ^ 2) ⟨hε₂.le.trans ha, haT⟩ ⟨hε₂.le, ha.trans haT⟩
    rw [hwε, sub_zero, abs_of_nonneg (sub_nonneg.mpr ha)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hε₂, haT]) L.coe_nonneg)
  have hzero (s b : ℝ) (x y : Torus2) (hb : b - s ≤ ε ^ 2) : R s x y b = 0 := by
    by_cases hsb : s < b
    · simp only [R, ite_eq_left hsb, regularizedCovariantHeatKernel,
        deriv_rhoEps_eq_zero_of_mem_Icc hρ hε ⟨sub_nonneg.mpr hsb.le, hb⟩, zero_smul]
    · exact ite_eq_right hsb
  have hformula (s b : ℝ) (x y : Torus2) (hb : ε ^ 2 < b - s) :
      R s x y b = w (b - s) • K s y b x := by
    have hsb := sub_pos.mp (hε₂.trans hb)
    simp only [R, ite_eq_left hsb, w, regularizedCovariantHeatKernel]
  let A : ℝ≥0 := L * T.toNNReal
  have hA : (A : ℝ) = (L : ℝ) * T := by
    simp only [A, NNReal.coe_mul, Real.coe_toNNReal T hT.le]
  refine ⟨A * C, L * C + A * D, ?_, ?_⟩
  · intro s hs b hb x y
    by_cases hlag : ε ^ 2 < b - s
    · rw [hformula s b x y hlag, norm_smul, Real.norm_eq_abs, NNReal.coe_mul]
      exact mul_le_mul ((hsize (b - s) hlag.le (by linarith only [hs, hb.2])).trans_eq hA.symm)
        (hC s b hs (by linarith only [hlag]) hb.2 y x) (norm_nonneg _) A.coe_nonneg
    · rw [hzero s b x y (le_of_not_gt hlag), norm_zero]
      exact (A * C).coe_nonneg
  have hordered (s : ℝ) (hs : 0 < s) (x y : Torus2) (b b' : ℝ)
      (hb : b ∈ Icc 0 T) (hb' : b' ∈ Icc 0 T) (hbb' : b' ≤ b) :
      ‖R s x y b - R s x y b'‖ ≤ ((L * C + A * D : ℝ≥0) : ℝ) * |b - b'| := by
    by_cases hlag : ε ^ 2 < b - s
    · have hsB : s + ε ^ 2 ≤ b := by linarith only [hlag]
      have hlagT : b - s ≤ T := by linarith only [hs, hb.2]
      have hK := hC s b hs hsB hb.2 y x
      rw [hformula s b x y hlag]
      by_cases hlag' : ε ^ 2 < b' - s
      · have hsB' : s + ε ^ 2 ≤ b' := by linarith only [hlag']
        have hlagT' : b' - s ≤ T := by linarith only [hs, hb'.2]
        have hwB := hw (b - s) (b' - s) ⟨hε₂.le.trans hlag.le, hlagT⟩
          ⟨hε₂.le.trans hlag'.le, hlagT'⟩
        rw [sub_sub_sub_cancel_right] at hwB
        have hsplit :
            w (b - s) • K s y b x - w (b' - s) • K s y b' x =
            (w (b - s) - w (b' - s)) • K s y b x +
              w (b' - s) • (K s y b x - K s y b' x) := by
          rw [sub_smul, smul_sub]
          abel
        rw [hformula s b' x y hlag', hsplit]
        calc
          _ ≤ ‖(w (b - s) - w (b' - s)) • K s y b x‖ +
                ‖w (b' - s) • (K s y b x - K s y b' x)‖ := norm_add_le _ _
          _ ≤ ((L : ℝ) * |b - b'|) * (C : ℝ) + (A : ℝ) * ((D : ℝ) * |b - b'|) := by
            simp only [norm_smul, Real.norm_eq_abs]
            exact add_le_add
              (mul_le_mul hwB hK (norm_nonneg _) (mul_nonneg L.coe_nonneg (abs_nonneg _)))
              (mul_le_mul ((hsize (b' - s) hlag'.le hlagT').trans_eq hA.symm)
                (hD s b b' hs hsB hsB' hb.2 hb'.2 y x) (norm_nonneg _) A.coe_nonneg)
          _ = _ := by push_cast; ring
      · have hwB := hw (b - s) (ε ^ 2) ⟨hε₂.le.trans hlag.le, hlagT⟩
          ⟨hε₂.le, hlag.le.trans hlagT⟩
        have hd : |b - s - ε ^ 2| ≤ |b - b'| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hlag.le), abs_of_nonneg (sub_nonneg.mpr hbb')]
          linarith only [le_of_not_gt hlag']
        rw [hwε, sub_zero] at hwB
        rw [hzero s b' x y (le_of_not_gt hlag'), sub_zero, norm_smul, Real.norm_eq_abs]
        calc
          _ ≤ ((L : ℝ) * |b - b'|) * (C : ℝ) :=
            mul_le_mul (hwB.trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)) hK
              (norm_nonneg _) (mul_nonneg L.coe_nonneg (abs_nonneg _))
          _ ≤ _ := by
            push_cast
            have hnonneg := mul_nonneg (mul_nonneg A.coe_nonneg D.coe_nonneg) (abs_nonneg (b - b'))
            nlinarith only [hnonneg]
    · rw [hzero s b x y (le_of_not_gt hlag),
        hzero s b' x y (by linarith only [le_of_not_gt hlag, hbb']), sub_self, norm_zero]
      exact mul_nonneg (L * C + A * D).coe_nonneg (abs_nonneg _)
  intro s hs x y
  refine LipschitzOnWith.of_dist_le_mul fun b hb b' hb' => ?_
  rw [dist_eq_norm, Real.dist_eq]
  rcases le_total b' b with h | h
  · exact hordered s hs x y b b' hb hb' h
  · rw [norm_sub_rev, abs_sub_comm]
    exact hordered s hs x y b' b hb' hb h

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The actual regulated curvature kernel, extended by zero at and past the
terminal time, has uniform size and terminal-time Lipschitz constants for
every positive source time on a fixed smooth Yang–Mills background. -/
theorem exists_regularizedCovariantHeatKernel_restart_terminal_bounds
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε : ℝ} (hε : 0 < ε) :
    let R (s : ℝ) (x y : Torus2) (b : ℝ) :=
      if s < b then regularizedCovariantHeatKernel q ρ ε b x s y else 0
    ∃ C D : ℝ≥0,
      (∀ s, 0 < s → ∀ b ∈ Icc 0 T, ∀ x y, ‖R s x y b‖ ≤ (C : ℝ)) ∧
      ∀ s, 0 < s → ∀ x y, LipschitzOnWith D (R s x y) (Icc 0 T) := by
  let F (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  have hLift : Continuous (fun p : Icc 0 T × Torus2 => curvature S (B p.1) p.2 0 1) :=
    continuous_torusLift_slab (f := fun r z => curvature S (B r) z 0 1)
      (contDiffOn_curvature S hT (m := 0) (hB.1.of_le (by simp))).continuousOn
  let curv : C(Icc 0 T × Torus2, 𝔤) := ⟨_, hLift⟩
  have hFcont : ContinuousOn F (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert curv.curry.continuous.norm using 1
    funext t
    exact (ContinuousMap.norm_eq_iSup_norm (curv.curry t)).symm
  have hF : IntervalIntegrable F volume 0 T :=
    hFcont.intervalIntegrable_of_Icc hT.le
  let G : ℝ≥0 := ⟨Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * ∫ r in 0..T, F r),
    (Real.exp_pos _).le⟩
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (fun _ h => ⟨Ioc_subset_Icc_self h.1, h.2⟩),
      fun t ht x => hB.2 t (interior_mono Ioc_subset_Icc_self ht) x⟩
  have henv (s m : ℝ) (hs : 0 < s) (hsm : s < m) (hm : m ≤ T) (y z : Torus2) :
      ‖q s y m z‖ ≤ (G : ℝ) * torusHeatKernel (m - s) (z - y) := by
    refine (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel
      S hB' hq hs hsm hm y z).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (torusHeatKernel_pos (sub_pos.mpr hsm) _).le
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact intervalIntegral.integral_mono_interval hs.le hsm.le hm
      (Filter.Eventually.of_forall fun r => Real.iSup_nonneg fun _ => norm_nonneg _) hF
  obtain ⟨C, D, hC, hD⟩ := exists_terminal_bounds_of_kernel_composition hq (sq_pos_of_pos hε)
    G henv (fun _ _ _ hs hsm hmb hb y x =>
      Proofs.isCovHeatKernelCurv_bracket_comp S hB' hq hs hsm hmb hb y x)
  exact exists_zeroExtended_regularized_terminal_bounds q hρ hε hT C D hC hD

end YangMillsGlobal

end
