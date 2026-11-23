module

public import YangMillsGlobal.Frozen.Initial.CovDOneForm
public import YangMillsGlobal.Frozen.Initial.CovHolderNormOf
public import YangMillsGlobal.Heat.HigherCurvatureKernelGradients

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! # Weighted linear jets for the prescribed rough Yang–Mills flow -/

@[expose] public section

open Set
open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The order-two weighted quantity of the selected linear evolution. The
second-order term sums the spatial suprema over both derivative directions. -/
noncomputable def covariantHeatJetOrderTwoNormOf (S : YMHSetting n 𝔤 V)
    (α T : ℝ) (B v : ℝ → Torus2 → OneFormVal 𝔤) : ℝ≥0∞ :=
  max (covHolderNormOf (fun s i => covDOneForm S.bracket (B s) i) α T v)
    (⨆ s ∈ Ioc 0 T, ENNReal.ofReal (min (s ^ ((-α + 2) / 2)) 1) *
      ∑ i : Fin 2, ∑ j : Fin 2,
        ⨆ x : Torus2, ‖covDOneForm S.bracket (B s) i
          (covDOneForm S.bracket (B s) j (v s)) x‖ₑ)

private theorem norm_covariantGradientOneForm_le_sum (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    ‖covariantGradientOneForm S.bracket B u x‖ ≤
      ∑ j : Fin 2, ‖covDOneForm S.bracket B j u x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mp ?_
  calc
    _ = ∑ j : Fin 2, ‖covDOneForm S.bracket B j u x‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)

private theorem norm_covariantHessianOneForm_le_sum (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    ‖covariantHessianOneForm S.bracket B u x‖ ≤
      ∑ k : Fin 2, ∑ j : Fin 2, ‖covDOneForm S.bracket B k
        (covDOneForm S.bracket B j u) x‖ := by
  let H (k j : Fin 2) := covDOneForm S.bracket B k (covDOneForm S.bracket B j u) x
  have h (k : Fin 2) : 0 ≤ ∑ j : Fin 2, ‖H k j‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun k _ => h k)).mp ?_
  calc
    _ = ∑ k : Fin 2, ∑ j : Fin 2, ‖H k j‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2]
      let f (i j k : Fin 2) := ‖covariantHessianOneForm S.bracket B u x i j k‖ ^ 2
      change (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k
      calc
        _ = ∑ j, ∑ i, ∑ k, f i j k := Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ i, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ ∑ k : Fin 2, (∑ j : Fin 2, ‖H k j‖) ^ 2 :=
      Finset.sum_le_sum fun _ _ => Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => h k

/-- On a horizon at most one, the order-two Hölder bound controls the
packed value, gradient, and Hessian used in the first-exit argument. -/
theorem weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le
    (S : YMHSetting n 𝔤 V) {κ T K : ℝ} (hκ : 0 ≤ κ) (hT : T ≤ 1) (hK : 0 ≤ K)
    {B v : ℝ → Torus2 → OneFormVal 𝔤}
    (hNorm : covariantHeatJetOrderTwoNormOf S (-κ) T B v ≤ ENNReal.ofReal K) :
    ∀ t ∈ Ioc 0 T, ∀ x,
      t ^ (κ / 2) * ‖v t x‖ ≤ K ∧
      t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤ K ∧
      t ^ (1 + κ / 2) * ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤ K := by
  intro t ht x
  let D (i : Fin 2) := covDOneForm S.bracket (B t) i (v t)
  let H (i j : Fin 2) := covDOneForm S.bracket (B t) i (D j)
  have ht₁ := ht.2.trans hT
  have hPow {e : ℝ} (he : 0 ≤ e) : t ^ e ≤ 1 := Real.rpow_le_one ht.1.le ht₁ he
  have hLo : covHolderNormOf (fun s i => covDOneForm S.bracket (B s) i) (-κ) T v ≤
      ENNReal.ofReal K := (le_max_left _ _).trans hNorm
  have h₀ : ENNReal.ofReal (t ^ (κ / 2)) * ‖v t x‖ₑ ≤ ENNReal.ofReal K := by
    refine le_trans ?_ hLo
    apply le_max_of_le_left
    refine le_iSup_of_le t (le_iSup_of_le ht ?_)
    rw [neg_neg, min_eq_left (hPow (by positivity))]
    exact mul_le_mul' le_rfl (le_iSup (fun y : Torus2 => ‖v t y‖ₑ) x)
  have h₁ : ENNReal.ofReal (t ^ ((1 + κ) / 2)) *
      (∑ i : Fin 2, ‖D i x‖ₑ) ≤ ENNReal.ofReal K := by
    refine le_trans ?_ hLo
    apply le_max_of_le_right
    refine le_iSup_of_le t (le_iSup_of_le ht ?_)
    rw [neg_neg, add_comm κ, min_eq_left (hPow (by positivity))]
    exact mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ =>
      le_iSup (fun y : Torus2 => ‖D i y‖ₑ) x)
  have h₂ : ENNReal.ofReal (t ^ (1 + κ / 2)) *
      (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ₑ) ≤ ENNReal.ofReal K := by
    refine le_trans ?_ hNorm
    apply le_max_of_le_right
    refine le_iSup_of_le t (le_iSup_of_le ht ?_)
    rw [neg_neg, show (κ + 2) / 2 = 1 + κ / 2 by ring,
      min_eq_left (hPow (by positivity))]
    exact mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      le_iSup (fun y : Torus2 => ‖H i j y‖ₑ) x)
  have hreal {e m : ℝ} (hm : 0 ≤ m)
      (h : ENNReal.ofReal (t ^ e) * ENNReal.ofReal m ≤ ENNReal.ofReal K) :
      t ^ e * m ≤ K := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hK).1 h
  refine ⟨hreal (norm_nonneg _) (by simpa only [ofReal_norm] using h₀), ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (norm_covariantGradientOneForm_le_sum S (B t) (v t) x)
      (Real.rpow_nonneg ht.1.le _)).trans (hreal (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    simpa only [ofReal_norm] using h₁
  · refine (mul_le_mul_of_nonneg_left (norm_covariantHessianOneForm_le_sum S (B t) (v t) x)
      (Real.rpow_nonneg ht.1.le _)).trans (hreal (by positivity) ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ofReal_norm]
    exact h₂

end YangMillsGlobal

end
