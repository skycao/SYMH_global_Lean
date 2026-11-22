module

public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Renorm.CasimirGG
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.TorusProj

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.YMFlow.Bracket

/-!
# Pointwise nonlinear estimates

Internal helpers for issue #105 from `Yang-Mills_Global.tex` §8.2, L9834–9858 and
L9914–10046 (`local:lem-nl-power` and `local:lem-nl-remainders`).
-/

public section

open scoped TensorProduct

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L9968–9987, `local:eq-power-type-p2`–`-p7`): the pointwise decomposition of the
argument of the first summand of `local:eq-nl-power`, component k, with Ψ the linear object, W
the remainder, S the deterministic part and `c = σ²_{ρ,ε}`. The counterterm `−c Cov^𝔤_𝔤(Ψ_k + W_k)`
is distributed as `−c Cov(Ψ_k)` (p2), `+c Cov(W_k)` (p4), `−2c Cov(W_k)` (p5). Bilinearity of the
bracket and linearity of `casimirGG`. -/
theorem bracket_cubic_counterterm_decomp (S : YMHSetting n 𝔤 V) {ι : Type*} [Fintype ι]
    (u : OrthonormalBasis ι ℝ 𝔤) (c : ℝ) (Ψ W Sd : OneFormVal 𝔤) (k : Fin 2) :
    (∑ j : Fin 2, S.bracket (Ψ j + W j) (S.bracket (Ψ j + W j) (Ψ k + W k)))
        - c • casimirGG S u (Ψ k + W k)
        - ∑ j : Fin 2, S.bracket (Sd j) (S.bracket (Sd j) (Sd k)) =
      ((∑ j : Fin 2, S.bracket (Ψ j) (S.bracket (Ψ j) (Ψ k))) - c • casimirGG S u (Ψ k))
        + (∑ j : Fin 2, S.bracket (W j) (S.bracket (Ψ j) (Ψ k)))
        + ((∑ j : Fin 2, S.bracket (Ψ j) (S.bracket (W j) (Ψ k))) + c • casimirGG S u (W k))
        + ((∑ j : Fin 2, S.bracket (Ψ j) (S.bracket (Ψ j) (W k)))
            - (2 * c) • casimirGG S u (W k))
        + (∑ j : Fin 2, (S.bracket (Ψ j) (S.bracket (W j) (W k))
            + S.bracket (W j) (S.bracket (Ψ j) (W k))
            + S.bracket (W j) (S.bracket (W j) (Ψ k))))
        + ((∑ j : Fin 2, S.bracket (W j) (S.bracket (W j) (W k)))
            - ∑ j : Fin 2, S.bracket (Sd j) (S.bracket (Sd j) (Sd k))) := by
  simp only [Fin.sum_univ_two, map_add, LinearMap.add_apply]
  module

/-- Internal (L9988–10004, counterterm of `local:eq-power-type-p2`): the Wick contraction behind
the gauge counterterm of `local:eq-nl-power`. Under `𝐋(X ⊗ Y ⊗ Z) = [X, [Y, Z]]`,
`𝐋(δ^j_j u_a ⊗ u^a ⊗ Ψ_k + δ^k_j u_a ⊗ Ψ_j ⊗ u^a + δ^{kj} Ψ_j ⊗ u_a ⊗ u^a)`, summed over j and a,
is `2 Cov^𝔤_𝔤(Ψ_k) − Cov^𝔤_𝔤(Ψ_k) + 0 = Cov^𝔤_𝔤(Ψ_k)` (`[u_a, [Ψ_k, u_a]] = −[u_a, [u_a, Ψ_k]]`
by `YMHSetting.bracket_swap`, `[u_a, u_a] = 0` by `YMHSetting.bracket_self`). -/
theorem sum_bracket_wick_contractions_eq_casimirGG (S : YMHSetting n 𝔤 V) {ι : Type*}
    [Fintype ι] (u : OrthonormalBasis ι ℝ 𝔤) (Ψ : OneFormVal 𝔤) (k : Fin 2) :
    (∑ j : Fin 2, ∑ a, (S.bracket (u a) (S.bracket (u a) (Ψ k))
        + (if k = j then (1 : ℝ) else 0) • S.bracket (u a) (S.bracket (Ψ j) (u a))
        + (if k = j then (1 : ℝ) else 0) • S.bracket (Ψ j) (S.bracket (u a) (u a)))) =
        casimirGG S u (Ψ k) := by
  have h : ∀ (j : Fin 2) (a : ι), (if k = j then (1 : ℝ) else 0) •
      S.bracket (u a) (S.bracket (Ψ j) (u a)) =
      (if k = j then (1 : ℝ) else 0) • -S.bracket (u a) (S.bracket (u a) (Ψ k)) := by
    intro j a
    split_ifs with hkj
    · subst hkj
      rw [S.bracket_swap (u a) (Ψ k), map_neg]
    · simp
  simp only [h, S.bracket_self, map_zero, smul_zero, add_zero, casimirGG, LinearMap.sum_apply,
    LinearMap.comp_apply]
  fin_cases k <;> simp [Finset.sum_add_distrib] <;> module

omit [FiniteDimensional ℝ V] in
/-- Internal (L9914, L9933 "similar arguments"; Higgs analogue of L9996–10004): under
`(X, Y, Z) ↦ ⟨X, Y⟩ Z`, the three pairings of `|Φ|² Φ` give
`Σ_m (⟨v_m, v_m⟩ Φ + ⟨v_m, Φ⟩ v_m + ⟨Φ, v_m⟩ v_m) = (dim V + 2) Φ`, the counterterm
`(dim V + 2) σ² Φ` of `local:eq-nl-power` (by `OrthonormalBasis.sum_repr'` and
`Σ_m ‖v_m‖² = card = dim V`). -/
theorem sum_inner_wick_contractions_eq_finrank_add_two_smul {μ : Type*} [Fintype μ]
    (v : OrthonormalBasis μ ℝ V) (Φ : V) :
    (∑ m, (inner ℝ (v m) (v m) • Φ + inner ℝ (v m) Φ • v m + inner ℝ Φ (v m) • v m)) =
      ((Module.finrank ℝ V : ℝ) + 2) • Φ := by
  have h1 : ∀ m, inner ℝ (v m) (v m) = (1 : ℝ) := fun m => by
    rw [real_inner_self_eq_norm_sq, v.orthonormal.1 m, one_pow]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp_rw [h1, one_smul, real_inner_comm _ Φ]
  rw [v.sum_repr', Finset.sum_const, Finset.card_univ,
    ← Module.finrank_eq_card_basis v.toBasis, add_smul, Nat.cast_smul_eq_nsmul]
  module

/-- Internal (L10038–10046, `local:eq-power-type-p7`; Higgs analogue L9914): inserting
`W = S + R`, the cubic terms in S cancel and every remaining term contains R, so pointwise
`|Σ_j [W_j, [W_j, W_k]] − Σ_j [S_j, [S_j, S_k]]| ≤ C |R| (|S| + |R|)²` and
`| |H + r|² (H + r) − |H|² H | ≤ C |r| (|H| + |r|)²` (one-form norm |C|² = Σ_j |C_j|²). Expand
by bilinearity; `S.bracket` is a bilinear map on a finite-dimensional space, hence bounded. -/
theorem exists_norm_cubic_sub_cubic_le (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (Sd R : OneFormVal 𝔤) (k : Fin 2),
        ‖(∑ j : Fin 2, S.bracket (Sd j + R j) (S.bracket (Sd j + R j) (Sd k + R k)))
            - ∑ j : Fin 2, S.bracket (Sd j) (S.bracket (Sd j) (Sd k))‖ ≤
          C * ‖R‖ * (‖Sd‖ + ‖R‖) ^ 2) ∧
      ∀ H r : V, ‖‖H + r‖ ^ 2 • (H + r) - ‖H‖ ^ 2 • H‖ ≤ C * ‖r‖ * (‖H‖ + ‖r‖) ^ 2 := by
  let br := S.bracket.toContinuousBilinearMap
  let C := max (6 * ‖br‖ ^ 2) 3
  refine ⟨C, (by norm_num : (0 : ℝ) < 3).trans_le (le_max_right _ _), ?_, ?_⟩
  · intro Sd R k
    let U (j : Fin 2) := Sd j + R j
    let M := ‖Sd‖ + ‖R‖
    let F (a b c : 𝔤) := S.bracket a (S.bracket b c)
    have hU (j : Fin 2) : ‖U j‖ ≤ M :=
      (norm_add_le _ _).trans (add_le_add (PiLp.norm_apply_le Sd j) (PiLp.norm_apply_le R j))
    have hSd (j : Fin 2) : ‖Sd j‖ ≤ M :=
      (PiLp.norm_apply_le Sd j).trans (le_add_of_nonneg_right (norm_nonneg R))
    have hF (a b c : 𝔤) : ‖F a b c‖ ≤ ‖br‖ ^ 2 * ‖a‖ * ‖b‖ * ‖c‖ := by
      calc
        _ ≤ ‖br‖ * ‖a‖ * ‖S.bracket b c‖ := br.le_opNorm₂ a (S.bracket b c)
        _ ≤ ‖br‖ * ‖a‖ * (‖br‖ * ‖b‖ * ‖c‖) :=
          mul_le_mul_of_nonneg_left (br.le_opNorm₂ b c) (by positivity)
        _ = _ := by ring
    have hterm (j : Fin 2) : ‖F (U j) (U j) (U k) - F (Sd j) (Sd j) (Sd k)‖ ≤
        3 * ‖br‖ ^ 2 * ‖R‖ * M ^ 2 := by
      have hsplit : F (U j) (U j) (U k) - F (Sd j) (Sd j) (Sd k) =
          F (R j) (U j) (U k) + F (Sd j) (R j) (U k) + F (Sd j) (Sd j) (R k) := by
        simp only [F, U, map_add, LinearMap.add_apply]
        abel
      calc
        _ ≤ ‖F (R j) (U j) (U k)‖ + ‖F (Sd j) (R j) (U k)‖ + ‖F (Sd j) (Sd j) (R k)‖ := by
          rw [hsplit]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ‖br‖ ^ 2 * ‖R‖ * M * M + ‖br‖ ^ 2 * M * ‖R‖ * M + ‖br‖ ^ 2 * M * M * ‖R‖ := by
          refine add_le_add (add_le_add ((hF _ _ _).trans ?_) ((hF _ _ _).trans ?_))
            ((hF _ _ _).trans ?_)
          · gcongr
            · exact PiLp.norm_apply_le R j
            · exact hU j
            · exact hU k
          · gcongr
            · exact hSd j
            · exact PiLp.norm_apply_le R j
            · exact hU k
          · gcongr
            · exact hSd j
            · exact hSd j
            · exact PiLp.norm_apply_le R k
        _ = _ := by ring
    change ‖(∑ j : Fin 2, F (U j) (U j) (U k)) - ∑ j : Fin 2, F (Sd j) (Sd j) (Sd k)‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j : Fin 2, ‖F (U j) (U j) (U k) - F (Sd j) (Sd j) (Sd k)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 2, 3 * ‖br‖ ^ 2 * ‖R‖ * M ^ 2 := Finset.sum_le_sum fun j _ => hterm j
      _ = 6 * ‖br‖ ^ 2 * ‖R‖ * M ^ 2 := by simp only [Fin.sum_univ_two]; ring
      _ ≤ C * ‖R‖ * M ^ 2 := by
        gcongr
        exact le_max_left _ _
  · intro H r
    let M := ‖H‖ + ‖r‖
    have hHr : ‖H + r‖ ≤ M := norm_add_le _ _
    have hH : ‖H‖ ≤ M := le_add_of_nonneg_right (norm_nonneg r)
    have hdiff : |‖H + r‖ ^ 2 - ‖H‖ ^ 2| ≤ 2 * ‖r‖ * M := by
      rw [show ‖H + r‖ ^ 2 - ‖H‖ ^ 2 =
          inner ℝ r (H + r) + inner ℝ H r by
        simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right]
        ring]
      calc
        _ ≤ |inner ℝ r (H + r)| + |inner ℝ H r| := abs_add_le _ _
        _ ≤ ‖r‖ * ‖H + r‖ + ‖H‖ * ‖r‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ ‖r‖ * M + M * ‖r‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hHr (norm_nonneg r))
            (mul_le_mul_of_nonneg_right hH (norm_nonneg r))
        _ = _ := by ring
    calc
      _ = ‖‖H + r‖ ^ 2 • r + (‖H + r‖ ^ 2 - ‖H‖ ^ 2) • H‖ := by
        congr 1
        module
      _ ≤ ‖‖H + r‖ ^ 2 • r‖ + ‖(‖H + r‖ ^ 2 - ‖H‖ ^ 2) • H‖ := norm_add_le _ _
      _ = ‖H + r‖ ^ 2 * ‖r‖ + |‖H + r‖ ^ 2 - ‖H‖ ^ 2| * ‖H‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
        congr 2
        exact abs_of_nonneg (by positivity)
      _ ≤ M ^ 2 * ‖r‖ + (2 * ‖r‖ * M) * M := by
        exact add_le_add (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg (H + r)) hHr 2) (norm_nonneg r))
          (mul_le_mul hdiff hH (norm_nonneg H) (by positivity))
      _ = 3 * ‖r‖ * M ^ 2 := by ring
      _ ≤ C * ‖r‖ * M ^ 2 := by
        gcongr
        exact le_max_right _ _

/-- Internal (L9851–9858, `local:eq-nl-remainders-p1`, and the first and third summands of
`local:eq-nl-remainders`, L9834–9835, "treated using similar arguments"): with `W = S + R`,
`φ = H + r` (S, H deterministic; R, r remainders) and ∇ = ∇_B for any connection B, pointwise
* `Σ_j [W_j, 2∇_j W_i − ∇_i W_j] − Σ_j [S_j, 2∇_j S_i − ∇_i S_j]
    = Σ_j ([R_j, 2∇_j S_i − ∇_i S_j] + [S_j, 2∇_j R_i − ∇_i R_j] + [R_j, 2∇_j R_i − ∇_i R_j])`;
* `𝐁(φ ⊗ ∇_j φ) − 𝐁(H ⊗ ∇_j H) = 𝐁(r ⊗ ∇_j H) + 𝐁(H ⊗ ∇_j r) + 𝐁(r ⊗ ∇_j r)`;
* `Σ_j ρ_*(W_j) ∇_j φ − Σ_j ρ_*(S_j) ∇_j H
    = Σ_j (ρ_*(R_j) ∇_j H + ρ_*(S_j) ∇_j r + ρ_*(R_j) ∇_j r)`.
Differentiability is what makes `∇_B` additive (`Proofs.covD_add_of_differentiable`); then
bilinearity. -/
theorem nl_remainders_split (S : YMHSetting n 𝔤 V) (B : Torus2 → OneFormVal 𝔤)
    {Sd R : Torus2 → OneFormVal 𝔤} {H r : Torus2 → V}
    (hSd : ∀ j : Fin 2, Differentiable ℝ ((fun z => Sd z j) ∘ torusProj))
    (hR : ∀ j : Fin 2, Differentiable ℝ ((fun z => R z j) ∘ torusProj))
    (hH : Differentiable ℝ (H ∘ torusProj)) (hr : Differentiable ℝ (r ∘ torusProj))
    (x : Torus2) :
    (∀ i : Fin 2,
      (∑ j : Fin 2, S.bracket (Sd x j + R x j)
          ((2 : ℝ) • covD S.bracket B j (fun z => Sd z i + R z i) x
            - covD S.bracket B i (fun z => Sd z j + R z j) x))
        - ∑ j : Fin 2, S.bracket (Sd x j)
            ((2 : ℝ) • covD S.bracket B j (fun z => Sd z i) x
              - covD S.bracket B i (fun z => Sd z j) x) =
      ∑ j : Fin 2,
        (S.bracket (R x j) ((2 : ℝ) • covD S.bracket B j (fun z => Sd z i) x
            - covD S.bracket B i (fun z => Sd z j) x)
          + S.bracket (Sd x j) ((2 : ℝ) • covD S.bracket B j (fun z => R z i) x
            - covD S.bracket B i (fun z => R z j) x)
          + S.bracket (R x j) ((2 : ℝ) • covD S.bracket B j (fun z => R z i) x
            - covD S.bracket B i (fun z => R z j) x))) ∧
    (∀ j : Fin 2,
      bil S ((H x + r x) ⊗ₜ[ℝ]
          covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B j (fun z => H z + r z) x)
        - bil S (H x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B j H x) =
      bil S (r x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B j H x)
        + bil S (H x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B j r x)
        + bil S (r x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B j r x)) ∧
    (∑ j : Fin 2, S.ρStar (Sd x j + R x j)
          (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B j (fun z => H z + r z) x))
        - ∑ j : Fin 2, S.ρStar (Sd x j)
            (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B j H x) =
      ∑ j : Fin 2,
        (S.ρStar (R x j) (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B j H x)
          + S.ρStar (Sd x j) (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B j r x)
          + S.ρStar (R x j) (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B j r x)) := by
  refine ⟨fun i => ?_, fun j => ?_, ?_⟩
  · simp only [Proofs.covD_add_of_differentiable _ _ (hSd _) (hR _), Fin.sum_univ_two, map_add,
      LinearMap.add_apply, map_sub, map_smul, smul_add]
    abel
  · rw [Proofs.covD_add_of_differentiable _ _ hH hr]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
    abel
  · simp only [Proofs.covD_add_of_differentiable _ _ hH hr, Fin.sum_univ_two, map_add,
      add_apply]
    abel

end YangMillsGlobal

end
