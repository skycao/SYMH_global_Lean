/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.Reg2Of
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Renorm.CasimirGG
public import YangMillsGlobal.Frozen.Section5.DeterministicSmallness
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.TorusProj

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.Order.Basic
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.YMFlow.Bracket

/-!
# Pointwise nonlinear estimates

Internal helpers for issue #105 from `Yang-Mills_Global.tex` §8.2, L9834–9858 and
L9914–10046 (`local:lem-nl-power` and `local:lem-nl-remainders`), and the parameter instances
of §8.3 and exponent closures of §8.2 (L9376–9890).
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

open Set Filter
open scoped Topology

private theorem nonlinear_pow_le_one_sixteenth {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1 / 2)
    {m n : ℕ} (hmn : m + 4 ≤ n) : x ^ n ≤ x ^ m / 16 := by
  calc
    x ^ n ≤ x ^ (m + 4) :=
      pow_le_pow_of_le_one hx (hhalf.trans (by norm_num)) hmn
    _ = x ^ m * x ^ 4 := pow_add _ _ _
    _ ≤ x ^ m * (1 / 2 : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hhalf _) (pow_nonneg hx _)
    _ = x ^ m / 16 := by ring

/-! ## J8-P: parameter instances of §8.3 and the exponent closures of §8.2

Parameters: `κ = kappaOf ϰ = ϰ⁶⁴`, `1/r = ϰ¹²⁸`, `ϱ₁ = ϱ₂ = ϰ³²`, `θ = ϰ¹⁶`, `θ′ = ϰ⁸`, `λ = ϰ⁴`,
`λ₁ = ϰ²`, `λ₂ = ϰ`, `δ = ϰ²⁵⁶` (`prelim:eq-parameters`, L2498–2513). Each lemma checks the
hypotheses of the §7.3 lemma at the printed instance; only `eventually_nlXterms_pc1` also states
the resulting `T`-exponent (the other exponents are left to the consumers, since the §7.3
statements are not yet drafted). Proofs: as
`eventually_trichotomy_q1_highLow_exponents` (`ParacontrolledMap.lean`): restrict to
`ϰ ∈ (0, 1/2)` (`Ioo_mem_nhdsGT`), unfold the frozen abbreviations, compare powers
(`pow_le_pow_of_le_one`, `power_le_one_sixteenth`-type bounds), `nlinarith`/`linarith`. -/

section Parameters

/-- Internal (L9571–9575, `local:eq-nl-Xterms-pc1`): `(α,β,γ,ν,η) = (−κ, 2κ, −1−ϱ₁, 0, −3κ)`
satisfies `local:lem-product-neg-c1` (L8924–8926): `α ∈ (−1, 0)`, `−1 < α+η < 0`, `β > 0`,
`α+β > 0`, `−1 < η ≤ ν`, `γ+ν−η < −1+α−2/r` (i.e. `4κ + 2/r < ϱ₁`); and the resulting exponent
`(2α+β−γ−ν+η−1)/2 − 1/r − ε` with `ε = κ` is `≥ ϱ₁/2 − 3κ` (L9577 "`ϱ₁/2 − O(κ)`"). -/
theorem eventually_nlXterms_pc1 :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      (-1 < -kappaOf ϰ ∧ -kappaOf ϰ < 0) ∧
      (-1 < -kappaOf ϰ + -3 * kappaOf ϰ ∧ -kappaOf ϰ + -3 * kappaOf ϰ < 0) ∧
      0 < 2 * kappaOf ϰ ∧ 0 < -kappaOf ϰ + 2 * kappaOf ϰ ∧
      (-1 < -3 * kappaOf ϰ ∧ -3 * kappaOf ϰ ≤ 0) ∧
      (-1 - reg1Of ϰ) + 0 - (-3 * kappaOf ϰ) < -1 + -kappaOf ϰ - 2 / rOf ϰ ∧
      reg1Of ϰ / 2 - 3 * kappaOf ϰ ≤
        (2 * -kappaOf ϰ + 2 * kappaOf ϰ - (-1 - reg1Of ϰ) - 0 + -3 * kappaOf ϰ - 1) / 2
          - 1 / rOf ϰ - kappaOf ϰ := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hκ : 0 < ϰ ^ 64 := pow_pos hϰ.1 _
  have hreg : 0 < ϰ ^ 32 := pow_pos hϰ.1 _
  have hκsmall : ϰ ^ 64 ≤ 1 / 16 := by
    simpa only [pow_zero] using nonlinear_pow_le_one_sixteenth hϰ.1.le hϰ.2.le
      (m := 0) (n := 64) (by decide)
  have hκreg : ϰ ^ 64 ≤ ϰ ^ 32 / 16 :=
    nonlinear_pow_le_one_sixteenth hϰ.1.le hϰ.2.le (by decide)
  have hrκ : ϰ ^ 128 ≤ ϰ ^ 64 / 16 :=
    nonlinear_pow_le_one_sixteenth hϰ.1.le hϰ.2.le (by decide)
  simp only [kappaOf, reg1Of, rOf, zpow_neg, zpow_ofNat, div_inv_eq_mul, one_mul]
  exact ⟨⟨by linarith only [hκsmall], neg_neg_of_pos hκ⟩,
    ⟨by linarith only [hκsmall], by linarith only [hκ]⟩,
    by linarith only [hκ], by linarith only [hκ],
    ⟨by linarith only [hκsmall], by linarith only [hκ]⟩,
    by linarith only [hκreg, hrκ, hreg], by linarith only [hrκ, hκ]⟩

/-- Internal (L9596–9601 `local:eq-nl-Xterms-pc2`, and L9612–9616): the two instances
`(−κ, 1−3κ, −1−ϱ₁, 0, −1+2κ)` and `(−κ, 1−ϱ₁, −1−ϱ₁, 0, −λ)` satisfy
`local:eq-high-low-c1a`–`c1b` (L9134–9137): `−1−η < α < 0`, `0 < β < 1`, `−1 < η ≤ ν`,
`θ(1+α) > (1−θ)(1−α−β)` and `γ+ν−η < α − ((1−θ)/θ)(1−α−β) − 2/r` (here `κ/θ = ϰ⁴⁸` and
`ϱ₁/θ = ϰ¹⁶` are small, Remark L9146). -/
theorem eventually_nlXterms_highLow :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ β η : ℝ, (β = 1 - 3 * kappaOf ϰ ∧ η = -1 + 2 * kappaOf ϰ) ∨
          (β = 1 - reg1Of ϰ ∧ η = -lambdaOf ϰ) →
        (-1 - η < -kappaOf ϰ ∧ -kappaOf ϰ < 0) ∧ (0 < β ∧ β < 1) ∧ (-1 < η ∧ η ≤ 0) ∧
        thetaOf ϰ * (1 + -kappaOf ϰ) > (1 - thetaOf ϰ) * (1 - -kappaOf ϰ - β) ∧
        (-1 - reg1Of ϰ) + 0 - η <
          -kappaOf ϰ - (1 - thetaOf ϰ) / thetaOf ϰ * (1 - -kappaOf ϰ - β) - 2 / rOf ϰ := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hsmall {m n : ℕ} (h : m + 4 ≤ n) := nonlinear_pow_le_one_sixteenth hϰ.1.le hϰ.2.le h
  have hκ : 0 < ϰ ^ 64 := pow_pos hϰ.1 _
  have hreg : 0 < ϰ ^ 32 := pow_pos hϰ.1 _
  have hθ : 0 < ϰ ^ 16 := pow_pos hϰ.1 _
  have hlam : 0 < ϰ ^ 4 := pow_pos hϰ.1 _
  have hθone : ϰ ^ 16 ≤ 1 := pow_le_one₀ hϰ.1.le (hϰ.2.le.trans (by norm_num))
  have hlamsmall : ϰ ^ 4 ≤ 1 / 16 := by
    simpa only [pow_zero] using hsmall (m := 0) (n := 4) (by decide)
  have hθsmall : ϰ ^ 16 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hregθ : ϰ ^ 32 ≤ ϰ ^ 16 / 16 := hsmall (by decide)
  have hκθ : ϰ ^ 64 ≤ ϰ ^ 16 / 16 := hsmall (by decide)
  have hrreg : ϰ ^ 128 ≤ ϰ ^ 32 / 16 := hsmall (by decide)
  have hratioReg : ϰ ^ 32 / ϰ ^ 16 = ϰ ^ 16 :=
    (div_eq_iff hθ.ne').2 (pow_add ϰ 16 16)
  have hratioκ : ϰ ^ 64 / ϰ ^ 16 = ϰ ^ 48 :=
    (div_eq_iff hθ.ne').2 (by rw [← pow_add])
  intro β η h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [kappaOf, reg1Of, thetaOf, lambdaOf, rOf, zpow_neg, zpow_ofNat, div_inv_eq_mul]
  · refine ⟨⟨by linarith only [hκ], neg_neg_of_pos hκ⟩,
      ⟨by linarith only [hκθ, hθone], by linarith only [hκ]⟩,
      ⟨by linarith only [hκ], by linarith only [hκθ, hθone]⟩, ?_, ?_⟩
    · have hprod : 0 ≤ ϰ ^ 16 * ϰ ^ 64 := mul_nonneg hθ.le hκ.le
      linarith only [hκθ, hθ, hprod]
    · rw [show 1 - -ϰ ^ 64 - (1 - 3 * ϰ ^ 64) = 4 * ϰ ^ 64 by ring,
        div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc, hratioκ]
      have hratio : ϰ ^ 48 ≤ ϰ ^ 32 / 16 := hsmall (by decide)
      have hcross : (1 - ϰ ^ 16) * (4 * ϰ ^ 48) ≤ 4 * ϰ ^ 48 :=
        mul_le_of_le_one_left (by positivity) (by linarith only [hθ])
      linarith only [hcross, hratio, hrreg, hreg, hκ]
  · refine ⟨⟨by linarith only [hκθ, hθsmall, hlamsmall], neg_neg_of_pos hκ⟩,
      ⟨by linarith only [hregθ, hθone], by linarith only [hreg]⟩,
      ⟨by linarith only [hlamsmall], by linarith only [hlam]⟩, ?_, ?_⟩
    · have hprod : 0 ≤ ϰ ^ 16 * ϰ ^ 32 := mul_nonneg hθ.le hreg.le
      linarith only [hκθ, hregθ, hθ, hprod]
    · rw [show 1 - -ϰ ^ 64 - (1 - ϰ ^ 32) = ϰ ^ 64 + ϰ ^ 32 by ring,
        div_mul_eq_mul_div, mul_div_assoc, add_div, hratioκ, hratioReg]
      have hratio : ϰ ^ 48 ≤ ϰ ^ 16 / 16 := hsmall (by decide)
      have hcross : (1 - ϰ ^ 16) * (ϰ ^ 48 + ϰ ^ 16) ≤ ϰ ^ 48 + ϰ ^ 16 :=
        mul_le_of_le_one_left (by positivity) (by linarith only [hθ])
      linarith only [hcross, hratio, hrreg, hregθ, hκθ, hθsmall, hlamsmall]

/-- Internal (L9662–9686, `local:lem-nl-Y-high-high`): the two instances
`(−κ, 1+2κ, −1+ϱ₂, −λ, −1−3κ)` and `(−κ, 1+ϱ₂, −1+ϱ₂, −λ, −λ)` satisfy
`local:eq-high-high-c1` (L9023–9028): `α < 0`, `β > 0`, `γ+ν−η < 0`, `η > −2`, `ν > −1`, `ν ≥ η`,
`α+(1−θ)β > 1+γ+ν−η` and `α+(1−θ)(β−1) > 0`. -/
theorem eventually_nlYHighHigh :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ β η : ℝ, (β = 1 + 2 * kappaOf ϰ ∧ η = -1 - 3 * kappaOf ϰ) ∨
          (β = 1 + reg2Of ϰ ∧ η = -lambdaOf ϰ) →
        -kappaOf ϰ < 0 ∧ 0 < β ∧ (-1 + reg2Of ϰ) + -lambdaOf ϰ - η < 0 ∧ -2 < η ∧
        -1 < -lambdaOf ϰ ∧ η ≤ -lambdaOf ϰ ∧
        -kappaOf ϰ + (1 - thetaOf ϰ) * β > 1 + (-1 + reg2Of ϰ) + -lambdaOf ϰ - η ∧
        -kappaOf ϰ + (1 - thetaOf ϰ) * (β - 1) > 0 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hsmall {m n : ℕ} (h : m + 4 ≤ n) := nonlinear_pow_le_one_sixteenth hϰ.1.le hϰ.2.le h
  have hκ : 0 < ϰ ^ 64 := pow_pos hϰ.1 _
  have hreg : 0 < ϰ ^ 32 := pow_pos hϰ.1 _
  have hlam : 0 < ϰ ^ 4 := pow_pos hϰ.1 _
  have hlamsmall : ϰ ^ 4 ≤ 1 / 16 := by
    simpa only [pow_zero] using hsmall (m := 0) (n := 4) (by decide)
  have hθlam : ϰ ^ 16 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hreglam : ϰ ^ 32 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hκreg : ϰ ^ 64 ≤ ϰ ^ 32 / 16 := hsmall (by decide)
  have hθquarter : ϰ ^ 16 ≤ 1 / 4 := by linarith only [hθlam, hlamsmall]
  have hprodκ : ϰ ^ 16 * ϰ ^ 64 ≤ ϰ ^ 64 / 4 := by
    have h := mul_le_mul_of_nonneg_right hθquarter hκ.le
    linarith only [h]
  have hprodreg : ϰ ^ 16 * ϰ ^ 32 ≤ ϰ ^ 32 / 4 := by
    have h := mul_le_mul_of_nonneg_right hθquarter hreg.le
    linarith only [h]
  intro β η h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [kappaOf, reg2Of, thetaOf, lambdaOf]
  · exact ⟨neg_neg_of_pos hκ, by linarith only [hκ],
      by linarith only [hreglam, hκreg, hlam],
      by linarith only [hκreg, hreglam, hlamsmall],
      by linarith only [hlamsmall], by linarith only [hκ, hlamsmall],
      by linarith only [hθlam, hreglam, hκreg, hprodκ, hlam],
      by linarith only [hκ, hprodκ]⟩
  · exact ⟨neg_neg_of_pos hκ, by linarith only [hreg],
      by linarith only [hreglam, hlamsmall], by linarith only [hlamsmall],
      by linarith only [hlamsmall], le_rfl,
      by linarith only [hθquarter, hreglam, hlamsmall, hκreg, hprodreg],
      by linarith only [hκreg, hprodreg, hreg]⟩

/-- Internal (L9716–9720, `local:lem-nl-total-derivative`): `(−κ, λ−κ, −1+ϱ₂, −λ, −λ)` satisfies
`local:eq-high-high-c2` (L9035–9037): `α < 0`, `0 < β < 1`, `ν ≥ η > −1` and
`α+(1−θ)β > max(0, γ+ν−η+1)`. -/
theorem eventually_nlTotalDerivative :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      -kappaOf ϰ < 0 ∧ (0 < lambdaOf ϰ - kappaOf ϰ ∧ lambdaOf ϰ - kappaOf ϰ < 1) ∧
        -1 < -lambdaOf ϰ ∧
        -kappaOf ϰ + (1 - thetaOf ϰ) * (lambdaOf ϰ - kappaOf ϰ) >
          max 0 ((-1 + reg2Of ϰ) + -lambdaOf ϰ - -lambdaOf ϰ + 1) := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hsmall {m n : ℕ} (h : m + 4 ≤ n) := nonlinear_pow_le_one_sixteenth hϰ.1.le hϰ.2.le h
  have hκ : 0 < ϰ ^ 64 := pow_pos hϰ.1 _
  have hlam : 0 < ϰ ^ 4 := pow_pos hϰ.1 _
  have hlamsmall : ϰ ^ 4 ≤ 1 / 16 := by
    simpa only [pow_zero] using hsmall (m := 0) (n := 4) (by decide)
  have hθlam : ϰ ^ 16 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hreglam : ϰ ^ 32 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hκlam : ϰ ^ 64 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hθquarter : ϰ ^ 16 ≤ 1 / 4 := by linarith only [hθlam, hlamsmall]
  have hprod : ϰ ^ 16 * ϰ ^ 4 ≤ ϰ ^ 4 / 4 := by
    have h := mul_le_mul_of_nonneg_right hθquarter hlam.le
    linarith only [h]
  have hprodκ : 0 ≤ ϰ ^ 16 * ϰ ^ 64 := by positivity
  simp only [kappaOf, reg2Of, thetaOf, lambdaOf]
  refine ⟨neg_neg_of_pos hκ, ⟨by linarith only [hlam, hκlam], ?_⟩, ?_, ?_⟩
  · linarith only [hκ, hlamsmall]
  · linarith only [hlamsmall]
  · apply max_lt
    · linarith only [hlam, hκlam, hprod, hprodκ]
    · linarith only [hlam, hκlam, hreglam, hprod, hprodκ]

/-- Internal (L9756–9760 `local:lem-nl-stochastic-low` and L9803–9808 `local:lem-nl-nonres`):
`(α,β,γ,ν,η) = (−κ, 1−ϱ₁, −1+ϱ₂, −λ, −1+ϱ₁−κ)` satisfies `local:eq-low-high-c1` (L8962–8964),
`local:eq-low-high-c2` (L8971–8974) and `local:eq-high-low-c1a`–`c1b` (L9134–9137). -/
theorem eventually_nlLowHigh_nonres :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      let α := -kappaOf ϰ
      let β := 1 - reg1Of ϰ
      let γ := -1 + reg2Of ϰ
      let ν := -lambdaOf ϰ
      let η := -1 + reg1Of ϰ - kappaOf ϰ
      let θ := thetaOf ϰ
      (α < 0 ∧ 0 < β ∧ β < 1 ∧ γ + ν - η < 0 ∧ -2 < η ∧ η ≤ ν ∧
          (1 - θ) * α + β > 1 - θ) ∧
        (-1 < η ∧ (1 - θ) * α + β > 1 + γ + ν - η) ∧
        (-1 - η < α ∧ -1 < η ∧ θ * (1 + α) > (1 - θ) * (1 - α - β) ∧
          γ + ν - η < α - (1 - θ) / θ * (1 - α - β) - 2 / rOf ϰ) := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hsmall {m n : ℕ} (h : m + 4 ≤ n) := nonlinear_pow_le_one_sixteenth hϰ.1.le hϰ.2.le h
  have hκ : 0 < ϰ ^ 64 := pow_pos hϰ.1 _
  have hreg : 0 < ϰ ^ 32 := pow_pos hϰ.1 _
  have hθ : 0 < ϰ ^ 16 := pow_pos hϰ.1 _
  have hlam : 0 < ϰ ^ 4 := pow_pos hϰ.1 _
  have hlamsmall : ϰ ^ 4 ≤ 1 / 16 := by
    simpa only [pow_zero] using hsmall (m := 0) (n := 4) (by decide)
  have hθlam : ϰ ^ 16 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hregθ : ϰ ^ 32 ≤ ϰ ^ 16 / 16 := hsmall (by decide)
  have hκθ : ϰ ^ 64 ≤ ϰ ^ 16 / 16 := hsmall (by decide)
  have hκreg : ϰ ^ 64 ≤ ϰ ^ 32 / 16 := hsmall (by decide)
  have hrθ : ϰ ^ 128 ≤ ϰ ^ 16 / 16 := hsmall (by decide)
  have hprodκ : 0 ≤ ϰ ^ 16 * ϰ ^ 64 := mul_nonneg hθ.le hκ.le
  have hprodreg : 0 ≤ ϰ ^ 16 * ϰ ^ 32 := mul_nonneg hθ.le hreg.le
  simp only [kappaOf, reg1Of, reg2Of, thetaOf, lambdaOf, rOf, zpow_neg, zpow_ofNat,
    div_inv_eq_mul]
  refine ⟨⟨neg_neg_of_pos hκ, by linarith only [hlamsmall, hθlam, hregθ],
      by linarith only [hreg], by linarith only [hκθ, hθlam, hlam],
      by linarith only [hκreg, hreg], by linarith only [hlamsmall, hθlam, hregθ, hκ],
      by linarith only [hκθ, hregθ, hθ, hprodκ]⟩,
    ⟨by linarith only [hκreg, hreg], ?_⟩,
    ⟨by linarith only [hκreg, hreg], by linarith only [hκreg, hreg],
      by linarith only [hκθ, hregθ, hθ, hprodreg], ?_⟩⟩
  · linarith only [hκθ, hregθ, hθlam, hlamsmall, hlam, hprodκ]
  · have hratioReg : ϰ ^ 32 / ϰ ^ 16 = ϰ ^ 16 :=
      (div_eq_iff hθ.ne').2 (pow_add ϰ 16 16)
    have hratioκ : ϰ ^ 64 / ϰ ^ 16 = ϰ ^ 48 :=
      (div_eq_iff hθ.ne').2 (by rw [← pow_add])
    rw [show 1 - -ϰ ^ 64 - (1 - ϰ ^ 32) = ϰ ^ 64 + ϰ ^ 32 by ring,
      div_mul_eq_mul_div, mul_div_assoc, add_div, hratioκ, hratioReg]
    have hratio : ϰ ^ 48 ≤ ϰ ^ 16 / 16 := hsmall (by decide)
    have hcross : (1 - ϰ ^ 16) * (ϰ ^ 48 + ϰ ^ 16) ≤ ϰ ^ 48 + ϰ ^ 16 :=
      mul_le_of_le_one_left (by positivity) (by linarith only [hθ])
    linarith only [hcross, hratio, hrθ, hκθ, hθlam, hlam]

/-- Internal (L9859–9890, `local:lem-nl-remainders`): with `(γ,ν) = (−1+ϱ₂, −λ)` the three
instances `(α,β,η₁,η₂) = (1−ϱ₁−λ, 1−ϱ₁, 0, −1+ϱ₁−κ)`, `(ϱ₁+κ, 1−ϱ₁, −ϱ₁−2κ, −λ)` and
`(1−ϱ₁, 1−ϱ₁, −λ, −λ)` satisfy the hypotheses of `local:lem-product-estimate` (L8860–8863):
`0 < α, β < 1`, `α+β > 1`, `η₁, η₂ > −1`, `η₂ ≤ ν` and `γ+ν−η₁−η₂ < β−1`. -/
theorem eventually_nlRemainders :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ α β η₁ η₂ : ℝ,
        (α = 1 - reg1Of ϰ - lambdaOf ϰ ∧ β = 1 - reg1Of ϰ ∧ η₁ = 0 ∧
            η₂ = -1 + reg1Of ϰ - kappaOf ϰ) ∨
          (α = reg1Of ϰ + kappaOf ϰ ∧ β = 1 - reg1Of ϰ ∧ η₁ = -reg1Of ϰ - 2 * kappaOf ϰ ∧
            η₂ = -lambdaOf ϰ) ∨
          (α = 1 - reg1Of ϰ ∧ β = 1 - reg1Of ϰ ∧ η₁ = -lambdaOf ϰ ∧ η₂ = -lambdaOf ϰ) →
        (0 < α ∧ α < 1) ∧ (0 < β ∧ β < 1) ∧ 1 < α + β ∧ η₁ ≤ 0 ∧ η₂ ≤ 0 ∧
          -1 < η₁ ∧ -1 < η₂ ∧ η₂ ≤ -lambdaOf ϰ ∧
          (-1 + reg2Of ϰ) + -lambdaOf ϰ - η₁ - η₂ < β - 1 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hsmall {m n : ℕ} (h : m + 4 ≤ n) := nonlinear_pow_le_one_sixteenth hϰ.1.le hϰ.2.le h
  have hκ : 0 < ϰ ^ 64 := pow_pos hϰ.1 _
  have hreg : 0 < ϰ ^ 32 := pow_pos hϰ.1 _
  have hlam : 0 < ϰ ^ 4 := pow_pos hϰ.1 _
  have hlamsmall : ϰ ^ 4 ≤ 1 / 16 := by
    simpa only [pow_zero] using hsmall (m := 0) (n := 4) (by decide)
  have hreglam : ϰ ^ 32 ≤ ϰ ^ 4 / 16 := hsmall (by decide)
  have hκreg : ϰ ^ 64 ≤ ϰ ^ 32 / 16 := hsmall (by decide)
  intro α β η₁ η₂ h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp only [kappaOf, reg1Of, reg2Of, lambdaOf] <;>
    repeat' apply And.intro
  all_goals linarith only [hκ, hreg, hlam, hlamsmall, hreglam, hκreg]

/-- Internal (`local:prop-higgsdet-sdet`, L9376–9503, without the simplification `H ≥ 1` of L9382;
FINDINGS F-8b): with `γ₀ > 2` fixed before `ϰ` (R-027 (7)), eventually in `ϰ`, for `0 < T ≤ 1`
and `0 ≤ H ≤ 2 T^{−1/γ₀}` (Assumption `local:assumption-higgs-initial`, `H` the sum of the two
initial norms), each printed contribution is bounded by the target with a constant:
the small-`S` bound `T^{1−2δ−κ} H² ≤ 4 T^δ` (L9376–9381), the Higgs term
`T^{1−4δ−κ} H³ ≤ 4 T^{−δ} H` (L9424–9433), and the connection terms
`T^{1−3δ−κ} H⁴`, `T^{2−4δ−2κ} H⁶`, `T^{1−4δ−κ} H⁴ ≤ C T^{−3δ} H²` (L9453–9503). Route:
`H^{k} ≤ (2T^{−1/γ₀})^{k−j} H^{j}` and `a − (k−j)/γ₀ ≥ b` for small `ϰ`. -/
theorem eventually_higgsdet_sdet_closure {γ₀ : ℝ} (hγ₀ : 2 < γ₀) :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ T H : ℝ, 0 < T → T ≤ 1 → 0 ≤ H → H ≤ 2 * T ^ (-(1 / γ₀)) →
      T ^ (1 - 2 * deltaLossOf ϰ - kappaOf ϰ) * H ^ 2 ≤ 4 * T ^ deltaLossOf ϰ ∧
      T ^ (1 - 4 * deltaLossOf ϰ - kappaOf ϰ) * H ^ 3 ≤ 4 * (T ^ (-deltaLossOf ϰ) * H) ∧
      T ^ (1 - 3 * deltaLossOf ϰ - kappaOf ϰ) * H ^ 4 ≤ 4 * (T ^ (-(3 * deltaLossOf ϰ)) * H ^ 2) ∧
      T ^ (2 - 4 * deltaLossOf ϰ - 2 * kappaOf ϰ) * H ^ 6 ≤
        16 * (T ^ (-(3 * deltaLossOf ϰ)) * H ^ 2) ∧
      T ^ (1 - 4 * deltaLossOf ϰ - kappaOf ϰ) * H ^ 4 ≤
        4 * (T ^ (-(3 * deltaLossOf ϰ)) * H ^ 2) := by
  have hγpos : 0 < γ₀ := by linarith only [hγ₀]
  let q : ℝ := 1 / γ₀
  have hgap : 0 < 1 - 2 * q := by
    have htwo : 2 / γ₀ < 1 :=
      (div_lt_iff₀ hγpos).2 (by simpa only [one_mul] using hγ₀)
    change 0 < 1 - 2 * (1 / γ₀)
    rw [← mul_div_assoc, mul_one]
    exact sub_pos.mpr htwo
  have hcut : (0 : ℝ) < min (1 / 2) ((1 - 2 * q) / 4) :=
    lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hcut] with ϰ hϰ
  let δ := deltaLossOf ϰ
  let κ := kappaOf ϰ
  have hϰone : ϰ ≤ 1 := (hϰ.2.le.trans (min_le_left _ _)).trans (by norm_num)
  have hδ : δ ≤ ϰ := by
    simpa only [δ, deltaLossOf, pow_one] using
      pow_le_pow_of_le_one hϰ.1.le hϰone (by decide : 1 ≤ 256)
  have hκ : κ ≤ ϰ := by
    simpa only [κ, kappaOf, pow_one] using
      pow_le_pow_of_le_one hϰ.1.le hϰone (by decide : 1 ≤ 64)
  have hδ₀ : 0 ≤ δ := pow_nonneg hϰ.1.le _
  have hbudget : 3 * δ + κ < 1 - 2 * q := by
    have hlt := hϰ.2.trans_le (min_le_right _ _)
    linarith only [hδ, hκ, hlt]
  intro T H hT hT₁ hH hbound
  change H ≤ 2 * T ^ (-q) at hbound
  have hHpow (n : ℕ) : H ^ n ≤ (2 : ℝ) ^ n * T ^ (-q * (n : ℝ)) := calc
    _ ≤ (2 * T ^ (-q)) ^ n := pow_le_pow_left₀ hH hbound n
    _ = _ := by rw [mul_pow, Real.rpow_mul_natCast hT.le]
  have hweighted {a b : ℝ} (n m : ℕ) (hb : b ≤ a + -q * (n : ℝ)) :
      T ^ a * H ^ (n + m) ≤ (2 : ℝ) ^ n * (T ^ b * H ^ m) := by
    have hpower : T ^ a * H ^ n ≤ (2 : ℝ) ^ n * T ^ b := calc
      _ ≤ T ^ a * ((2 : ℝ) ^ n * T ^ (-q * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (hHpow n) (by positivity)
      _ = (2 : ℝ) ^ n * T ^ (a + -q * (n : ℝ)) := by
        rw [Real.rpow_add hT]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hT hT₁ hb) (by positivity)
    rw [pow_add, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpower (pow_nonneg hH _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hweighted (a := 1 - 2 * δ - κ) (b := δ) 2 0 (by
      norm_num
      linarith only [hbudget])
    simpa only [Nat.add_zero, pow_zero, mul_one, show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  · have h := hweighted (a := 1 - 4 * δ - κ) (b := -δ) 2 1 (by
      norm_num
      linarith only [hbudget])
    simpa only [pow_one, show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  · have h := hweighted (a := 1 - 3 * δ - κ) (b := -(3 * δ)) 2 2 (by
      norm_num
      linarith only [hbudget, hδ₀])
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  · have h := hweighted (a := 2 - 4 * δ - 2 * κ) (b := -(3 * δ)) 4 2 (by
      norm_num
      linarith only [hbudget, hδ₀])
    simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using h
  · have h := hweighted (a := 1 - 4 * δ - κ) (b := -(3 * δ)) 2 2 (by
      norm_num
      linarith only [hbudget, hδ₀])
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using h

end Parameters

end YangMillsGlobal

end

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (A1, L9206–9209).
A1, the displayed inequality of L9206–9209 (with `M_T(B,10) ≤ Λ_T`, L9205): under
`Λ_T(F_B) ≤ T^{−δ}` and `max(‖φ₀⁺‖_{Lʳ}, ‖φ₀⁻‖_{𝒞^{−κ}_{B(0),T}}) ≤ T^{−1/γ₀}`, the left side of
`eq:Sdet-higgsdet-main-prop-smallness-assumption` is at most
`T^{−δ} (T^{1/2−1/r} T^{−1/γ₀} + T^{(1−κ)/2} T^{−1/γ₀})`. No parameter regime is needed. -/
theorem deterministicSmallness_le_of_assumptions (S : YMHSetting n 𝔤 V)
    {C₀ ϰ γ₀ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {h₀ : Torus2 → V} {Hrough₀ : TestDual V}
    (hT : 0 < T)
    (hloss : lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)))
    (hdata : max (eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume)
        (covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) T B Hrough₀) ≤
      ENNReal.ofReal (T ^ (-γ₀⁻¹))) :
    deterministicSmallness S C₀ (kappaOf ϰ) (rOf ϰ) T B h₀ Hrough₀ ≤
      ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) *
        (ENNReal.ofReal (T ^ (1 / 2 - 1 / rOf ϰ)) * ENNReal.ofReal (T ^ (-γ₀⁻¹)) +
          ENNReal.ofReal (T ^ ((1 - kappaOf ϰ) / 2)) * ENNReal.ofReal (T ^ (-γ₀⁻¹))) := by
  -- The fixed statement assumes positive time; the order comparison holds independently.
  have _ := hT
  unfold deterministicSmallness
  exact mul_le_mul' ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B).trans hloss)
    (add_le_add (mul_le_mul' le_rfl ((le_max_left _ _).trans hdata))
      (mul_le_mul' le_rfl ((le_max_right _ _).trans hdata)))

private theorem deterministicSmallness_parameter_bounds {γ₀ : ℝ} (hγ₀ : 2 < γ₀) :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      0 < 1 / 2 - (rOf ϰ)⁻¹ - γ₀⁻¹ - deltaLossOf ϰ ∧
      0 < (1 - kappaOf ϰ) / 2 - γ₀⁻¹ - deltaLossOf ϰ := by
  have hInv : γ₀⁻¹ < 1 / 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ₀
  have hϰ : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), 0 < ϰ := self_mem_nhdsWithin
  have hϰCap : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ϰ < min (1 / 2) ((1 / 2 - γ₀⁻¹) / 3) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by norm_num) (by linarith)))
  filter_upwards [hϰ, hϰCap] with ϰ hϰ hϰCap
  obtain ⟨hϰ₁, hϰ₂⟩ := lt_min_iff.mp hϰCap
  have hpow (m : ℕ) (hm : m ≠ 0) : ϰ ^ m ≤ ϰ :=
    pow_le_of_le_one hϰ.le (by linarith) hm
  have hκ : kappaOf ϰ ≤ ϰ := hpow 64 (by decide)
  have hδ : deltaLossOf ϰ ≤ ϰ := hpow 256 (by decide)
  have hInvR : (rOf ϰ)⁻¹ = ϰ ^ (128 : ℕ) := by
    unfold rOf
    rw [zpow_neg, inv_inv]
    rfl
  have hr : (rOf ϰ)⁻¹ ≤ ϰ := hInvR.le.trans (hpow 128 (by decide))
  exact ⟨by linarith only [hϰ, hϰ₂, hr, hδ], by linarith only [hϰ, hϰ₂, hκ, hδ]⟩

/-- Internal (A2, L9211).
A2, the conclusion of L9211: for `γ₀ > 2` fixed before `ϰ` (R-027 (7)), eventually in `ϰ`,
for every threshold `c₁ > 0` there is a horizon `T₀ ∈ (0, 1/128]` such that Assumptions B and
higgs-initial (only the loss bound and the data bound are used) give
`eq:Sdet-higgsdet-main-prop-smallness-assumption` with constant `c₁`. The constant `C₀` of
`Λ_T` and `M_T` is arbitrary and the same in both. -/
theorem eventually_deterministicSmallness_le_of_assumptions (S : YMHSetting n 𝔤 V)
    {γ₀ : ℝ} (hγ₀ : 2 < γ₀) :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ c₁ : ℝ, 0 < c₁ → ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
      ∀ {C₀ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {h₀ : Torus2 → V} {Hrough₀ : TestDual V},
        0 < T → T ≤ T₀ →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        max (eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume)
            (covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) T B Hrough₀) ≤
          ENNReal.ofReal (T ^ (-γ₀⁻¹)) →
        deterministicSmallness S C₀ (kappaOf ϰ) (rOf ϰ) T B h₀ Hrough₀ ≤ ENNReal.ofReal c₁ := by
  filter_upwards [deterministicSmallness_parameter_bounds hγ₀] with ϰ hϰ
  intro c₁ hc₁
  obtain ⟨ε, hε, hSmall⟩ := AdmissibleRestart.exists_higgs_smallness_threshold hc₁ hϰ.1 hϰ.2
  refine ⟨min ε (1 / 128), ⟨lt_min hε (by norm_num), min_le_right _ _⟩, ?_⟩
  intro C₀ T B h₀ Hrough₀ hT hT₀ hloss hdata
  unfold deterministicSmallness
  rw [one_div (rOf ϰ)]
  exact hSmall hT (hT₀.trans (min_le_left _ _))
    ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B).trans hloss)
    ((le_max_left _ _).trans hdata) ((le_max_right _ _).trans hdata)

end YangMillsGlobal.Proofs

end
