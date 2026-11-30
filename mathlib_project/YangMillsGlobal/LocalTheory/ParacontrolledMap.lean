/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Renorm.CasimirGV
public import YangMillsGlobal.Frozen.Renorm.CasimirVG
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Params.ThetaPrimeOf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Frozen.Renorm.InnerBil
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.SchauderAndParaproduct
import YangMillsGlobal.LocalTheory.WeightedSpaces

/-!
# Counterterms and trichotomy exponents for the paracontrolled map

Internal helpers for issue #105 from `Yang-Mills_Global.tex` L1108–1112, L3312–3405,
L10153–10283 and L10493–10565 (§8.3–8.4 and the Casimir identities used there).
-/

public section

open Set Filter
open scoped TensorProduct Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L1112, L8081, L10549, "the skew-symmetry of 𝐁"): 𝐁(u ⊗ v) = −𝐁(v ⊗ u). Pair both sides
with h ∈ 𝔤: by `inner_bil` (`intro:eq-bil`, L1108–1110), ⟨u, ρ_*(h) v⟩ = −⟨ρ_*(h) u, v⟩
= −⟨v, ρ_*(h) u⟩, since ρ_*(h) is skew (`YMHSetting.inner_rhoStar_left`). -/
theorem bil_tmul_swap (S : YMHSetting n 𝔤 V) (u v : V) :
    bil S (u ⊗ₜ[ℝ] v) = -bil S (v ⊗ₜ[ℝ] u) := by
  apply ext_inner_right ℝ
  intro h
  rw [inner_neg_left, inner_bil, inner_bil, ← real_inner_comm u (S.ρStar h v)]
  exact S.inner_rhoStar_left h v u

/-- Internal (L10545–10549, term `local:eq-paracontrolled-specific-2`): for every orthonormal
basis (v_m) of V and W ∈ 𝔤, Σ_m 𝐁(ρ_*(W) v_m ⊗ v_m) = −Cov^𝔤_V(W); so the renormalisation term
`4 · ¼ δ^k_ℓ (σ² + C_ρ) 𝐁(W^ℓ v_m ⊗ v^m)` equals `−(σ² + C_ρ) Cov^𝔤_V(W^k)`, as required by
`local:eq-paracontrolled-specific-2` (L10493–10495). By `bil_tmul_swap` termwise and the definition
of `casimirGV` (L3312). -/
theorem sum_bil_rhoStar_tmul_eq_neg_casimirGV (S : YMHSetting n 𝔤 V) {μ : Type*} [Fintype μ]
    (v : OrthonormalBasis μ ℝ V) (W : 𝔤) :
    ∑ m, bil S (S.ρStar W (v m) ⊗ₜ[ℝ] v m) = -casimirGV S v W := by
  simp only [casimirGV, LinearMap.sum_apply, LinearMap.comp_apply,
    TensorProduct.mk_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => bil_tmul_swap S _ _

/-- Internal (L3390–3405, `prelim:lem-identity-Casrhog`): for all orthonormal bases (u_a) of 𝔤
and (v_m) of V and Φ ∈ V, Σ_m ρ_*(𝐁(v_m ⊗ Φ)) v_m = Cov^V_𝔤(Φ) = Σ_a ρ_*(u_a) ρ_*(u_a) Φ.
Expand 𝐁(v_m ⊗ Φ) = Σ_a ⟨𝐁(v_m ⊗ Φ), u_a⟩ u_a = Σ_a ⟨v_m, ρ_*(u_a) Φ⟩ u_a (`inner_bil`), swap the
sums, and use Σ_m ⟨v_m, w⟩ v_m = w (`OrthonormalBasis.sum_repr'`). -/
theorem sum_rhoStar_bil_tmul_eq_casimirVG (S : YMHSetting n 𝔤 V) {ι μ : Type*} [Fintype ι]
    [Fintype μ] (u : OrthonormalBasis ι ℝ 𝔤) (v : OrthonormalBasis μ ℝ V) (Φ : V) :
    ∑ m, S.ρStar (bil S (v m ⊗ₜ[ℝ] Φ)) (v m) = casimirVG S u Φ := by
  have hB : ∀ m, bil S (v m ⊗ₜ[ℝ] Φ) = ∑ a, inner ℝ (v m) (S.ρStar (u a) Φ) • u a := by
    intro m
    conv_lhs => rw [← u.sum_repr' (bil S (v m ⊗ₜ[ℝ] Φ))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_comm, inner_bil]
  simp only [hB, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply]
  rw [Finset.sum_comm]
  simp only [casimirVG, LinearMap.sum_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [← v.sum_repr' (S.ρStar (u a) Φ)]
  simp only [map_sum, map_smul]

/-- Internal (L10561–10565, term `local:eq-paracontrolled-specific-3`): with the factors in the
order printed there (φ in the first slot of 𝐁, as in `𝒟^F(𝐁(φ ⊲ ∇φ_lin))^j ⊳ ∇_j φ_lin`,
L10559), Σ_m ρ_*(𝐁(φ ⊗ v_m)) v_m = −Cov^V_𝔤(φ); with `δ^j_j = 2` the renormalisation
term `2 · ¼ δ^j_j (σ² + C_ρ) 𝐁(φ ⊗ v_m) v^m` equals `−(σ² + C_ρ) Cov^V_𝔤(φ)`, as required by
`local:eq-paracontrolled-specific-3` (L10496–10498). By `bil_tmul_swap` and
`sum_rhoStar_bil_tmul_eq_casimirVG` (the source cites only Casrhog at L10565; the sign also uses
the skew-symmetry of 𝐁, as at L10549). -/
theorem sum_rhoStar_bil_tmul_swap_eq_neg_casimirVG (S : YMHSetting n 𝔤 V) {ι μ : Type*}
    [Fintype ι] [Fintype μ] (u : OrthonormalBasis ι ℝ 𝔤) (v : OrthonormalBasis μ ℝ V) (φ : V) :
    ∑ m, S.ρStar (bil S (φ ⊗ₜ[ℝ] v m)) (v m) = -casimirVG S u φ := by
  rw [← sum_rhoStar_bil_tmul_eq_casimirVG S u v φ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [bil_tmul_swap S φ, map_neg, neg_apply]

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (L10531–10537, term `local:eq-paracontrolled-specific-1`): the Kronecker
bookkeeping of the renormalisation term, written with δ_{ab} = `if a = b then 1 else 0` on
`Fin 2` and the printed coefficient
`δ_{jk}(2δ^{jℓ}δ^{ik} − 2δ^{ℓi}δ^{kj} − δ^{kj}δ^{ℓi} + δ^{ik}δ^{jℓ})
  + δ^{ik}(2δ^{ℓj}δ_{kj} − δ^j_kδ^ℓ_j)`
summed over j, k: for every W ∈ 𝔤², constant c (= σ² + C_ρ) and linear map L (= Cov^𝔤_𝔤),
`Σ_ℓ 2 · ¼ · c · coeff(i, ℓ) L(W_ℓ) = −c L(W_i)`. The coefficient is
`(2 − 4 − 2 + 1) δ^{iℓ} + δ^{iℓ} = −2δ^{iℓ}` (the trace δ^j_j = 2 enters twice), checked by
`fin_cases` on i, ℓ. -/
theorem sum_kronecker_paracontrolled_specific_one (L : 𝔤 →ₗ[ℝ] 𝔤) (c : ℝ) (W : Fin 2 → 𝔤)
    (i : Fin 2) :
    ∑ ℓ : Fin 2, (2 * (1 / 4 : ℝ) * c *
        ∑ j : Fin 2, ∑ k : Fin 2,
          ((if j = k then 1 else 0) *
              (2 * (if j = ℓ then 1 else 0) * (if i = k then 1 else 0)
                - 2 * (if ℓ = i then 1 else 0) * (if k = j then 1 else 0)
                - (if k = j then 1 else 0) * (if ℓ = i then 1 else 0)
                + (if i = k then 1 else 0) * (if j = ℓ then 1 else 0))
            + (if i = k then 1 else 0) *
              (2 * (if ℓ = j then 1 else 0) * (if k = j then 1 else 0)
                - (if j = k then 1 else 0) * (if ℓ = j then 1 else 0)))) • L (W ℓ) =
      -(c • L (W i)) := by
  fin_cases i <;> simp [Fin.sum_univ_two] <;> module

private theorem power_le_one_sixteenth {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1 / 2)
    {m n : ℕ} (hmn : m + 4 ≤ n) : x ^ n ≤ x ^ m / 16 := by
  calc
    x ^ n ≤ x ^ (m + 4) :=
      pow_le_pow_of_le_one hx (hhalf.trans (by norm_num)) hmn
    _ = x ^ m * x ^ 4 := pow_add _ _ _
    _ ≤ x ^ m * (1 / 2 : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hhalf _) (pow_nonneg hx _)
    _ = x ^ m / 16 := by ring

private theorem trichotomy_sector_bounds {a b ε : ℝ} (hb : 1 ≤ b) (hε : 0 ≤ ε)
    (hab : a ≤ b ^ (1 - ε)) : a ≤ b ∧ a / b ≤ b ^ (-ε) := by
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  refine ⟨hab.trans ?_, ?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le hb
      (show 1 - ε ≤ 1 by linarith)).trans_eq (Real.rpow_one b)
  · calc
      a / b ≤ b ^ (1 - ε) / b := div_le_div_of_nonneg_right hab hbpos.le
      _ = b ^ (-ε) := by
        rw [show 1 - ε = -ε + 1 by ring, Real.rpow_add_one hbpos.ne',
          mul_div_cancel_right₀ _ hbpos.ne']

/-- Internal (L10153–10157, L10175, L10178–10200, closure of `local:eq-trichotomy-q0` and
`local:eq-trichotomy-r1` to `local:eq-trichotomy-e1`/`-e3`): with `δ = ϰ²⁵⁶`, `κ = ϰ⁶⁴`,
`θ = ϰ¹⁶`, `θ′ = ϰ⁸` (`prelim:eq-parameters`, L2499–2511) and ϰ small, for N_lo as in
`local:eq-N-lo`, `K, N ≥ N_lo` with `K ≁_{θ′} N` (i.e. `K ≤ N^{1−θ′}` or `N ≤ K^{1−θ′}`,
`local:eq-ll-theta`, L7940) and every exponent `p ≥ 1 − 2κ` (`p = 1` for q0, `p = 1 − 2κ` for r1):
`T^{−δ} K^{−1} N^{3κ} min(N/K, K/N)^p ≤ C K^{−1−2θ} N^{−κ}`.
Proof: `min ≤ 1` lowers p to `1 − 2κ`; `T^{−δ} ≤ 128^δ min(K, N)^{2δ}`
(`rpow_neg_le_of_isGreatest_lowScale_le`); in either sector the min is at most
`max(K, N)^{−θ′}`, and `2δ + 4κ + 2θ < θ′(1 − 2κ)`. -/
theorem eventually_trichotomy_q0_closure :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → ∀ Nlo : ℝ,
      IsGreatest
        {N : ℝ | N ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) ∧ N ≤ (32 * T) ^ (-(1 / 2 : ℝ))}
        Nlo →
      ∀ K N : ℝ, Nlo ≤ K → Nlo ≤ N → (K ≤ N ^ (1 - ϰ ^ 8) ∨ N ≤ K ^ (1 - ϰ ^ 8)) →
        ∀ p : ℝ, 1 - 2 * ϰ ^ 64 ≤ p →
          T ^ (-ϰ ^ 256) * K⁻¹ * N ^ (3 * ϰ ^ 64) * (min (N / K) (K / N)) ^ p ≤
            C * K ^ (-1 - 2 * ϰ ^ 16) * N ^ (-ϰ ^ 64) := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  let δ := ϰ ^ 256
  let κ := ϰ ^ 64
  let θ := ϰ ^ 16
  let ε := ϰ ^ 8
  have hδ : 0 ≤ δ := by positivity
  have hκ : 0 ≤ κ := by positivity
  have hθ : 0 ≤ θ := by positivity
  have hε : 0 ≤ ε := by positivity
  have hsmall {m n : ℕ} (h : m + 4 ≤ n) := power_le_one_sixteenth hϰ.1.le hϰ.2.le h
  have hκsmall : κ ≤ 1 / 16 := by
    simpa [κ] using hsmall (m := 0) (n := 64) (by decide)
  have hp₀ : 0 ≤ 1 - 2 * κ := by linarith only [hκsmall]
  have hgap : 2 * δ + 2 * θ + 4 * κ - ε * (1 - 2 * κ) ≤ 0 := by
    have hδle : δ ≤ ε / 16 := hsmall (by decide : 8 + 4 ≤ 256)
    have hθle : θ ≤ ε / 16 := hsmall (by decide : 8 + 4 ≤ 16)
    have hκle : κ ≤ ε / 16 := hsmall (by decide : 8 + 4 ≤ 64)
    have hgain := mul_le_mul_of_nonneg_left hκsmall hε
    linarith only [hδle, hθle, hκle, hgain, hε]
  let C := (128 : ℝ) ^ δ
  refine ⟨C, by positivity, ?_⟩
  intro T hT Nlo hNlo K N hK hN hsector p hp
  have hNlo₁ : 1 ≤ Nlo := by
    obtain ⟨j, rfl⟩ := hNlo.1.1
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hK₁ := hNlo₁.trans hK
  have hN₁ := hNlo₁.trans hN
  have hKpos := zero_lt_one.trans_le hK₁
  have hNpos := zero_lt_one.trans_le hN₁
  let M := max K N
  have hM : 1 ≤ M := hK₁.trans (le_max_left _ _)
  have hMpos := zero_lt_one.trans_le hM
  let r := min (N / K) (K / N)
  have hr : 0 < r := lt_min (div_pos hNpos hKpos) (div_pos hKpos hNpos)
  have hr₁ : r ≤ 1 := by
    rcases le_total K N with h | h
    · exact (min_le_right _ _).trans ((div_le_one hNpos).2 h)
    · exact (min_le_left _ _).trans ((div_le_one hKpos).2 h)
  have hrM : r ≤ M ^ (-ε) := by
    rcases hsector with h | h
    · obtain ⟨hKN, hratio⟩ := trichotomy_sector_bounds hN₁ hε h
      simpa only [M, max_eq_right hKN] using (min_le_right (N / K) (K / N)).trans hratio
    · obtain ⟨hNK, hratio⟩ := trichotomy_sector_bounds hK₁ hε h
      simpa only [M, max_eq_left hNK] using (min_le_left (N / K) (K / N)).trans hratio
  have hrp : r ^ p ≤ M ^ (-(ε * (1 - 2 * κ))) := by
    calc
      r ^ p ≤ r ^ (1 - 2 * κ) := Real.rpow_le_rpow_of_exponent_ge hr hr₁ hp
      _ ≤ (M ^ (-ε)) ^ (1 - 2 * κ) := Real.rpow_le_rpow hr.le hrM hp₀
      _ = M ^ (-(ε * (1 - 2 * κ))) := by rw [← Real.rpow_mul hMpos.le, neg_mul]
  have htime : T ^ (-δ) ≤ C * M ^ (2 * δ) := by
    have h := rpow_neg_le_of_isGreatest_lowScale_le hT hNlo
      (show 0 ≤ 2 * δ by positivity) (hK.trans (le_max_left K N))
    rw [show 2 * δ / 2 = δ by ring, Real.mul_rpow (by norm_num) hT.le,
      Real.rpow_neg hMpos.le] at h
    rw [Real.rpow_neg hT.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hT _)]
    calc
      1 = (M ^ (2 * δ))⁻¹ * M ^ (2 * δ) := (inv_mul_cancel₀
        (Real.rpow_pos_of_pos hMpos _).ne').symm
      _ ≤ (C * T ^ δ) * M ^ (2 * δ) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = C * M ^ (2 * δ) * T ^ δ := by ring
  have hweighted : T ^ (-δ) * K ^ (2 * θ) * N ^ (4 * κ) * r ^ p ≤ C := by
    have hKpow : K ^ (2 * θ) ≤ M ^ (2 * θ) :=
      Real.rpow_le_rpow hKpos.le (le_max_left _ _) (by positivity)
    have hNpow : N ^ (4 * κ) ≤ M ^ (4 * κ) :=
      Real.rpow_le_rpow hNpos.le (le_max_right _ _) (by positivity)
    calc
      _ ≤ C * M ^ (2 * δ) * M ^ (2 * θ) * M ^ (4 * κ) *
          M ^ (-(ε * (1 - 2 * κ))) :=
        mul_le_mul (mul_le_mul (mul_le_mul htime hKpow (by positivity) (by positivity))
          hNpow (by positivity) (by positivity)) hrp (by positivity) (by positivity)
      _ = C * M ^ (2 * δ + 2 * θ + 4 * κ - ε * (1 - 2 * κ)) := by
        rw [Real.rpow_sub hMpos, Real.rpow_add hMpos, Real.rpow_add hMpos,
          div_eq_mul_inv, ← Real.rpow_neg hMpos.le, ← mul_assoc, ← mul_assoc,
          ← mul_assoc]
      _ ≤ C := by
        simpa only [Real.rpow_zero, mul_one] using mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hM hgap) (show 0 ≤ C by positivity)
  calc
    _ = (T ^ (-δ) * K ^ (2 * θ) * N ^ (4 * κ) * r ^ p) *
        (K ^ (-1 - 2 * θ) * N ^ (-κ)) := by
      change T ^ (-δ) * K⁻¹ * N ^ (3 * κ) * r ^ p = _
      have hKfactor : K⁻¹ = K ^ (2 * θ) * K ^ (-1 - 2 * θ) := calc
        _ = K ^ (-1 : ℝ) := (Real.rpow_neg_one K).symm
        _ = K ^ (2 * θ + (-1 - 2 * θ)) := by congr 1; ring
        _ = _ := Real.rpow_add hKpos _ _
      have hNfactor : N ^ (3 * κ) = N ^ (4 * κ) * N ^ (-κ) := calc
        _ = N ^ (4 * κ + -κ) := by congr 1; ring
        _ = _ := Real.rpow_add hNpos _ _
      rw [hKfactor, hNfactor]
      ring
    _ ≤ C * (K ^ (-1 - 2 * θ) * N ^ (-κ)) :=
      mul_le_mul_of_nonneg_right hweighted (by positivity)
    _ = _ := by rw [mul_assoc]

/-- Internal (L10216–10223, closure of `local:eq-trichotomy-q1` to `local:eq-trichotomy-e2`):
with `κ = ϰ⁶⁴`, `θ = ϰ¹⁶`, `θ′ = ϰ⁸`, `λ = ϰ⁴` and ϰ small, for `K, N ≥ 1` with `K ≁_{θ′} N`,
`min(N^{2κ} N/K, (KN)^{2κ} (K/N)^λ + K^{−λ}) ≤ 2 K^{−2θ}`
(the common factor `T^{1/2−λ} K^{−1} N^{−κ}` of q1 and e2 is dropped). If `N ≤ K^{1−θ′}`, the first
argument is `≤ K^{2κ−θ′} ≤ K^{−2θ}`; if `K ≤ N^{1−θ′}`, then `(KN)^{2κ}(K/N)^λ ≤ N^{4κ−λθ′}
≤ N^{−2θ} ≤ K^{−2θ}` ("`λθ′` is much larger than `θ`", L10223) and `K^{−λ} ≤ K^{−2θ}`. -/
theorem eventually_trichotomy_q1_closure :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ K N : ℝ, 1 ≤ K → 1 ≤ N →
      (K ≤ N ^ (1 - ϰ ^ 8) ∨ N ≤ K ^ (1 - ϰ ^ 8)) →
        min (N ^ (2 * ϰ ^ 64) * (N / K))
            ((K * N) ^ (2 * ϰ ^ 64) * (K / N) ^ (ϰ ^ 4) + K ^ (-ϰ ^ 4)) ≤
          2 * K ^ (-2 * ϰ ^ 16) := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  let κ := ϰ ^ 64
  let θ := ϰ ^ 16
  let ε := ϰ ^ 8
  let lam := ϰ ^ 4
  have hκ : 0 ≤ κ := by positivity
  have hθ : 0 ≤ θ := by positivity
  have hε : 0 ≤ ε := by positivity
  have hlam : 0 ≤ lam := by positivity
  have hsmall {m n : ℕ} (h : m + 4 ≤ n) := power_le_one_sixteenth hϰ.1.le hϰ.2.le h
  have hgap₁ : 2 * κ - ε ≤ -2 * θ := by
    have hκle : κ ≤ ε / 16 := hsmall (by decide : 8 + 4 ≤ 64)
    have hθle : θ ≤ ε / 16 := hsmall (by decide : 8 + 4 ≤ 16)
    linarith only [hκle, hθle, hε]
  have hgap₂ : 4 * κ - ε * lam ≤ -2 * θ := by
    have hprod_exp : ε * lam = ϰ ^ 12 := (pow_add ϰ 8 4).symm
    have hκle : κ ≤ ϰ ^ 12 / 16 := hsmall (by decide : 12 + 4 ≤ 64)
    have hθle : θ ≤ ϰ ^ 12 / 16 := hsmall (by decide : 12 + 4 ≤ 16)
    rw [hprod_exp]
    linarith only [hκle, hθle, show 0 ≤ ϰ ^ 12 by positivity]
  have hgap₃ : -lam ≤ -2 * θ := by
    have hθle : θ ≤ lam / 16 := hsmall (by decide : 4 + 4 ≤ 16)
    linarith only [hθle, hlam]
  intro K N hK hN hsector
  have hKpos := zero_lt_one.trans_le hK
  have hNpos := zero_lt_one.trans_le hN
  change min (N ^ (2 * κ) * (N / K)) ((K * N) ^ (2 * κ) * (K / N) ^ lam + K ^ (-lam)) ≤
    2 * K ^ (-2 * θ)
  rcases hsector with h | h
  · obtain ⟨hKN, hratio⟩ := trichotomy_sector_bounds hN hε h
    refine (min_le_right _ _).trans ?_
    have hprod : (K * N) ^ (2 * κ) ≤ N ^ (4 * κ) := by
      calc
        _ ≤ (N * N) ^ (2 * κ) := Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_right hKN hNpos.le) (by positivity)
        _ = _ := by
          rw [Real.mul_rpow hNpos.le hNpos.le, ← Real.rpow_add hNpos,
            show 2 * κ + 2 * κ = 4 * κ by ring]
    have hterm : (K * N) ^ (2 * κ) * (K / N) ^ lam ≤ K ^ (-2 * θ) := by
      calc
        _ ≤ N ^ (4 * κ) * (N ^ (-ε)) ^ lam :=
          mul_le_mul hprod (Real.rpow_le_rpow (by positivity) hratio hlam)
            (by positivity) (by positivity)
        _ = N ^ (4 * κ - ε * lam) := by
          rw [← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos, neg_mul, ← sub_eq_add_neg]
        _ ≤ N ^ (-2 * θ) := Real.rpow_le_rpow_of_exponent_le hN hgap₂
        _ ≤ K ^ (-2 * θ) := Real.rpow_le_rpow_of_nonpos hKpos hKN (by linarith only [hθ])
    have htail := Real.rpow_le_rpow_of_exponent_le hK hgap₃
    calc
      _ ≤ K ^ (-2 * θ) + K ^ (-2 * θ) := add_le_add hterm htail
      _ = _ := (two_mul _).symm
  · obtain ⟨hNK, hratio⟩ := trichotomy_sector_bounds hK hε h
    refine (min_le_left _ _).trans ?_
    calc
      _ ≤ K ^ (2 * κ) * K ^ (-ε) :=
        mul_le_mul (Real.rpow_le_rpow hNpos.le hNK (by positivity)) hratio
          (by positivity) (by positivity)
      _ = K ^ (2 * κ - ε) := by
        rw [Real.rpow_neg hKpos.le, ← div_eq_mul_inv, ← Real.rpow_sub hKpos]
      _ ≤ K ^ (-2 * θ) := Real.rpow_le_rpow_of_exponent_le hK hgap₁
      _ ≤ 2 * K ^ (-2 * θ) := by linarith only [Real.rpow_nonneg hKpos.le (-2 * θ)]

/-- Internal (L10238–10268, first summand of `local:eq-trichotomy-p1`): with `λ = ϰ⁴`,
`ϱ₁ = ϰ³²`, `κ = ϰ⁶⁴`, `1/r = ϰ¹²⁸`, `δ = ϰ²⁵⁶`, `η₁ = −1 + ϱ₁ − κ` and ϰ small, the choice
`α = −λ` satisfies the three printed conditions `α ≤ −κ`, `α ≥ η₁ + 2κ`, `(α − 2κ) + α > −1`;
moreover `2/r ≤ 2κ` (so `K^{2/r} N^{2κ} ≤ (KN)^{2κ}` for `K ≥ 1`) and the resulting power of T,
`−δ + (1 + α − ϱ₁ − κ)/2`, is at least `1/2 − λ` (L10263–10266), since `λ/2 ≥ (ϱ₁ + κ)/2 + δ`. -/
theorem eventually_trichotomy_q1_first_summand_exponents :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      -ϰ ^ 4 ≤ -ϰ ^ 64 ∧ (-1 + ϰ ^ 32 - ϰ ^ 64) + 2 * ϰ ^ 64 ≤ -ϰ ^ 4 ∧
        -1 < (-ϰ ^ 4 - 2 * ϰ ^ 64) + -ϰ ^ 4 ∧ 2 * ϰ ^ 128 ≤ 2 * ϰ ^ 64 ∧
        (1 / 2 : ℝ) - ϰ ^ 4 ≤ -ϰ ^ 256 + (1 + -ϰ ^ 4 - ϰ ^ 32 - ϰ ^ 64) / 2 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hsmall {m n : ℕ} (h : m + 4 ≤ n) := power_le_one_sixteenth hϰ.1.le hϰ.2.le h
  have h₄ : ϰ ^ 4 ≤ 1 / 16 := by simpa using hsmall (m := 0) (n := 4) (by decide)
  have h₄₀ : 0 ≤ ϰ ^ 4 := by positivity
  have h₆₄₀ : 0 ≤ ϰ ^ 64 := by positivity
  have h₃₂ := hsmall (by decide : 4 + 4 ≤ 32)
  have h₆₄ := hsmall (by decide : 4 + 4 ≤ 64)
  have h₁₂₈ := hsmall (by decide : 64 + 4 ≤ 128)
  have h₂₅₆ := hsmall (by decide : 4 + 4 ≤ 256)
  exact ⟨by linarith only [h₆₄, h₄₀], by linarith only [h₄, h₃₂, h₆₄],
    by linarith only [h₄, h₆₄], by linarith only [h₁₂₈, h₆₄₀],
    by linarith only [h₄₀, h₃₂, h₆₄, h₂₅₆]⟩

/-- Internal (L10268–10283, second summand of `local:eq-trichotomy-p1`): with
`λ = ϰ⁴`, `θ = ϰ¹⁶`, `ϱ₁ = ϰ³²`, `κ = ϰ⁶⁴`, `1/r = ϰ¹²⁸`, `δ = ϰ²⁵⁶`, `η₁ = −1 + ϱ₁ − κ` and ϰ
small, the printed choice `(α, β, γ, ν, η) = (−2κ, 1 − ϱ₁, −2ϱ₁/θ, η₁, η₁)` satisfies every
hypothesis of `local:lem-high-low` (`η, ν ≤ 0` of L9133, `local:eq-high-low-c1a`, `-c1b`,
L9135–9136; `−1 − η < α` is kept as printed, Q11; `η ≤ ν` holds trivially as `η = ν`); the exponent
`−1 + λ + 2ϱ₁/θ` of `K^{−2+2ϱ₁/θ} = K^{−1−λ} K^{−1+λ+2ϱ₁/θ}`
is `≤ 0` (so `K ≥ N_lo` turns it into `T^{(1−λ)/2 − ϱ₁/θ}`, L10278–10281); and the total power of
T, `−δ + ϱ₁/θ − (1−θ)/(2θ)(ϱ₁ + 2κ) − 1/r − 2κ + (1−λ)/2 − ϱ₁/θ`, is at least `1/2 − λ`
("`λ` is much larger than `ϱ₁/θ`", L10283). Here `ϱ₁/θ = ϰ¹⁶`, and `ε = κ` in
`local:eq-high-low-e1`. -/
theorem eventually_trichotomy_q1_highLow_exponents :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      (-1 - (-1 + ϰ ^ 32 - ϰ ^ 64) < -2 * ϰ ^ 64 ∧ -2 * ϰ ^ 64 < 0) ∧
        (0 < 1 - ϰ ^ 32 ∧ 1 - ϰ ^ 32 < 1) ∧
        (-1 < -1 + ϰ ^ 32 - ϰ ^ 64 ∧ -1 + ϰ ^ 32 - ϰ ^ 64 ≤ 0) ∧
        (1 - ϰ ^ 16) * (1 - -2 * ϰ ^ 64 - (1 - ϰ ^ 32)) < ϰ ^ 16 * (1 + -2 * ϰ ^ 64) ∧
        -2 * ϰ ^ 32 / ϰ ^ 16 + (-1 + ϰ ^ 32 - ϰ ^ 64) - (-1 + ϰ ^ 32 - ϰ ^ 64) <
          -2 * ϰ ^ 64 - (1 - ϰ ^ 16) / ϰ ^ 16 * (1 - -2 * ϰ ^ 64 - (1 - ϰ ^ 32)) - 2 * ϰ ^ 128 ∧
        -1 + ϰ ^ 4 + 2 * ϰ ^ 32 / ϰ ^ 16 ≤ 0 ∧
        (1 / 2 : ℝ) - ϰ ^ 4 ≤
          -ϰ ^ 256 + ϰ ^ 32 / ϰ ^ 16 - (1 - ϰ ^ 16) / (2 * ϰ ^ 16) * (ϰ ^ 32 + 2 * ϰ ^ 64)
            - ϰ ^ 128 - 2 * ϰ ^ 64 + (1 - ϰ ^ 4) / 2 - ϰ ^ 32 / ϰ ^ 16 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hsmall {m n : ℕ} (h : m + 4 ≤ n) := power_le_one_sixteenth hϰ.1.le hϰ.2.le h
  have h₄ : ϰ ^ 4 ≤ 1 / 16 := by simpa using hsmall (m := 0) (n := 4) (by decide)
  have h₁₆ := hsmall (by decide : 4 + 4 ≤ 16)
  have h₃₂ := hsmall (by decide : 16 + 4 ≤ 32)
  have h₆₄ := hsmall (by decide : 32 + 4 ≤ 64)
  have h₆₄θ := hsmall (by decide : 16 + 4 ≤ 64)
  have h₁₂₈ := hsmall (by decide : 16 + 4 ≤ 128)
  have h₄₈ := hsmall (by decide : 16 + 4 ≤ 48)
  have h₂₅₆ := hsmall (by decide : 4 + 4 ≤ 256)
  have h₁₆pos : 0 < ϰ ^ 16 := pow_pos hϰ.1 _
  have h₃₂pos : 0 < ϰ ^ 32 := pow_pos hϰ.1 _
  have h₆₄pos : 0 < ϰ ^ 64 := pow_pos hϰ.1 _
  have h₄₀ : 0 ≤ ϰ ^ 4 := by positivity
  have h₄₈₀ : 0 ≤ ϰ ^ 48 := by positivity
  have h₆₄one : ϰ ^ 64 ≤ 1 / 16 := by
    simpa using hsmall (m := 0) (n := 64) (by decide)
  have h₁₆one : ϰ ^ 16 ≤ 1 := by linarith only [h₄, h₁₆]
  have h₃₂one : ϰ ^ 32 < 1 := by linarith only [h₃₂, h₁₆one]
  have h₃₂factor : ϰ ^ 32 = ϰ ^ 16 * ϰ ^ 16 := pow_add ϰ 16 16
  have h₆₄factor : ϰ ^ 64 = ϰ ^ 16 * ϰ ^ 48 := pow_add ϰ 16 48
  have hratio : ϰ ^ 32 / ϰ ^ 16 = ϰ ^ 16 := by
    apply (div_eq_iff h₁₆pos.ne').2
    exact h₃₂factor
  have hproduct : (1 - ϰ ^ 16) * (ϰ ^ 32 + 2 * ϰ ^ 64) ≤ ϰ ^ 32 + 2 * ϰ ^ 64 :=
    mul_le_of_le_one_left (by positivity) (by linarith only [h₁₆pos])
  have hcross : (1 - ϰ ^ 16) / ϰ ^ 16 * (ϰ ^ 32 + 2 * ϰ ^ 64) =
      (1 - ϰ ^ 16) * (ϰ ^ 16 + 2 * ϰ ^ 48) := by
    conv_lhs => rw [h₃₂factor, h₆₄factor]
    field_simp [h₁₆pos.ne']
  have hcrossle : (1 - ϰ ^ 16) * (ϰ ^ 16 + 2 * ϰ ^ 48) ≤ ϰ ^ 16 + 2 * ϰ ^ 48 :=
    mul_le_of_le_one_left (by positivity) (by linarith only [h₁₆pos])
  refine ⟨⟨by linarith only [h₆₄, h₃₂pos], by linarith only [h₆₄pos]⟩,
    ⟨by linarith only [h₃₂one], by linarith only [h₃₂pos]⟩,
    ⟨by linarith only [h₆₄, h₃₂pos], by linarith only [h₃₂one, h₆₄pos]⟩,
    ?_, ?_, ?_, ?_⟩
  · have hgain := mul_le_mul_of_nonneg_left h₆₄one h₁₆pos.le
    linarith only [h₃₂, h₆₄θ, hproduct, hgain, h₁₆pos]
  · rw [show 1 - -2 * ϰ ^ 64 - (1 - ϰ ^ 32) = ϰ ^ 32 + 2 * ϰ ^ 64 by ring,
      hcross, show -2 * ϰ ^ 32 / ϰ ^ 16 = -2 * (ϰ ^ 32 / ϰ ^ 16) by ring, hratio]
    linarith only [hcrossle, h₆₄θ, h₁₂₈, h₄₈, h₁₆pos]
  · rw [show 2 * ϰ ^ 32 / ϰ ^ 16 = 2 * (ϰ ^ 32 / ϰ ^ 16) by ring, hratio]
    linarith only [h₄, h₁₆]
  · rw [hratio, show (1 - ϰ ^ 16) / (2 * ϰ ^ 16) * (ϰ ^ 32 + 2 * ϰ ^ 64) =
      ((1 - ϰ ^ 16) / ϰ ^ 16 * (ϰ ^ 32 + 2 * ϰ ^ 64)) / 2 by ring, hcross]
    linarith only [hcrossle, h₄₈, h₂₅₆, h₁₂₈, h₆₄θ, h₁₆, h₄₀]

namespace Proofs

open scoped ENNReal

local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

private theorem xStructure_rpow_neg_le {T X b : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128)
    (hb : 0 ≤ b) (hX : lowDyadicScale T ≤ X) :
    X ^ (-b) ≤ (128 : ℝ) ^ (b / 2) * T ^ (b / 2) := by
  rw [← Real.mul_rpow (by norm_num) hT.le]
  exact rpow_neg_le_of_isGreatest_lowScale_le hT (isGreatest_lowDyadicScale hT hT') hb hX

private theorem xStructure_cutoff_loss {T X b : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128)
    (hXpos : 0 < X) (hb : 0 ≤ b) (hX : lowDyadicScale T ≤ X) :
    T ^ (-b) ≤ (128 : ℝ) ^ b * X ^ (2 * b) := by
  have h := xStructure_rpow_neg_le hT hT' (show 0 ≤ 2 * b by positivity) hX
  rw [show 2 * b / 2 = b by ring, Real.rpow_neg hXpos.le,
    inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hXpos _)] at h
  rw [Real.rpow_neg hT.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hT _)]
  rwa [mul_right_comm] at h

private theorem xStructure_tsum_dyadic_tail {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      (∑' m : ℕ, if x ≤ d m then ENNReal.ofReal ((d m) ^ (-b)) else 0) ≤
        ENNReal.ofReal (C * x ^ (-b)) := by
  obtain ⟨C, hC, htail⟩ := sum_dyadic_tail_rpow_neg_le hb
  refine ⟨C, hC, fun x hx => ?_⟩
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let L := s.sup id + 1
  calc
    _ ≤ ∑ m ∈ Finset.range L, if x ≤ d m then ENNReal.ofReal ((d m) ^ (-b)) else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)))
        (fun _ _ _ => zero_le)
    _ ≤ _ := by
      rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal (htail x hx L)

/-- Internal (L10338–10371). Absorb the near-scale q4, p4 and p5 prefactors into the
localized majorant. -/
theorem xStructure_near_exponent_absorption :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ} {j l k : ℕ}, 0 < T → T ≤ 1 / 128 →
        lowDyadicScale T ≤ d j → lowDyadicScale T ≤ d l →
        let θ := thetaOf ϰ
        let θ' := thetaPrimeOf ϰ
        let a := reg1Of ϰ
        let κ := kappaOf ϰ
        let w := 2 * κ
        let δ := deltaLossOf ϰ
        let τ := (1 - lambda1Of ϰ) / 2
        let K := d j
        let M := d l
        let N := d k
        M ≤ N ^ (1 - θ) → (¬ K ≤ N ^ (1 - θ') ∧ ¬ N ≤ K ^ (1 - θ')) →
        let B := C * T ^ τ * K ^ (-1 - 2 * θ) * N ^ (-κ)
        T ^ (-(1 - w) / 2 - δ) * K ^ (-3 + w) * M ^ (-1 + a) * N ^ (1 + κ) ≤ B ∧
        T ^ (-δ) * (K ^ (-4 : ℝ) * M ^ (1 + a) + K ^ (-3 : ℝ) * M ^ a) * N ^ (1 + κ) ≤ B ∧
        T ^ (-(1 - w) / 2 - δ) * K ^ (-2 + w) * M ^ (-1 + a) * N ^ κ ≤ B := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  let θ := thetaOf ϰ
  let θ' := thetaPrimeOf ϰ
  let a := reg1Of ϰ
  let κ := kappaOf ϰ
  let δ := deltaLossOf ϰ
  let lam := lambda1Of ϰ
  let τ := (1 - lam) / 2
  have hsmall {m : ℕ} (hm : 6 ≤ m) : ϰ ^ m ≤ lam / 16 :=
    power_le_one_sixteenth hϰ.1.le hϰ.2.le hm
  have hlam : lam ≤ 1 / 4 := by
    change ϰ ^ 2 ≤ 1 / 4
    exact (pow_le_pow_left₀ hϰ.1.le hϰ.2.le 2).trans_eq (by norm_num)
  have ha : 0 ≤ a := pow_nonneg hϰ.1.le _
  have hκ : 0 ≤ κ := pow_nonneg hϰ.1.le _
  have hδ : 0 ≤ δ := pow_nonneg hϰ.1.le _
  have hθ : 0 ≤ θ := pow_nonneg hϰ.1.le _
  have hθ' : 0 ≤ θ' := pow_nonneg hϰ.1.le _
  have has : a ≤ lam / 16 := hsmall (by decide : 6 ≤ 32)
  have hκs : κ ≤ lam / 16 := hsmall (by decide : 6 ≤ 64)
  have hδs : δ ≤ lam / 16 := hsmall (by decide : 6 ≤ 256)
  have hθs : θ ≤ lam / 16 := hsmall (by decide : 6 ≤ 16)
  have hθ's : θ' ≤ lam / 16 := hsmall (by decide : 6 ≤ 8)
  have hden : (1 / 2 : ℝ) ≤ 1 - θ' := by linarith only [hlam, hθ's]
  have hdenPos : 0 < 1 - θ' := by linarith only [hden]
  have hexponent {i z : ℝ} (hi : i ≤ 2) (hz : z ≤ 2 * κ) :
      -2 - i + z + 2 * δ + (a + i + 2 * κ) / (1 - θ') ≤ -1 - 2 * θ - (1 - lam) := by
    have hdiv : (a + i + 2 * κ) / (1 - θ') ≤ i + 2 * (a + 2 * κ + 2 * θ') := by
      apply (div_le_iff₀ hdenPos).2
      have hmul := mul_le_mul_of_nonneg_right hi hθ'
      have hbound := mul_le_mul_of_nonneg_left hden
        (show 0 ≤ 2 * (a + 2 * κ + 2 * θ') by positivity)
      nlinarith only [hmul, hbound]
    linarith only [hdiv, hz, has, hκs, hδs, hθs, hθ's]
  let H := (128 : ℝ) ^ (1 / 2 : ℝ)
  let F := (128 : ℝ) ^ δ * (128 : ℝ) ^ τ
  refine ⟨(H + 2) * F, by positivity, ?_⟩
  intro T j l k hT hT' hK hM _ _ _ _ w _ _ K M N hlow hnear B
  have hK₁ : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hKpos : 0 < K := zero_lt_one.trans_le hK₁
  have hMpos : 0 < M := by dsimp only [M]; positivity
  have hN₁ : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hNpos : 0 < N := zero_lt_one.trans_le hN₁
  have hT₁ : T ≤ 1 := hT'.trans (by norm_num)
  have hMN : M ≤ N := (trichotomy_sector_bounds hN₁ hθ hlow).1
  have hnear' := (not_le_rpow_and_not_le_rpow_iff_max_rpow_lt_min
    (show θ' < 1 by linarith only [hdenPos]) hK₁ hN₁).1 hnear
  have hNK : N ^ (1 - θ') ≤ K :=
    (Real.rpow_le_rpow hNpos.le (le_max_right K N) hdenPos.le).trans
      (hnear'.le.trans (min_le_left K N))
  let Y := K ^ (1 / (1 - θ'))
  have hNY : N ≤ Y := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hNK
      (show 0 ≤ 1 / (1 - θ') by positivity)
    rw [← Real.rpow_mul hNpos.le, mul_one_div_cancel hdenPos.ne', Real.rpow_one] at h
    exact h
  have hMY : M ≤ Y := hMN.trans hNY
  have htime := xStructure_cutoff_loss hT hT' hKpos hδ hK
  have hburn := xStructure_rpow_neg_le hT hT' (show 0 ≤ 1 - lam by linarith only [hlam]) hK
  let G := (T ^ τ * K ^ (-1 - 2 * θ)) * N ^ (-κ)
  have hfinish {e m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
      (he : e + 2 * δ + (m + (n + κ)) / (1 - θ') ≤ -1 - 2 * θ - (1 - lam)) :
      T ^ (-δ) * K ^ e * M ^ m * N ^ n ≤ F * G := by
    have hfreq : M ^ m * N ^ (n + κ) ≤ K ^ ((m + (n + κ)) / (1 - θ')) := by
      calc
        _ ≤ Y ^ m * Y ^ (n + κ) := by gcongr
        _ = _ := by
          rw [← Real.rpow_add (show 0 < Y by positivity)]
          dsimp only [Y]
          rw [← Real.rpow_mul hKpos.le]
          congr 1
          ring
    have hdecay : T ^ (-δ) * K ^ e * (M ^ m * N ^ (n + κ)) ≤ F * (T ^ τ * K ^ (-1 - 2 * θ)) := by
      calc
        _ ≤ (128 : ℝ) ^ δ * K ^ (2 * δ) * K ^ e *
            K ^ ((m + (n + κ)) / (1 - θ')) := by gcongr
        _ = (128 : ℝ) ^ δ * K ^ (e + 2 * δ + (m + (n + κ)) / (1 - θ')) := by
          rw [Real.rpow_add hKpos, Real.rpow_add hKpos]
          ring
        _ ≤ (128 : ℝ) ^ δ * K ^ (-1 - 2 * θ - (1 - lam)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK₁ he) (by positivity)
        _ = (128 : ℝ) ^ δ * K ^ (-1 - 2 * θ) * K ^ (-(1 - lam)) := by
          rw [sub_eq_add_neg, Real.rpow_add hKpos, mul_assoc]
        _ ≤ (128 : ℝ) ^ δ * K ^ (-1 - 2 * θ) * ((128 : ℝ) ^ τ * T ^ τ) := by gcongr
        _ = _ := by dsimp only [F]; ring
    calc
      _ = T ^ (-δ) * K ^ e * M ^ m * (N ^ (n + κ) * N ^ (-κ)) := by
        rw [← Real.rpow_add hNpos, add_neg_cancel_right]
      _ ≤ F * G := by
        simpa only [G, mul_assoc] using
          mul_le_mul_of_nonneg_right hdecay (Real.rpow_nonneg hNpos.le (-κ))
  have hcancel : T ^ (-(1 - w) / 2 - δ) * M ^ (-1 + a) ≤ H * (T ^ (-δ) * M ^ a) := by
    have hMloss := xStructure_cutoff_loss hT hT' hMpos (by norm_num : 0 ≤ (1 / 2 : ℝ)) hM
    have hw : T ^ (w / 2) ≤ 1 := by
      rw [← Real.rpow_zero T]
      exact Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by positivity)
    calc
      _ = (T ^ (-(1 / 2 : ℝ)) * M ^ (-1 : ℝ)) * T ^ (w / 2) * (T ^ (-δ) * M ^ a) := by
        rw [show -(1 - w) / 2 - δ = (-(1 / 2 : ℝ) + w / 2) + (-δ) by ring,
          Real.rpow_add hT, Real.rpow_add hT, Real.rpow_add hMpos]
        ring
      _ ≤ (H * M ^ (2 * (1 / 2 : ℝ)) * M ^ (-1 : ℝ)) * 1 * (T ^ (-δ) * M ^ a) := by
        gcongr
      _ = _ := by
        rw [mul_one, mul_assoc H, ← Real.rpow_add hMpos,
          show 2 * (1 / 2 : ℝ) + -1 = 0 by norm_num, Real.rpow_zero, mul_one]
  have hwithTime {e n : ℝ} (hn : 0 ≤ n)
      (he : e + 2 * δ + (a + (n + κ)) / (1 - θ') ≤ -1 - 2 * θ - (1 - lam)) :
      T ^ (-(1 - w) / 2 - δ) * K ^ e * M ^ (-1 + a) * N ^ n ≤ H * (F * G) := by
    calc
      _ = (T ^ (-(1 - w) / 2 - δ) * M ^ (-1 + a)) * (K ^ e * N ^ n) := by ring
      _ ≤ (H * (T ^ (-δ) * M ^ a)) * (K ^ e * N ^ n) := by gcongr
      _ = H * (T ^ (-δ) * K ^ e * M ^ a * N ^ n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hfinish ha hn he) (by positivity)
  have hboundC : H * (F * G) ≤ B ∧ F * G + F * G ≤ B := by
    have hB : B = (H + 2) * (F * G) := by dsimp only [B, G]; ring
    rw [hB]
    have hFG : 0 ≤ F * G := by positivity
    have hHFG : 0 ≤ H * (F * G) := by positivity
    constructor <;> nlinarith only [hFG, hHFG]
  have hq4 := hwithTime (e := -3 + w) (n := 1 + κ) (by positivity) (by
    convert hexponent (i := 1) (z := w) (by norm_num) le_rfl using 1
    ring)
  have hp4₁ := hfinish (e := -4) (m := 1 + a) (n := 1 + κ) (by positivity) (by positivity) (by
    convert hexponent (i := 2) (z := 0) (by norm_num) (by positivity) using 1
    ring)
  have hp4₂ := hfinish (e := -3) (m := a) (n := 1 + κ) ha (by positivity) (by
    convert hexponent (i := 1) (z := 0) (by norm_num) (by positivity) using 1
    ring)
  have hp5 := hwithTime (e := -2 + w) (n := κ) hκ (by
    convert hexponent (i := 0) (z := w) (by norm_num) le_rfl using 1
    ring)
  refine ⟨hq4.trans hboundC.1, ?_, hp5.trans hboundC.1⟩
  rw [mul_add, add_mul]
  exact (add_le_add (by simpa only [mul_assoc] using hp4₁)
    (by simpa only [mul_assoc] using hp4₂)).trans hboundC.2

/-- Internal (L10389–10425). Sum the geometric majorants for r1, r2 and r3 on the
non-strict low–high sector and its exact complement. -/
theorem xStructure_sector_sums :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ} {j : ℕ}, 0 < T → T ≤ 1 / 128 → lowDyadicScale T ≤ d j →
        let θ := thetaOf ϰ
        let a := reg1Of ϰ
        let κ := kappaOf ϰ
        let θ' := thetaPrimeOf ϰ
        let τ := (1 - lambda1Of ϰ) / 2
        let K := d j
        let admissible := {v : ℕ × ℕ // lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2}
        let near := fun k : ℕ => ¬ K ≤ (d k) ^ (1 - θ') ∧ ¬ d k ≤ K ^ (1 - θ')
        let majorant := fun v : admissible =>
          if d v.1.1 ≤ (d v.1.2) ^ (1 - θ) then
            ENNReal.ofReal (T ^ τ * K ^ (-1 - 2 * θ) * (d v.1.2) ^ (-κ))
          else if near v.1.2 then
            ENNReal.ofReal (T ^ (-deltaLossOf ϰ) * (d v.1.1) ^ (-1 + a) *
              K ^ (-1 : ℝ) * (d v.1.2) ^ κ)
          else
            ENNReal.ofReal ((d v.1.1) ^ (-1 + a) * K ^ (-1 - 2 * θ) * (d v.1.2) ^ (-κ))
        (∑' v : admissible, majorant v) ≤ ENNReal.ofReal (C * T ^ τ * K ^ (-1 - 2 * θ)) := by
  classical
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  let θ := thetaOf ϰ
  let a := reg1Of ϰ
  let κ := kappaOf ϰ
  let θ' := thetaPrimeOf ϰ
  let τ := (1 - lambda1Of ϰ) / 2
  let δ := deltaLossOf ϰ
  let lam := lambda1Of ϰ
  let b := (1 - θ) * (1 - a) - κ
  have hd₁ (m : ℕ) : 1 ≤ d m := one_le_pow₀ (by norm_num)
  have hd (m : ℕ) : 0 < d m := zero_lt_one.trans_le (hd₁ m)
  have hsmall {m : ℕ} (hm : 6 ≤ m) : ϰ ^ m ≤ lam / 16 :=
    power_le_one_sixteenth hϰ.1.le hϰ.2.le hm
  have hlam : lam ≤ 1 / 4 := by
    change ϰ ^ 2 ≤ 1 / 4
    exact (pow_le_pow_left₀ hϰ.1.le hϰ.2.le 2).trans_eq (by norm_num)
  have hθ : 0 ≤ θ := pow_nonneg hϰ.1.le _
  have ha : 0 ≤ a := pow_nonneg hϰ.1.le _
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hθ' : 0 ≤ θ' := pow_nonneg hϰ.1.le _
  have hδ : 0 ≤ δ := pow_nonneg hϰ.1.le _
  have hθs : θ ≤ lam / 16 := hsmall (by decide : 6 ≤ 16)
  have has : a ≤ lam / 16 := hsmall (by decide : 6 ≤ 32)
  have hκs : κ ≤ lam / 16 := hsmall (by decide : 6 ≤ 64)
  have hθ's : θ' ≤ lam / 16 := hsmall (by decide : 6 ≤ 8)
  have hδs : δ ≤ lam / 16 := hsmall (by decide : 6 ≤ 256)
  have hτ : 0 ≤ τ := by dsimp [τ]; linarith only [hlam]
  have hα : 0 < 1 - a := by linarith only [has, hlam]
  have haLam : a ≤ lam := by linarith only [has, ha]
  have hbLower : 1 - a - θ - κ ≤ b := by dsimp [b]; nlinarith only [mul_nonneg hθ ha]
  have hbUpper : b ≤ 1 := by
    have := mul_le_of_le_one_left hα.le (sub_le_self 1 hθ)
    dsimp only [b]
    linarith only [this, ha, hκ]
  have hb : 0 < b := by linarith only [hbLower, has, hθs, hκs, hlam]
  have hgap : -1 + 2 * δ - (1 - θ') * b ≤ -1 - 2 * θ - (1 - lam) := by
    have := mul_le_of_le_one_right hθ' hbUpper
    nlinarith only [this, hbLower, hδs, hθs, has, hκs, hθ's, hθ]
  obtain ⟨A, hA, tailA⟩ := xStructure_tsum_dyadic_tail (show 0 < κ / 2 by positivity)
  obtain ⟨B, hB, tailB⟩ := xStructure_tsum_dyadic_tail hα
  obtain ⟨D, hD, tailD⟩ := xStructure_tsum_dyadic_tail hb
  obtain ⟨E, hE, tailE⟩ := xStructure_tsum_dyadic_tail hκ
  let C₂ := (128 : ℝ) ^ δ * (128 : ℝ) ^ τ
  let C₃ := (128 : ℝ) ^ ((1 - a) / 2)
  refine ⟨A * A + B * D * C₂ + B * E * C₃, by positivity, ?_⟩
  intro T j hT hT' hK _ _ _ _ _ K admissible near majorant
  have hK₁ : 1 ≤ K := hd₁ j
  have hKpos : 0 < K := hd j
  let X := lowDyadicScale T
  have hX : 0 < X :=
    lt_of_lt_of_le (by norm_num)
      (isGreatest_dyadic_lowScale_bounds hT hT' (isGreatest_lowDyadicScale hT hT')).1
  let P := T ^ τ * K ^ (-1 - 2 * θ)
  let R := T ^ (-δ) * K ^ (-1 : ℝ)
  let S := K ^ (-1 - 2 * θ)
  have hP : 0 ≤ P := by positivity
  have hS : 0 ≤ S := by positivity
  -- The low–high restriction lets us spend half the N decay on summing M.
  let r₁ := fun (k l : ℕ) =>
    ENNReal.ofReal (P * (d k) ^ (-(κ / 2))) * ENNReal.ofReal ((d l) ^ (-(κ / 2)))
  let r₂ := fun (k l : ℕ) =>
    if K ^ (1 - θ') ≤ d k then
      ENNReal.ofReal (R * (d k) ^ κ) *
        (if (d k) ^ (1 - θ) ≤ d l then ENNReal.ofReal ((d l) ^ (-(1 - a))) else 0)
    else 0
  let r₃ := fun (k l : ℕ) =>
    ENNReal.ofReal (S * (d k) ^ (-κ)) *
      (if X ≤ d l then ENNReal.ofReal ((d l) ^ (-(1 - a))) else 0)
  have hpt (v : admissible) : majorant v ≤
      r₁ v.1.2 v.1.1 + r₂ v.1.2 v.1.1 + r₃ v.1.2 v.1.1 := by
    dsimp only [majorant]
    split_ifs with hlow hnear
    · have hlk : d v.1.1 ≤ d v.1.2 := (trichotomy_sector_bounds (hd₁ _) hθ hlow).1
      refine (show _ ≤ r₁ v.1.2 v.1.1 from ?_).trans (le_self_add.trans le_self_add)
      dsimp only [r₁]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change P * (d v.1.2) ^ (-κ) ≤ _
      rw [show -κ = -(κ / 2) + -(κ / 2) by ring, Real.rpow_add (hd _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hd _) hlk
          (neg_nonpos.mpr (div_nonneg hκ.le (by norm_num)))) (by positivity)
    · refine (show _ ≤ r₂ v.1.2 v.1.1 from ?_).trans (le_add_self.trans le_self_add)
      dsimp only [r₂]
      rw [ite_eq_left (le_of_lt (lt_of_not_ge hnear.2)),
        ite_eq_left (le_of_lt (lt_of_not_ge hlow)),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [show -(1 - a) = -1 + a by ring]
      change T ^ (-δ) * (d v.1.1) ^ (-1 + a) * K ^ (-1 : ℝ) * (d v.1.2) ^ κ ≤
        T ^ (-δ) * K ^ (-1 : ℝ) * (d v.1.2) ^ κ * (d v.1.1) ^ (-1 + a)
      apply le_of_eq
      ring
    · refine (show _ ≤ r₃ v.1.2 v.1.1 from ?_).trans le_add_self
      dsimp only [r₃]
      rw [ite_eq_left v.property.1, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [show -(1 - a) = -1 + a by ring]
      change (d v.1.1) ^ (-1 + a) * K ^ (-1 - 2 * θ) * (d v.1.2) ^ (-κ) ≤
        K ^ (-1 - 2 * θ) * (d v.1.2) ^ (-κ) * (d v.1.1) ^ (-1 + a)
      apply le_of_eq
      ring
  have hfull {F : ℕ → ℕ → ℝ≥0∞} :
      (∑' v : admissible, F v.1.2 v.1.1) ≤ ∑' k : ℕ, ∑' l : ℕ, F k l := by
    rw [← tsum_prod]
    exact tsum_comp_le_tsum_of_injective
      (show Function.Injective (fun v : admissible => v.1.swap) from
        fun _ _ he => Subtype.ext (Prod.swap_injective he)) (fun p => F p.1 p.2)
  have htotal {s A : ℝ}
      (h : (∑' m : ℕ, if (1 : ℝ) ≤ d m then ENNReal.ofReal ((d m) ^ (-s)) else 0) ≤
        ENNReal.ofReal (A * (1 : ℝ) ^ (-s))) :
      (∑' m : ℕ, ENNReal.ofReal ((d m) ^ (-s))) ≤ ENNReal.ofReal A := by
    simpa only [hd₁, ite_true, Real.one_rpow, mul_one] using h
  have hA₀ := htotal (tailA 1 one_pos)
  have hE₀ := htotal (tailE 1 one_pos)
  have hr₁ : (∑' k : ℕ, ∑' l : ℕ, r₁ k l) ≤ ENNReal.ofReal (A * A * P) := by
    simp only [r₁, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      ENNReal.ofReal_mul hP]
    calc
      _ ≤ ENNReal.ofReal P * ENNReal.ofReal A * ENNReal.ofReal A := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hP, ← ENNReal.ofReal_mul (by positivity)]; ring_nf
  have hr₂ : (∑' k : ℕ, ∑' l : ℕ, r₂ k l) ≤ ENNReal.ofReal (B * D * C₂ * P) := by
    have hrow (k : ℕ) : (∑' l : ℕ, r₂ k l) ≤
        if K ^ (1 - θ') ≤ d k then ENNReal.ofReal (B * R) * ENNReal.ofReal ((d k) ^ (-b))
        else 0 := by
      by_cases hk : K ^ (1 - θ') ≤ d k
      · simp only [r₂, ite_eq_left hk, ENNReal.tsum_mul_left]
        calc
          _ ≤ ENNReal.ofReal (R * (d k) ^ κ) *
              ENNReal.ofReal (B * ((d k) ^ (1 - θ)) ^ (-(1 - a))) := by
            gcongr
            exact tailB _ (by positivity)
          _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← Real.rpow_mul (hd k).le, show -b = κ + (1 - θ) * (-(1 - a)) by
                dsimp only [b]; ring,
              Real.rpow_add (hd k)]
            congr 1
            ring
      · simp [r₂, hk]
    have hfactor (k : ℕ) : (if K ^ (1 - θ') ≤ d k then
        ENNReal.ofReal (B * R) * ENNReal.ofReal ((d k) ^ (-b)) else 0) =
        ENNReal.ofReal (B * R) *
          (if K ^ (1 - θ') ≤ d k then ENNReal.ofReal ((d k) ^ (-b)) else 0) := by
      rw [mul_ite, mul_zero]
    calc
      _ ≤ ENNReal.ofReal (B * R) * ENNReal.ofReal (D * (K ^ (1 - θ')) ^ (-b)) := by
        refine (tsum_le_tsum hrow).trans ?_
        simp only [hfactor, ENNReal.tsum_mul_left]
        gcongr
        exact tailD _ (by positivity)
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have htime : T ^ (-δ) ≤ (128 : ℝ) ^ δ * K ^ (2 * δ) :=
          xStructure_cutoff_loss hT hT' hKpos hδ hK
        have hburn := xStructure_rpow_neg_le hT hT' (show 0 ≤ 1 - lam by linarith) hK
        change K ^ (-(1 - lam)) ≤ (128 : ℝ) ^ τ * T ^ τ at hburn
        calc
          _ = B * D * (T ^ (-δ) * K ^ (-1 - (1 - θ') * b)) := by
            rw [← Real.rpow_mul hKpos.le, show -1 - (1 - θ') * b =
              (-1 : ℝ) + (1 - θ') * (-b) by ring, Real.rpow_add hKpos]
            dsimp only [R]
            ring
          _ ≤ B * D * ((128 : ℝ) ^ δ * K ^ (2 * δ) * K ^ (-1 - (1 - θ') * b)) := by gcongr
          _ = B * D * ((128 : ℝ) ^ δ * K ^ (-1 + 2 * δ - (1 - θ') * b)) := by
            rw [show -1 + 2 * δ - (1 - θ') * b = 2 * δ + (-1 - (1 - θ') * b) by ring,
              Real.rpow_add hKpos, mul_assoc ((128 : ℝ) ^ δ)]
          _ ≤ B * D * ((128 : ℝ) ^ δ * K ^ (-1 - 2 * θ - (1 - lam))) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hK₁ hgap) (by positivity)) (by positivity)
          _ = B * D * ((128 : ℝ) ^ δ * K ^ (-1 - 2 * θ) * K ^ (-(1 - lam))) := by
            rw [sub_eq_add_neg, Real.rpow_add hKpos, mul_assoc ((128 : ℝ) ^ δ)]
          _ ≤ B * D * ((128 : ℝ) ^ δ * K ^ (-1 - 2 * θ) * ((128 : ℝ) ^ τ * T ^ τ)) := by
            gcongr
          _ = _ := by dsimp only [C₂, P]; ring
  have hr₃ : (∑' k : ℕ, ∑' l : ℕ, r₃ k l) ≤ ENNReal.ofReal (B * E * C₃ * P) := by
    simp only [r₃, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.ofReal_mul hS]
    calc
      _ ≤ ENNReal.ofReal S * ENNReal.ofReal E * ENNReal.ofReal (B * X ^ (-(1 - a))) := by
        gcongr
        exact tailB X hX
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hS, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hfloor := xStructure_rpow_neg_le hT hT' hα.le (le_refl X)
        have hτ' : τ ≤ (1 - a) / 2 := by change (1 - lam) / 2 ≤ _; linarith only [haLam]
        calc
          _ ≤ S * E * (B * (C₃ * T ^ τ)) := by
            gcongr
            exact hfloor.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hT (hT'.trans (by norm_num)) hτ') (by positivity))
          _ = _ := by dsimp only [P, S]; ring
  calc
    _ ≤ ∑' v : admissible, (r₁ v.1.2 v.1.1 + r₂ v.1.2 v.1.1 + r₃ v.1.2 v.1.1) :=
      tsum_le_tsum hpt
    _ ≤ ENNReal.ofReal (A * A * P) + ENNReal.ofReal (B * D * C₂ * P) +
        ENNReal.ofReal (B * E * C₃ * P) := by
      simp only [tsum_add]
      exact add_le_add (add_le_add (hfull.trans hr₁) (hfull.trans hr₂)) (hfull.trans hr₃)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp only [P, θ, τ]
      ring

/-- Internal (L10373–10388). Absorb the two separated-scale time prefactors. -/
theorem xStructure_far_exponent_absorption :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ} {l : ℕ}, 0 < T → T ≤ 1 / 128 → lowDyadicScale T ≤ d l →
        let τ := (1 - lambda1Of ϰ) / 2
        T ^ ((1 : ℝ) / 2 - lambdaOf ϰ) ≤ T ^ τ ∧
          (d l) ^ (-1 + reg1Of ϰ) ≤ C * T ^ τ := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hlam : lambda1Of ϰ ≤ 1 / 4 :=
    (pow_le_pow_left₀ hϰ.1.le hϰ.2.le 2).trans_eq (by norm_num)
  have hlam' : 2 * lambdaOf ϰ ≤ lambda1Of ϰ := by
    change ϰ ^ 2 ≤ 1 / 4 at hlam
    unfold lambdaOf lambda1Of
    nlinarith [mul_nonneg (sq_nonneg ϰ) (sub_nonneg.mpr hlam)]
  have ha : reg1Of ϰ ≤ lambda1Of ϰ :=
    (power_le_one_sixteenth hϰ.1.le hϰ.2.le (by decide : 6 ≤ 32)).trans
      (div_le_self (sq_nonneg ϰ) (by norm_num))
  refine ⟨(128 : ℝ) ^ ((1 - reg1Of ϰ) / 2), by positivity, ?_⟩
  intro T l hT hTmax hl τ
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  refine ⟨Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by dsimp [τ]; linarith), ?_⟩
  rw [show -1 + reg1Of ϰ = -(1 - reg1Of ϰ) by ring]
  exact (xStructure_rpow_neg_le hT hTmax (by linarith : 0 ≤ 1 - reg1Of ϰ) hl).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by dsimp [τ]; linarith)) (by positivity))

end Proofs

end YangMillsGlobal

end
