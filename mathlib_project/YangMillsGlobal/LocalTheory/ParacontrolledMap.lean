module

public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Renorm.CasimirGV
public import YangMillsGlobal.Frozen.Renorm.CasimirVG
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic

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

end YangMillsGlobal

end
