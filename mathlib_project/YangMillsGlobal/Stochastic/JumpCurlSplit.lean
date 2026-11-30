/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.YMFlow.RoughComparison
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.Monotonicity
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.Heat.StationaryComparison
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.RefinedUhBound
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.CovariantCurlEvolution
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantRemainder
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothForcedEvolution

/-! # The jump term and the pre-jump curl split

Internal helpers for #107, §10, covering the jump term `J_σ` of
`le:curl_square_expectation` (L12562–12609) and the pre-jump curl split for a background
singular at `a`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal

section JumpTerm

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L12573–12576, the jump `J_σ = v_h(σ+) − v_h(σ−)` of the curl). For connections
`A`, `A'` and any `u` (no regularity: the derivative terms cancel),
`curl_{A'} u(x) − curl_A u(x) = [A'₀ − A₀, u₁](x) − [A'₁ − A₁, u₀](x)` (Lean indices `0, 1` are
the source's `1, 2`; in the source `A' = B(σ+)`, `A = B(σ−)`, `u = u_h(σ)`). Route: unfold
`covariantCurl`, `covD`; `map_sub` of `S.bracket` in its first argument; `abel`. -/
theorem covariantCurl_sub_covariantCurl_eq (S : YMHSetting n 𝔤 V)
    (A A' u : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    covariantCurl S A' u x - covariantCurl S A u x =
      S.bracket (A' x 0 - A x 0) (u x 1) - S.bracket (A' x 1 - A x 1) (u x 0) := by
  simp only [covariantCurl, covD, map_sub, LinearMap.sub_apply]
  abel

private theorem circleHeatKernel_le_twice_diagonal {r : ℝ} (hr : 0 < r)
    (z : AddCircle (2 * Real.pi)) : circleHeatKernel r z ≤ 2 * circleHeatKernel r 0 := by
  let L := 2 * Real.pi
  let y := AddCircle.equivIoc L 0 z
  let g (m : ℤ) := Real.exp (-((y.val + (m : ℝ) * L) ^ 2) / (4 * r))
  let d (m : ℤ) := Real.exp (-(((m : ℝ) * L) ^ 2) / (4 * r))
  have hL : 0 < L := by dsimp [L]; positivity
  have hy₀ : 0 ≤ y.val := y.property.1.le
  have hyL : y.val ≤ L := by simpa only [zero_add] using y.property.2
  have hdiag : circleHeatKernel r 0 = (Real.sqrt (4 * Real.pi * r))⁻¹ * ∑' m, d m := by
    change circleHeatKernel r (↑(0 : ℝ) : AddCircle L) = _
    rw [circleHeatKernel_coe r 0 hr]
    simp only [zero_add, d, L]
  have hd : Summable d := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h, mul_zero] at hdiag
    exact (circleHeatKernel_pos r hr 0).ne' hdiag
  have hshift : Summable (fun m : ℤ => d (m + 1)) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hd
  have hle (m : ℤ) : g m ≤ d m + d (m + 1) := by
    -- On each half of the lattice, compare to the closer endpoint of the period cell.
    by_cases hm : 0 ≤ m
    · have hmL : 0 ≤ (m : ℝ) * L := mul_nonneg (by exact_mod_cast hm) hL.le
      have hsq := pow_le_pow_left₀ hmL (le_add_of_nonneg_left hy₀) 2
      have hgd : g m ≤ d m :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))
      exact hgd.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
    · have hm' : m + 1 ≤ 0 := by omega
      have hmL : 0 ≤ -((↑(m + 1) : ℝ) * L) :=
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm') hL.le)
      have hdist : -((↑(m + 1) : ℝ) * L) ≤ -(y.val + (m : ℝ) * L) := by
        push_cast
        linarith
      have hsq := pow_le_pow_left₀ hmL hdist 2
      simp only [neg_sq] at hsq
      have hgd : g m ≤ d (m + 1) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))
      exact hgd.trans (le_add_of_nonneg_left (Real.exp_nonneg _))
  have hsum := (hd.add hshift).of_nonneg_of_le (fun m => Real.exp_nonneg _) hle
  have hbound := hsum.tsum_le_tsum hle (hd.add hshift)
  have hshift_eq : (∑' m : ℤ, d (m + 1)) = ∑' m, d m :=
    (Equiv.addRight (1 : ℤ)).tsum_eq d
  rw [hd.tsum_add hshift, hshift_eq] at hbound
  rw [← AddCircle.coe_equivIoc (a := 0) (y := z), circleHeatKernel_coe _ _ hr, hdiag]
  change (Real.sqrt (4 * Real.pi * r))⁻¹ * (∑' m, g m) ≤ _
  simpa only [two_mul, mul_add] using
    mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (Real.sqrt_nonneg (4 * Real.pi * r)))

/-- Internal (L12605, the `L^p → L^∞` smoothing of the diamagnetic bound). There is a universal `C`
such that for `p ≥ 2`, `0 < r ≤ 2` and an a.e.-measurable operator kernel with
`|k(z)| ≤ p(r, x − z)`, `|∫ k(z) w(z) dz| ≤ C r^{−1/p} ‖w‖_{L^p}`. Route: Hölder with the
conjugate exponent `p'`, then `∫ p(r, ·)^{p'} ≤ (sup p(r, ·))^{p' − 1} ∫ p(r, ·)`,
`sup p(r, ·) = p(r, 0) ≤ C₀/r` (`exists_torusHeatKernel_two_mul_zero_le_div_of_le_two` at `r/2`,
and the diagonal bound, private `torusHeatKernel_le_diagonal` in `Heat/CovariantRegularity`), so
`‖p(r, x − ·)‖_{L^{p'}} ≤ (C₀/r)^{1/p} ≤ max 1 C₀ · r^{−1/p}`. -/
theorem exists_norm_integral_le_rpow_of_norm_le_torusHeatKernel :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (p : ℝ), 2 ≤ p → ∀ {r : ℝ}, 0 < r → r ≤ 2 → ∀ (x : Torus2)
      {k : Torus2 → E →L[ℝ] E}, AEStronglyMeasurable k →
      (∀ z, ‖k z‖ ≤ torusHeatKernel r (x - z)) →
      ∀ {w : Torus2 → E}, MemLp w (ENNReal.ofReal p) →
        ‖∫ z, k z (w z)‖ ≤ C * r ^ (-(1 / p)) * (∫ z, ‖w z‖ ^ p) ^ (1 / p) := by
  obtain ⟨D, _, hdiag⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  let C := max 1 (8 * D)
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C, hC₀, ?_⟩
  intro E _ _ _ p hp r hr hr₂ x k hk hkle w hw
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  let f (z : Torus2) := torusHeatKernel r (x - z)
  have hf : Continuous f :=
    (continuous_torusHeatKernel hr).comp (continuous_const.sub continuous_id)
  have hf₀ (z : Torus2) : 0 < f z := torusHeatKernel_pos hr _
  have hf_le (z : Torus2) : f z ≤ C / r := by
    have h := hdiag (r / 2) (half_pos hr) (by linarith)
    rw [show 2 * (r / 2) = r by ring] at h
    calc
      f z ≤ 4 * torusHeatKernel r 0 := by
        simp only [f, torusHeatKernel, Fin.prod_univ_two, Pi.zero_apply]
        calc
          _ ≤ (2 * circleHeatKernel r 0) * (2 * circleHeatKernel r 0) :=
            mul_le_mul (circleHeatKernel_le_twice_diagonal hr _)
              (circleHeatKernel_le_twice_diagonal hr _)
              (circleHeatKernel_pos r hr _).le
              (mul_nonneg (by norm_num) (circleHeatKernel_pos r hr _).le)
          _ = _ := by ring
      _ ≤ 4 * (D / (r / 2)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 8 * D / r := by ring
      _ ≤ C / r := div_le_div_of_nonneg_right (le_max_right _ _) hr.le
  have hmass : (∫ z, f z) = 1 := by
    let t : ℝ≥0 := ⟨r, hr.le⟩
    have h := congrArg (fun g : C(Torus2, ℝ) => g x) (flatHeatEvolution_const t (1 : ℝ))
    change (∫ z, torusHeatKernel (t : ℝ) (x - z)) = 1
    simpa only [flatHeatEvolution_apply_pos_kernel_sub (show (0 : ℝ) < t from hr),
      ContinuousMap.const_apply, smul_eq_mul, mul_one] using h
  have hf_top : MemLp f ⊤ :=
    hf.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) volume
  have hfq : MemLp f (ENNReal.ofReal q) := hf_top.mono_exponent le_top
  have hmajor : Integrable (fun z => f z * ‖w z‖) := by
    let : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) :=
      hpq.symm.ennrealOfReal
    exact hfq.integrable_mul hw.norm
  have hle (z : Torus2) : ‖k z (w z)‖ ≤ f z * ‖w z‖ :=
    ((k z).le_opNorm (w z)).trans (mul_le_mul_of_nonneg_right (hkle z) (norm_nonneg _))
  have hkw : Integrable (fun z => k z (w z)) :=
    hmajor.mono' ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hk.prodMk hw.aestronglyMeasurable)) (Eventually.of_forall hle)
  have hpow : (∫ z, f z ^ q) ≤ (C / r) ^ (q - 1) := by
    calc
      _ ≤ ∫ z, (C / r) ^ (q - 1) * f z := by
        refine integral_mono
          ((hf.rpow_const (fun _ => Or.inr hpq.symm.nonneg)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hf.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).const_mul _) ?_
        intro z
        calc
          f z ^ q = f z ^ (q - 1) * f z := by
            rw [← Real.rpow_add_one (hf₀ z).ne', sub_add_cancel]
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hf₀ z).le (hf_le z) (sub_nonneg.mpr hpq.symm.lt.le)) (hf₀ z).le
      _ = _ := by rw [integral_const_mul, hmass, mul_one]
  have hroot : (∫ z, f z ^ q) ^ (1 / q) ≤ C * r ^ (-(1 / p)) := by
    have hexp : (q - 1) * (1 / q) = 1 / p := by
      rw [sub_mul, one_mul, mul_one_div_cancel hpq.symm.ne_zero, one_div, one_div,
        hpq.symm.one_sub_inv]
    have hCp : C ^ (1 / p) ≤ C := by
      conv_rhs => rw [← Real.rpow_one C]
      exact Real.rpow_le_rpow_of_exponent_le hC ((div_le_iff₀ hpq.pos).2 (by linarith))
    calc
      _ ≤ ((C / r) ^ (q - 1)) ^ (1 / q) :=
        Real.rpow_le_rpow (integral_nonneg fun z => Real.rpow_nonneg (hf₀ z).le _) hpow
          hpq.symm.one_div_nonneg
      _ = C ^ (1 / p) * r ^ (-(1 / p)) := by
        rw [← Real.rpow_mul (div_nonneg hC₀.le hr.le), hexp, Real.div_rpow hC₀.le hr.le,
          Real.rpow_neg hr.le, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCp (Real.rpow_nonneg hr.le _)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
    (Eventually.of_forall fun z => (hf₀ z).le) (Eventually.of_forall fun z => norm_nonneg (w z))
    hfq hw.norm
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono hkw.norm hmajor hle).trans
      (hholder.trans (mul_le_mul_of_nonneg_right hroot
        (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _))))

/-- Internal (L12428–12432 at the closed source face: the scalar source slice is continuous and
obeys the diamagnetic bound). If `p` is the covariant heat kernel of a skew action on `(0, T]`,
`0 < b ≤ T`, the background is smooth on the closed slab `[0, b] × 𝕋²` and
`p(r, z; b, x) → P(z)` as `r ↓ 0` for every `z`, then `P` is continuous and
`‖P(z)‖ ≤ p(b, x − z)`. Not an exact duplicate of #293 (which bounds its own extension `K`, not a
limit-named `P`); after merging `origin/main` it is a ~15-line corollary: take
`exists_covHeatKernel_closed_source_joint` (`Heat/ScalarClosedSourceKernel`) with `a' = b/2`; for
each `z`, `K r z x = p r z b x` on `Ioc 0 a'` and `K · z x` is continuous within `Icc 0 a'` at `0`,
so `P z = K 0 z x` (`tendsto_nhds_unique`); continuity from the smooth lift of `K 0 · x`, the bound
from the third conjunct at `r = 0`. Do not re-prove the diamagnetic limit. (Without #293:
`le_of_tendsto` of `Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew` gives the bound and
`measurable_of_tendsto_metrizable` only measurability.) -/
theorem continuous_and_norm_le_of_tendsto_isCovHeatKernel_sourceSlice {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (hb : 0 < b) (hbT : b ≤ T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc 0 b ×ˢ univ))
    {x : Torus2} {P : Torus2 → E →L[ℝ] E}
    (hP : ∀ z, Tendsto (fun r => p r z b x) (𝓝[>] 0) (𝓝 (P z))) :
    Continuous P ∧ ∀ z, ‖P z‖ ≤ torusHeatKernel b (x - z) := by
  let a := b / 2
  have ha : 0 < a := half_pos hb
  obtain ⟨K, hK, hEq, hbound⟩ :=
    exists_covHeatKernel_closed_source_joint act hskew ha (half_lt_self hb) hbT hB hp
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have h₀ : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩
  have hIoc : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 a := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)]
      with r hr hra
    exact ⟨hr, hra.le⟩
  have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 a] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hIoc.mono fun _ hr => Ioc_subset_Icc_self hr))
  have hP_eq : P = fun z => K 0 z (torusProj ξ) := by
    funext z
    obtain ⟨η, rfl⟩ := torusProj_surjective z
    have htime : ContinuousOn (fun r => K r (torusProj η) (torusProj ξ)) (Icc 0 a) :=
      hK.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr => show (r, η, ξ) ∈ Icc (0 : ℝ) a ×ˢ univ from ⟨hr, mem_univ _⟩)
    exact tendsto_nhds_unique_of_eventuallyEq (hP (torusProj η))
      ((htime 0 h₀).tendsto.mono_left hfilter)
      (hIoc.mono fun r hr => (hEq r hr _ _).symm)
  rw [hP_eq]
  refine ⟨continuous_of_continuous_comp_torusProj (continuousOn_univ.mp ?_), fun z => ?_⟩
  · exact hK.continuousOn.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      (fun η _ => show ((0 : ℝ), η, ξ) ∈ Icc (0 : ℝ) a ×ˢ univ from ⟨h₀, mem_univ _⟩)
  · simpa only [sub_zero] using hbound 0 h₀ z (torusProj ξ)

private theorem scalarJumpSlice_continuous_and_norm_le (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {pp : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hpp : IsCovHeatKernel S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) pp)
    {t : ℝ} (ht : t ∈ Ioc σ (a + 2)) {x : Torus2} {Pp : Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hPp : ∀ z, Tendsto (fun r => pp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Pp z))) :
    Continuous Pp ∧ ∀ z, ‖Pp z‖ ≤ torusHeatKernel (t - σ) (x - z) := by
  refine continuous_and_norm_le_of_tendsto_isCovHeatKernel_sourceSlice
    S.bracket S.inner_bracket_left hpp (sub_pos.mpr ht.1) (sub_le_sub_right ht.2 σ) ?_ hPp
  exact (hBp.comp_const_add σ).1.mono
    (fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2, ht.2]⟩, trivial⟩)

private theorem scalarJumpSlice_preJump_bound (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    {pm : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hpm : IsCovHeatKernel S.bracket (σ - a) (fun τ => Bm (a + τ)) pm)
    {s : ℝ} (hs : s ∈ Ioo a σ) (y z : Torus2) :
    ‖pm (s - a) y (σ - a) z‖ ≤ torusHeatKernel (σ - s) (z - y) := by
  rw [← sub_sub_sub_cancel_right σ s a]
  refine Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew S.bracket S.inner_bracket_left
    hpm (sub_pos.mpr hs.1) (sub_lt_sub_right hs.2 a) le_rfl (fun r hr => ?_) y z
  exact (contDiff_torusLift_slice hBm.1
    (show a + r ∈ Ioc a σ from ⟨by linarith [hs.1, hr.1], by linarith [hr.2]⟩)).of_le (by simp)

/-- Internal (L12428–12432 for `𝔭_B`, `s < σ < t`; the glued scalar kernel
`𝔭_B(s, y; t, x) = ∫ 𝔭⁺(σ, z; t, x) 𝔭⁻(s, y; σ, z) dz` obeys the diamagnetic bound, used for
`e:vh_mod_2` and the last term `e:vh_mod_last_term`). Route:
`continuous_and_norm_le_of_tendsto_isCovHeatKernel_sourceSlice` for `Pp` (`Bp(σ + ·)` smooth on
the closed slab by `hBp`),
`Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew` for `pm` (source `s − a > 0`, target
`σ − a`), and `norm_integral_kernel_comp_le_torusHeatKernel_add` (`Stochastic/JumpKernel`) with
`G = H = 1`, lags `σ − s` and `t − σ`. Consumed through
`integral_scalarJumpSlice_apply_duhamel_eq` (`e:vh_mod_2_1`). Rev3: `hBm` on `Ioc a σ` (the
diamagnetic bound only needs `Bm r` to be `C¹` for `r ∈ (s, σ)`); no `hInt` (no Gronwall). -/
theorem norm_integral_scalarJumpSlice_comp_isCovHeatKernel_le (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {pm pp : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hpm : IsCovHeatKernel S.bracket (σ - a) (fun τ => Bm (a + τ)) pm)
    (hpp : IsCovHeatKernel S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) pp)
    {t : ℝ} (ht : t ∈ Ioc σ (a + 2)) {x : Torus2} {Pp : Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hPp : ∀ z, Tendsto (fun r => pp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Pp z)))
    {s : ℝ} (hs : s ∈ Ioo a σ) (y : Torus2) :
    ‖∫ z, (Pp z).comp (pm (s - a) y (σ - a) z)‖ ≤ torusHeatKernel (t - s) (x - y) := by
  have h := norm_integral_kernel_comp_le_torusHeatKernel_add
    (G := 1) (H := 1) (sub_pos.mpr hs.2) (sub_pos.mpr ht.1)
    (fun z => by simpa only [one_mul] using scalarJumpSlice_preJump_bound S hBm hpm hs y z)
    (fun z => by simpa only [one_mul] using
      (scalarJumpSlice_continuous_and_norm_le S hBp hpp ht hPp).2 z)
  simpa only [one_mul, show (σ - s) + (t - σ) = t - s by ring] using h

private theorem jumpSplit_continuousOn_terminal_kernel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {a b T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hq : IsFundamentalSolOn L T q) (hb : b - a ≤ T) :
    ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => q (z.1.1 - a) z.2 (b - a) z.1.2)
      ((Ioo a b ×ˢ univ) ×ˢ univ) := by
  let e := ((IsOpenQuotientMap.id (X := ℝ)).prodMap torusProj_isOpenQuotientMap).prodMap
    torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  apply (e.restrictPreimage _).continuous_comp_iff.mp
  let R (z : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ)) :
      ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (z.1.1 - a, z.2, b - a, z.1.2)
  have hR : Continuous R := by fun_prop
  exact hq.1.continuousOn.comp_continuous (hR.comp continuous_subtype_val)
    (fun z => ⟨sub_pos.mpr z.property.1.1.1, sub_lt_sub_right z.property.1.1.2 a, hb⟩)

private theorem jumpSplit_integral_duhamel_swap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → Torus2 → Torus2 → E} {D : ℝ}
    (hg : ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => g z.1.1 z.2 z.1.2)
      ((Ioo a b ×ˢ univ) ×ˢ univ))
    (hD : ∀ r ∈ Ioo a b, ∀ z, ‖∫ y, g r y z‖ ≤ D) :
    Continuous (fun z => ∫ r in a..b, ∫ y, g r y z) ∧
      ∀ {P : Torus2 → E →L[ℝ] F}, Continuous P →
        (∫ z, P z (∫ r in a..b, ∫ y, g r y z)) =
          ∫ r in a..b, ∫ y, ∫ z, P z (g r y z) := by
  let F₀ (r : ℝ) (z : Torus2) := ∫ y, g r y z
  let μ := volume.restrict (Ioo a b)
  have hμ : ∀ᵐ r ∂μ, r ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  have hF₀ : ContinuousOn (Function.uncurry F₀) (Ioo a b ×ˢ univ) :=
    continuousOn_integral_of_compact_support isCompact_univ hg (by simp)
  have hFi (z : Torus2) : Integrable (fun r => F₀ r z) μ := by
    refine (integrable_const D).mono' ?_ (hμ.mono fun r hr => hD r hr z)
    exact (hF₀.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr, trivial⟩)).aestronglyMeasurable measurableSet_Ioo
  constructor
  · simp only [intervalIntegral.integral_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact continuous_of_dominated (bound := fun _ => D)
      (fun z => (hFi z).aestronglyMeasurable)
      (fun z => hμ.mono fun r hr => hD r hr z) (integrable_const _)
      (hμ.mono fun r hr => hF₀.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hr, trivial⟩))
  intro P hP
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hP.continuousOn
  have hPF : Integrable (fun p : ℝ × Torus2 => P p.2 (F₀ p.1 p.2)) (μ.prod volume) := by
    refine (integrable_const (M * D)).mono' ?_ ?_
    · rw [show μ = volume.restrict (Ioo a b) from rfl, Measure.restrict_prod_eq_prod_univ]
      exact ((hP.comp continuous_snd).continuousOn.clm_apply hF₀).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ] with p hp
      exact ((P p.2).le_opNorm _).trans (mul_le_mul (hM p.2 (mem_univ _)) (hD p.1 hp p.2)
        (norm_nonneg _) ((norm_nonneg (P p.2)).trans (hM p.2 (mem_univ _))))
  simp only [intervalIntegral.integral_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  calc
    _ = ∫ z, ∫ r, P z (F₀ r z) ∂μ :=
      integral_congr_ae (ae_of_all _ fun z => ((P z).integral_comp_comm (hFi z)).symm)
    _ = ∫ r, (∫ z, P z (F₀ r z)) ∂μ := (integral_integral_swap hPF).symm
    _ = _ := by
      refine integral_congr_ae (hμ.mono fun r hr => ?_)
      have hgr : Continuous (fun p : Torus2 × Torus2 => g r p.2 p.1) :=
        hg.comp_continuous ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
          (fun _ => ⟨⟨hr, trivial⟩, trivial⟩)
      calc
        _ = ∫ z, ∫ y, P z (g r y z) := integral_congr_ae (ae_of_all _ fun z =>
          ((P z).integral_comp_comm
            ((hgr.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
              (.of_compactSpace _))).symm)
        _ = _ := integral_integral_swap
          (((hP.comp continuous_fst).clm_apply hgr).integrable_of_hasCompactSupport
            (.of_compactSpace _))

private theorem jumpSplit_terminal_norm_integral_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r D : ℝ} (hr : 0 < r)
    (z : Torus2) {f : Torus2 → E} (hf : ∀ y, ‖f y‖ ≤ D * torusHeatKernel r (z - y)) :
    ‖∫ y, f y‖ ≤ D := by
  have hK := (continuous_torusHeatKernel hr).comp ((continuous_const (y := z)).sub continuous_id)
  have hmass : (∫ y, torusHeatKernel r (z - y)) = 1 := by
    simp_rw [show ∀ y : Torus2, torusHeatKernel r (z - y) =
      torusHeatKernel r (y - z) from fun y => by rw [← neg_sub y z, torusHeatKernel_neg hr]]
    rw [integral_sub_right_eq_self _ z, integral_torusHeatKernel hr]
  calc
    _ ≤ ∫ y, D * torusHeatKernel r (z - y) :=
      norm_integral_le_of_norm_le
        ((hK.const_mul D).integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ hf)
    _ = D := by rw [integral_const_mul, hmass, mul_one]

/-- Internal (L12601–12620, `e:vh_mod_2`, `e:vh_mod_2_1` with the jump; review O3: the glued
scalar kernel appears after Fubini). For `f` continuous on `[a, σ] × 𝕋²`,
`∫ Pp(z) (∫_a^σ ∫ 𝔭⁻(s, y; σ, z) f(s, y)) dz = ∫_a^σ ∫ (∫ Pp(z) 𝔭⁻(s, y; σ, z) dz) f(s, y)`,
which turns the propagated pre-jump forcing of B8 + B9 into an integral against the glued kernel
bounded by `norm_integral_scalarJumpSlice_comp_isCovHeatKernel_le`. Route: Fubini–Tonelli on
`(a, σ) × 𝕋² × 𝕋²` (integrable: `‖Pp‖ ≤ p(t − σ, ·)` bounded by
`continuous_and_norm_le_of_tendsto_isCovHeatKernel_sourceSlice`,
`‖𝔭⁻(s, y; σ, z)‖ ≤ p(σ − s, z − y)`
with mass one, `f` bounded, finite slab; measurable: `pm` jointly continuous for `s ∈ (a, σ)` by
`hpm.1`, `Pp` continuous), and `ContinuousLinearMap.integral_apply` for the inner operator integral
(integrable in `z` by `integrable_kernel_comp_of_continuous`). Rev3: `hBm` on `Ioc a σ`; the
domination is diamagnetic, so no `hInt`. -/
theorem integral_scalarJumpSlice_apply_duhamel_eq (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {pm pp : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hpm : IsCovHeatKernel S.bracket (σ - a) (fun τ => Bm (a + τ)) pm)
    (hpp : IsCovHeatKernel S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) pp)
    (haσ : a ≤ σ) {t : ℝ} (ht : t ∈ Ioc σ (a + 2)) {x : Torus2} {Pp : Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hPp : ∀ z, Tendsto (fun r => pp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Pp z)))
    {f : ℝ → Torus2 → 𝔤}
    (hf : ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (Icc a σ ×ˢ univ)) :
    (∫ z, Pp z (∫ s in a..σ, ∫ y, pm (s - a) y (σ - a) z (f s y))) =
      ∫ s in a..σ, ∫ y, (∫ z, (Pp z).comp (pm (s - a) y (σ - a) z)) (f s y) := by
  obtain ⟨hc, _⟩ := scalarJumpSlice_continuous_and_norm_le S hBp hpp ht hPp
  have hpmc := jumpSplit_continuousOn_terminal_kernel (show IsFundamentalSolOn _ _ pm from hpm)
    (b := σ) le_rfl
  have hfc := hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun z (hz : z ∈ (Ioo a σ ×ˢ (univ : Set Torus2)) ×ˢ (univ : Set Torus2)) =>
      show (z.1.1, z.2) ∈ Icc a σ ×ˢ univ from ⟨Ioo_subset_Icc_self hz.1.1, trivial⟩)
  obtain ⟨H, hH⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hf
  have hD (r : ℝ) (hr : r ∈ Ioo a σ) (z : Torus2) :
      ‖∫ y, pm (r - a) y (σ - a) z (f r y)‖ ≤ H := by
    refine jumpSplit_terminal_norm_integral_le (sub_pos.mpr hr.2) z (fun y => ?_)
    rw [mul_comm H]
    exact ((pm (r - a) y (σ - a) z).le_opNorm _).trans
      (mul_le_mul (scalarJumpSlice_preJump_bound S hBm hpm hr y z)
        (hH (r, y) ⟨Ioo_subset_Icc_self hr, trivial⟩) (norm_nonneg _)
        (torusHeatKernel_pos (sub_pos.mpr hr.2) _).le)
  rw [(jumpSplit_integral_duhamel_swap haσ (hpmc.clm_apply hfc) hD).2 hc]
  refine intervalIntegral.integral_congr_Ioo_of_le haσ fun r hr => integral_congr_ae
    (ae_of_all _ fun y => ?_)
  have hcol : Continuous (fun z => pm (r - a) y (σ - a) z) :=
    hpmc.comp_continuous ((continuous_const.prodMk continuous_id).prodMk continuous_const)
      (fun _ => ⟨⟨hr, trivial⟩, trivial⟩)
  exact (ContinuousLinearMap.integral_apply (integrable_kernel_comp_of_continuous hcol hc)
    (f r y)).symm

private theorem jumpSplit_curl_energy_on_slab (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    (haσ : a < σ) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a σ ×ˢ univ))
    {h : ℝ → Torus2 → OneFormVal 𝔤}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => h q.1 (torusProj q.2))
      (Icc a σ ×ˢ univ))
    {u : ℝ → Torus2 → 𝔤}
    (hu : IsClassicalSolOn
      (fun r φ x => covLap S.bracket (B r) φ x + covariantCurl S (B r) (h r) x) (Icc a σ) u) :
    (∫ x, ‖u σ x‖ ^ 2) ≤ (∫ x, ‖u a x‖ ^ 2) + ∫ r in a..σ, ∫ x, ‖h r x‖ ^ 2 := by
  let H (j : Fin 2) (r : ℝ) (x : Torus2) := rotBlock LinearMap.id (h r x) j
  let ut (r : ℝ) (x : Torus2) :=
    covLap S.bracket (B r) (u r) x + ∑ j : Fin 2, covD S.bracket (B r) j (H j r) x
  have hcurl (r : ℝ) (x : Torus2) :
      (∑ j : Fin 2, covD S.bracket (B r) j (H j r) x) =
        covariantCurl S (B r) (h r) x := by
    change (∑ j : Fin 2, covD S.bracket (B r) j (fun z =>
      rotBlock LinearMap.id (h r z) j) x) = _
    have hneg : covD S.bracket (B r) 1 (fun z => -h r z 0) x =
        -covD S.bracket (B r) 1 (fun z => h r z 0) x := by
      simp only [covD, torusPartial, deriv.fun_neg, map_neg, neg_add_rev]
      abel
    simp only [Fin.sum_univ_two, rotBlock_apply_zero, rotBlock_apply_one, LinearMap.id_apply,
      covariantCurl, sub_eq_add_neg, hneg]
  have hH (j : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => H j q.1 (torusProj q.2))
        (Icc a σ ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn
      ((rotBlockLin (LinearMap.id : 𝔤 →ₗ[ℝ] 𝔤)).toContinuousLinearMap.contDiff.comp_contDiffOn hh)
  have hu' := hu.1
  have hDc (j : Fin 2) := Proofs.contDiffOn_covD_torusLift S.bracket haσ (m := (⊤ : ℕ∞))
    hB (u := u) (by simpa using hu') j
  have hDH (j : Fin 2) := Proofs.contDiffOn_covD_torusLift S.bracket haσ (m := (⊤ : ℕ∞))
    hB (u := H j) (by simpa using hH j) j
  have hLap (j : Fin 2) := Proofs.contDiffOn_covD_torusLift S.bracket haσ (m := (⊤ : ℕ∞)) hB
    (u := fun r => covD S.bracket (B r) j (u r)) (by simpa using hDc j) j
  have hDc' (j : Fin 2) : Continuous (fun q : Icc a σ × Torus2 =>
      covD S.bracket (B q.1) j (u q.1) q.2) :=
    continuous_torusLift_slab (f := fun r => covD S.bracket (B r) j (u r)) (hDc j).continuousOn
  have hDH' (j : Fin 2) : Continuous (fun q : Icc a σ × Torus2 =>
      covD S.bracket (B q.1) j (H j q.1) q.2) :=
    continuous_torusLift_slab (f := fun r => covD S.bracket (B r) j (H j r)) (hDH j).continuousOn
  have hLap' (j : Fin 2) : Continuous (fun q : Icc a σ × Torus2 =>
      covD S.bracket (B q.1) j (covD S.bracket (B q.1) j (u q.1)) q.2) :=
    continuous_torusLift_slab
      (f := fun r => covD S.bracket (B r) j (covD S.bracket (B r) j (u r))) (hLap j).continuousOn
  have hutc : Continuous (fun q : Icc a σ × Torus2 => ut q.1 q.2) := by
    dsimp only [ut, covLap]
    exact (continuous_finsetSum _ fun j _ => hLap' j).add
      (continuous_finsetSum _ fun j _ => hDH' j)
  have hud (r : ℝ) (hr : r ∈ Ioo a σ) (x : Torus2) :
      HasDerivAt (fun s => u s x) (ut r x) r := by
    simpa only [ut, hcurl] using hu.2 r (by rwa [interior_Icc]) x
  have henergy := integral_norm_sq_covHeat_divergence_le S.bracket S.inner_bracket_left haσ.le
    (H := H) (continuous_torusLift_slab hu'.continuousOn) hutc
    (fun j => continuous_torusLift_slab (hH j).continuousOn)
    hDH' hDc' hud
    (fun _ hr => (contDiff_torusLift_slice hB (Ioo_subset_Icc_self hr)).of_le (by simp))
    (fun _ hr => (contDiff_torusLift_slice hu' (Ioo_subset_Icc_self hr)).of_le (by simp))
    (fun _ hr j => (contDiff_torusLift_slice (hH j) (Ioo_subset_Icc_self hr)).of_le (by simp))
    (fun _ _ _ => rfl)
  have hnorm (r : ℝ) (x : Torus2) : (∑ j : Fin 2, ‖H j r x‖ ^ 2) = ‖h r x‖ ^ 2 := by
    simp only [H, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, rotBlock_apply_zero,
      rotBlock_apply_one, LinearMap.id_apply, norm_neg, add_comm]
  simp only [hnorm] at henergy
  refine le_trans (le_add_of_nonneg_right ?_) henergy
  exact intervalIntegral.integral_nonneg haσ.le fun _ _ =>
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem jumpSplit_continuousOn_torus_of_lift {E : Type*} [TopologicalSpace E]
    {I : Set ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) (I ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × Torus2 => f z.1 z.2) (I ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_torusLift_slab hf).comp
    (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => z.property.1)).prodMk
      (continuous_snd.comp continuous_subtype_val))

/-- Internal (L12601–12602, `e:vh_mod_1` with the jump: the forcing part, Gronwall-free). There is a
universal `C` such that: if `u` solves `∂_r u = Δ_{B⁻} u + curl_{B⁻} h` on `[a, σ]` with
`u(a) = 0` and `Pp` is the source slice of the `B⁺` scalar kernel at `(t, x)`, then
`|∫ Pp(z) u(σ, z) dz|² ≤ C (t − σ)⁻¹ ‖h‖²_{L²((a,σ) × 𝕋²)}`. Route: as
`exists_norm_sq_integral_isCovHeatKernel_curl_forcing_le`, with
`continuous_and_norm_le_of_tendsto_isCovHeatKernel_sourceSlice` (for `Bp(σ + ·)`, smooth on
`[0, t − σ]` by `hBp`) in place of the interior diamagnetic bound: `Pp` is continuous (it is
`K 0 · x` of #293), so `norm_sq_integral_le_of_norm_le_torusHeatKernel` applies as is;
`exists_torusHeatKernel_two_mul_zero_le_div_of_le_two` (`t − σ ≤ 2`), and the energy bound
`‖u(σ)‖²_{L²} ≤ ‖h‖²_{L²}`. Rev3 (`Bm` on `Ioc a σ`, singular at `a`): the energy bound is no
longer `integral_norm_sq_covHeat_curl_forcing_le` directly (it needs `Bm` smooth on `[a, σ]`);
prove its nonzero-datum form `‖u(σ)‖² ≤ ‖u(a')‖² + ‖h‖²_{L²((a',σ) × 𝕋²)}` on `[a', σ]`
(private copy of that proof keeping the boundary term, ~40 lines), then `a' ↓ a` with `hu`
(continuity of `u` on the closed slab) and `u a = 0`. -/
theorem exists_norm_sq_integral_scalarJumpSlice_curl_forcing_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ t : ℝ}
      {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} {h : ℝ → Torus2 → OneFormVal 𝔤}
      {u : ℝ → Torus2 → 𝔤} {pp : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
      {Pp : Torus2 → 𝔤 →L[ℝ] 𝔤} (x : Torus2),
      IsYMFlowOn S (Ioc a σ) Bm → IsYMFlowOn S (Icc σ (a + 2)) Bp →
      IsCovHeatKernel S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) pp →
      a ≤ σ → σ < t → t ≤ a + 2 →
      (∀ z, Tendsto (fun r => pp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Pp z))) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => h q.1 (torusProj q.2))
        (Icc a σ ×ˢ univ) →
      IsClassicalSolOn
        (fun r φ y => covLap S.bracket (Bm r) φ y + covariantCurl S (Bm r) (h r) y)
        (Icc a σ) u →
      (∀ y, u a y = 0) →
        ‖∫ z, Pp z (u σ z)‖ ^ 2 ≤ C / (t - σ) * ∫ r in a..σ, ∫ y, ‖h r y‖ ^ 2 := by
  obtain ⟨C, hC, hdiag⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  refine ⟨C, hC, ?_⟩
  intro S a σ t Bm Bp h u pp Pp x hBm hBp hpp haσ hσt ht hPp hh hu hzero
  obtain ⟨hc, hP⟩ := scalarJumpSlice_continuous_and_norm_le S hBp hpp ⟨hσt, ht⟩ hPp
  have huσ := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hu.1 (show σ ∈ Icc a σ from ⟨haσ, le_rfl⟩)).continuous
  have hmem : MemLp (u σ) 2 :=
    (memLp_two_iff_integrable_sq_norm huσ.aestronglyMeasurable).2
      ((huσ.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  have henergy : (∫ y, ‖u σ y‖ ^ 2) ≤ ∫ r in a..σ, ∫ y, ‖h r y‖ ^ 2 := by
    rcases haσ.lt_or_eq with haσ' | rfl
    · let U (r : ℝ) := ∫ y, ‖u r y‖ ^ 2
      let H (r : ℝ) := ∫ y, ‖h r y‖ ^ 2
      have hU : ContinuousOn U (Icc a σ) :=
        continuousOn_integral_of_compact_support isCompact_univ
          ((jumpSplit_continuousOn_torus_of_lift hu.1.continuousOn).norm.pow 2) (by simp)
      have hH : ContinuousOn H (Icc a σ) :=
        continuousOn_integral_of_compact_support isCompact_univ
          ((jumpSplit_continuousOn_torus_of_lift hh.continuousOn).norm.pow 2) (by simp)
      have hNear : ∀ᶠ r : ℝ in 𝓝[>] a, r ∈ Ioo a σ := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds haσ')]
          with r hr hrσ
        exact ⟨hr, hrσ⟩
      have hlim : Tendsto U (𝓝[>] a) (𝓝 0) := by
        simpa [U, hzero] using (hU a ⟨le_rfl, haσ⟩).tendsto.mono_left
          (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hNear.mono fun _ hr =>
            Ioo_subset_Icc_self hr)))
      have hle : U σ ≤ 0 + ∫ r in a..σ, H r := by
        apply ge_of_tendsto (hlim.add tendsto_const_nhds)
        filter_upwards [hNear] with r hr
        have hsub : Icc r σ ⊆ Icc a σ := Icc_subset_Icc_left hr.1.le
        have hsub' : Icc r σ ⊆ Ioc a σ := fun _ hz => ⟨hr.1.trans_le hz.1, hz.2⟩
        have hlocal := jumpSplit_curl_energy_on_slab S hr.2
          (hBm.1.mono (prod_mono hsub' Subset.rfl)) (hh.mono (prod_mono hsub Subset.rfl))
          ⟨hu.1.mono (prod_mono hsub Subset.rfl), fun s hs => hu.2 s (interior_mono hsub hs)⟩
        exact hlocal.trans (add_le_add_right
          (intervalIntegral.integral_mono_interval hr.1.le hr.2.le le_rfl
            (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
            (hH.intervalIntegrable_of_Icc haσ)) _)
      simpa only [zero_add] using hle
    · simp [hzero]
  have hlag := sub_pos.mpr hσt
  calc
    _ ≤ torusHeatKernel (2 * (t - σ)) 0 * ∫ z, ‖u σ z‖ ^ 2 :=
      norm_sq_integral_le_of_norm_le_torusHeatKernel hlag x hc hP hmem
    _ ≤ C / (t - σ) * ∫ z, ‖u σ z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hdiag _ hlag (by linarith)) (integral_nonneg fun _ => sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy (div_nonneg hC.le hlag.le)

private theorem jumpSplit_shifted_curvatureFlow (S : YMHSetting n 𝔤 V) {a b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc a b) B) :
    IsYMFlowOn S (Ioc 0 (b - a)) (fun r => B (a + r)) :=
  (hB.comp_const_add a).mono fun _ hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩

private theorem jumpSplit_integral_shift {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) (f : ℝ → E) :
    (∫ r in (0 : ℝ)..b - a, f (a + r)) = ∫ r in a..b, f r := by
  rw [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel]

private theorem jumpSplit_curvature_duhamel_bound (S : YMHSetting n 𝔤 V) {a b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc a b) B)
    (hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) volume a b)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket (b - a) (fun τ => B (a + τ)) q)
    {h : ℝ → Torus2 → OneFormVal 𝔤}
    (hh : ContinuousOn (fun z : ℝ × Torus2 => h z.1 z.2) (Icc a b ×ˢ univ)) :
    ∃ D : ℝ, ∀ r ∈ Ioo a b, ∀ z, ‖∫ y, q (r - a) y (b - a) z (h r y)‖ ≤ D := by
  obtain ⟨H, hH⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hh
  let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let M (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let G := Real.exp (L * ∫ r in a..b, M r)
  refine ⟨G * H, fun r hr z => jumpSplit_terminal_norm_integral_le (sub_pos.mpr hr.2) z
    (fun y => ?_)⟩
  have hmono := intervalIntegral.integral_mono_interval hr.1.le hr.2.le (le_refl b)
    (ae_of_all _ fun r => Real.iSup_nonneg (fun z : Torus2 =>
      norm_nonneg (curvature S (B r) z 0 1))) hInt
  have hk := Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S
    (jumpSplit_shifted_curvatureFlow S hB) hq (sub_pos.mpr hr.1) (sub_lt_sub_right hr.2 a)
    le_rfl y z
  change ‖q (r - a) y (b - a) z‖ ≤
    Real.exp (L * ∫ s in r - a..b - a, M (a + s)) * torusHeatKernel (b - a - (r - a)) (z - y)
    at hk
  rw [intervalIntegral.integral_comp_add_left, add_sub_cancel, add_sub_cancel,
    sub_sub_sub_cancel_right] at hk
  have hlag := sub_pos.mpr hr.2
  have hqG := hk.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmono (by dsimp [L]; positivity)))
      (torusHeatKernel_pos hlag _).le)
  rw [mul_right_comm G H]
  exact ((q (r - a) y (b - a) z).le_opNorm _).trans
    (mul_le_mul hqG (hH (r, y) ⟨Ioo_subset_Icc_self hr, trivial⟩) (norm_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (torusHeatKernel_pos hlag _).le))

/-- Internal (L12603–12609, `e:vh_mod_3`: the jump term). **Stronger internal form** of the printed
estimate (author confirmation on #107; the lead, comment 7091943795: use it internally, derive the
exact form where consumed). It feeds the jump case of `le:curl_square_expectation` (L12562–12620,
its fourth right-hand term), used by `pr:expectation_one_step` (L13983–14029); no frozen anchor
consumes it yet, and when that statement is frozen its provider derives the printed term by
`(1 + 𝓕_{σ,0})² ≥ 1`, `(σ − a)^{1−κ} ≤ σ^{1−κ}` (`0 ≤ a`) and T2 for `Gr`. Rev3: `Bm` on
`Ioc a σ` with `hInt` (the input of the `Lᵖ` core). For `0 < κ < 1` there is `C(κ)` such
that, with `u = u_h(σ) = ∫_a^σ ∫ 𝔮⁻(r, y; σ, ·) h(r, y)` (`h` continuous on `[a, σ] × 𝕋²`),
`J = [B(σ+)₀ − B(σ−)₀, u₁] − [B(σ+)₁ − B(σ−)₁, u₀]` and `Pp` the `B⁺` scalar source slice at
`(t, x)`,
`|∫ Pp J|² ≤ C ‖[·,·]‖² ‖B(σ+) − B(σ−)‖²_∞ Gr² (σ − a)^{1−κ} (t − σ)^{−(1−κ)} ‖h‖²_{L²}` with
`Gr = exp(2‖[·,·]‖ ∫_a^σ sup|F_{B⁻}|)` (printed: `Gr_σ(2C₀F_B)(1 + 𝓕_{σ,0})² (t − σ)^{−1+κ}
σ^{1−κ} ‖B(σ+) − B(σ−)‖²_∞`; two sound strengthenings: no `(1 + 𝓕_{σ,0})² ≥ 1` factor is
needed with the Lean `u_h` bound, and `(σ − a)^{1−κ}` stands in place of the printed `σ^{1−κ}`,
stronger for `a ≥ 0`). `u` is bounded and measurable, so in `L^p` for every `p`. Route:
`exists_norm_integral_le_rpow_of_norm_le_torusHeatKernel` with `p = 2/(1 − κ)` (`r = t − σ ≤ 2`;
`k = Pp`, bounded by `continuous_and_norm_le_of_tendsto_isCovHeatKernel_sourceSlice`),
`|J| ≤ 2‖[·,·]‖ ‖ΔB‖_∞ |u|`
pointwise (`ΔB` continuous, so the `⨆` is finite), and
`exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_le` for `Bm(a + ·)` on `Ioc 0 (σ − a)`
(`T = s = σ − a ≤ 2`, `h(a + ·)`, then `r ↦ r − a`). -/
theorem exists_norm_sq_integral_scalarJumpSlice_jumpTerm_le {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ t : ℝ}
      {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
      {qm : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {pp : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} {Pp : Torus2 → 𝔤 →L[ℝ] 𝔤}
      {h : ℝ → Torus2 → OneFormVal 𝔤} {u : Torus2 → OneFormVal 𝔤} (x : Torus2),
      IsYMFlowOn S (Ioc a σ) Bm →
      IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ →
      IsYMFlowOn S (Icc σ (a + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      IsCovHeatKernel S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) pp →
      a < σ → σ < t → t ≤ a + 2 →
      (∀ z, Tendsto (fun r => pp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Pp z))) →
      ContinuousOn (fun z : ℝ × Torus2 => h z.1 z.2) (Icc a σ ×ˢ univ) →
      (∀ z, u z = ∫ r in a..σ, ∫ y, qm (r - a) y (σ - a) z (h r y)) →
        ‖∫ z, Pp z (S.bracket (Bp σ z 0 - Bm σ z 0) (u z 1) -
            S.bracket (Bp σ z 1 - Bm σ z 1) (u z 0))‖ ^ 2 ≤
          C * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 *
            (⨆ z : Torus2, ‖Bp σ z - Bm σ z‖) ^ 2 *
            Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) *
            (σ - a) ^ (1 - κ) / (t - σ) ^ (1 - κ) * ∫ r in a..σ, ∫ y, ‖h r y‖ ^ 2 := by
  let p := 2 / (1 - κ)
  have hp : 2 ≤ p := (le_div_iff₀ (sub_pos.mpr hκ₁)).2 (by nlinarith)
  have hp₀ : 0 < p := by linarith
  have hexp : 1 / p * 2 = 1 - κ := by dsimp [p]; field_simp [ne_of_lt hκ₁]
  obtain ⟨C₁, hC₁, hsmooth⟩ := exists_norm_integral_le_rpow_of_norm_le_torusHeatKernel
  obtain ⟨C₂, hC₂, hLp⟩ :=
    exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_le (n := n) (𝔤 := 𝔤) (V := V) p hp
  refine ⟨(2 * C₁ * C₂) ^ 2, by positivity, ?_⟩
  intro S a σ t Bm Bp qm pp Pp h u x hBm hInt hBp hqm hpp haσ hσt ht hPp hh hu
  obtain ⟨hP, hPk⟩ := scalarJumpSlice_continuous_and_norm_le S hBp hpp ⟨hσt, ht⟩ hPp
  have hqmC := jumpSplit_continuousOn_terminal_kernel (show IsFundamentalSolOn _ _ qm from hqm)
    (b := σ) le_rfl
  have hhC := hh.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun z (hz : z ∈ (Ioo a σ ×ˢ (univ : Set Torus2)) ×ˢ (univ : Set Torus2)) =>
      show (z.1.1, z.2) ∈ Icc a σ ×ˢ univ from ⟨Ioo_subset_Icc_self hz.1.1, trivial⟩)
  obtain ⟨D, hD⟩ := jumpSplit_curvature_duhamel_bound S hBm hInt hqm hh
  have huC : Continuous u :=
    (jumpSplit_integral_duhamel_swap (F := 𝔤) haσ.le (hqmC.clm_apply hhC) hD).1.congr
      (fun z => (hu z).symm)
  let ΔB (z : Torus2) := Bp σ z - Bm σ z
  let J (z : Torus2) := S.bracket (ΔB z 0) (u z 1) - S.bracket (ΔB z 1) (u z 0)
  let K := ‖S.bracket.toContinuousBilinearMap‖
  let A := ⨆ z : Torus2, ‖ΔB z‖
  let M (r : ℝ) := ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖
  let G := Real.exp (2 * K * ∫ r in a..σ, M r)
  let E₂ := ∫ r in a..σ, ∫ y, ‖h r y‖ ^ 2
  have hE₂ : 0 ≤ E₂ :=
    intervalIntegral.integral_nonneg haσ.le fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hΔ : Continuous ΔB :=
    (continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice hBp.1
          (show σ ∈ Icc σ (a + 2) from ⟨le_rfl, hσt.le.trans ht⟩)).continuous).sub
      (continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice hBm.1 (show σ ∈ Ioc a σ from ⟨haσ, le_rfl⟩)).continuous)
  have hA : ∀ z, ‖ΔB z‖ ≤ A := fun z =>
    le_ciSup (by simpa only [image_univ] using (isCompact_univ.image hΔ.norm).bddAbove) z
  have hA₀ : 0 ≤ A := (norm_nonneg (ΔB 0)).trans (hA 0)
  let π (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hJ : Continuous J := by
    change Continuous (fun z =>
      S.bracket.toContinuousBilinearMap (π 0 (ΔB z)) (π 1 (u z)) -
        S.bracket.toContinuousBilinearMap (π 1 (ΔB z)) (π 0 (u z)))
    exact ((S.bracket.toContinuousBilinearMap.continuous.comp
      ((π 0).continuous.comp hΔ)).clm_apply ((π 1).continuous.comp huC)).sub
      ((S.bracket.toContinuousBilinearMap.continuous.comp
        ((π 1).continuous.comp hΔ)).clm_apply ((π 0).continuous.comp huC))
  have hJmem : MemLp J (ENNReal.ofReal p) :=
    (hJ.memLp_top_of_hasCompactSupport (.of_compactSpace _) volume).mono_exponent le_top
  have hJnorm (z : Torus2) : ‖J z‖ ≤ (2 * K * A) * ‖u z‖ := by
    have hpair (j k : Fin 2) : ‖S.bracket (ΔB z j) (u z k)‖ ≤ K * A * ‖u z‖ :=
      S.bracket.toContinuousBilinearMap.le_of_opNorm₂_le_of_le le_rfl
        ((PiLp.norm_apply_le (ΔB z) j).trans (hA z)) (PiLp.norm_apply_le (u z) k)
    exact (norm_sub_le _ _).trans ((add_le_add (hpair 0 1) (hpair 1 0)).trans_eq (by ring))
  have hJp : (∫ z, ‖J z‖ ^ p) ≤ (2 * K * A) ^ p * ∫ z, ‖u z‖ ^ p := by
    have hpow {f : Torus2 → 𝔤} (hf : Continuous f) :
        Integrable (fun z => ‖f z‖ ^ p) :=
      ((Real.continuous_rpow_const hp₀.le).comp hf.norm).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hpowU : Integrable (fun z => ‖u z‖ ^ p) :=
      ((Real.continuous_rpow_const hp₀.le).comp huC.norm).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [← integral_const_mul]
    refine integral_mono (hpow hJ) (hpowU.const_mul _) (fun z => ?_)
    rw [← Real.mul_rpow (by dsimp [K]; positivity : 0 ≤ 2 * K * A) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hJnorm z) hp₀.le
  have hh' : ContinuousOn (fun z : ℝ × Torus2 => h (a + z.1) z.2) (Icc 0 (σ - a) ×ˢ univ) :=
    hh.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      (fun z hz => show (a + z.1, z.2) ∈ Icc a σ ×ˢ univ from
        ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, trivial⟩)
  have hInt' : IntervalIntegrable (fun r => M (a + r)) volume 0 (σ - a) := by
    simpa only [sub_self] using hInt.comp_add_left a
  have hshiftU (z : Torus2) :
      (∫ r in (0 : ℝ)..σ - a, ∫ y, qm r y (σ - a) z (h (a + r) y)) = u z := by
    simpa only [add_sub_cancel_left, hu] using
      (jumpSplit_integral_shift a σ (fun r => ∫ y, qm (r - a) y (σ - a) z (h r y)))
  have hup := hLp S (T := σ - a) (σ := σ - a) (s := σ - a)
    (h := fun r y => h (a + r) y)
    (jumpSplit_shifted_curvatureFlow S hBm) hqm (by linarith) hInt'
    (sub_pos.mpr haσ) (sub_pos.mpr haσ) le_rfl hh'
  simp only [min_self, hshiftU] at hup
  change (∫ z, ‖u z‖ ^ p) ≤
    (C₂ * Real.exp (2 * K * ∫ r in (0 : ℝ)..σ - a, M (a + r)) * (σ - a) ^ (1 / p)) ^ p *
      (∫ r in (0 : ℝ)..σ - a, ∫ y, ‖h (a + r) y‖ ^ 2) ^ (p / 2) at hup
  rw [jumpSplit_integral_shift a σ M,
    jumpSplit_integral_shift a σ (fun r => ∫ y, ‖h r y‖ ^ 2)] at hup
  let B := C₂ * G * (σ - a) ^ (1 / p)
  have hB₀ : 0 ≤ B := by dsimp [B, G]; positivity
  have hA' : 0 ≤ 2 * K * A := by dsimp [K]; positivity
  have hroot : (∫ z, ‖J z‖ ^ p) ^ (1 / p) ≤ (2 * K * A) * B * Real.sqrt E₂ := by
    have hle := hJp.trans (mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg hA' _))
    have h := Real.rpow_le_rpow
      (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg (J z)) _) hle
      (one_div_nonneg.mpr hp₀.le)
    change _ ≤ (((2 * K * A) ^ p) * (B ^ p * E₂ ^ (p / 2))) ^ (1 / p) at h
    rw [← mul_assoc, ← Real.mul_rpow hA' hB₀,
      Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hA' hB₀) _) (Real.rpow_nonneg hE₂ _),
      ← Real.rpow_mul (mul_nonneg hA' hB₀), mul_one_div_cancel hp₀.ne', Real.rpow_one,
      ← Real.rpow_mul hE₂, show p / 2 * (1 / p) = 1 / 2 by field_simp,
      ← Real.sqrt_eq_rpow] at h
    exact h
  have hlag := sub_pos.mpr hσt
  have h := (hsmooth p hp hlag (by linarith) x hP.aestronglyMeasurable hPk hJmem).trans
    (mul_le_mul_of_nonneg_left hroot (by positivity))
  calc
    ‖∫ z, Pp z (J z)‖ ^ 2 ≤
        (C₁ * (t - σ) ^ (-(1 / p)) * ((2 * K * A) * B * Real.sqrt E₂)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by
      change _ = (2 * C₁ * C₂) ^ 2 * K ^ 2 * A ^ 2 *
        Real.exp (4 * K * ∫ r in a..σ, M r) * (σ - a) ^ (1 - κ) / (t - σ) ^ (1 - κ) * E₂
      have hPow (r e : ℝ) (hr : 0 ≤ r) : (r ^ e) ^ (2 : ℕ) = r ^ (e * 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr]
        norm_num
      unfold B
      simp only [mul_pow, Real.sq_sqrt hE₂]
      rw [hPow _ _ hlag.le, neg_mul, hexp, Real.rpow_neg hlag.le,
        hPow _ _ (sub_nonneg.mpr haσ.le), hexp]
      have hG : G ^ 2 = Real.exp (4 * K * ∫ r in a..σ, M r) := by
        unfold G
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      rw [hG]
      ring

private theorem jumpSplit_integral_restart {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a m t : ℝ} {f : ℝ → E}
    (ham : a ≤ m) (hmt : m ≤ t) (hzero : ∀ r ∈ Ioo a m, f r = 0) :
    (∫ r in a..t, f r) = ∫ r in m..t, f r := by
  simp only [intervalIntegral.integral_of_le (ham.trans hmt), intervalIntegral.integral_of_le hmt]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (f := f) (μ := volume)
    measurableSet_Ioc.nullMeasurableSet
    (Ioc_subset_Ioc_left ham) ?_
  filter_upwards [Measure.ae_ne volume m] with r hne hr
  exact hzero r ⟨hr.1.1, lt_of_le_of_ne
    (le_of_not_gt fun hmr => hr.2 ⟨hmr, hr.1.2⟩) hne⟩

private theorem jumpSplit_curvature_kernel_restart (S : YMHSetting n 𝔤 V) {a m σ : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket (σ - a) (fun r => B (a + r)) q) (ham : a ≤ m) :
    IsCovHeatKernelCurv S S.bracket (σ - m) (fun r => B (m + r))
      (fun r y s x => q (m - a + r) y (m - a + s) x) := by
  have h := IsCovHeatKernelCurv.comp_const_add S S.bracket (sub_nonneg.mpr ham) hq
  simpa only [← add_assoc, add_sub_cancel, show σ - a - (m - a) = σ - m by ring] using h

private theorem jumpSplit_duhamel_restart {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a m s : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} {h : ℝ × Torus2 → E}
    (ham : a ≤ m) (hms : m ≤ s) (hm : ∀ r < m, ∀ y, h (r, y) = 0) (x : Torus2) :
    (∫ r in a..s, ∫ y, q (r - a) y (s - a) x (h (r, y))) =
      ∫ r in m..s, ∫ y, q (r - a) y (s - a) x (h (r, y)) :=
  jumpSplit_integral_restart ham hms fun r hr => by simp [hm r hr.2]

private theorem jumpSplit_exists_classical_curvature (S : YMHSetting n 𝔤 V) {T : ℝ}
    (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {f : Torus2 → OneFormVal 𝔤} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
    ∃ u : ℝ → Torus2 → OneFormVal 𝔤,
      IsClassicalSolOn (fun r => covLapCurv S S.bracket (B r)) (Icc 0 T) u ∧ u 0 = f := by
  -- Subtract the time-independent negative datum from a zero-initial-data forced solution.
  let v (y : Torus2) := -f y
  let G (r : ℝ) (y : Torus2) := -covLapCurv S S.bracket (B r) v y
  let A := S.bracket.toContinuousBilinearMap
  have hv := hf.neg
  have hv' : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => v (torusProj z.2)) (Icc 0 T ×ˢ univ) :=
    (hv.comp contDiff_snd).contDiffOn
  have hD (j : Fin 2) := contDiffOn_covLapCurvFirstOrder_lift A hB.1 j
  have hZ := contDiffOn_covLapCurvZerothOrder_lift S A hT (m := (⊤ : ℕ∞)) (by simpa using hB.1)
  have hpart (j : Fin 2) := contDiffOn_torusPartial_lift (f := fun _ => v) hT
    (m := (⊤ : ℕ∞)) (by simpa using hv') j
  have hpart₂ (j : Fin 2) := contDiffOn_torusPartial_lift (f := fun _ => torusPartial j v) hT
    (m := (⊤ : ℕ∞)) (by simpa using hpart j) j
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap = S.bracket := by
    ext X y
    exact S.bracket.toContinuousBilinearMap_apply X y
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => G z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ) := by
    refine (((ContDiffOn.sum (s := Finset.univ) fun j _ =>
      (hpart₂ j).add ((hD j).clm_apply (hpart j))).add
      (hZ.clm_apply hv')).neg).congr fun z hz => ?_
    simpa only [G, hAct] using congrArg Neg.neg
      (covLapCurv_eq_sum_torusPartial_add S A
        (contDiff_torusLift_slice (hB.1.of_le (by simp)) hz.1) (hv.of_le (by simp)) (torusProj z.2))
  obtain ⟨w, P, hw, hw₀, _, hwEq⟩ := exists_smooth_forcedCovLapCurvSlab_zero S S.bracket hT hB.1 hG
  refine ⟨fun r y => w r y - v y, ⟨hw.sub hv', ?_⟩, ?_⟩
  · intro r hr y
    have hr' := interior_subset hr
    have hd := (ContinuousMap.evalCLM ℝ y).hasFDerivAt.comp_hasDerivAt r
      (((hwEq r hr').1).hasDerivAt (mem_interior_iff_mem_nhds.mp hr))
    have hd' := hd.sub_const (v y)
    change HasDerivAt (fun s => w s y - v y) (P r y) r at hd'
    rw [(hwEq r hr').2] at hd'
    dsimp only [G] at hd'
    rw [← sub_eq_add_neg] at hd'
    have hBs : ContDiff ℝ 1 (B r ∘ torusProj) :=
      (contDiff_torusLift_slice hB.1 hr').of_le (by simp)
    have hws : ContDiff ℝ 2 ((w r : Torus2 → OneFormVal 𝔤) ∘ torusProj) :=
      (contDiff_torusLift_slice (f := fun s x => w s x) hw hr').of_le (by simp)
    change HasDerivAt (fun s => w s y - v y)
      (covLapCurv S S.bracket (B r) (fun z => w r z - v z) y) r
    rw [covLapCurv_sub_of_spatialContDiff S S.bracket hBs hws (hv.of_le (by simp))]
    exact hd'
  · funext y
    simp [hw₀, v]

private theorem jumpSplit_classical_eq_sourceSlice (S : YMHSetting n 𝔤 V) {T b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {u : ℝ → Torus2 → OneFormVal 𝔤}
    (hu : IsClassicalSolOn (fun r => covLapCurv S S.bracket (B r)) (Icc 0 T) u)
    (hb : 0 < b) (hbT : b ≤ T) (x : Torus2) {K : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ z, Tendsto (fun r => q r z b x) (𝓝[>] 0) (𝓝 (K z))) :
    Continuous K ∧ u b x = ∫ z, K z (u 0 z) := by
  obtain ⟨L, hL, hLq⟩ := exists_curvatureKernel_closed_source_slice S S.bracket
    S.inner_bracket_left (half_pos hb) (half_lt_self hb) hbT
    (hB.1.mono (prod_mono (Icc_subset_Icc_right hbT) Subset.rfl)) hq x
  have hL' := jumpSplit_continuousOn_torus_of_lift hL.continuousOn
  have h₀ : (0 : ℝ) ∈ Icc 0 (b / 2) := ⟨le_rfl, (half_pos hb).le⟩
  have hNear : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc 0 (b / 2) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hb))] with r hr hr'
    exact ⟨hr, hr'.le⟩
  have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 (b / 2)] 0 :=
    le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (hNear.mono fun _ hr => Ioc_subset_Icc_self hr))
  have hKL : K = L 0 := by
    funext z
    have hLz := hL'.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => show (r, z) ∈ Icc 0 (b / 2) ×ˢ univ from ⟨hr, trivial⟩)
    exact tendsto_nhds_unique_of_eventuallyEq (hK z) ((hLz 0 h₀).mono_left hFilter)
      (hNear.mono fun r hr => (hLq r hr z).symm)
  rw [hKL]
  refine ⟨hL'.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨h₀, trivial⟩), ?_⟩
  have hSmall : Icc 0 (b / 2) ⊆ Icc 0 T := Icc_subset_Icc_right ((half_lt_self hb).le.trans hbT)
  have hInt : ContinuousOn (fun r => ∫ z, L r z (u r z)) (Icc 0 (b / 2)) :=
    continuousOn_integral_of_compact_support isCompact_univ
      (hL'.clm_apply ((jumpSplit_continuousOn_torus_of_lift hu.1.continuousOn).mono
        (prod_mono hSmall Subset.rfl))) (by simp)
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    ((hInt 0 h₀).mono_left hFilter) ?_
  filter_upwards [hNear] with r hr
  have hrb := hr.2.trans_lt (half_lt_self hb)
  have hrT := hrb.trans_le hbT
  have hr₀ : r ∈ Icc 0 T := ⟨hr.1.le, hrT.le⟩
  obtain ⟨w, hw, hw₀, hwRep⟩ := hq.2 r ⟨hr.1, hrT⟩ (u r) (contDiff_torusLift_slice hu.1 hr₀)
  have hsub : Icc r T ⊆ Icc 0 T := Icc_subset_Icc_left hr.1.le
  have hu' : IsClassicalSolOn (fun s => covLapCurv S S.bracket (B s)) (Icc r T) u :=
    ⟨hu.1.mono (prod_mono hsub Subset.rfl), fun s hs => hu.2 s (interior_mono hsub hs)⟩
  rw [(eqOn_isClassicalSolOn_covLapCurv S S.bracket S.inner_bracket_left hrT
    (hB.1.mono (prod_mono hsub Subset.rfl)) hu' hw hw₀.symm ⟨hrb.le, hbT⟩ : u b = w b),
    hwRep b ⟨hrb, hbT⟩ x]
  simp_rw [hLq r hr]

/-- Internal (L12577–12600, `e:vh_mod_last_term` and the propagation `e^{(t−σ)Δ_B} v_h(σ+)`: the
curl of `u_h` after the jump). For `h` in the smooth test class (time support `[c, d] ⊆ (a, σ)`),
`u_σ = ∫_a^σ ∫ 𝔮⁻(s, y; σ, ·) h`, `u(r) = ∫_a^σ ∫ Q(s, y; r, ·) h` for `r ∈ (σ, a + 2]` and `Pp`
the `B⁺` scalar source slice at `(t, x)`:
`curl_{B(t)} u(t)(x) = ∫ Pp(z) (curl_{B(σ+)} u_σ)(z) dz − ∫_σ^t ∫ 𝔭⁺(2 ad(∇²F¹²) u²)
− ∫_σ^t ∫ 𝔭⁺(2 ad(∇¹F¹²) u¹)` (Lean indices `1 ↔ 2`, `0 ↔ 1`, as
`covariantCurl_duhamel_isCovHeatKernelCurv_shift_eq`). Then `covariantCurl_sub_covariantCurl_eq`
splits `curl_{B(σ+)} u_σ = curl_{B(σ−)} u_σ + J_σ`, and
`covariantCurl_duhamel_isCovHeatKernelCurv_horizon_eq_of_Ioc` (B10) at `t = σ` expands the
first part into `e:vh_mod_1` and `e:vh_mod_2` (then `integral_scalarJumpSlice_apply_duhamel_eq`).
Rev3: `hBm` on `Ioc a σ`. Route: the Fubini identity `u(r, x) = ∫ Kp(r, x, z) u_σ(z) dz` for
`r ∈ (σ, a + 2]` (`hQ`; the integrand is bounded and continuous on `[c, d] × 𝕋² × 𝕋²`, so only
`Bm` on `[c, σ]` enters), proved directly here because
`IsCovHeatPropagationCurv.apply_eq_duhamel_jumpKernel` (RefinedUhBound) takes `hBm` on `Icc a σ`;
then smoothness of `u` on the closed slab
(`u = u_σ + w`, `exists_smooth_forcedCovLapCurvSlab_zero`, uniqueness) +
`IsYMFlowOn.isClassicalSolOn_covariantCurl_forced` (`g = 0`) for `Bp` on `[σ, a + 2]` +
`eq_integral_sourceSlice_add_duhamel_isCovHeatKernel_of_isClassicalSolOn` for `Bp(σ + ·)`,
`T = a + 2 − σ`, `b = t − σ`, `P = Pp`, then `r ↦ r − σ`. (`hPp` is instantiable by #293.) -/
theorem covariantCurl_duhamel_jumpKernel_eq (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {pp : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hpp : IsCovHeatKernel S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) pp)
    {h : ℝ × Torus2 → OneFormVal 𝔤}
    (hh : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => h (p.1, torusProj p.2)))
    {c d : ℝ} (hac : a < c) (hdσ : d < σ)
    (hsupp : ∀ z : ℝ × Torus2, z.1 ∉ Icc c d → h z = 0)
    {t : ℝ} (ht : t ∈ Ioc σ (a + 2)) (x : Torus2) {Pp : Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hPp : ∀ z, Tendsto (fun r => pp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Pp z))) :
    covariantCurl S (Bp t) (fun x' => ∫ s in a..σ, ∫ y, Q s y t x' (h (s, y))) x =
      (∫ z, Pp z (covariantCurl S (Bp σ)
          (fun z' => ∫ s in a..σ, ∫ y, qm (s - a) y (σ - a) z' (h (s, y))) z)) -
      (∫ r in σ..t, ∫ y, pp (r - σ) y (t - σ) x ((2 : ℝ) • S.bracket
          (covD S.bracket (Bp r) 1 (fun y' => curvature S (Bp r) y' 0 1) y)
          ((∫ s in a..σ, ∫ z, Q s z r y (h (s, z))) 1))) -
      (∫ r in σ..t, ∫ y, pp (r - σ) y (t - σ) x ((2 : ℝ) • S.bracket
          (covD S.bracket (Bp r) 0 (fun y' => curvature S (Bp r) y' 0 1) y)
          ((∫ s in a..σ, ∫ z, Q s z r y (h (s, z))) 0))) := by
  rcases lt_or_ge a σ with haσ | haσ
  swap
  · have hdc : d < c := hdσ.trans_le (haσ.trans hac.le)
    have hz (z : ℝ × Torus2) : h z = 0 :=
      hsupp z fun hm => (not_le_of_gt hdc) (hm.1.trans hm.2)
    simp [hz, covariantCurl, covD, torusPartial]
  let T := a + 2 - σ
  let B (r : ℝ) := Bp (σ + r)
  have hT : 0 < T := sub_pos.mpr (ht.1.trans_le ht.2)
  have hB : IsYMFlowOn S (Icc 0 T) B :=
    (hBp.comp_const_add σ).mono fun _ hr =>
      ⟨by linarith [hr.1], by dsimp [T] at hr; linarith [hr.2]⟩
  let f (z : Torus2) := ∫ s in a..σ, ∫ y, qm (s - a) y (σ - a) z (h (s, y))
  let m := min ((a + c) / 2) ((a + σ) / 2)
  have ham : a < m := lt_min (by linarith) (by linarith)
  have hmσ : m < σ := (min_le_right _ _).trans_lt (by linarith)
  have hmc : m < c := (min_le_left _ _).trans_lt (by linarith)
  have hBm' := hBm.mono (show Icc m σ ⊆ Ioc a σ from fun _ hz => ⟨ham.trans_le hz.1, hz.2⟩)
  have hqm' := jumpSplit_curvature_kernel_restart S hqm ham.le
  have hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) := by
    let w (t : ℝ) (x : Torus2) :=
      ∫ s in m..t, ∫ y, qm (m - a + (s - m)) y (m - a + (t - m)) x (h (s, y))
    have hsol := isClassicalSolOn_duhamel_isCovHeatKernelCurv_horizon S hBm' hqm'
      (h := fun r y => h (r, y)) hh.contDiffOn
    have hs := contDiff_torusLift_slice (f := w) hsol.1
      (show σ ∈ Icc m σ from ⟨hmσ.le, le_rfl⟩)
    have hfw : f = w σ := by
      funext z
      simpa only [f, w, show ∀ r : ℝ, m - a + (r - m) = r - a by intro r; ring] using
        (jumpSplit_duhamel_restart (q := qm) ham.le hmσ.le
          (fun r hr y => hsupp (r, y) fun hz => (not_lt_of_ge hz.1) (hr.trans hmc)) z)
    rw [hfw]
    exact hs
  obtain ⟨u, hu, hu₀⟩ := jumpSplit_exists_classical_curvature S hT hB hf
  let response (r : ℝ) (y : Torus2) := ∫ s in a..σ, ∫ z, Q s z r y (h (s, z))
  have hqmC := jumpSplit_continuousOn_terminal_kernel (show IsFundamentalSolOn _ _ qm from hqm)
    (b := σ) le_rfl
  have hhC : Continuous h := by
    apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    exact hh.continuous
  have hg := hqmC.clm_apply
    (hhC.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).continuousOn
  have hsub : (Icc c d ×ˢ (univ : Set Torus2)) ×ˢ (univ : Set Torus2) ⊆
      (Ioo a σ ×ˢ univ) ×ˢ univ :=
    prod_mono (prod_mono (fun _ hz => ⟨hac.trans_le hz.1, hz.2.trans_lt hdσ⟩) Subset.rfl)
      Subset.rfl
  obtain ⟨D, hD⟩ := ((isCompact_Icc.prod isCompact_univ).prod isCompact_univ)
    |>.exists_bound_of_continuousOn (hg.mono hsub)
  have hD' (r : ℝ) (_hr : r ∈ Ioo a σ) (z : Torus2) :
      ‖∫ y, qm (r - a) y (σ - a) z (h (r, y))‖ ≤ ∫ _ : Torus2, max D 0 := by
    refine norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun y => ?_)
    by_cases hr : r ∈ Icc c d
    · exact (hD ((r, z), y) ⟨⟨hr, trivial⟩, trivial⟩).trans (le_max_left _ _)
    · simp [hsupp (r, y) hr]
  have hpost (r : ℝ) (hr : r ∈ Ioc σ (a + 2)) : u (r - σ) = response r := by
    funext y
    obtain ⟨hKc, hrep⟩ := jumpSplit_classical_eq_sourceSlice S hB hqp hu
      (sub_pos.mpr hr.1) (sub_le_sub_right hr.2 σ) y (hKp r hr y)
    rw [hrep, hu₀]
    change (∫ z, Kp r y z (∫ s in a..σ, ∫ w, qm (s - a) w (σ - a) z (h (s, w)))) = response r y
    rw [(jumpSplit_integral_duhamel_swap haσ.le hg hD').2 hKc]
    refine intervalIntegral.integral_congr_Ioo_of_le haσ.le fun s hs =>
      integral_congr_ae (ae_of_all _ fun z => ?_)
    have hcol : Continuous (fun w => qm (s - a) z (σ - a) w) :=
      hqmC.comp_continuous ((continuous_const.prodMk continuous_id).prodMk continuous_const)
        (fun _ => ⟨⟨hs, trivial⟩, trivial⟩)
    change (∫ w, Kp r y w (qm (s - a) z (σ - a) w (h (s, z)))) = Q s z r y (h (s, z))
    rw [hQ s hs z r hr y]
    exact (ContinuousLinearMap.integral_apply (integrable_kernel_comp_of_continuous hcol hKc)
      (h (s, z))).symm
  let F (j : Fin 2) (r : ℝ) (y : Torus2) : 𝔤 :=
    (2 : ℝ) • S.bracket (covD S.bracket (B r) j (fun z => curvature S (B r) z 0 1) y) (u r y j)
  have hu' : IsClassicalSolOn (fun r w y => covLapCurv S S.bracket (B r) w y + 0)
      (Icc 0 T) u := by simpa only [add_zero] using hu
  have hv₀ := hB.isClassicalSolOn_covariantCurl_forced hT hu'
    (g := fun _ _ => 0) (fun _ _ => contDiff_const)
  have hzero (r : ℝ) (y : Torus2) : covariantCurl S (B r) (fun _ => 0) y = 0 := by
    simp [covariantCurl, covD, torusPartial]
  have hv : IsClassicalSolOn
      (fun r w y => covLap S.bracket (B r) w y + (-F 1 r y - F 0 r y))
      (Icc 0 T) (fun r => covariantCurl S (B r) (u r)) :=
    ⟨hv₀.1, fun r hr y => (hv₀.2 r hr y).congr_deriv (by
      simp only [hzero, add_zero, F]
      abel)⟩
  have hF (j : Fin 2) : ContinuousOn (fun z : ℝ × Torus2 => F j z.1 z.2) (Icc 0 T ×ˢ univ) := by
    apply jumpSplit_continuousOn_torus_of_lift (f := F j)
    have hCurv := Proofs.contDiffOn_curvature_torusLift S hT (m := (⊤ : ℕ∞))
      (by simpa using hB.1) 0 1
    have hdF := Proofs.contDiffOn_covD_torusLift S.bracket hT (m := (⊤ : ℕ∞)) hB.1
      (u := fun r y => curvature S (B r) y 0 1) (by simpa using hCurv) j
    have huj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hu.1
    have hbr := ((S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn hdF).clm_apply
      huj).continuousOn
    refine (hbr.const_smul (2 : ℝ)).congr fun z _ => ?_
    simp only [F, Pi.smul_apply, Function.comp_apply, LinearMap.toContinuousBilinearMap_apply,
      PiLp.proj_apply]
  let b := t - σ
  have hb : 0 < b := sub_pos.mpr ht.1
  have hbT : b ≤ T := sub_le_sub_right ht.2 σ
  have hrep := eq_integral_sourceSlice_add_duhamel_isCovHeatKernel_of_isClassicalSolOn S hB hpp
    ((hF 1).neg.sub (hF 0)) hv hb hbT x hPp
  have hB' := hB.mono Ioc_subset_Icc_self
  have hp' : IsCovHeatKernel S.bracket (T - 0) (fun r => B (0 + r)) pp := by
    simpa only [sub_zero, zero_add] using hpp
  have hInt (j : Fin 2) := integrable_intervalIntegrable_isCovHeatKernel_bracket_horizon
    S hB' hp' (hF j) (show b ∈ Ioc 0 T from ⟨hb, hbT⟩) x
  simp only [sub_zero] at hInt
  have hsplit : (∫ r in (0 : ℝ)..b, ∫ y, pp r y b x (-F 1 r y - F 0 r y)) =
      -(∫ r in (0 : ℝ)..b, ∫ y, pp r y b x (F 1 r y)) -
        ∫ r in (0 : ℝ)..b, ∫ y, pp r y b x (F 0 r y) := by
    calc
      _ = ∫ r in (0 : ℝ)..b, (-(∫ y, pp r y b x (F 1 r y))) - ∫ y, pp r y b x (F 0 r y) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hb.le fun r hr => ?_
        simp only [map_sub, map_neg]
        simpa only [Pi.neg_apply, integral_neg] using
          integral_sub ((hInt 1).1 r hr).neg ((hInt 0).1 r hr)
      _ = _ := by
        simpa only [Pi.neg_apply, Pi.sub_apply, intervalIntegral.integral_neg] using
          intervalIntegral.integral_sub ((hInt 1).2.neg) (hInt 0).2
  let Fp (j : Fin 2) (r : ℝ) (y : Torus2) : 𝔤 :=
    (2 : ℝ) • S.bracket (covD S.bracket (Bp r) j (fun z => curvature S (Bp r) z 0 1) y)
      (response r y j)
  have hShift (j : Fin 2) : (∫ r in (0 : ℝ)..b, ∫ y, pp r y b x (F j r y)) =
      ∫ r in σ..t, ∫ y, pp (r - σ) y b x (Fp j r y) := by
    rw [← jumpSplit_integral_shift σ t (fun r => ∫ y, pp (r - σ) y b x (Fp j r y))]
    refine intervalIntegral.integral_congr_Ioo_of_le hb.le fun r hr => ?_
    have hr' : σ + r ∈ Ioc σ (a + 2) :=
      ⟨by linarith [hr.1], by dsimp [b] at hr; linarith [hr.2, ht.2]⟩
    simp only [Fp, F, B, ← hpost _ hr', add_sub_cancel_left]
  rw [hsplit, hShift 1, hShift 0, hu₀] at hrep
  change covariantCurl S (Bp t) (response t) x = (∫ z, Pp z (covariantCurl S (Bp σ) f z)) -
    (∫ r in σ..t, ∫ y, pp (r - σ) y b x (Fp 1 r y)) -
      (∫ r in σ..t, ∫ y, pp (r - σ) y b x (Fp 0 r y))
  rw [← hpost t ht]
  have heq : B b = Bp t := by simp only [B, b, add_sub_cancel]
  rw [heq] at hrep
  simpa only [b, show B 0 = Bp σ by simp [B], sub_eq_add_neg, add_assoc] using hrep

/-- Internal (B10; L12492–12499 and L12569–12573 for a pre-jump flow singular at `a`: `e:vh_duhamel`
for `v_h(σ−)` when `B⁻` is a flow on `(a, σ]` only, as in `le:curl_square_expectation`, where
`B ↾ (0, σ]` is a rough-data flow). The formula of B9 for `B` on `Ioc a σ` and `h` in the test
class with time support in `[c, ∞)`, `c > a` (as in C11 and B8). If `t ≤ c` both sides vanish.
Route: for `t > c` take `a' = (a + c)/2`; the translated kernels
`q' (s, y, t, x) = q (s + (a' − a)) y (t + (a' − a)) x` and `p'` are the kernels of `B(a' + ·)` on
horizon `σ − a'` (plan row K2, `IsFundamentalSolOn.comp_const_add`, in
`YMFlow/RoughBackgroundScalarDuhamel`); B9 on `[a', σ]` (`B` smooth on `Icc a' σ` by `hB.mono`);
every integral over `(a, a')` vanishes because `h = 0` there and `u_h(s) = 0` for `s ≤ c`. -/
theorem covariantCurl_duhamel_isCovHeatKernelCurv_horizon_eq_of_Ioc (S : YMHSetting n 𝔤 V)
    {a σ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc a σ) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => B (a + τ)) q)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket (σ - a) (fun τ => B (a + τ)) p)
    {h : ℝ × Torus2 → OneFormVal 𝔤}
    (hh : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2)))
    {c : ℝ} (hac : a < c) (hsupp : ∀ z : ℝ × Torus2, z.1 < c → h z = 0)
    {t : ℝ} (ht : t ∈ Ioc a σ) (x : Torus2) :
    covariantCurl S (B t)
        (fun x' => ∫ s in a..t, ∫ y, q (s - a) y (t - a) x' (h (s, y))) x =
      (∫ s in a..t, ∫ y, p (s - a) y (t - a) x
          (covariantCurl S (B s) (fun y' => h (s, y')) y)) -
      (∫ s in a..t, ∫ y, p (s - a) y (t - a) x ((2 : ℝ) • S.bracket
          (covD S.bracket (B s) 1 (fun y' => curvature S (B s) y' 0 1) y)
          ((∫ r in a..s, ∫ z, q (r - a) z (s - a) y (h (r, z))) 1))) -
      (∫ s in a..t, ∫ y, p (s - a) y (t - a) x ((2 : ℝ) • S.bracket
          (covD S.bracket (B s) 0 (fun y' => curvature S (B s) y' 0 1) y)
          ((∫ r in a..s, ∫ z, q (r - a) z (s - a) y (h (r, z))) 0))) := by
  -- Choose the restart before both the support threshold and the evaluation time.
  let m := min ((a + c) / 2) ((a + t) / 2)
  have ham : a < m := lt_min (by linarith) (by linarith [ht.1])
  have hmt : m < t := (min_le_right _ _).trans_lt (by linarith [ht.1])
  have hmc : m < c := (min_le_left _ _).trans_lt (by linarith)
  have hB' := hB.mono (show Icc m σ ⊆ Ioc a σ from fun _ hz => ⟨ham.trans_le hz.1, hz.2⟩)
  have hq' := jumpSplit_curvature_kernel_restart S hq ham.le
  have hp' : IsCovHeatKernel S.bracket (σ - m) (fun r => B (m + r))
      (fun r y s x => p (m - a + r) y (m - a + s) x) := by
    have h := IsFundamentalSolOn.comp_const_add (sub_nonneg.mpr ham.le)
      (show IsFundamentalSolOn (fun r => covLap S.bracket (B (a + r))) (σ - a) p from hp)
    change IsFundamentalSolOn (fun r => covLap S.bracket (B (m + r))) (σ - m) _
    simpa only [← add_assoc, add_sub_cancel, show σ - a - (m - a) = σ - m by ring] using h
  let u (s : ℝ) (y : Torus2) := ∫ r in a..s, ∫ z, q (r - a) z (s - a) y (h (r, z))
  let u' (s : ℝ) (y : Torus2) := ∫ r in m..s, ∫ z, q (r - a) z (s - a) y (h (r, z))
  have hzero (s : ℝ) (hs : s ∈ Ioo a m) (y : Torus2) : u s y = 0 := by
    unfold u
    calc
      _ = ∫ r in a..s, (0 : OneFormVal 𝔤) :=
        intervalIntegral.integral_congr_Ioo_of_le hs.1.le fun r hr => by
          simp [hsupp (r, _) (hr.2.trans (hs.2.trans hmc))]
      _ = 0 := intervalIntegral.integral_zero
  have hcut (s : ℝ) (hs : m ≤ s) : u s = u' s := funext fun y =>
    jumpSplit_duhamel_restart ham.le hs (fun r hr z => hsupp (r, z) (hr.trans hmc)) y
  have hcurl (s : ℝ) (hs : s ∈ Ioo a m) (y : Torus2) :
      covariantCurl S (B s) (fun z => h (s, z)) y = 0 := by
    rw [show (fun z => h (s, z)) = 0 from funext fun z => hsupp (s, z) (hs.2.trans hmc)]
    simp [covariantCurl, covD, torusPartial]
  let F (j : Fin 2) (s : ℝ) (y : Torus2) (w : OneFormVal 𝔤) :=
    (2 : ℝ) • S.bracket (covD S.bracket (B s) j (fun z => curvature S (B s) z 0 1) y) (w j)
  have hI₀ := jumpSplit_integral_restart ham.le hmt.le
    (f := fun s => ∫ y, p (s - a) y (t - a) x
      (covariantCurl S (B s) (fun z => h (s, z)) y))
    (fun s hs => by simp [hcurl s hs])
  have hI (j : Fin 2) : (∫ s in a..t, ∫ y, p (s - a) y (t - a) x (F j s y (u s y))) =
      ∫ s in m..t, ∫ y, p (s - a) y (t - a) x (F j s y (u' s y)) := by
    rw [jumpSplit_integral_restart ham.le hmt.le
      (f := fun s => ∫ y, p (s - a) y (t - a) x (F j s y (u s y)))
      (fun s hs => by simp [F, hzero s hs])]
    exact intervalIntegral.integral_congr_Ioo_of_le hmt.le fun s hs => by rw [hcut s hs.1.le]
  have hrep := covariantCurl_duhamel_isCovHeatKernelCurv_horizon_eq S hB' hq' hp'
    hh ⟨hmt, ht.2⟩ x
  simp only [show ∀ r : ℝ, m - a + (r - m) = r - a by intro r; ring] at hrep
  change covariantCurl S (B t) (u t) x = _ - (∫ s in a..t, ∫ y,
      p (s - a) y (t - a) x (F 1 s y (u s y))) - (∫ s in a..t, ∫ y,
      p (s - a) y (t - a) x (F 0 s y (u s y)))
  rw [hcut t hmt.le, hI₀, hI 1, hI 0]
  exact hrep

end JumpTerm

end YangMillsGlobal

end
