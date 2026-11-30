/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Gauge.HolderMultiplierExtension
public import YangMillsGlobal.Frozen.Analysis.HolderNormLtOne
public import YangMillsGlobal.Frozen.Setting.TorusPartial
public import Mathlib.Topology.MetricSpace.HolderNorm
import YangMillsGlobal.Gauge.TorusPartialNegHolder

/-! # The distributional derivative of Hölder gauge approximations -/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The continuous coordinate derivative of a differentiable periodic field. -/
@[expose] noncomputable def continuousTorusPartial (j : Fin 2) (f : C(Torus2, E))
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) : C(Torus2, E) :=
  ⟨torusPartial j f, continuous_torusPartial hf j⟩

omit [CompleteSpace E] in
private theorem torusPartial_sub_continuousMap (j : Fin 2) (f g : C(Torus2, E))
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) (hg : ContDiff ℝ 1 (g ∘ torusProj)) (x : Torus2) :
    torusPartial j (⇑(f - g)) x = torusPartial j f x - torusPartial j g x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hfd := hf.differentiable (by norm_num) y
  have hgd := hg.differentiable (by norm_num) y
  have hd : HasFDerivAt ((⇑(f - g)) ∘ torusProj)
      (fderiv ℝ (f ∘ torusProj) y - fderiv ℝ (g ∘ torusProj) y) y :=
    hfd.hasFDerivAt.sub hgd.hasFDerivAt
  rw [torusPartial_torusProj hd.differentiableAt, hd.fderiv, torusPartial_torusProj hfd,
    torusPartial_torusProj hgd, sub_apply]

private theorem exists_negHolderNorm_continuousTorusPartial_sub_le (j : Fin 2) {κ : ℝ}
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ≥0} (f g : C(Torus2, E))
      (hf : ContDiff ℝ 1 (f ∘ torusProj)) (hg : ContDiff ℝ 1 (g ∘ torusProj)),
      HolderWith L (1 - κ).toNNReal (⇑(f - g)) →
      negHolderNorm (-κ)
        (continuousFieldDual (continuousTorusPartial j f hf) -
          continuousFieldDual (continuousTorusPartial j g hg)) ≤ ENNReal.ofReal (C * (L : ℝ)) := by
  obtain ⟨C, hC, hD⟩ := exists_negHolderNorm_torusPartial_le_of_holderWith (E := E) j hκ₀ hκ₁
  refine ⟨C, hC, ?_⟩
  intro L f g hf hg hfg
  let F := continuousTorusPartial j f hf
  let G := continuousTorusPartial j g hg
  have hRep : IsRepresentedBy (continuousFieldDual F - continuousFieldDual G)
      (torusPartial j (⇑(f - g))) := by
    have h := (isRepresentedBy_continuousFieldDual F).sub (isRepresentedBy_continuousFieldDual G)
      (integrable_of_continuous_torus F.continuous) (integrable_of_continuous_torus G.continuous)
    have heq : torusPartial j (⇑(f - g)) = (⇑F - ⇑G) :=
      funext (torusPartial_sub_continuousMap j f g hf hg)
    rwa [heq]
  exact hD (f - g) hfg (hf.sub hg) _ hRep

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem holderWith_of_holderNormLtOne_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {L : ℝ≥0} {f : Torus2 → E} (hf : holderNormLtOne α f ≤ (L : ℝ≥0∞)) :
    HolderWith L α.toNNReal f := by
  rw [holderNormLtOne, ite_eq_left ⟨hα₀, hα₁⟩] at hf
  have hseminorm : eHolderNorm α.toNNReal f ≤ (L : ℝ≥0∞) :=
    (le_add_of_nonneg_left zero_le).trans hf
  have hH : MemHolder α.toNNReal f :=
    eHolderNorm_ne_top.mp (ne_top_of_le_ne_top ENNReal.coe_ne_top hseminorm)
  apply hH.holderWith.mono
  rw [← ENNReal.coe_le_coe, hH.coe_nnHolderNorm_eq_eHolderNorm]
  exact hseminorm

private theorem exists_continuousTorusPartial_sub_le_of_common_limit (j : Fin 2)
    {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (u : Torus2 → E) (f g : ℕ → C(Torus2, E))
    (hf : ∀ n, ContDiff ℝ 1 (f n ∘ torusProj)) (hg : ∀ n, ContDiff ℝ 1 (g n ∘ torusProj))
    (hfu : Tendsto (fun n => holderNormLtOne (1 - κ) (u - ⇑(f n))) atTop (𝓝 0))
    (hgu : Tendsto (fun n => holderNormLtOne (1 - κ) (u - ⇑(g n))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, negHolderNorm (-κ)
      (continuousFieldDual (continuousTorusPartial j (f n) (hf n)) -
        continuousFieldDual (continuousTorusPartial j (g m) (hg m))) ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, hD⟩ := exists_negHolderNorm_continuousTorusPartial_sub_le (E := E) j hκ₀ hκ₁
  have hA : 0 < 2 * C + 1 := by positivity
  let L : ℝ≥0 := ⟨ε / (2 * C + 1), div_nonneg hε.le hA.le⟩
  have hL : 0 < (L : ℝ≥0∞) := ENNReal.coe_pos.mpr
    (NNReal.coe_pos.mp (div_pos hε hA))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hfu _ hL).and
    (ENNReal.tendsto_nhds_zero.mp hgu _ hL))
  refine ⟨N, fun n hn m hm => ?_⟩
  have hf' := holderWith_of_holderNormLtOne_le (by linarith : 0 < 1 - κ)
    (by linarith : 1 - κ < 1) (hN n hn).1
  have hg' := holderWith_of_holderNormLtOne_le (by linarith : 0 < 1 - κ)
    (by linarith : 1 - κ < 1) (hN m hm).2
  have hneg : HolderWith L (1 - κ).toNNReal (-(u - ⇑(f n))) := by
    simpa using hf'.smul (-1 : ℝ)
  have hEq : ⇑(f n - g m) = (u - ⇑(g m)) + -(u - ⇑(f n)) := by
    ext x
    simp only [ContinuousMap.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    abel
  have hH : HolderWith (L + L) (1 - κ).toNNReal (⇑(f n - g m)) := by
    rw [hEq]
    exact hg'.add hneg
  refine (hD (f n) (g m) (hf n) (hg m) hH).trans (ENNReal.ofReal_le_ofReal ?_)
  change C * (ε / (2 * C + 1) + ε / (2 * C + 1)) ≤ ε
  rw [← add_div, ← mul_div_assoc, div_le_iff₀ hA]
  nlinarith

/-- The derivatives of all smooth approximations converging to the same
periodic Hölder field converge to a common element of the little negative space. -/
theorem exists_continuousTorusPartial_limit_of_holderApproximation (j : Fin 2)
    {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (u : Torus2 → E)
    (f : ℕ → C(Torus2, E)) (hf : ∀ n, ContDiff ℝ 1 (f n ∘ torusProj))
    (hfu : Tendsto (fun n => holderNormLtOne (1 - κ) (u - ⇑(f n))) atTop (𝓝 0)) :
    ∃ v ∈ negHolderSpace (-κ), ∀ (g : ℕ → C(Torus2, E))
      (hg : ∀ n, ContDiff ℝ 1 (g n ∘ torusProj)),
      Tendsto (fun n => holderNormLtOne (1 - κ) (u - ⇑(g n))) atTop (𝓝 0) →
      Tendsto (fun n => negHolderNorm (-κ)
        (continuousFieldDual (continuousTorusPartial j (g n) (hg n)) - v)) atTop (𝓝 0) := by
  let F (n : ℕ) := continuousFieldDual (continuousTorusPartial j (f n) (hf n))
  have hF (n : ℕ) : F n ∈ negHolderSpace (-κ) :=
    (isRepresentedBy_continuousFieldDual _).mem_negHolderSpace (neg_lt_zero.mpr hκ₀) _
  obtain ⟨v, hv, hvlim⟩ := exists_mem_negHolderSpace_limit_of_cauchy hκ₀ (by linarith) F hF
    (exists_continuousTorusPartial_sub_le_of_common_limit j hκ₀ hκ₁ u f f hf hf hfu hfu)
  refine ⟨v, hv, fun g hg hgu => ?_⟩
  let G (n : ℕ) := continuousFieldDual (continuousTorusPartial j (g n) (hg n))
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ, _, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hδpos : 0 < δ := ENNReal.ofReal_pos.mp hδ
  obtain ⟨N, hN⟩ := exists_continuousTorusPartial_sub_le_of_common_limit j hκ₀ hκ₁
    u g f hg hf hgu hfu (δ / 2) (by positivity)
  filter_upwards [eventually_ge_atTop N,
    ENNReal.tendsto_nhds_zero.mp hvlim (ENNReal.ofReal (δ / 2))
      (ENNReal.ofReal_pos.mpr (by positivity))]
    with n hn hV
  calc
    negHolderNorm (-κ) (G n - v) ≤ negHolderNorm (-κ) (G n - F n) + negHolderNorm (-κ) (F n - v) :=
      negHolderNorm_sub_triangle (neg_lt_zero.mpr hκ₀) (isDistribution_continuousFieldDual _)
        hv.1 (hF n).1
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add (hN n hn n hn) hV
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    _ ≤ ε := hδε.le

end YangMillsGlobal

end
