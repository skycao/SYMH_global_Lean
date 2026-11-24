module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.ParabolicOrder
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.BackwardKernelEquation
public import YangMillsGlobal.Heat.CurvatureKernelBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Compact
import YangMillsGlobal.Heat.CurvatureKernelRowEnergy
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.Bracket

/-! # Quantitative spatial derivative energy for covariant heat kernels -/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable abbrev liftField {W : Type*} (f : ℝ → Torus2 → W)
    (v : ℝ × (Fin 2 → ℝ)) : W :=
  f v.1 (torusProj v.2)

private theorem continuous_kernel_pair
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    Continuous (fun v : Torus2 × Torus2 => p s v.1 t v.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact continuousOn_univ.mp (hp.1.continuousOn.comp
    (continuous_const.prodMk (continuous_fst.prodMk
      (continuous_const.prodMk continuous_snd))).continuousOn
    (fun _ _ => ⟨hs, hst, ht⟩))

private theorem column_classical_of_composition
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s a b : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hsa : s < a) (hab : a < b) (hb : b ≤ T)
    (y : Torus2) (w : W)
    (hcomp : ∀ t ∈ Ioc a b, ∀ x, p s y t x = ∫ z, (p a z t x).comp (p s y a z)) :
    IsClassicalSolOn L (Icc a b) (fun t x => p s y t x w) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let f (z : Torus2) := p s (torusProj η) a z w
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) :=
    (ContinuousLinearMap.apply ℝ W w).contDiff.comp
      (hp.1.comp_contDiff
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
        (fun _ => ⟨hs, hsa, hab.le.trans hb⟩))
  obtain ⟨u, hu, _, huRep⟩ := hp.2 a ⟨hs.trans hsa, hab.trans_le hb⟩ f hφ
  have hColumn :
      ContDiffOn ℝ (⊤ : ℕ∞) (liftField (fun t x => p s (torusProj η) t x w))
        (Icc a b ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ W w).contDiff.comp_contDiffOn
      (hp.1.comp (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))).contDiffOn
        (fun _ hv => ⟨hs, hsa.trans_le hv.1.1, hv.1.2.trans hb⟩))
  refine ⟨hColumn, ?_⟩
  have hEq : EqOn u (fun t x => p s (torusProj η) t x w) (Ioo a b) := by
    intro t ht
    funext x
    change u t x = p s (torusProj η) t x w
    rw [huRep t ⟨ht.1, ht.2.le.trans hb⟩ x, hcomp t ⟨ht.1, ht.2.le⟩ x]
    have hLeft : Continuous (fun z => p a z t x) :=
      (continuous_kernel_pair hp (hs.trans hsa) ht.1 (ht.2.le.trans hb)).comp
        (continuous_id.prodMk continuous_const)
    have hRight : Continuous (fun z => p s (torusProj η) a z) :=
      (continuous_kernel_pair hp hs hsa (hab.le.trans hb)).comp
        (continuous_const.prodMk continuous_id)
    have hInt : Integrable (fun z => (p a z t x).comp (p s (torusProj η) a z)) volume :=
      (hLeft.clm_comp hRight).integrable_of_hasCompactSupport (.of_compactSpace _)
    simpa only [f, ContinuousLinearMap.comp_apply] using
      (ContinuousLinearMap.integral_apply hInt w).symm
  intro t ht x
  rw [interior_Icc] at ht
  have huD := hu.2 t (by rw [interior_Icc]; exact ⟨ht.1, ht.2.trans_le hb⟩) x
  rw [hEq ht] at huD
  have hNear : ∀ᶠ r in 𝓝 t, r ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
  exact huD.congr_of_eventuallyEq (hNear.mono fun r hr => congrFun (hEq hr).symm x)

private theorem integral_torusHeatKernel_column_sq {d : ℝ} (hd : 0 < d) (y : Torus2) :
    (∫ x, torusHeatKernel d (x - y) ^ 2) = torusHeatKernel (2 * d) 0 := by
  rw [integral_sub_right_eq_self (fun x : Torus2 => torusHeatKernel d x ^ 2) y,
    ← integral_neg_eq_self (fun x : Torus2 => torusHeatKernel d x ^ 2) volume]
  simpa only [zero_sub] using integral_torusHeatKernel_sub_sq hd 0

private theorem integral_norm_sq_column_apply_le
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q : Torus2 → W →L[ℝ] W} {c d : ℝ} (hd : 0 < d) (hQ : Continuous Q)
    (y : Torus2) (w : W) (h : ∀ x, ‖Q x‖ ≤ c * torusHeatKernel d (x - y)) :
    (∫ x, ‖Q x w‖ ^ 2) ≤ c ^ 2 * (‖w‖ ^ 2 * torusHeatKernel (2 * d) 0) := by
  have hFlat : Continuous (fun x => torusHeatKernel d (x - y)) :=
    (continuous_torusHeatKernel hd).comp (continuous_id.sub continuous_const)
  calc
    _ ≤ ∫ x, (c ^ 2 * ‖w‖ ^ 2) * torusHeatKernel d (x - y) ^ 2 := by
      refine integral_mono
        (((hQ.clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        (((hFlat.pow 2).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
      intro x
      calc
        _ ≤ ((c * torusHeatKernel d (x - y)) * ‖w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (((Q x).le_opNorm w).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))) 2
        _ = _ := by simp only [mul_pow]; ring
    _ = _ := by rw [integral_const_mul, integral_torusHeatKernel_column_sq hd, mul_assoc]

private theorem unit_backward_heat (r : ℝ) (x : Torus2) :
    HasDerivAt (fun _ : ℝ => (1 : ℝ)) (-flatLap (fun _ : Torus2 => (1 : ℝ)) x) r := by
  simpa [flatLap, torusPartial] using hasDerivAt_const r (1 : ℝ)

/-- Terminal derivative energy of an actual scalar covariant kernel column on a
strictly later closed slab. The initial column is estimated with the sharp flat
diagonal at twice its positive lag from the source. -/
theorem integral_covD_sq_isCovHeatKernel_column_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ × (Fin 2 → ℝ) => B v.1 (torusProj v.2))
      (Icc s T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (hs : 0 < s) (hsa : s < a) (hab : a < b) (hb : b ≤ T)
    (y : Torus2) (w : E) :
    (∫ x, ‖p s y b x w‖ ^ 2) +
      2 * (∫ r in a..b, ∫ x, ∑ j : Fin 2,
        ‖covD act (B r) j (fun z => p s y r z w) x‖ ^ 2) ≤
      ‖w‖ ^ 2 * torusHeatKernel (2 * (a - s)) 0 := by
  let u (r : ℝ) (x : Torus2) := p s y r x w
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (liftField B) (Icc a T ×ˢ univ) :=
    hB.mono (fun _ hv => ⟨⟨hsa.le.trans hv.1.1, hv.1.2⟩, hv.2⟩)
  have hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) u :=
    column_classical_of_composition hp hs hsa hab hb y w
      (fun r hr x => isCovHeatKernel_comp act hskew hp hs hsa hr.1 (hr.2.trans hb) hBa y x)
  have hBab : ContDiffOn ℝ 1 (liftField B) (Icc a b ×ˢ univ) :=
    (hBa.of_le (by simp)).mono (fun _ hv => ⟨Icc_subset_Icc_right hb hv.1, hv.2⟩)
  have hE := integral_weighted_norm_sq_add_integral_covD_sq_eq act hskew hab hBab hu
    (K := fun _ _ => 1) contDiffOn_const (fun r _ => unit_backward_heat r)
  have hcont : Continuous (fun x => p s y a x) :=
    (continuous_kernel_pair hp hs hsa (hab.le.trans hb)).comp
      (continuous_const.prodMk continuous_id)
  have hBslice (r : ℝ) (hr : r ∈ Ioo s a) : ContDiff ℝ 1 (B r ∘ torusProj) :=
    contDiff_torusLift_slice (hB.of_le (by simp))
      ⟨hr.1.le, hr.2.le.trans (hab.le.trans hb)⟩
  have hinit := integral_norm_sq_column_apply_le (sub_pos.mpr hsa) hcont y w (c := 1)
    (fun x => by
      simpa only [one_mul] using (norm_isCovHeatKernel_le_torusHeatKernel_of_skew
        act hskew hp hs hsa (hab.le.trans hb) hBslice y x))
  simp only [u, one_mul] at hE
  simp only [one_pow, one_mul] at hinit
  exact hE.le.trans hinit

private theorem continuous_column_potential (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {s b : ℝ} (hsb : s < b)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 1 (liftField B) (Icc s b ×ˢ univ)) :
    Continuous (fun p : Icc s b × Torus2 => curvatureHeatPotential S act (B p.1) p.2) := by
  have hF (i j : Fin 2) :
      Continuous (fun p : Icc s b × Torus2 => curvature S (B p.1) p.2 i j) := by
    apply continuous_torusLift_slab (f := fun r x => curvature S (B r) x i j)
    have hc (k : Fin 2) :
        ContDiffOn ℝ 1 (liftField (fun r x => B r x k)) (Icc s b ×ˢ univ) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) k).contDiff.comp_contDiffOn hB
    have hp (i j : Fin 2) := contDiffOn_torusPartial_lift (f := fun r x => B r x j)
      hsb (m := 0) (by simpa only [zero_add] using hc j) i
    exact ((hp i j).continuousOn.sub (hp j i).continuousOn).add
      ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
        (hc i).continuousOn).clm_apply (hc j).continuousOn)
  change Continuous (fun p : Icc s b × Torus2 =>
    (2 : ℝ) • curvatureHeatAction act (curvature S (B p.1) p.2))
  exact ((curvatureHeatAction act).continuous.comp
    (continuous_pi fun i => continuous_pi (hF i))).const_smul (2 : ℝ)

private theorem exp_add_adjacent_sq {s a b : ℝ} (hsa : s ≤ a) (hab : a ≤ b)
    {κ : ℝ → ℝ} (hκ : ContinuousOn κ (Icc s b)) :
    Real.exp (2 * ∫ r in a..b, κ r) * (Real.exp (∫ r in s..a, κ r)) ^ 2 =
      Real.exp (2 * ∫ r in s..b, κ r) := by
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    ((hκ.mono (Icc_subset_Icc_right hab)).intervalIntegrable_of_Icc (μ := volume) hsa)
    ((hκ.mono (Icc_subset_Icc_left hsa)).intervalIntegrable_of_Icc (μ := volume) hab)
  rw [pow_two, ← Real.exp_add, ← Real.exp_add]
  congr 1
  linarith

section

-- Supply the operator normed group directly for elaboration with the default Lean options.
private noncomputable local instance kernelColumnOperatorNormedAddCommGroup :
    NormedAddCommGroup (OneFormVal E →L[ℝ] OneFormVal E) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Terminal derivative energy for an actual curvature-coupled kernel column.
The full curvature factor combines its propagation up to the initial column
with that along the later slab. -/
theorem integral_covD_sq_isCovHeatKernelCurv_column_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ × (Fin 2 → ℝ) => B v.1 (torusProj v.2))
      (Ioc 0 T ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (hs : 0 < s) (hsa : s < a) (hab : a < b) (hb : b ≤ T)
    (y : Torus2) (w : OneFormVal E) :
    (∫ x, ‖q s y b x w‖ ^ 2) +
      2 * (∫ r in a..b, ∫ x, ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD act (B r) j (fun z => q s y r z w i) x‖ ^ 2) ≤
      Real.exp (2 * ∫ r in s..b, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
        (‖w‖ ^ 2 * torusHeatKernel (2 * (a - s)) 0) := by
  let u (r : ℝ) (x : Torus2) := q s y r x w
  let R (r : ℝ) (x : Torus2) := curvatureHeatPotential S act (B r) x
  let κ (r : ℝ) := ⨆ z : Torus2, ‖R r z‖
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (liftField B) (Icc a T ×ˢ univ) :=
    hB.mono (fun _ hv => ⟨⟨(hs.trans hsa).trans_le hv.1.1, hv.1.2⟩, hv.2⟩)
  have hB₁ : ContDiffOn ℝ 1 (liftField B) (Ioc 0 T ×ˢ univ) := hB.of_le (by simp)
  have hBslab {c : ℝ} (hc : s ≤ c) :
      ContDiffOn ℝ 1 (liftField B) (Icc c b ×ˢ univ) :=
    hB₁.mono (fun _ hv => ⟨⟨hs.trans_le (hc.trans hv.1.1), hv.1.2.trans hb⟩, hv.2⟩)
  have hu : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a b) u :=
    column_classical_of_composition hq hs hsa hab hb y w
      (fun r hr x => isCovHeatKernelCurv_comp S act hskew hq hs hsa hr.1 (hr.2.trans hb) hBa y x)
  have hOperator :
      (fun r (f : Torus2 → OneFormVal E) x => covLapOneForm act (B r) f x + R r x (f x)) =
        fun r => covLapCurv S act (B r) := by
    funext r f x
    dsimp only [R]
    rw [curvatureHeatPotential_apply, covLapCurv]
  have hU : IsClassicalSolOn
      (fun r (f : Torus2 → OneFormVal E) x => covLapOneForm act (B r) f x + R r x (f x))
      (Icc a b) u := by
    rw [hOperator]
    exact hu
  have hE := integral_weighted_oneForm_norm_sq_add_covD_sq_le act hskew hab
    (hBslab hsa.le) (continuous_column_potential S act hab (hBslab hsa.le)) hU
    (K := fun _ _ => 1) contDiffOn_const (fun r _ => unit_backward_heat r)
    (fun _ _ _ => zero_le_one)
  have hcont : Continuous (fun x => q s y a x) :=
    (continuous_kernel_pair hq hs hsa (hab.le.trans hb)).comp
      (continuous_const.prodMk continuous_id)
  have hinit := integral_norm_sq_column_apply_le (sub_pos.mpr hsa) hcont y w
    (fun x => norm_isCovHeatKernelCurv_le_torusHeatKernel S act hskew hB₁ hq hs hsa
      (hab.le.trans hb) y x)
  let H : C(Icc s b × Torus2, OneFormVal E →L[ℝ] OneFormVal E) :=
    ⟨_, continuous_column_potential S act (hsa.trans hab) (hBslab le_rfl)⟩
  have hκ : ContinuousOn κ (Icc s b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc s b => κ r)
    have hNorm (r : Icc s b) : κ r = ‖H.curry r‖ :=
      (ContinuousMap.norm_eq_iSup_norm (H.curry r)).symm
    simp only [hNorm]
    exact H.curry.continuous.norm
  simp only [one_mul, u] at hE
  have h := hE.trans (mul_le_mul_of_nonneg_left hinit (Real.exp_nonneg (2 * ∫ r in a..b, κ r)))
  have hFactor := exp_add_adjacent_sq hsa.le hab.le hκ
  change Real.exp (2 * ∫ r in a..b, κ r) * (Real.exp (∫ r in s..a, κ r)) ^ 2 = _ at hFactor
  change _ ≤ Real.exp (2 * ∫ r in a..b, κ r) *
    ((Real.exp (∫ r in s..a, κ r)) ^ 2 * (‖w‖ ^ 2 * torusHeatKernel (2 * (a - s)) 0)) at h
  rwa [← mul_assoc, hFactor] at h

end

private theorem midpoint_sum_energy_le {s t A B J : ℝ} (hst : s < t) (h₁ : t - s ≤ 1)
    (hJ : 0 ≤ J) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {C : ℝ} (hC : ∀ d : ℝ, 0 < d → d ≤ 1 → torusHeatKernel (2 * d) 0 ≤ C / d)
    {D₁ D₂ : ℝ}
    (h₁D : 2 * D₁ ≤ J * (A * torusHeatKernel (2 * ((s + t) / 2 - s)) 0))
    (h₂D : 2 * D₂ ≤ J * (B * torusHeatKernel (2 * (t - (s + t) / 2)) 0)) :
    D₁ + D₂ ≤ J * (C * (A + B) / (t - s)) := by
  let δ := (t - s) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; linarith
  have hleft : (s + t) / 2 - s = δ := by dsimp [δ]; ring
  have hright : t - (s + t) / 2 = δ := by dsimp [δ]; ring
  rw [hleft] at h₁D
  rw [hright] at h₂D
  have hsum := add_le_add
    (h₁D.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hC δ hδ hδ₁) hA) hJ))
    (h₂D.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hC δ hδ hδ₁) hB) hJ))
  have hrewrite : J * (A * (C / δ)) + J * (B * (C / δ)) =
      2 * (J * (C * (A + B) / (t - s))) := by
    dsimp [δ]
    field_simp [ne_of_gt (sub_pos.mpr hst)]
  rw [hrewrite] at hsum
  linarith only [hsum]

/-- The integrated terminal and source derivative energies of the scalar
covariant kernel are bounded by a universal constant divided by the lag.
Each derivative is integrated on the half interval far from its singular
endpoint. -/
theorem exists_integral_covD_sq_isCovHeatKernel_column_and_adjoint_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨},
      ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ × (Fin 2 → ℝ) => B v.1 (torusProj v.2))
        (Icc s T ×ˢ univ) →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (v w : E),
      (∫ r in ((s + t) / 2)..t, ∫ z, ∑ j : Fin 2,
        ‖covD act (B r) j (fun h => p s y r h v) z‖ ^ 2) +
        (∫ r in s..((s + t) / 2), ∫ z, ∑ j : Fin 2,
          ‖covD act (B r) j (fun h => (p r h t x).adjoint w) z‖ ^ 2) ≤
        C * (‖v‖ ^ 2 + ‖w‖ ^ 2) / (t - s) := by
  obtain ⟨C, hC, hFlat⟩ := exists_torusHeatKernel_two_mul_zero_le_div
  refine ⟨C, hC, ?_⟩
  intro act hskew T s t B hB p hp hs hst ht hlag y x v w
  let a := (s + t) / 2
  have hsa : s < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have hCol := integral_covD_sq_isCovHeatKernel_column_le act hskew
    hB hp hs hsa hat ht y v
  have hRow := integral_covD_sq_isCovHeatKernel_adjoint_le act hskew hB hp hs hsa hat ht x w
  let G (r : ℝ) := ∫ z, ∑ j : Fin 2,
    ‖covD act (B r) j (fun h => (p r h t x).adjoint w) z‖ ^ 2
  change _ + 2 * (∫ η in 0..(a - s), G (a - η)) ≤ _ at hRow
  rw [intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero] at hRow
  have hColD := (le_add_of_nonneg_left (integral_nonneg (fun z =>
      sq_nonneg ‖p s y t z v‖))).trans hCol
  have hRowD := (le_add_of_nonneg_left (integral_nonneg (fun z =>
      sq_nonneg ‖(p s z t x).adjoint w‖))).trans hRow
  simpa only [one_mul, a, G] using
    midpoint_sum_energy_le hst hlag (J := 1) zero_le_one (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)
      hFlat (by simpa only [one_mul] using hColD) (by simpa only [one_mul] using hRowD)

/-- The two first derivative energies of the actual adjoint-carrier curvature
kernel scale as the inverse lag, with the square of the full curvature loss. -/
theorem exists_integral_covD_sq_isCovHeatKernelCurv_bracket_column_and_adjoint_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V)
      {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔨 →L[ℝ] OneFormVal 𝔨},
      IsCovHeatKernelCurv S S.bracket T B q →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (v w : OneFormVal 𝔨),
      (∫ r in ((s + t) / 2)..t, ∫ z, ∑ i : Fin 2, ∑ j : Fin 2,
        ‖covD S.bracket (B r) j (fun h => q s y r h v i) z‖ ^ 2) +
        (∫ r in s..((s + t) / 2), ∫ z, ∑ i : Fin 2, ∑ j : Fin 2,
          ‖covD S.bracket (B r) j (fun h => (q r h t x).adjoint w i) z‖ ^ 2) ≤
        Real.exp (2 * ∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖) *
          (C * (‖v‖ ^ 2 + ‖w‖ ^ 2) / (t - s)) := by
  obtain ⟨C, hC, hFlat⟩ := exists_torusHeatKernel_two_mul_zero_le_div
  refine ⟨C, hC, ?_⟩
  intro S T s t B hB q hq hs hst ht hlag y x v w
  let a := (s + t) / 2
  let κ (r : ℝ) := ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖
  have hsa : s < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have hCol := integral_covD_sq_isCovHeatKernelCurv_column_le S S.bracket S.inner_bracket_left
    hB.1 hq hs hsa hat ht y v
  have hRow := integral_covD_sq_isCovHeatKernelCurv_bracket_adjoint_le S hB hq hs hsa hat ht x w
  let G (r : ℝ) := ∫ z, ∑ i : Fin 2, ∑ j : Fin 2,
    ‖covD S.bracket (B r) j (fun h => (q r h t x).adjoint w i) z‖ ^ 2
  change _ + 2 * (∫ η in 0..(a - s), G (a - η)) ≤ _ at hRow
  rw [intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero] at hRow
  have hColD := (le_add_of_nonneg_left (integral_nonneg (fun z =>
      sq_nonneg ‖q s y t z v‖))).trans hCol
  have hRowD := (le_add_of_nonneg_left (integral_nonneg (fun z =>
      sq_nonneg ‖(q s z t x).adjoint w‖))).trans hRow
  exact midpoint_sum_energy_le hst hlag (Real.exp_nonneg (2 * ∫ r in s..t, κ r))
    (sq_nonneg ‖v‖) (sq_nonneg ‖w‖) hFlat hColD hRowD

section MixedRowsFromOneSided

open scoped ENNReal

variable {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

/-- TeX L4873–4909 and L8498–8513. Combine one-sided Gaussian estimates with
the exact midpoint identity at `r = (s + t) / 2`, splitting the interval loss at the midpoint.
The midpoint integral halves the Gaussian rate. -/
theorem mixedKernelRow_le_of_oneSided_gaussians
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {C₀ D₁ D₂ c : ℝ} (h₀ : 0 ≤ C₀) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hc : 0 < c)
    (k m d : ℕ) (hd : d ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ} {K : OperatorKernel E},
      IsYMFlowOn S (Ioc 0 T) B → IsPositiveGapSmooth K T →
      (∀ {a b r : ℝ}, 0 < a → a < b → b < r → r ≤ T →
        ∀ x y : Torus2, K a y r x = ∫ z, (K b z r x).comp (K a y b z)) →
      (∀ {a b : ℝ}, 0 < a → a < b → b ≤ T → b - a ≤ 1 →
        ∀ (w : List (Option (Fin 2))), parabolicOrder w = k → ∀ y x : Torus2,
          ‖mixedKernelRow act B K T w [] 0 a y b x‖ₑ ≤
            mixedLagGaussianBound S B T C₀ D₁ c a b k 0 y x) →
      (∀ {a b : ℝ}, 0 < a → a < b → b ≤ T → b - a ≤ 1 →
        ∀ (v : List (Fin 2)), v.length = m → ∀ y x : Torus2,
          ‖mixedKernelRow act B K T [] v d a y b x‖ₑ ≤
            mixedLagGaussianBound S B T C₀ D₂ c a b 0 (m + 2 * d) y x) →
      ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (w : List (Option (Fin 2))) (v : List (Fin 2)), parabolicOrder w = k → v.length = m →
        ∀ y x : Torus2,
          ‖mixedKernelRow act B K T w v d s y t x‖ₑ ≤
            mixedLagGaussianBound S B T C₀ D (c / 2) s t k (m + 2 * d) y x := by
  -- Gronwall splitting holds for every real coefficient.
  have _ := h₀
  obtain ⟨C, hC, hgaussian⟩ := integral_gaussian_mul_gaussian_half_le hc
  let p := m + 2 * d
  let β : ℝ := -((k : ℝ) + 2) / 2
  let γ : ℝ := -(p : ℝ) / 2
  let scale : ℝ := C * ((1 / 2 : ℝ) ^ β * (1 / 2 : ℝ) ^ γ * 2)
  have hscalePos : 0 < scale := by dsimp only [scale]; positivity
  refine ⟨D₁ * D₂ * scale, by positivity, ?_⟩
  intro B T K hB hK hcomp hterm hsource s t hs hst ht hlag w v hw hv y x
  let r := (s + t) / 2
  let τ := t - s
  have hτ : 0 < τ := sub_pos.mpr hst
  have hhalf : 0 < τ / 2 := by positivity
  have hsr : s < r := by dsimp only [r]; linarith
  have hrt : r < t := by dsimp only [r]; linarith
  have hrs : r - s = τ / 2 := by dsimp only [r, τ]; ring
  have htr : t - r = τ / 2 := by dsimp only [r, τ]; ring
  have hhalflag : τ / 2 ≤ 1 := by linarith only [hlag, hτ]
  let F (j : ℕ) : ℝ≥0∞ := 1 + curvNorm S B (fun a => curvature S (B a)) 0 T j
  let P := F (max k p)
  let G (a b : ℝ) := gronwallFactor C₀ (fun u => curvature S (B u)) a b
  have hF {j : ℕ} (hj : j ≤ max k p) : F j ≤ P :=
    add_le_add_right (curvNorm_mono_k S B _ 0 T hj) 1
  have hG : G s r * G r t = G s t :=
    gronwallFactor_mul_split C₀ _ hsr.le hrt.le
  let g (u v : Torus2) := Real.exp (-(c * dist u v ^ 2 / (τ / 2)))
  let e := Real.exp (-(c / 2 * dist x y ^ 2 / τ))
  let a₁ := (τ / 2) ^ β
  let a₂ := (min s (τ / 2)) ^ γ * (τ / 2)⁻¹
  have ha₁ : 0 ≤ a₁ := Real.rpow_nonneg hhalf.le _
  have ha₂ : 0 ≤ a₂ := by
    exact mul_nonneg (Real.rpow_nonneg (le_min hs.le hhalf.le) _) (inv_nonneg.mpr hhalf.le)
  let A₁ := ENNReal.ofReal D₁ * G r t * P ^ k * ENNReal.ofReal a₁
  let A₂ := ENNReal.ofReal D₂ * G s r * P ^ p * ENNReal.ofReal a₂
  let L (z : Torus2) := mixedKernelRow act B K T w [] 0 r z t x
  let R (z : Torus2) := mixedKernelRow act B K T [] v d s y r z
  have hL (z : Torus2) : ‖L z‖ₑ ≤ A₁ * ENNReal.ofReal (g x z) := by
    refine (hterm (hs.trans hsr) hrt ht (htr ▸ hhalflag) w hw z x).trans ?_
    simp only [mixedLagGaussianBound, Nat.max_zero, Nat.add_zero, Nat.cast_zero, neg_zero,
      zero_div, Real.rpow_zero, one_mul, htr]
    change ENNReal.ofReal D₁ * G r t * F k ^ k * ENNReal.ofReal (a₁ * g x z) ≤ _
    rw [ENNReal.ofReal_mul ha₁, ← mul_assoc]
    exact mul_le_mul_left
      (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hF (le_max_left k p)) k) _) _) _
  have hR (z : Torus2) : ‖R z‖ₑ ≤ A₂ * ENNReal.ofReal (g z y) := by
    refine (hsource hs hsr (hrt.le.trans ht) (hrs ▸ hhalflag) v hv y z).trans ?_
    simp only [mixedLagGaussianBound, Nat.zero_max, Nat.zero_add, Nat.cast_zero, hrs,
      show -((0 : ℝ) + 2) / 2 = -1 by norm_num, Real.rpow_neg_one]
    change ENNReal.ofReal D₂ * G s r * F p ^ p * ENNReal.ofReal (a₂ * g z y) ≤ _
    rw [ENNReal.ofReal_mul ha₂, ← mul_assoc]
    exact mul_le_mul_left
      (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hF (le_max_right k p)) p) _) _) _
  have hmid := (mixedKernelRow_eq_integral_midpoint act hB.1 hK hcomp hs hsr hrt ht w v hd y x).2
  change mixedKernelRow act B K T w v d s y t x = ∫ z, (L z).comp (R z) at hmid
  let f (z : Torus2) := g x z * g z y
  have hf : Continuous f := by dsimp only [f, g]; fun_prop
  have hfnonneg (z : Torus2) : 0 ≤ f z := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hfint : Integrable f := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfe := ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all _ hfnonneg)
  have hbound (z : Torus2) : ‖(L z).comp (R z)‖ₑ ≤ (A₁ * A₂) * ENNReal.ofReal (f z) := by
    calc
      _ ≤ ‖L z‖ₑ * ‖R z‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((L z).opNorm_comp_le (R z))
      _ ≤ (A₁ * ENNReal.ofReal (g x z)) * (A₂ * ENNReal.ofReal (g z y)) :=
        mul_le_mul' (hL z) (hR z)
      _ = _ := by
        dsimp only [f]
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
        ac_rfl
  -- The half-lag costs a factor of two in the source cutoff and in the inverse lag.
  have hmin : (1 / 2 : ℝ) * min s τ ≤ min s (τ / 2) := by
    apply le_min
    · linarith only [min_le_left s τ, hs]
    · linarith only [min_le_right s τ]
  have hminPos : 0 < min s τ := lt_min hs hτ
  have hγ : γ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  have hcut : (min s (τ / 2)) ^ γ ≤ (1 / 2 : ℝ) ^ γ * (min s τ) ^ γ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hminPos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hmin hγ
  have hpow : a₁ = (1 / 2 : ℝ) ^ β * τ ^ β := by
    dsimp only [a₁]
    rw [show τ / 2 = 1 / 2 * τ by ring, Real.mul_rpow (by norm_num) hτ.le]
  have hinv : (τ / 2)⁻¹ * τ = 2 := by field_simp
  have hscale : a₁ * a₂ * (C * τ * e) ≤ scale * ((min s τ) ^ γ * τ ^ β * e) := by
    calc
      _ = (C * a₁ * (min s (τ / 2)) ^ γ) * ((τ / 2)⁻¹ * τ) * e := by
        dsimp only [a₂]
        ring
      _ ≤ (C * ((1 / 2 : ℝ) ^ β * τ ^ β) * ((1 / 2 : ℝ) ^ γ * (min s τ) ^ γ)) *
          2 * e := by
        rw [hpow, hinv]
        gcongr
      _ = _ := by dsimp only [scale]; ring
  calc
    ‖mixedKernelRow act B K T w v d s y t x‖ₑ ≤ ∫⁻ z, ‖(L z).comp (R z)‖ₑ := by
      rw [hmid]
      exact enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z, (A₁ * A₂) * ENNReal.ofReal (f z) := lintegral_mono hbound
    _ = (A₁ * A₂) * ENNReal.ofReal (∫ z, f z) := by
      rw [lintegral_const_mul _ hf.measurable.ennreal_ofReal, ← hfe]
    _ ≤ (A₁ * A₂) * ENNReal.ofReal (C * τ * e) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (hgaussian hτ hlag x y)) _
    _ = (G s t * P ^ (k + p)) *
        (ENNReal.ofReal D₁ * ENNReal.ofReal D₂ * ENNReal.ofReal (a₁ * a₂ * (C * τ * e))) := by
      dsimp only [A₁, A₂]
      rw [← hG, pow_add P k p, ENNReal.ofReal_mul (mul_nonneg ha₁ ha₂),
        ENNReal.ofReal_mul ha₁]
      ac_rfl
    _ ≤ (G s t * P ^ (k + p)) *
        (ENNReal.ofReal D₁ * ENNReal.ofReal D₂ *
          ENNReal.ofReal (scale * ((min s τ) ^ γ * τ ^ β * e))) :=
      mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hscale) _) _
    _ = _ := by
      change _ = ENNReal.ofReal (D₁ * D₂ * scale) * G s t * P ^ (k + p) *
        ENNReal.ofReal ((min s τ) ^ γ * τ ^ β * e)
      rw [ENNReal.ofReal_mul hscalePos.le, ENNReal.ofReal_mul (mul_nonneg hD₁.le hD₂.le),
        ENNReal.ofReal_mul hD₁.le]
      ac_rfl

end MixedRowsFromOneSided

end YangMillsGlobal.Proofs
