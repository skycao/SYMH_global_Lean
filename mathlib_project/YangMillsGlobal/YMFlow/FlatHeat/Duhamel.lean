module

public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
public import YangMillsGlobal.YMFlow.FlatHeat.Comparison
import YangMillsGlobal.YMFlow.DeTurck.Orbit

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc

/-!
# The classical heat equation and Duhamel formula on the two-torus
-/

public section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace YangMillsGlobal

noncomputable local instance duhamelMapGroup {E : Type*} [NormedAddCommGroup E] :
    NormedAddCommGroup C(Torus2, E) := inferInstance

noncomputable local instance duhamelMapSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ C(Torus2, E) := inferInstance

/-- Strong continuity and the contraction bound give joint continuity with
a continuously varying datum, including elapsed time zero. -/
theorem continuousOn_flatHeatOperator_apply_variable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : Type*} [TopologicalSpace X]
    {I : Set X} {g : X → ℝ} {u : X → C(Torus2, E)}
    (hg : ContinuousOn g I) (hu : ContinuousOn u I) (hpos : ∀ s ∈ I, 0 ≤ g s) :
    ContinuousOn (fun s => flatHeatOperator (g s) (u s)) I := by
  intro t ht
  have hgt : Tendsto g (𝓝[I] t) (𝓝[Ici 0] (g t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hg t ht,
      (show ∀ᶠ s in 𝓝[I] t, s ∈ I from self_mem_nhdsWithin).mono fun s hs => hpos s hs⟩
  have hfixed := ((continuousOn_flatHeatOperator_apply (u t)) (g t) (hpos t ht)).tendsto.comp hgt
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto
      (fun s => dist (u s) (u t) +
        dist (flatHeatOperator (g s) (u t)) (flatHeatOperator (g t) (u t)))
      (𝓝[I] t) (𝓝 0) := by
    simpa only [Function.comp_def, dist_self, zero_add] using
      ((hu t ht).dist (tendsto_const_nhds (x := u t))).add
        (hfixed.dist (tendsto_const_nhds (x := flatHeatOperator (g t) (u t))))
  apply squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) hlim
  apply (dist_triangle _ (flatHeatOperator (g s) (u t)) _).trans
  apply add_le_add _ le_rfl
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact ((flatHeatOperator (g s)).le_opNorm (u s - u t)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_flatHeatOperator_le_one _))

private theorem duhamel_partial_update {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Torus2 → E)
    (x : Fin 2 → ℝ) (j : Fin 2) :
    torusPartial j f (torusProj x) =
      deriv (fun y => f (torusProj (Function.update x j y))) (x j) := by
  unfold torusPartial
  have heq (s : ℝ) : torusProj x + Pi.single j (s : AddCircle (2 * Real.pi)) =
      torusProj (Function.update x j (x j + s)) := by
    ext i
    by_cases hij : i = j
    · subst i
      simp [torusProj]
    · simp [torusProj, hij]
  simp_rw [heq]
  simpa only [add_zero] using deriv_comp_const_add
    (fun y => f (torusProj (Function.update x j y))) (x j) 0

private theorem duhamel_partial_twice_update {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Torus2 → E)
    (x : Fin 2 → ℝ) (j : Fin 2) :
    torusPartial j (torusPartial j f) (torusProj x) =
      iteratedDeriv 2 (fun y => f (torusProj (Function.update x j y))) (x j) := by
  rw [duhamel_partial_update]
  have heq (y : ℝ) : torusPartial j f (torusProj (Function.update x j y)) =
      deriv (fun z => f (torusProj (Function.update x j z))) y := by
    rw [duhamel_partial_update]
    simp only [Function.update_self, Function.update_idem]
  simp_rw [heq]
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- The normalized kernel solves the heat equation in the project's actual
torus-partial convention. -/
theorem hasDerivAt_torusHeatKernel {t : ℝ} (ht : 0 < t) (x : Torus2) :
    HasDerivAt (fun s => torusHeatKernel s x)
      (∑ j : Fin 2, torusPartial j (torusPartial j (torusHeatKernel t)) x) t := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun s => torusHeatKernel s (torusProj y)) (Ioi 0) :=
    contDiffOn_torusHeatKernel_lift.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s hs => ⟨hs, mem_univ y⟩)
  have hd := (hs.differentiableOn (by simp) t ht).differentiableAt (Ioi_mem_nhds ht)
  convert hd.hasDerivAt using 1
  rw [deriv_torusHeatKernel ht]
  exact Finset.sum_congr rfl fun j _ => duhamel_partial_twice_update _ y j

private theorem duhamel_partial_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {u : Torus2 → E}
    (hu : Differentiable ℝ (u ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => L (u y)) x = L (torusPartial j u x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hd := L.hasFDerivAt.comp y (hu y).hasFDerivAt
  change HasFDerivAt ((fun y => L (u y)) ∘ torusProj) _ y at hd
  rw [torusPartial_torusProj hd.differentiableAt, torusPartial_torusProj (hu y), hd.fderiv]
  rfl

/-- The periodic derivative has zero integral, also for Banach-valued fields. -/
theorem integral_torusPartial_eq_zero_vector {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Torus2 → E} (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j : Fin 2) :
    (∫ x, torusPartial j u x) = 0 := by
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro L
  have hi : Integrable (torusPartial j u) :=
    (continuous_torusPartial hu j).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← L.integral_comp_comm hi]
  have heq : (fun x => L (torusPartial j u x)) = torusPartial j (fun x => L (u x)) :=
    funext fun x => (duhamel_partial_clm L (hu.differentiable (by simp)) j x).symm
  rw [heq]
  exact integral_torusPartial_eq_zero (L.contDiff.comp hu) j

private theorem duhamel_partial_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Torus2 → ℝ} {u : Torus2 → E}
    (ha : ContDiff ℝ 1 (a ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => a y • u y) x =
      torusPartial j a x • u x + a x • torusPartial j u x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have ha' := ha.differentiable (by simp) y
  have hu' := hu.differentiable (by simp) y
  have hprod : ContDiff ℝ 1 ((fun z => a z • u z) ∘ torusProj) := ha.smul hu
  rw [torusPartial_torusProj (hprod.differentiable (by simp) y),
    torusPartial_torusProj ha', torusPartial_torusProj hu']
  have hp := fderiv_fun_smul ha' hu'
  change fderiv ℝ ((fun z => a z • u z) ∘ torusProj) y = _ at hp
  rw [hp]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, Function.comp_apply]
  abel

/-- Integration by parts against a scalar periodic coefficient. -/
theorem integral_smul_torusPartial_eq_neg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : Torus2 → ℝ} {u : Torus2 → E}
    (ha : ContDiff ℝ 1 (a ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j : Fin 2) :
    (∫ x, a x • torusPartial j u x) = -(∫ x, torusPartial j a x • u x) := by
  have hac := continuous_of_continuous_comp_torusProj ha.continuous
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  have hi₁ : Integrable (fun x => torusPartial j a x • u x) :=
    ((continuous_torusPartial ha j).smul huc).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi₂ : Integrable (fun x => a x • torusPartial j u x) :=
    (hac.smul (continuous_torusPartial hu j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz := integral_torusPartial_eq_zero_vector (u := fun x => a x • u x) (ha.smul hu) j
  simp_rw [duhamel_partial_smul ha hu] at hz
  rw [integral_add hi₁ hi₂] at hz
  exact eq_neg_of_add_eq_zero_right hz

private theorem duhamel_partial_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Torus2 → E}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j u ∘ torusProj) := by
  have heq : torusPartial j u ∘ torusProj =
      fun y => fderiv ℝ (u ∘ torusProj) y (Pi.single j 1) :=
    funext fun y => torusPartial_torusProj (hu.differentiable (by simp) y) j
  rw [heq]
  have hfd : ContDiff ℝ 1 (fderiv ℝ (u ∘ torusProj)) :=
    contDiff_iff_contDiffAt.mpr fun _ => hu.contDiffAt.fderiv_right_succ (n := 1)
  exact (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).contDiff.comp hfd

/-- Two periodic integrations by parts transfer each diagonal second partial. -/
theorem integral_torusPartial_twice_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : Torus2 → ℝ} {u : Torus2 → E}
    (ha : ContDiff ℝ 2 (a ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (j : Fin 2) :
    (∫ x, torusPartial j (torusPartial j a) x • u x) =
      ∫ x, a x • torusPartial j (torusPartial j u) x := by
  have h₁ := integral_smul_torusPartial_eq_neg (duhamel_partial_smooth ha j)
    (hu.of_le (by norm_num)) j
  have h₂ := integral_smul_torusPartial_eq_neg (ha.of_le (by norm_num))
    (duhamel_partial_smooth hu j) j
  rw [h₁, neg_neg] at h₂
  exact h₂.symm

private theorem duhamel_proj_sub (x y : Fin 2 → ℝ) :
    torusProj (x - y) = torusProj x - torusProj y := by
  ext j
  simp [torusProj]

private theorem duhamel_reflect_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Torus2 → E} {m : ℕ∞ω}
    (hu : ContDiff ℝ m (u ∘ torusProj)) (x : Torus2) :
    ContDiff ℝ m ((fun y => u (x - y)) ∘ torusProj) := by
  obtain ⟨a, rfl⟩ := torusProj_surjective x
  have hmap : ContDiff ℝ m (fun y : Fin 2 → ℝ => a - y) := contDiff_const.sub contDiff_id
  have hh := hu.comp hmap
  simpa only [Function.comp_def, duhamel_proj_sub] using hh

private theorem duhamel_partial_reflect {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Torus2 → E)
    (x y : Torus2) (j : Fin 2) :
    torusPartial j (fun z => u (x - z)) y = -torusPartial j u (x - y) := by
  unfold torusPartial
  have heq (s : ℝ) : x - (y + Pi.single j (s : AddCircle (2 * Real.pi))) =
      (x - y) + Pi.single j ((-s : ℝ) : AddCircle (2 * Real.pi)) := by
    ext i
    by_cases hij : i = j
    · subst i
      simp [sub_eq_add_neg, add_assoc, add_comm]
    · simp [hij]
  simp_rw [heq]
  simpa only [neg_zero] using deriv_comp_neg
    (fun s : ℝ => u (x - y + Pi.single j (s : AddCircle (2 * Real.pi)))) 0

private theorem duhamel_partial_neg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Torus2 → E)
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => -u y) x = -torusPartial j u x := by
  simp only [torusPartial, deriv.fun_neg]

private theorem duhamel_partial_twice_reflect {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Torus2 → E)
    (x y : Torus2) (j : Fin 2) :
    torusPartial j (torusPartial j (fun z => u (x - z))) y =
      torusPartial j (torusPartial j u) (x - y) := by
  have heq : torusPartial j (fun z => u (x - z)) =
      fun z => -torusPartial j u (x - z) :=
    funext fun z => duhamel_partial_reflect u x z j
  rw [heq, duhamel_partial_neg, duhamel_partial_reflect, neg_neg]

/-- The kernel generator transfers to a smooth datum, by actual periodic
integration by parts. -/
theorem integral_heatKernel_laplacian_transfer {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Torus2 → E} (hu : ContDiff ℝ 2 (u ∘ torusProj)) {t : ℝ} (ht : 0 < t)
    (x : Torus2) :
    (∫ y, (∑ j : Fin 2, torusPartial j (torusPartial j (torusHeatKernel t)) y) • u (x - y)) =
      ∫ y, torusHeatKernel t y •
        (∑ j : Fin 2, torusPartial j (torusPartial j u) (x - y)) := by
  have hk : ContDiff ℝ 2 (torusHeatKernel t ∘ torusProj) :=
    contDiffOn_torusHeatKernel_lift.comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩) |>.of_le (by simp)
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  have hkc := continuous_of_continuous_comp_torusProj hk.continuous
  have hleft (j : Fin 2) : Integrable
      (fun y => torusPartial j (torusPartial j (torusHeatKernel t)) y • u (x - y)) :=
    ((continuous_torusPartial (duhamel_partial_smooth hk j) j).smul
      (huc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hright (j : Fin 2) : Integrable
      (fun y => torusHeatKernel t y • torusPartial j (torusPartial j u) (x - y)) :=
    (hkc.smul ((continuous_torusPartial (duhamel_partial_smooth hu j) j).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have heq (j : Fin 2) :
      (∫ y, torusPartial j (torusPartial j (torusHeatKernel t)) y • u (x - y)) =
        ∫ y, torusHeatKernel t y • torusPartial j (torusPartial j u) (x - y) := by
    rw [integral_torusPartial_twice_smul hk (duhamel_reflect_smooth hu x) j]
    simp_rw [duhamel_partial_twice_reflect]
  simp only [Fin.sum_univ_two, add_smul, smul_add]
  rw [integral_add (hleft 0) (hleft 1), integral_add (hright 0) (hright 1), heq 0, heq 1]

private theorem duhamel_kernel_time_deriv_continuous :
    Continuous (fun z : Ioi (0 : ℝ) × Torus2 =>
      deriv (fun s => torusHeatKernel s z.2) z.1) := by
  apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  let F (z : ℝ × (Fin 2 → ℝ)) := torusHeatKernel z.1 (torusProj z.2)
  have hfd : ContinuousOn (fderiv ℝ F) (Ioi (0 : ℝ) ×ˢ univ) :=
    contDiffOn_torusHeatKernel_lift.continuousOn_fderiv_of_isOpen
      (isOpen_Ioi.prod isOpen_univ) (by simp)
  have hc := hfd.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun z : Ioi (0 : ℝ) × (Fin 2 → ℝ) => ⟨z.1.property, mem_univ _⟩)
  have heq (z : Ioi (0 : ℝ) × (Fin 2 → ℝ)) :
      deriv (fun s => F (s, z.2)) z.1 = fderiv ℝ F (z.1, z.2) (1, 0) := by
    have hdiff := (contDiffOn_torusHeatKernel_lift.contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (⟨z.1.property, mem_univ z.2⟩ : (z.1.val, z.2) ∈ Ioi (0 : ℝ) ×ˢ univ))).differentiableAt
      (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt z.1.val
      ((hasDerivAt_id z.1.val).prodMk (hasDerivAt_const z.1.val z.2))).deriv
  exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp hc).congr
    (fun z => (heq z).symm)

private theorem duhamel_kernel_continuous :
    Continuous (fun z : Ioi (0 : ℝ) × Torus2 => torusHeatKernel z.1 z.2) := by
  apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact contDiffOn_torusHeatKernel_lift.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun z : Ioi (0 : ℝ) × (Fin 2 → ℝ) => ⟨z.1.property, mem_univ _⟩)

private theorem duhamel_hasDerivAt_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f df : ℝ → Torus2 → E}
    (hf : Continuous (fun z : Ioi (0 : ℝ) × Torus2 => f z.1 z.2))
    (hdf : Continuous (fun z : Ioi (0 : ℝ) × Torus2 => df z.1 z.2))
    (hd : ∀ s, 0 < s → ∀ x, HasDerivAt (fun r => f r x) (df s x) s)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, f s x) (∫ x, df t x) t := by
  let I := Icc (t / 2) (2 * t)
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hpos (s : I) : 0 < (s : ℝ) := lt_of_lt_of_le (by linarith : 0 < t / 2) s.property.1
  have hdfI : Continuous (fun z : I × Torus2 => df z.1 z.2) :=
    hdf.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk
      (fun z : I × Torus2 => hpos z.1)).prodMk continuous_snd)
  obtain ⟨L, hL⟩ := isCompact_univ.bddAbove_image hdfI.norm.continuousOn
  have hneigh : ∀ᶠ s in 𝓝 t, s ∈ Ioo (t / 2) (2 * t) := Ioo_mem_nhds (by linarith) (by linarith)
  have hslice (g : ℝ → Torus2 → E)
      (hg : Continuous (fun z : Ioi (0 : ℝ) × Torus2 => g z.1 z.2))
      (s : ℝ) (hs : 0 < s) : Continuous (g s) :=
    hg.comp ((continuous_const (y := (⟨s, hs⟩ : Ioi (0 : ℝ)))).prodMk continuous_id)
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) (volume : Measure Torus2) :=
    hneigh.mono fun s hs => (hslice f hf s (by linarith [hs.1])).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hneigh hm
    ((hslice f hf t ht).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hslice df hdf t ht).aestronglyMeasurable
    (Eventually.of_forall fun x s hs =>
      hL ⟨(⟨s, ⟨hs.1.le, hs.2.le⟩⟩, x), mem_univ _, rfl⟩)
    (integrable_const L)
    (Eventually.of_forall fun x s hs => hd s (by linarith [hs.1]) x)).2

/-- Positive-time differentiation of the normalized heat convolution. -/
theorem hasDerivAt_heatKernel_convolution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Torus2 → E} (hu : ContDiff ℝ 2 (u ∘ torusProj)) {t : ℝ} (ht : 0 < t)
    (x : Torus2) :
    HasDerivAt (fun s => ∫ y, torusHeatKernel s y • u (x - y))
      (∫ y, torusHeatKernel t y •
        (∑ j : Fin 2, torusPartial j (torusPartial j u) (x - y))) t := by
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  have hc : Continuous (fun z : Ioi (0 : ℝ) × Torus2 => u (x - z.2)) :=
    huc.comp (continuous_const.sub continuous_snd)
  have hh := duhamel_hasDerivAt_integral
    (f := fun s y => torusHeatKernel s y • u (x - y))
    (df := fun s y => deriv (fun r => torusHeatKernel r y) s • u (x - y))
    (duhamel_kernel_continuous.smul hc) (duhamel_kernel_time_deriv_continuous.smul hc)
    (fun s hs y => (hasDerivAt_torusHeatKernel hs y).differentiableAt.hasDerivAt.smul_const
      (u (x - y))) ht
  convert hh using 1
  simp_rw [(hasDerivAt_torusHeatKernel ht _).deriv]
  exact (integral_heatKernel_laplacian_transfer hu ht x).symm

/-- The flat Laplacian of a C² datum, bundled as a continuous field. -/
@[expose] noncomputable def flatLaplacianMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : C(Torus2, E)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) : C(Torus2, E) :=
  ⟨fun y => ∑ j : Fin 2, torusPartial j (torusPartial j u) y, by
    simpa only [Fin.sum_univ_two, Pi.add_def] using
      (continuous_torusPartial (duhamel_partial_smooth hu 0) 0).add
        (continuous_torusPartial (duhamel_partial_smooth hu 1) 1)⟩

/-- The spatial Laplacian commutes with continuous linear maps. -/
theorem torusLaplacian_continuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {u : Torus2 → E}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    (∑ j : Fin 2, torusPartial j (torusPartial j (fun y => L (u y))) x) =
      L (∑ j : Fin 2, torusPartial j (torusPartial j u) x) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hfirst : torusPartial j (fun y => L (u y)) =
      fun y => L (torusPartial j u y) :=
    funext fun y => duhamel_partial_clm L (hu.differentiable (by norm_num)) j y
  rw [hfirst]
  exact duhamel_partial_clm L ((duhamel_partial_smooth hu j).differentiable (by norm_num)) j x

/-- A continuous time slice of a field valued in continuous paths. -/
@[expose] noncomputable def torusTimeSlice {E K : Type*}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace E]
    (u : C(Torus2, C(K, E))) (t : K) : C(Torus2, E) :=
  ⟨fun x => u x t, (continuous_eval_const t).comp u.continuous⟩

theorem continuous_torusTimeSlice {E K : Type*}
    [TopologicalSpace K] [CompactSpace K] [LocallyCompactSpace K] [TopologicalSpace E]
    (u : C(Torus2, C(K, E))) : Continuous (torusTimeSlice u) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (u.continuous.comp continuous_snd).eval continuous_fst

theorem contDiff_torusTimeSlice {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [CompactSpace K]
    (u : C(Torus2, C(K, E))) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (t : K) :
    ContDiff ℝ 2 (torusTimeSlice u t ∘ torusProj) :=
  (ContinuousMap.evalCLM ℝ (M := E) t).contDiff.comp hu

/-- Spatial C² regularity into the continuous time path gives continuity of
the spatial Laplacian in the time variable. -/
theorem continuous_flatLaplacianMap_torusTimeSlice {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [CompactSpace K] [LocallyCompactSpace K]
    (u : C(Torus2, C(K, E))) (hu : ContDiff ℝ 2 (u ∘ torusProj)) :
    Continuous (fun t => flatLaplacianMap (torusTimeSlice u t)
      (contDiff_torusTimeSlice u hu t)) := by
  have heq (t : K) : flatLaplacianMap (torusTimeSlice u t)
      (contDiff_torusTimeSlice u hu t) = torusTimeSlice (flatLaplacianMap u hu) t := by
    ext x
    exact torusLaplacian_continuousLinearMap (ContinuousMap.evalCLM ℝ (M := E) t) hu x
  simp_rw [heq]
  exact continuous_torusTimeSlice _

private noncomputable def duhamelIntegralCLM {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] : C(K, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ s, f s ∂μ
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun r f => integral_smul r f }
    (μ.real univ) (fun f => by
      change ‖∫ s, f s ∂μ‖ ≤ μ.real univ * ‖f‖
      simpa only [mul_comm] using norm_integral_le_of_norm_le_const
        (μ := μ) (Eventually.of_forall f.norm_coe_le_norm))

/-- Spatial Laplacians commute with integration of a C² spatial map into
continuous time paths. This is a Bochner integral identity for the actual
torus partials. -/
theorem torusLaplacian_integral {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ]
    (u : C(Torus2, C(K, E))) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    (∑ j : Fin 2, torusPartial j (torusPartial j (fun y => ∫ s, u y s ∂μ)) x) =
      ∫ s, (∑ j : Fin 2,
        torusPartial j (torusPartial j (fun y => u y s)) x) ∂μ := by
  have h₁ := torusLaplacian_continuousLinearMap (duhamelIntegralCLM (E := E) μ) hu x
  change (∑ j : Fin 2, torusPartial j (torusPartial j (fun y => ∫ s, u y s ∂μ)) x) =
    ∫ s, (∑ j : Fin 2, torusPartial j (torusPartial j u) x) s ∂μ at h₁
  rw [h₁]
  apply integral_congr_ae
  exact Eventually.of_forall fun s =>
    (torusLaplacian_continuousLinearMap (ContinuousMap.evalCLM ℝ (M := E) s) hu x).symm

/-- Heat convolution commutes with bounded linear maps of the target space. -/
theorem flatHeatOperator_continuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (u : C(Torus2, E)) (t : ℝ) (x : Torus2) :
    L (flatHeatOperator t u x) = flatHeatOperator t
      ⟨fun y => L (u y), L.continuous.comp u.continuous⟩ x := by
  by_cases ht : 0 < t
  · rw [flatHeatOperator_apply_pos ht, flatHeatOperator_apply_pos ht]
    have hk : Continuous (torusHeatKernel t) := duhamel_kernel_continuous.comp
      ((continuous_const (y := (⟨t, ht⟩ : Ioi (0 : ℝ)))).prodMk continuous_id)
    have hi : Integrable (fun y => torusHeatKernel t y • u (x - y)) :=
      (hk.smul
        (u.continuous.comp (continuous_const.sub continuous_id)))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← L.integral_comp_comm hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => L.map_smul _ _
  · simp only [flatHeatOperator_nonpos (le_of_not_gt ht), ContinuousLinearMap.id_apply,
      ContinuousMap.coe_mk]

/-- Each spatial derivative of a C¹ datum is transported by the actual heat
operator, including elapsed time zero. -/
theorem torusPartial_flatHeatOperator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : C(Torus2, E)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (t : ℝ) (j : Fin 2) (x : Torus2) :
    torusPartial j (flatHeatOperator t u) x = flatHeatOperator t
      ⟨torusPartial j u, continuous_torusPartial hu j⟩ x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let f := torusFirstJet u hu
  have hd := (flatHeatC1 t f).2 y
  rw [flatHeatC1_value, flatHeatC1_derivative] at hd
  change HasFDerivAt (flatHeatOperator t u ∘ torusProj)
    (flatHeatOperator t f.1.2 (torusProj y)) y at hd
  rw [torusPartial_torusProj hd.differentiableAt, hd.fderiv]
  let L := ContinuousLinearMap.apply ℝ E (Pi.single j (1 : ℝ) : Fin 2 → ℝ)
  change L (flatHeatOperator t f.1.2 (torusProj y)) = _
  rw [flatHeatOperator_continuousLinearMap L]
  apply congrArg (fun g : C(Torus2, E) => flatHeatOperator t g (torusProj y))
  apply ContinuousMap.ext
  intro z
  obtain ⟨w, rfl⟩ := torusProj_surjective z
  change torusSpatialDerivative u (torusProj w) (Pi.single j (1 : ℝ)) = _
  rw [torusSpatialDerivative_proj (hu.differentiable (by norm_num) w)]
  exact (torusPartial_torusProj (hu.differentiable (by norm_num) w) j).symm

/-- The flat spatial Laplacian commutes with heat evolution of C² data. -/
theorem torusLaplacian_flatHeatOperator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : C(Torus2, E)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (t : ℝ) (x : Torus2) :
    (∑ j : Fin 2, torusPartial j (torusPartial j (flatHeatOperator t u)) x) =
      flatHeatOperator t (flatLaplacianMap u hu) x := by
  let d (j : Fin 2) : C(Torus2, E) :=
    ⟨torusPartial j u, continuous_torusPartial (hu.of_le (by norm_num)) j⟩
  let dd (j : Fin 2) : C(Torus2, E) :=
    ⟨torusPartial j (torusPartial j u),
      continuous_torusPartial (duhamel_partial_smooth hu j) j⟩
  have h₁ (j : Fin 2) : torusPartial j (flatHeatOperator t u) = flatHeatOperator t (d j) :=
    funext fun y => torusPartial_flatHeatOperator u (hu.of_le (by norm_num)) t j y
  have h₂ (j : Fin 2) : torusPartial j (torusPartial j (flatHeatOperator t u)) x =
      flatHeatOperator t (dd j) x := by
    rw [h₁ j]
    exact torusPartial_flatHeatOperator (d j) (duhamel_partial_smooth hu j) t j x
  simp_rw [h₂]
  have heq : (∑ j : Fin 2, dd j) = flatLaplacianMap u hu := by ext y; rfl
  rw [← heq, map_sum, ContinuousMap.sum_apply]

private theorem duhamel_slice_norm_le {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [CompactSpace K]
    (f : C(Torus2, C(K, E))) (s : K) : ‖torusTimeSlice f s‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  exact ((f x).norm_coe_le_norm s).trans (f.norm_coe_le_norm x)

private theorem duhamel_forcing_integrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t)
    (f : C(Torus2, C(Icc (0 : ℝ) T, E))) :
    IntervalIntegrable (fun s => flatHeatOperator (t - s)
      (torusTimeSlice f (projIcc 0 T hT s)) (0 : Torus2)) volume 0 t := by
  have hc := continuousOn_flatHeatOperator_apply_variable
    (u := fun s : ℝ => torusTimeSlice f (projIcc 0 T hT s))
    (continuous_const.sub continuous_id).continuousOn
    (((continuous_torusTimeSlice f).comp (continuous_projIcc (h := hT))).continuousOn)
    (fun s (hs : s ∈ Icc (0 : ℝ) t) => sub_nonneg.mpr hs.2)
  exact ((ContinuousMap.evalCLM ℝ (M := E) (0 : Torus2)).continuous.comp_continuousOn hc)
    |>.intervalIntegrable_of_Icc ht

private theorem duhamelEval_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t)
    (f : C(Torus2, C(Icc (0 : ℝ) T, E))) :
    ‖∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
      (torusTimeSlice f (projIcc 0 T hT s)) (0 : Torus2)‖ ≤ t * ‖f‖ := by
  have hnorm (s : ℝ) : ‖flatHeatOperator (t - s)
      (torusTimeSlice f (projIcc 0 T hT s)) (0 : Torus2)‖ ≤ ‖f‖ := by
    let v := torusTimeSlice f (projIcc 0 T hT s)
    calc
      ‖flatHeatOperator (t - s) v (0 : Torus2)‖ ≤ ‖flatHeatOperator (t - s) v‖ :=
        (flatHeatOperator (t - s) v).norm_coe_le_norm 0
      _ ≤ ‖flatHeatOperator (E := E) (t - s)‖ * ‖v‖ :=
        (flatHeatOperator (t - s)).le_opNorm v
      _ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg v)
        (norm_flatHeatOperator_le_one (t - s))
      _ ≤ ‖f‖ := duhamel_slice_norm_le f _
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := t) (C := ‖f‖) (fun s _ => hnorm s)
  simpa only [sub_zero, abs_of_nonneg ht, mul_comm] using hh

private noncomputable def duhamelEvalCLM {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) :
    C(Torus2, C(Icc (0 : ℝ) T, E)) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
        (torusTimeSlice f (projIcc 0 T hT s)) (0 : Torus2)
      map_add' := fun f g => by
        rw [← intervalIntegral.integral_add
          (duhamel_forcing_integrable hT ht f) (duhamel_forcing_integrable hT ht g)]
        apply intervalIntegral.integral_congr
        intro s _
        change flatHeatOperator (t - s) (torusTimeSlice (f + g) _) 0 = _
        rw [show torusTimeSlice (f + g) (projIcc 0 T hT s) =
          torusTimeSlice f (projIcc 0 T hT s) + torusTimeSlice g (projIcc 0 T hT s) by
            ext x; rfl, map_add]
        rfl
      map_smul' := fun r f => by
        rw [← intervalIntegral.integral_smul]
        apply intervalIntegral.integral_congr
        intro s _
        change flatHeatOperator (t - s) (torusTimeSlice (r • f) _) 0 = _
        rw [show torusTimeSlice (r • f) (projIcc 0 T hT s) =
          r • torusTimeSlice f (projIcc 0 T hT s) by ext x; rfl, map_smul]
        rfl }
    t (fun f => by
      change ‖∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
        (torusTimeSlice f (projIcc 0 T hT s)) (0 : Torus2)‖ ≤ t * ‖f‖
      exact duhamelEval_norm hT ht f)

private theorem duhamelEvalCLM_translate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t)
    (f : C(Torus2, C(Icc (0 : ℝ) T, E))) (a : Torus2) :
    duhamelEvalCLM hT ht (torusTranslate a f) =
      ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
        (torusTimeSlice f (projIcc 0 T hT s)) a := by
  change (∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
    (torusTimeSlice (torusTranslate a f) (projIcc 0 T hT s)) 0) = _
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  change flatHeatOperator (t - s)
    (torusTimeSlice (torusTranslate a f) (projIcc 0 T hT s)) 0 =
    flatHeatOperator (t - s) (torusTimeSlice f (projIcc 0 T hT s)) a
  by_cases hlag : 0 < t - s
  · rw [flatHeatOperator_apply_pos hlag, flatHeatOperator_apply_pos hlag]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change torusHeatKernel (t - s) y • f (0 - y + a) _ =
        torusHeatKernel (t - s) y • f (a - y) _
      simp only [sub_eq_add_neg, zero_add, add_comm (-y) a]
  · have hz : t - s = 0 := le_antisymm (le_of_not_gt hlag) (sub_nonneg.mpr hs.2)
    simp only [hz, flatHeatOperator_zero, ContinuousLinearMap.id_apply, torusTimeSlice,
      ContinuousMap.coe_mk, torusTranslate_apply, zero_add]

/-- The Duhamel integral preserves spatial smoothness into continuous time
paths, without requiring any time derivative of the forcing. -/
theorem contDiff_heatDuhamel_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T)
    (F : C(Torus2, C(Icc (0 : ℝ) T, E)))
    (hF : ContDiff ℝ (⊤ : ℕ∞) (F ∘ torusProj))
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ (⊤ : ℕ∞) ((fun y => ∫ s in (0 : ℝ)..t,
      flatHeatOperator (t - s) (torusTimeSlice F (projIcc 0 T hT s)) y) ∘ torusProj) := by
  have hh := (duhamelEvalCLM (E := E) hT ht).contDiff.comp
    (contDiff_torusTranslate_orbit F hF)
  simpa only [Function.comp_def, duhamelEvalCLM_translate] using hh

/-- The spatial Laplacian passes through the complete Duhamel time integral
when the forcing is smooth as a map into continuous time paths. -/
theorem torusLaplacian_heatDuhamel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T)
    (F : C(Torus2, C(Icc (0 : ℝ) T, E)))
    (hF : ContDiff ℝ (⊤ : ℕ∞) (F ∘ torusProj))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Torus2) :
    (∑ j : Fin 2, torusPartial j (torusPartial j (fun y =>
      ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
        (torusTimeSlice F (projIcc 0 T hT s)) y)) x) =
      ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
        (flatLaplacianMap (torusTimeSlice F (projIcc 0 T hT s))
          (contDiff_torusTimeSlice F (hF.of_le (by simp)) _)) x := by
  let O (a : Torus2) := torusTranslate a F
  have hO : ContDiff ℝ (⊤ : ℕ∞) (O ∘ torusProj) := contDiff_torusTranslate_orbit F hF
  let LF := flatLaplacianMap F (hF.of_le (by simp))
  have hLO (a : Torus2) :
      (∑ j : Fin 2, torusPartial j (torusPartial j O) a) = torusTranslate a LF := by
    apply ContinuousMap.ext
    intro y
    have hh := torusLaplacian_continuousLinearMap
      (ContinuousMap.evalCLM ℝ (M := C(Icc (0 : ℝ) T, E)) y) (hO.of_le (by simp)) a
    change (∑ j : Fin 2, torusPartial j (torusPartial j (fun z => F (y + z))) a) =
      (∑ j : Fin 2, torusPartial j (torusPartial j O) a) y at hh
    rw [← hh]
    have hfirst (j : Fin 2) : torusPartial j (fun z => F (y + z)) =
        fun z => torusPartial j F (z + y) := by
      funext z
      simpa only [add_comm y] using torusPartial_translate F y z j
    simp_rw [hfirst, torusPartial_translate]
    change (∑ j : Fin 2, torusPartial j (torusPartial j F) (a + y)) =
      ∑ j : Fin 2, torusPartial j (torusPartial j F) (y + a)
    rw [add_comm a y]
  have hh := torusLaplacian_continuousLinearMap (duhamelEvalCLM hT ht.1)
    (hO.of_le (by simp)) x
  have heq : (fun y => duhamelEvalCLM hT ht.1 (O y)) =
      (fun y => ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s)
        (torusTimeSlice F (projIcc 0 T hT s)) y) :=
    funext fun y => duhamelEvalCLM_translate hT ht.1 F y
  rw [heq, hLO, duhamelEvalCLM_translate] at hh
  rw [hh]
  apply intervalIntegral.integral_congr
  intro s _
  apply congrArg (fun f : C(Torus2, E) => flatHeatOperator (t - s) f x)
  apply ContinuousMap.ext
  intro y
  exact (torusLaplacian_continuousLinearMap
    (ContinuousMap.evalCLM ℝ (M := E) (projIcc 0 T hT s)) (hF.of_le (by simp)) y).symm

/-- The generator of the actual heat operator on smooth data at positive times. -/
theorem hasDerivAt_flatHeatOperator_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : C(Torus2, E)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) {t : ℝ} (ht : 0 < t)
    (x : Torus2) : HasDerivAt (fun s => flatHeatOperator s u x)
      (flatHeatOperator t (flatLaplacianMap u hu) x) t := by
  have hh := hasDerivAt_heatKernel_convolution hu ht x
  have heq : (∫ y, torusHeatKernel t y •
      (∑ j : Fin 2, torusPartial j (torusPartial j u) (x - y))) =
      flatHeatOperator t (flatLaplacianMap u hu) x := by
    rw [flatHeatOperator_apply_pos ht]
    rfl
  rw [heq] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact flatHeatOperator_apply_pos hs u x

/-- The generator identity integrated through elapsed time zero. -/
theorem flatHeatOperator_eq_add_integral_laplacian {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : C(Torus2, E)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    {t : ℝ} (ht : 0 ≤ t) :
    flatHeatOperator t u = u +
      ∫ s in (0 : ℝ)..t, flatHeatOperator s (flatLaplacianMap u hu) := by
  have hc := (continuousOn_flatHeatOperator_apply u).mono
    (show Icc (0 : ℝ) t ⊆ Ici 0 from fun _ hs => hs.1)
  have hd := (continuousOn_flatHeatOperator_apply (flatLaplacianMap u hu)).mono
    (show Icc (0 : ℝ) t ⊆ Ici 0 from fun _ hs => hs.1)
  have hi : IntervalIntegrable (fun s => flatHeatOperator s (flatLaplacianMap u hu))
      volume 0 t := hd.intervalIntegrable_of_Icc ht
  ext x
  let ev := ContinuousMap.evalCLM ℝ (M := E) x
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (ev.continuous.comp_continuousOn hc)
    (fun s hs => hasDerivAt_flatHeatOperator_apply u hu hs.1 x)
    (ev.continuous.comp_continuousOn hd |>.intervalIntegrable_of_Icc ht)
  change (∫ s in (0 : ℝ)..t, flatHeatOperator s (flatLaplacianMap u hu) x) =
    flatHeatOperator t u x - flatHeatOperator 0 u x at hh
  simp only [flatHeatOperator_zero, ContinuousLinearMap.id_apply] at hh
  change flatHeatOperator t u x = u x + ev (∫ s in (0 : ℝ)..t,
    flatHeatOperator s (flatLaplacianMap u hu))
  rw [← ev.intervalIntegral_comp_comm hi]
  change flatHeatOperator t u x = u x + ∫ s in (0 : ℝ)..t,
    flatHeatOperator s (flatLaplacianMap u hu) x
  rw [hh]
  abel

private theorem duhamel_triangle_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : ℝ → ℝ → E} (hG : Continuous (Function.uncurry G)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, ∫ r in s..t, G r s) =
      ∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, G r s := by
  let μ := volume.restrict (Icc (0 : ℝ) t)
  let K (z : ℝ × ℝ) := if z.2 ≤ z.1 then G z.1 z.2 else 0
  have hK : Integrable K (μ.prod μ) := by
    have hGI : Integrable (Function.uncurry G) (μ.prod μ) := by
      rw [Measure.prod_restrict (Icc (0 : ℝ) t) (Icc (0 : ℝ) t)]
      exact hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hGI.indicator (isClosed_le continuous_snd continuous_fst).measurableSet
  have hswap := integral_integral_swap (f := fun r s => K (r, s)) hK
  have hleft (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      (∫ r, K (r, s) ∂μ) = ∫ r in s..t, G r s := by
    change (∫ r in Icc (0 : ℝ) t, (Ici s).indicator (fun r => G r s) r) = _
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have heq : Ici s ∩ Icc (0 : ℝ) t = Icc s t := by
      ext r
      simp only [mem_inter_iff, mem_Ici, mem_Icc]
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · exact fun h => ⟨h.1, hs.1.trans h.1, h.2⟩
    rw [heq, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hs.2]
  have hright (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) :
      (∫ s, K (r, s) ∂μ) = ∫ s in (0 : ℝ)..r, G r s := by
    change (∫ s in Icc (0 : ℝ) t, (Iic r).indicator (G r) s) = _
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have heq : Iic r ∩ Icc (0 : ℝ) t = Icc 0 r := by
      ext s
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · exact fun h => ⟨h.2.1, h.1⟩
      · exact fun h => ⟨h.2, h.1, h.2.trans hr.2⟩
    rw [heq, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hr.1]
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  change (∫ s, (∫ r in s..t, G r s) ∂μ) = ∫ r, (∫ s in (0 : ℝ)..r, G r s) ∂μ
  calc
    _ = ∫ s, ∫ r, K (r, s) ∂μ ∂μ :=
      setIntegral_congr_fun measurableSet_Icc fun s hs => (hleft s hs).symm
    _ = ∫ r, ∫ s, K (r, s) ∂μ ∂μ := hswap.symm
    _ = _ := setIntegral_congr_fun measurableSet_Icc hright

/-- Differentiating the inhomogeneous term requires continuity of the forcing
and of its spatial Laplacian, with no time derivative of the forcing. -/
theorem hasDerivAt_heatDuhamel_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → C(Torus2, E))
    (hFs : ∀ s, ContDiff ℝ 2 (F s ∘ torusProj))
    (hF : Continuous F)
    (hLF : Continuous (fun s => flatLaplacianMap (F s) (hFs s)))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, flatHeatOperator (r - s) (F s))
      (F t + ∫ s in (0 : ℝ)..t,
        flatHeatOperator (t - s) (flatLaplacianMap (F s) (hFs s))) t := by
  let L (s : ℝ) := flatLaplacianMap (F s) (hFs s)
  let G (r s : ℝ) := flatHeatOperator (max 0 (r - s)) (L s)
  have hGc : Continuous (Function.uncurry G) := by
    apply continuousOn_univ.mp
    exact continuousOn_flatHeatOperator_apply_variable
      ((continuous_const.max (continuous_fst.sub continuous_snd)).continuousOn)
      ((hLF.comp continuous_snd).continuousOn) (fun _ _ => le_max_left _ _)
  have hRc : Continuous (fun r => ∫ s in (0 : ℝ)..r, G r s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hGc continuous_id
  have hrep (r : ℝ) (hr : 0 ≤ r) :
      (∫ s in (0 : ℝ)..r, flatHeatOperator (r - s) (F s)) =
        (∫ s in (0 : ℝ)..r, F s) +
          ∫ a in (0 : ℝ)..r, ∫ s in (0 : ℝ)..a, G a s := by
    have hinner (s : ℝ) (hs : s ∈ Icc (0 : ℝ) r) :
        flatHeatOperator (r - s) (F s) = F s + ∫ a in s..r, G a s := by
      rw [flatHeatOperator_eq_add_integral_laplacian (F s) (hFs s)
        (sub_nonneg.mpr hs.2)]
      congr 1
      change (∫ a in (0 : ℝ)..r - s, flatHeatOperator a (L s)) = _
      have hshift := intervalIntegral.integral_comp_sub_right
        (fun a => flatHeatOperator a (L s)) (a := s) (b := r) s
      simp only [sub_self] at hshift
      rw [← hshift]
      apply intervalIntegral.integral_congr
      intro a ha
      rw [uIcc_of_le hs.2] at ha
      simp only [G, max_eq_right (sub_nonneg.mpr ha.1)]
    have hJc : Continuous (fun s => ∫ a in s..r, G a s) := by
      have hc : Continuous (fun z : ℝ × ℝ => G z.2 z.1) := hGc.comp continuous_swap
      have h₁ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun s a => G a s) hc (0 : ℝ) r
      have h₂ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (f := fun s a => G a s) (a₀ := (0 : ℝ)) hc continuous_id
      apply (h₁.sub h₂).congr
      intro s
      have ha : Continuous (fun a : ℝ => G a s) :=
        hGc.comp (continuous_id.prodMk continuous_const)
      exact intervalIntegral.integral_interval_sub_left
        (ha.intervalIntegrable (μ := volume) 0 r) (ha.intervalIntegrable (μ := volume) 0 s)
    calc
      _ = ∫ s in (0 : ℝ)..r, (F s + ∫ a in s..r, G a s) :=
        intervalIntegral.integral_congr fun s hs => hinner s (by rwa [uIcc_of_le hr] at hs)
      _ = _ := by
        rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _)
          (hJc.intervalIntegrable _ _), duhamel_triangle_integral hGc hr]
  have hd := ((hF.integral_hasStrictDerivAt 0 t).hasDerivAt).add
    ((hRc.integral_hasStrictDerivAt 0 t).hasDerivAt)
  have hvalue : F t + (∫ s in (0 : ℝ)..t, G t s) = F t +
      ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s) (L s) := by
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.le] at hs
    simp only [G, max_eq_right (sub_nonneg.mpr hs.2)]
  rw [hvalue] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with r hr
  exact hrep r hr.le

/-- The heat generator also holds in the sup norm on smooth data. -/
theorem hasDerivAt_flatHeatOperator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : C(Torus2, E)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    {t : ℝ} (ht : 0 < t) : HasDerivAt (fun r => flatHeatOperator r u)
      (flatHeatOperator t (flatLaplacianMap u hu)) t := by
  have hc := continuousOn_flatHeatOperator_apply (flatLaplacianMap u hu)
  have hi : IntervalIntegrable (fun r => flatHeatOperator r (flatLaplacianMap u hu))
      volume 0 t := (hc.mono fun _ (hr : _ ∈ Icc (0 : ℝ) t) => hr.1)
        |>.intervalIntegrable_of_Icc ht.le
  have hct := hc.continuousAt (Ici_mem_nhds ht)
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (hc.mono Ioi_subset_Ici_self) t ht) hct
  have hh := (hasDerivAt_const t u).add hd
  have hevent : ∀ᶠ r in 𝓝 t, 0 < r := Ioi_mem_nhds ht
  simpa only [zero_add] using hh.congr_of_eventuallyEq
    (hevent.mono fun r hr =>
      flatHeatOperator_eq_add_integral_laplacian u hu hr.le)

/-- The time derivative of the actual mild solution on an open time slab.
The forcing has two spatial derivatives; both it and its spatial Laplacian
are continuous in the sup norm. No time differentiability is imposed on it. -/
theorem hasDerivAt_heatDuhamel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : ℝ) (A : C(Torus2, E)) (hA : ContDiff ℝ 2 (A ∘ torusProj))
    (F : ℝ → C(Torus2, E))
    (hFs : ∀ s, ContDiff ℝ 2 (F s ∘ torusProj))
    (hF : ContinuousOn F (Icc 0 b))
    (hLF : ContinuousOn (fun s => flatLaplacianMap (F s) (hFs s)) (Icc 0 b))
    {t : ℝ} (ht : t ∈ Ioo 0 b) :
    HasDerivAt (fun r => flatHeatOperator r A +
      ∫ s in (0 : ℝ)..r, flatHeatOperator (r - s) (F s))
      (flatHeatOperator t (flatLaplacianMap A hA) + F t +
        ∫ s in (0 : ℝ)..t,
          flatHeatOperator (t - s) (flatLaplacianMap (F s) (hFs s))) t := by
  have hb : 0 ≤ b := ht.1.le.trans ht.2.le
  let c := projIcc (0 : ℝ) b hb
  let Fe (s : ℝ) := F (c s)
  have hFe : Continuous Fe := hF.domRestrict.comp continuous_projIcc
  have hFes (s : ℝ) : ContDiff ℝ 2 (Fe s ∘ torusProj) := hFs (c s)
  have hLFe : Continuous (fun s => flatLaplacianMap (Fe s) (hFes s)) :=
    hLF.domRestrict.comp continuous_projIcc
  have heq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) : Fe s = F s := by
    simp only [Fe, c, projIcc_of_mem hb hs]
  have hLeq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) :
      flatLaplacianMap (Fe s) (hFes s) = flatLaplacianMap (F s) (hFs s) := by
    ext x
    change (∑ j : Fin 2, torusPartial j (torusPartial j (Fe s)) x) = _
    rw [heq s hs]
    rfl
  have hd := hasDerivAt_heatDuhamel_integral Fe hFes hFe hLFe ht.1
  have hv : Fe t + (∫ s in (0 : ℝ)..t,
      flatHeatOperator (t - s) (flatLaplacianMap (Fe s) (hFes s))) =
      F t + ∫ s in (0 : ℝ)..t,
        flatHeatOperator (t - s) (flatLaplacianMap (F s) (hFs s)) := by
    rw [heq t ⟨ht.1.le, ht.2.le⟩]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1.le] at hs
    exact congrArg (fun f => flatHeatOperator (t - s) f)
      (hLeq s ⟨hs.1, hs.2.trans ht.2.le⟩)
  rw [hv] at hd
  have hdF : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r,
      flatHeatOperator (r - s) (F s))
      (F t + ∫ s in (0 : ℝ)..t,
        flatHeatOperator (t - s) (flatLaplacianMap (F s) (hFs s))) t := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr.1.le] at hs
    exact congrArg (fun f => flatHeatOperator (r - s) f)
      (heq s ⟨hs.1, hs.2.trans hr.2.le⟩).symm
  convert (hasDerivAt_flatHeatOperator A hA ht.1).add hdF using 1
  simp only [add_assoc]

private theorem duhamel_hasDerivAt_integral_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {f df : ℝ → Torus2 → E}
    (hf : Continuous (fun z : Ioo a b × Torus2 => f z.1 z.2))
    (hdf : Continuous (fun z : Ioo a b × Torus2 => df z.1 z.2))
    (hd : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun r => f r x) (df s x) s)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, f s x) (∫ x, df t x) t := by
  let J := Icc ((a + t) / 2) ((t + b) / 2)
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  have hmem (s : J) : (s : ℝ) ∈ Ioo a b := by
    have hs := s.property
    constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  have hdfJ : Continuous (fun z : J × Torus2 => df z.1 z.2) :=
    hdf.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk
      (fun z : J × Torus2 => hmem z.1)).prodMk continuous_snd)
  obtain ⟨L, hL⟩ := isCompact_univ.bddAbove_image hdfJ.norm.continuousOn
  have hneigh : ∀ᶠ s in 𝓝 t, s ∈ Ioo ((a + t) / 2) ((t + b) / 2) :=
    Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have hslice (g : ℝ → Torus2 → E)
      (hg : Continuous (fun z : Ioo a b × Torus2 => g z.1 z.2))
      (s : ℝ) (hs : s ∈ Ioo a b) : Continuous (g s) :=
    hg.comp ((continuous_const (y := (⟨s, hs⟩ : Ioo a b))).prodMk continuous_id)
  have hneighI : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b := isOpen_Ioo.mem_nhds ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hneigh
    (hneighI.mono fun s hs => (hslice f hf s hs).aestronglyMeasurable)
    ((hslice f hf t ht).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hslice df hdf t ht).aestronglyMeasurable
    (Eventually.of_forall fun x s hs =>
      hL ⟨(⟨s, ⟨hs.1.le, hs.2.le⟩⟩, x), mem_univ _, rfl⟩)
    (integrable_const L)
    (Eventually.of_forall fun x s hs => hd s (hmem ⟨s, ⟨hs.1.le, hs.2.le⟩⟩) x)).2

private theorem duhamel_continuous_slab {E : Type*} [TopologicalSpace E]
    {u : ℝ → Torus2 → E} {I : Set ℝ}
    (hu : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (I ×ˢ univ)) :
    Continuous (fun z : I × Torus2 => u z.1 z.2) := by
  apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact hu.comp_continuous (continuous_subtype_val.prodMap continuous_id)
    (fun z => ⟨z.1.property, mem_univ _⟩)

private theorem duhamel_timeDerivative_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → Torus2 → E} {I : Set ℝ}
    (hI : IsOpen I)
    (hu : ContDiffOn ℝ 2
      (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (I ×ˢ univ)) :
    Continuous (fun z : I × Torus2 => deriv (fun s => u s z.2) z.1) := by
  apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  let F (z : ℝ × (Fin 2 → ℝ)) := u z.1 (torusProj z.2)
  have hfd : ContinuousOn (fderiv ℝ F) (I ×ˢ univ) :=
    hu.continuousOn_fderiv_of_isOpen (hI.prod isOpen_univ) (by norm_num)
  have hc := hfd.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun z : I × (Fin 2 → ℝ) => ⟨z.1.property, mem_univ _⟩)
  have heq (z : I × (Fin 2 → ℝ)) :
      deriv (fun s => F (s, z.2)) z.1 = fderiv ℝ F (z.1, z.2) (1, 0) := by
    have hdiff := (hu.contDiffAt ((hI.prod isOpen_univ).mem_nhds
      (⟨z.1.property, mem_univ z.2⟩ : (z.1.val, z.2) ∈ I ×ˢ univ))).differentiableAt (by norm_num)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt z.1.val
      ((hasDerivAt_id z.1.val).prodMk (hasDerivAt_const z.1.val z.2))).deriv
  exact ((ContinuousLinearMap.apply ℝ E (1, 0)).continuous.comp hc).congr
    (fun z => (heq z).symm)

private theorem duhamel_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → Torus2 → E} {I : Set ℝ} {m : ℕ∞ω}
    (hu : ContDiffOn ℝ m
      (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) : ContDiff ℝ m (u t ∘ torusProj) :=
  hu.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

private theorem duhamel_backward_derivative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b t : ℝ} {U F : ℝ → C(Torus2, E)} (htb : t ≤ b)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2)) (Icc 0 b ×ˢ univ))
    (hPDE : ∀ s ∈ Ioo 0 b, ∀ x, HasDerivAt (fun r => U r x)
      ((∑ j : Fin 2, torusPartial j (torusPartial j (U s)) x) + F s x) s)
    {s : ℝ} (hs : s ∈ Ioo 0 t) (x : Torus2) :
    HasDerivAt (fun r => flatHeatOperator (t - r) (U r) x)
      (flatHeatOperator (t - s) (F s) x) s := by
  let G (r : ℝ) (y : Torus2) := torusHeatKernel (t - r) y • U r (x - y)
  let dG (r : ℝ) (y : Torus2) :=
    -deriv (fun a => torusHeatKernel a y) (t - r) • U r (x - y) +
      torusHeatKernel (t - r) y • deriv (fun a => U a (x - y)) r
  have hsub : Ioo (0 : ℝ) t ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc 0 b ×ˢ univ := by
    rintro ⟨r, y⟩ ⟨hr, hy⟩
    exact ⟨⟨hr.1.le, hr.2.le.trans htb⟩, hy⟩
  have hUc := duhamel_continuous_slab (u := fun r y => U r y) (hU.mono hsub).continuousOn
  have hUd := duhamel_timeDerivative_continuous (u := fun r y => U r y) isOpen_Ioo
    ((hU.mono hsub).of_le (by simp))
  have hlag : Continuous (fun z : Ioo (0 : ℝ) t × Torus2 =>
      ((⟨t - z.1.val, sub_pos.mpr z.1.property.2⟩ : Ioi (0 : ℝ)), z.2)) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      continuous_snd
  have hshift : Continuous (fun z : Ioo (0 : ℝ) t × Torus2 => (z.1, x - z.2)) :=
    continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have hGc : Continuous (fun z : Ioo (0 : ℝ) t × Torus2 => G z.1 z.2) :=
    (duhamel_kernel_continuous.comp hlag).smul (hUc.comp hshift)
  have hdGc : Continuous (fun z : Ioo (0 : ℝ) t × Torus2 => dG z.1 z.2) :=
    (((duhamel_kernel_time_deriv_continuous.comp hlag).neg).smul (hUc.comp hshift)).add
      ((duhamel_kernel_continuous.comp hlag).smul (hUd.comp hshift))
  have hGdt (r : ℝ) (hr : r ∈ Ioo 0 t) (y : Torus2) :
      HasDerivAt (fun a => G a y) (dG r y) r := by
    have hk := (hasDerivAt_torusHeatKernel (sub_pos.mpr hr.2) y).differentiableAt.hasDerivAt
    have hku := hk.comp r ((hasDerivAt_const r t).sub (hasDerivAt_id r))
    have hdU := (hPDE r ⟨hr.1, hr.2.trans_le htb⟩ (x - y)).differentiableAt.hasDerivAt
    convert hku.smul hdU using 1 <;> simp only [G, dG, Function.comp_apply, zero_sub, mul_neg,
      mul_one, neg_smul]
    · rfl
    · abel
  have hd := duhamel_hasDerivAt_integral_Ioo hGc hdGc hGdt hs
  have hlagpos : 0 < t - s := sub_pos.mpr hs.2
  have hu2 : ContDiff ℝ 2 (U s ∘ torusProj) :=
    duhamel_slice (u := fun r y => U r y) (hU.of_le (by simp)) ⟨hs.1.le, hs.2.le.trans htb⟩
  have hk2 : ContDiff ℝ 2 (torusHeatKernel (t - s) ∘ torusProj) :=
    contDiffOn_torusHeatKernel_lift.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨hlagpos, mem_univ _⟩) |>.of_le (by simp)
  let L (u : Torus2 → E) (y : Torus2) := ∑ j : Fin 2, torusPartial j (torusPartial j u) y
  let LK (y : Torus2) := ∑ j : Fin 2,
    torusPartial j (torusPartial j (torusHeatKernel (t - s))) y
  have hLc : Continuous (L (U s)) := by
    simpa only [L, Fin.sum_univ_two, Pi.add_def] using
      (continuous_torusPartial (duhamel_partial_smooth hu2 0) 0).add
        (continuous_torusPartial (duhamel_partial_smooth hu2 1) 1)
  have hkc := continuous_of_continuous_comp_torusProj hk2.continuous
  have hLkc : Continuous LK := by
    simpa only [LK, Fin.sum_univ_two, Pi.add_def] using
      (continuous_torusPartial (duhamel_partial_smooth hk2 0) 0).add
        (continuous_torusPartial (duhamel_partial_smooth hk2 1) 1)
  have hi₁ : Integrable (fun y => LK y • U s (x - y)) :=
    (hLkc.smul ((U s).continuous.comp (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi₂ : Integrable (fun y => torusHeatKernel (t - s) y • L (U s) (x - y)) :=
    (hkc.smul (hLc.comp (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi₃ : Integrable (fun y => torusHeatKernel (t - s) y • F s (x - y)) :=
    (hkc.smul ((F s).continuous.comp (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hineg : Integrable (fun y => -(LK y • U s (x - y))) := hi₁.neg
  have hisum : Integrable (fun y => torusHeatKernel (t - s) y • L (U s) (x - y) +
      torusHeatKernel (t - s) y • F s (x - y)) := hi₂.add hi₃
  have hvalue : (∫ y, dG s y) = flatHeatOperator (t - s) (F s) x := by
    simp_rw [dG, (hasDerivAt_torusHeatKernel hlagpos _).deriv,
      (hPDE s ⟨hs.1, hs.2.trans_le htb⟩ _).deriv, smul_add, neg_smul]
    rw [integral_add hineg hisum, integral_neg, integral_add hi₂ hi₃,
      integral_heatKernel_laplacian_transfer hu2 hlagpos x]
    dsimp only [L]
    simp only [neg_add_cancel_left]
    exact (flatHeatOperator_apply_pos hlagpos (F s) x).symm
  rw [hvalue] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
  exact flatHeatOperator_apply_pos (sub_pos.mpr hr.2) (U r) x

/-- The classical Duhamel formula for the actual mass-one flat heat operators.
The equation is required only at interior times; joint lift smoothness supplies
continuity at both closed time faces. -/
theorem classicalHeatDuhamel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : ℝ) (U F : ℝ → C(Torus2, E))
    (hU : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2)) (Icc 0 b ×ˢ univ))
    (hF : ContinuousOn F (Icc 0 b))
    (hPDE : ∀ s ∈ Ioo 0 b, ∀ x, HasDerivAt (fun r => U r x)
      ((∑ j : Fin 2, torusPartial j (torusPartial j (U s)) x) + F s x) s) :
    ∀ t ∈ Icc 0 b, ∀ x, U t x = flatHeatOperator t (U 0) x +
      ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s) (F s) x := by
  have hUc : ContinuousOn U (Icc 0 b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact duhamel_continuous_slab (u := fun r y => U r y) hU.continuousOn
  intro t ht x
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 b := Icc_subset_Icc le_rfl ht.2
  have hlag : ContinuousOn (fun s : ℝ => t - s) (Icc 0 t) :=
    (continuous_const.sub continuous_id).continuousOn
  have hpos : ∀ s ∈ Icc 0 t, 0 ≤ t - s := fun _ hs => sub_nonneg.mpr hs.2
  have hW := continuousOn_flatHeatOperator_apply_variable hlag (hUc.mono hsub) hpos
  have hR := continuousOn_flatHeatOperator_apply_variable hlag (hF.mono hsub) hpos
  let ev := ContinuousMap.evalCLM ℝ (M := E) x
  have hWx : ContinuousOn (fun s => flatHeatOperator (t - s) (U s) x) (Icc 0 t) :=
    ev.continuous.comp_continuousOn hW
  have hRx : ContinuousOn (fun s => flatHeatOperator (t - s) (F s) x) (Icc 0 t) :=
    ev.continuous.comp_continuousOn hR
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hWx
    (fun s hs => duhamel_backward_derivative ht.2 hU hPDE hs x)
    (hRx.intervalIntegrable_of_Icc ht.1)
  simp only [sub_self, sub_zero, flatHeatOperator_zero, ContinuousLinearMap.id_apply] at hftc
  rw [hftc]
  abel

/-- The same formula as an equality in the sup-norm space of continuous fields. -/
theorem classicalHeatDuhamel_continuousMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : ℝ) (U F : ℝ → C(Torus2, E))
    (hU : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2)) (Icc 0 b ×ˢ univ))
    (hF : ContinuousOn F (Icc 0 b))
    (hPDE : ∀ s ∈ Ioo 0 b, ∀ x, HasDerivAt (fun r => U r x)
      ((∑ j : Fin 2, torusPartial j (torusPartial j (U s)) x) + F s x) s) :
    ∀ t ∈ Icc 0 b, U t = flatHeatOperator t (U 0) +
      ∫ s in (0 : ℝ)..t, flatHeatOperator (t - s) (F s) := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 b := Icc_subset_Icc le_rfl ht.2
  have hR := continuousOn_flatHeatOperator_apply_variable
    (continuous_const.sub continuous_id).continuousOn (hF.mono hsub)
    (fun s (hs : s ∈ Icc (0 : ℝ) t) => sub_nonneg.mpr hs.2)
  have hi : IntervalIntegrable (fun s => flatHeatOperator (t - s) (F s)) volume 0 t :=
    hR.intervalIntegrable_of_Icc ht.1
  ext x
  have hh := classicalHeatDuhamel b U F hU hF hPDE t ht x
  rw [hh]
  congr 1
  exact (ContinuousMap.evalCLM ℝ (M := E) x).intervalIntegral_comp_comm hi

end YangMillsGlobal

end
