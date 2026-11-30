/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelLowerCutoffVersion

/-!
# Varying kernel parameters and both time cutoffs

The difference of two cutoff rows is controlled on their overlap and
on the two strips between corresponding endpoints. The strip estimates
allow a common integrable power envelope at the initial time.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem mem_endpoint_strip_of_mem_notMem {s a b c d : ℝ}
    (h : s ∈ Ioc a b) (h' : s ∉ Ioc c d) :
    s ∈ Ioc (min a c) (max a c) ∨ s ∈ Ioc (min b d) (max b d) := by
  by_cases hc : s ≤ c
  · exact Or.inl ⟨(min_le_left _ _).trans_lt h.1, hc.trans (le_max_right _ _)⟩
  · have hd : d < s := lt_of_not_ge (fun hs => h' ⟨lt_of_not_ge hc, hs⟩)
    exact Or.inr ⟨(min_le_right _ _).trans_lt hd, h.2.trans (le_max_left _ _)⟩

private theorem cylindricalKernelRow_cutoff
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y)) (a b : ℝ)
    (z : ℝ × Torus2) :
    cylindricalKernelRow (fun s y => (Ioc a b).indicator (fun t => K t y) s) j z =
      cylindricalKernelRowOn K j a b z := by
  rw [cylindricalKernelRow_eq_adjoint, cylindricalKernelRowOn]
  by_cases hz : z.1 ∈ Ioc a b
  · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc a b from hz),
      cylindricalKernelRow_eq_adjoint]
  · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc a b from hz),
      map_zero, zero_apply]

private theorem cylindricalKernelRow_sub
    (K J : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y)) (z : ℝ × Torus2) :
    cylindricalKernelRow (fun s y => K s y - J s y) j z =
      cylindricalKernelRow K j z - cylindricalKernelRow J j z := by
  simp only [cylindricalKernelRow_eq_adjoint, map_sub, sub_apply]

/-- For independently moving lower and upper cutoffs, control the
operator difference on the overlap and the absolute operator norm
on the original windows by the same time power. The overlap length
vanishes when the windows are disjoint. -/
theorem edist_cylindricalKernelRows_varyingWindows_le_power
    (K J : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y))
    {a b c d γ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (B D : ℝ≥0)
    (f g : Lp Y 2 (volume : Measure (ℝ × Torus2)))
    (hf : f =ᵐ[volume] cylindricalKernelRowOn K j a b)
    (hg : g =ᵐ[volume] cylindricalKernelRowOn J j c d)
    (hK : ∀ s ∈ Ioc a b, ∀ y, ‖K s y‖ ≤ (B : ℝ) * s ^ (-γ))
    (hJ : ∀ s ∈ Ioc c d, ∀ y, ‖J s y‖ ≤ (B : ℝ) * s ^ (-γ))
    (hD : ∀ s ∈ Ioc (max a c) (min b d), ∀ y, ‖K s y - J s y‖ ≤ (D : ℝ) * s ^ (-γ)) :
    let v := ((volume : Measure Torus2) univ / ENNReal.ofReal (1 - 2 * γ)) ^ (1 / 2 : ℝ)
    edist f g ≤
      (D : ℝ≥0∞) * v * ENNReal.ofReal (min b d - max a c) ^ (1 / 2 - γ : ℝ) +
        (B : ℝ≥0∞) * v *
          (ENNReal.ofReal |a - c| ^ (1 / 2 - γ : ℝ) +
            ENNReal.ofReal |b - d| ^ (1 / 2 - γ : ℝ)) := by
  intro v
  let μ : Measure (ℝ × Torus2) := volume
  let H : (ℝ × Torus2) → Y := (f - g : Lp Y 2 μ)
  let M (s : ℝ) (y : Torus2) :=
    (Ioc a b).indicator (fun t => K t y) s - (Ioc c d).indicator (fun t => J t y) s
  let O : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (max a c) (min b d)
  let L : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (min a c) (max a c)
  let R : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (min b d) (max b d)
  have hAE : H =ᵐ[μ] cylindricalKernelRow M j := by
    filter_upwards [Lp.coeFn_sub f g, hf, hg] with z hz hzf hzg
    change (f - g : Lp Y 2 μ) z = cylindricalKernelRow M j z
    rw [hz, Pi.sub_apply, hzf, hzg]
    unfold M
    rw [cylindricalKernelRow_sub, cylindricalKernelRow_cutoff, cylindricalKernelRow_cutoff]
  have hOo {s : ℝ} : s ∈ Ioc (max a c) (min b d) ↔ s ∈ Ioc a b ∧ s ∈ Ioc c d := by
    simp only [mem_Ioc, max_lt_iff, le_min_iff, and_and_and_comm]
  have hLnot {s : ℝ} (hs : s ∈ Ioc (min a c) (max a c)) :
      ¬(s ∈ Ioc a b ∧ s ∈ Ioc c d) := fun h =>
    (max_lt_iff.2 ⟨h.1.1, h.2.1⟩).not_ge hs.2
  have hRnot {s : ℝ} (hs : s ∈ Ioc (min b d) (max b d)) :
      ¬(s ∈ Ioc a b ∧ s ∈ Ioc c d) := fun h => hs.1.not_ge (le_min h.1.2 h.2.2)
  have hcover {s : ℝ} (h : s ∈ Ioc a b ∨ s ∈ Ioc c d) :
      s ∈ Ioc (max a c) (min b d) ∨
        s ∈ Ioc (min a c) (max a c) ∨ s ∈ Ioc (min b d) (max b d) := by
    by_cases hs : s ∈ Ioc a b
    · by_cases hs' : s ∈ Ioc c d
      · exact Or.inl (hOo.2 ⟨hs, hs'⟩)
      · exact Or.inr (mem_endpoint_strip_of_mem_notMem hs hs')
    · exact Or.inr (by simpa only [min_comm a c, max_comm a c, min_comm b d, max_comm b d] using
        mem_endpoint_strip_of_mem_notMem (h.resolve_left hs) hs)
  have hM {s : ℝ} (hs₀ : 0 ≤ s) (hs : ¬(s ∈ Ioc a b ∧ s ∈ Ioc c d)) (y : Torus2) :
      ‖M s y‖ ≤ (B : ℝ) * s ^ (-γ) := by
    unfold M
    by_cases hs₁ : s ∈ Ioc a b
    · rw [indicator_of_mem hs₁, indicator_of_notMem (fun hs₂ => hs ⟨hs₁, hs₂⟩), sub_zero]
      exact hK s hs₁ y
    · rw [indicator_of_notMem hs₁, zero_sub, norm_neg]
      by_cases hs₂ : s ∈ Ioc c d
      · rw [indicator_of_mem hs₂]
        exact hJ s hs₂ y
      · rw [indicator_of_notMem hs₂, norm_zero]
        exact mul_nonneg B.2 (Real.rpow_nonneg hs₀ _)
  have hSplit : H =ᵐ[μ] (O.indicator H + L.indicator H) + (R \ L).indicator H := by
    filter_upwards [hAE] with z hz
    rw [Pi.add_apply, Pi.add_apply]
    by_cases hO : z ∈ O
    · have hL : z ∉ L := fun hL => hLnot hL (hOo.1 hO)
      have hR : z ∉ R \ L := fun hR => hRnot hR.1 (hOo.1 hO)
      rw [indicator_of_mem hO, indicator_of_notMem hL, indicator_of_notMem hR, add_zero, add_zero]
    · by_cases hL : z ∈ L
      · have hR : z ∉ R \ L := fun hR => hR.2 hL
        rw [indicator_of_notMem hO, indicator_of_mem hL, indicator_of_notMem hR, zero_add, add_zero]
      · by_cases hR : z ∈ R
        · have hR' : z ∈ R \ L := ⟨hR, hL⟩
          rw [indicator_of_notMem hO, indicator_of_notMem hL, indicator_of_mem hR', zero_add,
            zero_add]
        · have hR' : z ∉ R \ L := fun hR' => hR hR'.1
          have hn : ¬(z.1 ∈ Ioc a b ∨ z.1 ∈ Ioc c d) :=
            fun h => (hcover h).elim hO (Or.elim · hL hR)
          rw [indicator_of_notMem hO, indicator_of_notMem hL, indicator_of_notMem hR', add_zero,
            add_zero, hz, cylindricalKernelRow_eq_adjoint]
          simp only [M, indicator_of_notMem (fun h => hn (Or.inl h)),
            indicator_of_notMem (fun h => hn (Or.inr h)), sub_zero, map_zero, zero_apply]
  have hSm : AEStronglyMeasurable H μ := Lp.aestronglyMeasurable (f - g)
  have hLmeas : MeasurableSet L := measurableSet_Ioc.preimage measurable_fst
  have hRmeas : MeasurableSet R := measurableSet_Ioc.preimage measurable_fst
  have hRnorm : eLpNorm ((R \ L).indicator H) 2 μ ≤ eLpNorm (R.indicator H) 2 μ := by
    apply eLpNorm_mono (hSm.indicator (hRmeas.diff hLmeas))
    intro z
    by_cases hz : z ∈ R \ L
    · rw [indicator_of_mem hz, indicator_of_mem hz.1]
    · rw [indicator_of_notMem hz, norm_zero]
      exact norm_nonneg _
  have hstrip (u w : ℝ) (hu : 0 ≤ u) (E : ℝ≥0)
      (hE : ∀ s ∈ Ioc u w, ∀ y, ‖M s y‖ ≤ (E : ℝ) * s ^ (-γ)) :
      eLpNorm ((Prod.fst ⁻¹' Ioc u w).indicator H) 2 μ ≤
        (E : ℝ≥0∞) * v * ENNReal.ofReal (w - u) ^ (1 / 2 - γ : ℝ) := by
    by_cases huw : u ≤ w
    · let S : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc u w
      have hS : MeasurableSet S := measurableSet_Ioc.preimage measurable_fst
      have hrep : S.indicator H =ᵐ[μ] cylindricalKernelRowOn M j u w := by
        filter_upwards [hAE] with z hz
        by_cases h : z ∈ S
        · rw [cylindricalKernelRowOn, indicator_of_mem h, indicator_of_mem h, hz]
        · rw [cylindricalKernelRowOn, indicator_of_notMem h, indicator_of_notMem h]
      rw [eLpNorm_congr_ae hrep]
      exact eLpNorm_cylindricalKernelRowOn_le_power M j hu huw hγ₀ hγ E
        ((hSm.indicator hS).congr hrep) hE
    · rw [Ioc_eq_empty (fun h => huw h.le), preimage_empty, indicator_empty]
      change eLpNorm (0 : ℝ × Torus2 → Y) 2 μ ≤ _
      rw [eLpNorm_zero]
      exact zero_le
  calc
    edist f g = eLpNorm H 2 μ := by
      rw [Lp.edist_def]
      exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
    _ = eLpNorm ((O.indicator H + L.indicator H) + (R \ L).indicator H) 2 μ :=
      eLpNorm_congr_ae hSplit
    _ ≤ eLpNorm (O.indicator H) 2 μ + eLpNorm (L.indicator H) 2 μ +
        eLpNorm (R.indicator H) 2 μ :=
      (eLpNorm_add_le (by norm_num)).trans (add_le_add (eLpNorm_add_le (by norm_num)) hRnorm)
    _ ≤ _ := by
      rw [mul_add, ← add_assoc]
      have hO := hstrip (max a c) (min b d) (ha.trans (le_max_left _ _)) D (by
        intro s hs y
        obtain ⟨hs₁, hs₂⟩ := hOo.1 hs
        simpa only [M, indicator_of_mem hs₁, indicator_of_mem hs₂] using hD s hs y)
      have hL := hstrip (min a c) (max a c) (le_min ha hc) B fun s hs y =>
        hM ((le_min ha hc).trans hs.1.le) (hLnot hs) y
      have hR := hstrip (min b d) (max b d)
        (le_min (ha.trans hab) (hc.trans hcd)) B fun s hs y =>
          hM ((le_min (ha.trans hab) (hc.trans hcd)).trans hs.1.le) (hRnot hs) y
      rw [max_sub_min_eq_abs, abs_sub_comm c a] at hL
      rw [max_sub_min_eq_abs, abs_sub_comm d b] at hR
      exact add_le_add (add_le_add hO hL) hR

private theorem endpoint_rpow_le_of_lipschitz {X : Type*} [PseudoEMetricSpace X] {T : ℝ}
    (u : X → Icc (0 : ℝ) T) {A : ℝ≥0} (hu : LipschitzWith A u) (x y : X)
    {α : ℝ} (hα : 0 ≤ α) :
    ENNReal.ofReal |(u x : ℝ) - (u y : ℝ)| ^ α ≤ (A : ℝ≥0∞) ^ α * edist x y ^ α := by
  have h := hu x y
  rw [edist_dist (u x) (u y), Subtype.dist_eq, Real.dist_eq] at h
  exact (ENNReal.rpow_le_rpow h hα).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hα)

/-- On a bounded metric parameter set, Lipschitz endpoints and an
operator difference on the overlap bounded by parameter distance
times the same power envelope give uniformly Hölder closed rows. -/
theorem exists_holderWith_cylindricalKernelRows_varyingWindows_of_power
    {X : Type*} [PseudoMetricSpace X] {T : ℝ}
    (l u : X → Icc (0 : ℝ) T) (hlu : ∀ x, (l x : ℝ) ≤ u x)
    (K : X → ℝ → Torus2 → Y →L[ℝ] Y)
    (F : X → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (A₁ A₂ B D R : ℝ≥0) (hl : LipschitzWith A₁ l) (hu : LipschitzWith A₂ u)
    (hR : ∀ x y : X, edist x y ≤ (R : ℝ≥0∞)) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hF : ∀ x j, (F x j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K x) j (l x) (u x))
    (hK : ∀ x, ∀ s ∈ Ioc (l x : ℝ) (u x : ℝ), ∀ z, ‖K x s z‖ ≤ (B : ℝ) * s ^ (-γ))
    (hD : ∀ x y, ∀ s ∈ Ioc (max (l x : ℝ) (l y : ℝ)) (min (u x : ℝ) (u y : ℝ)),
      ∀ z, ‖K x s z - K y s z‖ ≤ (D : ℝ) * dist x y * s ^ (-γ)) :
    ∃ C : ℝ≥0, ∀ j, HolderWith C ((1 / 2 - γ : ℝ).toNNReal) (fun x => F x j) := by
  let α := 1 / 2 - γ
  let ν := (volume : Measure Torus2) univ
  let v := (ν / ENNReal.ofReal (1 - 2 * γ)) ^ (1 / 2 : ℝ)
  let c := (D : ℝ≥0∞) * v * ENNReal.ofReal T ^ α * (R : ℝ≥0∞) ^ (1 - α) +
    (B : ℝ≥0∞) * v * ((A₁ : ℝ≥0∞) ^ α + (A₂ : ℝ≥0∞) ^ α)
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hα' : 0 ≤ 1 - α := by dsimp [α]; linarith
  have hν : ν ≠ ∞ := measure_ne_top _ _
  have hden : ENNReal.ofReal (1 - 2 * γ) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hv : v ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.div_ne_top hν hden)).ne
  have hfin (A : ℝ≥0) : (A : ℝ≥0∞) ^ α ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg hα ENNReal.coe_ne_top).ne
  have hc : c ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hv)
        (ENNReal.rpow_lt_top_of_nonneg hα ENNReal.ofReal_ne_top).ne)
      (ENNReal.rpow_lt_top_of_nonneg hα' ENNReal.coe_ne_top).ne,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hv)
        (ENNReal.add_ne_top.2 ⟨hfin A₁, hfin A₂⟩)⟩
  refine ⟨c.toNNReal, fun j x y => ?_⟩
  rw [ENNReal.coe_toNNReal hc, Real.coe_toNNReal _ hα]
  have hd : edist x y ≤ edist x y ^ α * (R : ℝ≥0∞) ^ (1 - α) := by
    calc
      edist x y = edist x y ^ α * edist x y ^ (1 - α) := by
        rw [← ENNReal.rpow_add_of_nonneg α (1 - α) hα hα',
          show α + (1 - α) = 1 by ring, ENNReal.rpow_one]
      _ ≤ _ := mul_le_mul_right (ENNReal.rpow_le_rpow (hR x y) hα') _
  have hO : ENNReal.ofReal (min (u x : ℝ) (u y : ℝ) - max (l x : ℝ) (l y : ℝ)) ^ α ≤
      ENNReal.ofReal T ^ α := by
    apply ENNReal.rpow_le_rpow _ hα
    exact ENNReal.ofReal_le_ofReal
      ((sub_le_self _ ((l x).2.1.trans (le_max_left _ _))).trans
        ((min_le_left _ _).trans (u x).2.2))
  have hstep := edist_cylindricalKernelRows_varyingWindows_le_power
    (K x) (K y) j (l x).2.1 (l y).2.1 (hlu x) (hlu y) hγ₀ hγ B (D * nndist x y)
    (F x j : Lp Y 2 (volume : Measure (ℝ × Torus2))) (F y j) (hF x j) (hF y j)
    (hK x) (hK y) (by simpa only [NNReal.coe_mul, coe_nndist] using hD x y)
  have h₁ := endpoint_rpow_le_of_lipschitz l hl x y hα
  have h₂ := endpoint_rpow_le_of_lipschitz u hu x y hα
  calc
    edist (F x j) (F y j) ≤
        ((D : ℝ≥0∞) * edist x y) * v *
          ENNReal.ofReal (min (u x : ℝ) (u y : ℝ) - max (l x : ℝ) (l y : ℝ)) ^ α +
        (B : ℝ≥0∞) * v *
          (ENNReal.ofReal |(l x : ℝ) - (l y : ℝ)| ^ α +
            ENNReal.ofReal |(u x : ℝ) - (u y : ℝ)| ^ α) := by
      rw [edist_nndist x y, ← ENNReal.coe_mul]
      exact hstep
    _ ≤ ((D : ℝ≥0∞) * (edist x y ^ α * (R : ℝ≥0∞) ^ (1 - α))) * v *
          ENNReal.ofReal T ^ α +
        (B : ℝ≥0∞) * v *
          ((A₁ : ℝ≥0∞) ^ α * edist x y ^ α + (A₂ : ℝ≥0∞) ^ α * edist x y ^ α) :=
      add_le_add (mul_le_mul' (mul_le_mul_left (mul_le_mul_right hd _) _) hO)
        (mul_le_mul_right (add_le_add h₁ h₂) _)
    _ = _ := by
      change _ = ((D : ℝ≥0∞) * v * ENNReal.ofReal T ^ α * (R : ℝ≥0∞) ^ (1 - α) +
        (B : ℝ≥0∞) * v * ((A₁ : ℝ≥0∞) ^ α + (A₂ : ℝ≥0∞) ^ α)) * edist x y ^ α
      rw [add_mul, ← add_mul, mul_assoc ((B : ℝ≥0∞) * v)]
      congr 1
      ac_rfl

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure P]

/-- Absolute moments of a vector integral increment tested by a scalar
continuous linear functional are the Gaussian moments at the norm of
the actual difference of tested deterministic rows. -/
theorem IsCylindricalWiener.integral_norm_pow_sub_tested_cylindricalVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W)
    (F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) (L : Y →L[ℝ] ℝ) (k : ℕ) :
    (∫ ω, ‖L (hW.cylindricalVectorIntegral F ω) - L (hW.cylindricalVectorIntegral G ω)‖ ^ k ∂P) =
      (∫ x : ℝ, ‖x‖ ^ k ∂ProbabilityTheory.gaussianReal 0 1) *
        ‖cylindricalVectorTest F L - cylindricalVectorTest G L‖ ^ k := by
  calc
    _ = ∫ ω, ‖hW.cylindricalIntegration (cylindricalVectorTest F L) ω -
        hW.cylindricalIntegration (cylindricalVectorTest G L) ω‖ ^ k ∂P := by
      apply integral_congr_ae
      filter_upwards [hW.ae_apply_cylindricalVectorIntegral F L,
        hW.ae_apply_cylindricalVectorIntegral G L] with ω hf hg
      rw [hf, hg]
    _ = _ := hW.integral_norm_pow_sub_cylindricalIntegration _ _ k

theorem IsCylindricalWiener.exists_powerWindowIntegrationRows
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W)
    (K : ℝ → Torus2 → Y →L[ℝ] Y) {l t : ℝ≥0} (hlt : l ≤ t)
    (hSmooth : KernelSmoothOnPositiveTails K t)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2) (B : ℝ≥0)
    (hB : ∀ s ∈ Ioc (0 : ℝ) (t : ℝ), ∀ z, ‖K s z‖ ≤ (B : ℝ) * s ^ (-γ)) :
    ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn K j l t) ∧
      (0 < l → hW.cylindricalVectorIntegral F =ᵐ[P] fun ω => noisePathIntegral (W ω) K l t) ∧
      (l = 0 → 0 < t → ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) K r t)
        (𝓝[>] (0 : ℝ)) (𝓝 (hW.cylindricalVectorIntegral F ω))) ∧
      (t = 0 → hW.cylindricalVectorIntegral F =ᵐ[P] 0) := by
  by_cases ht : 0 < t
  · let hF (j : Fin (Module.finrank ℝ Y)) :=
      memLp_cylindricalKernelInitialRow_of_power ht hSmooth j hγ₀ hγ B hB
    let F (j : Fin (Module.finrank ℝ Y)) := cylindricalKernelTruncatedInput ht hSmooth (hF j) l
    refine ⟨F, fun j => coe_cylindricalKernelTruncationLp (hF j) l.coe_nonneg, ?_, ?_, ?_⟩
    · intro hl
      have hr : (l : ℝ) ∈ Ioc (0 : ℝ) (t : ℝ) :=
        ⟨NNReal.coe_lt_coe.2 hl, NNReal.coe_le_coe.2 hlt⟩
      let e := stdOrthonormalBasis ℝ Y
      have hj (j : Fin (Module.finrank ℝ Y)) :=
        hW.ae_inner_noisePathIntegral_eq_truncatedInput ht hSmooth (hF j) hr
      filter_upwards [ae_all_iff.2 hj] with ω hω
      calc
        hW.cylindricalVectorIntegral F ω =
            ∑ j, inner ℝ (e j) (noisePathIntegral (W ω) K l t) • e j := by
          exact Finset.sum_congr rfl fun j _ => congrArg (fun s : ℝ => s • e j) (hω j).symm
        _ = _ := e.sum_repr' _
    · intro hl ht'
      subst l
      obtain ⟨V, _, _, hfixed, hzero, hsim⟩ :=
        hW.exists_continuous_lowerCutoff_noisePathIntegral_of_power ht' hSmooth hγ₀ hγ B hB
      let r₀ : Icc (0 : ℝ) (t : ℝ) := ⟨0, le_rfl, t.coe_nonneg⟩
      filter_upwards [hsim, hzero, hfixed r₀] with ω hω hz hf
      have hlim := hω.2
      change Tendsto (fun r => noisePathIntegral (W ω) K r t)
        (𝓝[>] (0 : ℝ)) (𝓝 (hW.cylindricalVectorIntegral F ω))
      have he : hW.cylindricalKernelInitialVectorIntegral ht' hSmooth hF ω =
          hW.cylindricalVectorIntegral F ω := hz.symm.trans hf
      rw [← he]
      exact hlim
    · intro h
      exact (ht.ne' h).elim
  · have ht₀ : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    have hl₀ : l = 0 := le_antisymm (hlt.trans ht₀.le) bot_le
    subst t
    subst l
    refine ⟨fun _ => 0, fun j => ?_, fun h => (lt_irrefl _ h).elim,
      fun _ h => (lt_irrefl _ h).elim, fun _ => ?_⟩
    · simpa only [Submodule.coe_zero, NNReal.coe_zero, cylindricalKernelRowOn, Ioc_self,
        preimage_empty, indicator_empty, Pi.zero_def] using (Lp.coeFn_zero (E := Y) (p := 2)
          (μ := (volume : Measure (ℝ × Torus2))))
    · filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω
      simp only [IsCylindricalWiener.cylindricalVectorIntegral, map_zero, hω, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero]

/-- On a real parameter interval, the joint power-envelope estimate
gives a measurable continuous version for both moving cutoffs.
At each fixed parameter with zero lower cutoff and positive terminal
time, its value is the full right limit of the frozen integrals. -/
theorem IsCylindricalWiener.exists_continuous_varyingWindows_noisePathIntegral_of_power
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W)
    {a b : ℝ} (hab : a ≤ b) {T : ℝ≥0}
    (l u : Icc a b → Icc (0 : ℝ) (T : ℝ)) (hlu : ∀ x, (l x : ℝ) ≤ u x)
    (K : Icc a b → ℝ → Torus2 → Y →L[ℝ] Y)
    (A₁ A₂ B D : ℝ≥0) (hl : LipschitzWith A₁ l) (hu : LipschitzWith A₂ u)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hSmooth : ∀ x, KernelSmoothOnPositiveTails (K x) ⟨u x, (u x).2.1⟩)
    (hB : ∀ x, ∀ s ∈ Ioc (0 : ℝ) (u x : ℝ), ∀ z, ‖K x s z‖ ≤ (B : ℝ) * s ^ (-γ))
    (hD : ∀ x y, ∀ s ∈ Ioc (max (l x : ℝ) (l y : ℝ)) (min (u x : ℝ) (u y : ℝ)),
      ∀ z, ‖K x s z - K y s z‖ ≤ (D : ℝ) * dist x y * s ^ (-γ)) :
    ∃ V : Icc a b × Ω → Y, Measurable V ∧
      (∀ ω, Continuous (fun x => V (x, ω))) ∧
      (∀ x, 0 < (l x : ℝ) →
        (fun ω => V (x, ω)) =ᵐ[P] fun ω => noisePathIntegral (W ω) (K x) (l x) (u x)) ∧
      (∀ x, (l x : ℝ) = 0 → 0 < (u x : ℝ) →
        ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) (K x) r (u x))
          (𝓝[>] (0 : ℝ)) (𝓝 (V (x, ω)))) ∧
      (∀ x, (u x : ℝ) = 0 → (fun ω => V (x, ω)) =ᵐ[P] 0) := by
  let l' (x : Icc a b) : ℝ≥0 := ⟨l x, (l x).2.1⟩
  let u' (x : Icc a b) : ℝ≥0 := ⟨u x, (u x).2.1⟩
  have hrows (x : Icc a b) :=
    hW.exists_powerWindowIntegrationRows (K x) (l := l' x) (t := u' x)
      (NNReal.coe_le_coe.1 (hlu x)) (hSmooth x) hγ₀ hγ B (hB x)
  choose F hF hPos hInit hZero using hrows
  have hDiam (x y : Icc a b) : edist x y ≤ ((b - a).toNNReal : ℝ≥0∞) := by
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal
      (abs_le.2 ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩)
  obtain ⟨C, hc⟩ := exists_holderWith_cylindricalKernelRows_varyingWindows_of_power
    l u hlu K F A₁ A₂ B D (b - a).toNNReal hl hu hDiam hγ₀ hγ hF
    (fun x s hs => hB x s ⟨(l x).2.1.trans_lt hs.1, hs.2⟩) hD
  let α := (1 / 2 - γ : ℝ).toNNReal
  have hα : 0 < α := Real.toNNReal_pos.2 (by linarith)
  obtain ⟨V, hm, hcont, hV⟩ := hW.exists_continuous_modification_cylindricalVectorIntegral
    hab F (fun _ => C) (fun _ => α) (fun _ => hα) hc
  refine ⟨V, hm, hcont, ?_, ?_, ?_⟩
  · intro x hx
    exact (hV x).trans (hPos x (NNReal.coe_lt_coe.1 hx))
  · intro x hx ht
    have h := hInit x (NNReal.eq hx) (NNReal.coe_lt_coe.1 ht)
    filter_upwards [h, hV x] with ω hs he
    rwa [he]
  · intro x hx
    exact (hV x).trans (hZero x (NNReal.eq hx))

end YangMillsGlobal
