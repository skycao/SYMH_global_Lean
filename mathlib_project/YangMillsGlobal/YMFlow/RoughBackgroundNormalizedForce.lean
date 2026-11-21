module

public import YangMillsGlobal.YMFlow.RoughBackground
public import YangMillsGlobal.YMFlow.RoughBackgroundMild
public import YangMillsGlobal.Heat.PositiveTimeEvolution
public import YangMillsGlobal.YMFlow.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

import YangMillsGlobal.Heat.PositiveTimeKernel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! # The normalized force for rough background DeTurck evolution -/

public section

open Set
open scoped ContDiff

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev BackgroundPointJet (𝔤 : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] :=
  OneFormVal 𝔤 × ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤)

private abbrev BackgroundForceParameters (𝔤 : Type*)
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] :=
  (Fin 2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) × (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) ×
    OneFormVal 𝔤 × (Fin 4 → ℝ)

noncomputable local instance backgroundPointDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance backgroundPointDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance backgroundPointEndGroup :
    NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance backgroundPointEndSpace :
    NormedSpace ℝ (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance backgroundDerivativeFieldGroup :
    NormedAddCommGroup C(Torus2, (Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) := inferInstance

noncomputable local instance backgroundDerivativeFieldSpace :
    NormedSpace ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) := inferInstance

noncomputable local instance backgroundJetFieldsGroup :
    NormedAddCommGroup (TorusJetFields (OneFormVal 𝔤)) := inferInstance

noncomputable local instance backgroundJetFieldsSpace :
    NormedSpace ℝ (TorusJetFields (OneFormVal 𝔤)) := inferInstance

private noncomputable def normalizedCovPartial (S : YMHSetting n 𝔤 V)
    (a : BackgroundForceParameters 𝔤) (z : BackgroundPointJet 𝔤) (j i : Fin 2) : 𝔤 :=
  z.2 (Pi.single j 1) i + a.2.2.2 2 • S.bracket (a.2.2.1 j) (z.1 i)

private noncomputable def normalizedBackgroundPolynomial (S : YMHSetting n 𝔤 V)
    (a : BackgroundForceParameters 𝔤) (z : BackgroundPointJet 𝔤) : OneFormVal 𝔤 :=
  a.2.2.2 0 • (∑ j, a.1 j (z.2 (Pi.single j 1))) + a.2.2.2 1 • a.2.1 z.1 +
    WithLp.toLp 2 (fun i => ∑ j,
      ((2 : ℝ) • S.bracket (z.1 j) (normalizedCovPartial S a z j i) -
        S.bracket (z.1 j) (normalizedCovPartial S a z i j) +
        a.2.2.2 3 • S.bracket (z.1 j) (S.bracket (z.1 j) (z.1 i))))

private theorem contDiff_normalizedBackgroundPolynomial (S : YMHSetting n 𝔤 V) :
    ContDiff ℝ 1 (fun q : BackgroundForceParameters 𝔤 × BackgroundPointJet 𝔤 =>
      normalizedBackgroundPolynomial S q.1 q.2) := by
  let P := BackgroundForceParameters 𝔤 × BackgroundPointJet 𝔤
  let component (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hU : ContDiff ℝ 1 (fun q : P => q.2.1) := contDiff_fst.comp contDiff_snd
  have hG : ContDiff ℝ 1 (fun q : P => q.2.2) := contDiff_snd.comp contDiff_snd
  have hGAt (j : Fin 2) : ContDiff ℝ 1 (fun q : P => q.2.2 (Pi.single j (1 : ℝ))) := by
    let e : Fin 2 → ℝ := Pi.single j 1
    let L := ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) e
    change ContDiff ℝ 1 (L ∘ fun q : P => q.2.2)
    exact L.contDiff.comp hG
  have hUAt (i : Fin 2) : ContDiff ℝ 1 (fun q : P => q.2.1 i) :=
    (component i).contDiff.comp hU
  have hA (j : Fin 2) : ContDiff ℝ 1 (fun q : P => q.1.1 j) := by fun_prop
  have hC : ContDiff ℝ 1 (fun q : P => q.1.2.1) := by fun_prop
  have hB (j : Fin 2) : ContDiff ℝ 1 (fun q : P => q.1.2.2.1 j) :=
    (component j).contDiff.comp (by fun_prop)
  have hWeight (k : Fin 4) : ContDiff ℝ 1 (fun q : P => q.1.2.2.2 k) := by fun_prop
  have hBr {f g : P → 𝔤} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
      ContDiff ℝ 1 (fun q => S.bracket (f q) (g q)) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp hf).clm_apply hg
  have hD (j i : Fin 2) :
      ContDiff ℝ 1 (fun q : P => normalizedCovPartial S q.1 q.2 j i) :=
    ((component i).contDiff.comp (hGAt j)).add ((hWeight 2).smul (hBr (hB j) (hUAt i)))
  have hLin₁ : ContDiff ℝ 1 (fun q : P => q.1.2.2.2 0 •
      ∑ j, q.1.1 j (q.2.2 (Pi.single j 1))) := by
    apply (hWeight 0).smul
    apply ContDiff.sum (s := Finset.univ)
    intro j _
    exact (hA j).clm_apply (hGAt j)
  have hLin₀ : ContDiff ℝ 1 (fun q : P => q.1.2.2.2 1 • q.1.2.1 q.2.1) :=
    (hWeight 1).smul (hC.clm_apply hU)
  have hnl (i : Fin 2) : ContDiff ℝ 1 (fun q : P => ∑ j,
      ((2 : ℝ) • S.bracket (q.2.1 j) (normalizedCovPartial S q.1 q.2 j i) -
        S.bracket (q.2.1 j) (normalizedCovPartial S q.1 q.2 i j) +
        q.1.2.2.2 3 • S.bracket (q.2.1 j) (S.bracket (q.2.1 j) (q.2.1 i)))) := by
    apply ContDiff.sum (s := Finset.univ)
    intro j _
    exact (((hBr (hUAt j) (hD j i)).const_smul (2 : ℝ)).sub
      (hBr (hUAt j) (hD i j))).add ((hWeight 3).smul (hBr (hUAt j) (hBr (hUAt j) (hUAt i))))
  have hInsert :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.contDiff.comp (contDiff_pi.mpr hnl)
  exact (hLin₁.add hLin₀).add hInsert

private theorem normalizedBackgroundPolynomial_zero (S : YMHSetting n 𝔤 V)
    (a : BackgroundForceParameters 𝔤) : normalizedBackgroundPolynomial S a 0 = 0 := by
  simp only [normalizedBackgroundPolynomial, normalizedCovPartial, Prod.fst_zero, Prod.snd_zero,
    zero_apply, PiLp.zero_apply, map_zero, smul_zero, zero_add, add_zero, sub_zero,
    Finset.sum_const_zero]
  rfl

private theorem exists_uniform_polynomial_lipschitz {A Z W : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set A} (hK : IsCompact K) {P : A × Z → W} (hP : ContDiff ℝ 1 P) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a ∈ K, ∀ z w : Z, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖P (a, z) - P (a, w)‖ ≤ L * ‖z - w‖ := by
  let B := Metric.closedBall (0 : Z) 1
  have hB : IsCompact B := isCompact_closedBall _ _
  have hD : Continuous (fderiv ℝ P) := (contDiff_one_iff_fderiv.mp hP).2
  obtain ⟨L₀, hL₀⟩ := (hK.prod hB).exists_bound_of_continuousOn hD.continuousOn
  let L := max L₀ 0
  refine ⟨L, le_max_right .., ?_⟩
  intro a ha z w hz hw
  have hz' : (a, z) ∈ ({a} : Set A) ×ˢ B :=
    ⟨mem_singleton _, by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hz⟩
  have hw' : (a, w) ∈ ({a} : Set A) ×ˢ B :=
    ⟨mem_singleton _, by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hw⟩
  have hBound (p : A × Z) (hp : p ∈ ({a} : Set A) ×ˢ B) : ‖fderiv ℝ P p‖ ≤ L := by
    have hp₀ : p.1 = a := hp.1
    exact (hL₀ p ⟨hp₀ ▸ ha, hp.2⟩).trans (le_max_left ..)
  have hConvex : Convex ℝ (({a} : Set A) ×ˢ B) :=
    (convex_singleton a).prod (convex_closedBall _ _)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hP.differentiable (by simp) p) hBound hConvex hw' hz'
  simpa only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
    max_eq_right (norm_nonneg (z - w))] using h

private noncomputable def normalizedBackgroundParameters (S : YMHSetting n 𝔤 V) (γ : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (t : ℝ) (x : Torus2) : BackgroundForceParameters 𝔤 :=
  (fun j => covLapCurvFirstOrder S.bracket.toContinuousBilinearMap (B t) j x,
    covLapCurvZerothOrder S S.bracket.toContinuousBilinearMap (B t) x,
    B t x, ![t ^ γ, t ^ (γ + 1 / 2), t ^ (1 / 2 : ℝ), t ^ (1 / 2 - γ)])

private theorem continuous_normalizedBackgroundParameters (S : YMHSetting n 𝔤 V)
    {γ T : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 2) (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T ×ˢ univ)) :
    Continuous (fun p : Icc (0 : ℝ) T × Torus2 =>
      normalizedBackgroundParameters S γ B p.1 p.2) := by
  let I := Icc (0 : ℝ) T
  let act := S.bracket.toContinuousBilinearMap
  have hDrift (j : Fin 2) : Continuous (fun p : I × Torus2 =>
      covLapCurvFirstOrder act (B p.1) j p.2) :=
    continuous_torusLift_slab (f := fun t x => covLapCurvFirstOrder act (B t) j x)
      (contDiffOn_covLapCurvFirstOrder_lift act hB j).continuousOn
  have hPot : Continuous (fun p : I × Torus2 => covLapCurvZerothOrder S act (B p.1) p.2) := by
    exact continuous_torusLift_slab (f := fun t x => covLapCurvZerothOrder S act (B t) x)
      (contDiffOn_covLapCurvZerothOrder_lift S act (m := 0) hT
        (by simpa only [zero_add] using hB)).continuousOn
  have hParam (d : ℝ) (hd : 0 ≤ d) :
      Continuous (fun p : I × Torus2 => (p.1 : ℝ) ^ d) :=
    (Real.continuous_rpow_const hd).comp (continuous_subtype_val.comp continuous_fst)
  have hWeights : Continuous (fun p : I × Torus2 =>
      ![(p.1 : ℝ) ^ γ, (p.1 : ℝ) ^ (γ + 1 / 2), (p.1 : ℝ) ^ (1 / 2 : ℝ),
        (p.1 : ℝ) ^ (1 / 2 - γ)]) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact hParam γ hγ
    · exact hParam (γ + 1 / 2) (add_nonneg hγ (by norm_num))
    · exact hParam (1 / 2) (by norm_num)
    · exact hParam (1 / 2 - γ) (sub_nonneg.mpr hγ₁)
  exact (continuous_pi hDrift).prodMk
    (hPot.prodMk ((continuous_torusLift_slab hB.continuousOn).prodMk hWeights))

private theorem exists_polynomialTorusField {I A Z₀ Z₁ W : Type*}
    [TopologicalSpace I] [CompactSpace I]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [FiniteDimensional ℝ Z₁]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A₀ : I × Torus2 → A} (hA : Continuous A₀)
    {P : A × (Z₀ × Z₁) → W} (hP : ContDiff ℝ 1 P) (hZero : ∀ p, P (p, 0) = 0) :
    ∃ N : C(I × (C(Torus2, Z₀) × C(Torus2, Z₁)), C(Torus2, W)),
      ∃ L : ℝ, 0 ≤ L ∧
        (∀ t, N (t, 0) = 0) ∧
        (∀ t u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖N (t, u) - N (t, v)‖ ≤ L * ‖u - v‖) ∧
        ∀ t u x, N (t, u) x = P (A₀ (t, x), (u.1 x, u.2 x)) := by
  let Y := C(Torus2, Z₀) × C(Torus2, Z₁)
  let φ (p : I × Y) (x : Torus2) := P (A₀ (p.1, x), (p.2.1 x, p.2.2 x))
  have hφ : Continuous (Function.uncurry φ) := by
    let D := (I × Y) × Torus2
    have h₀ : Continuous (fun r : D => A₀ (r.1.1, r.2)) :=
      hA.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h₁ : Continuous (fun r : D => r.1.2.1 r.2) :=
      continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd)
    have h₂ : Continuous (fun r : D => r.1.2.2 r.2) :=
      continuous_eval.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd)
    exact hP.continuous.comp (h₀.prodMk (h₁.prodMk h₂))
  let N₀ (p : I × Y) : C(Torus2, W) :=
    ⟨φ p, hφ.comp (continuous_const.prodMk continuous_id)⟩
  have hN : Continuous N₀ := ContinuousMap.continuous_of_continuous_uncurry N₀ hφ
  let N : C(I × Y, C(Torus2, W)) := ⟨N₀, hN⟩
  obtain ⟨L, hL, hBound⟩ := exists_uniform_polynomial_lipschitz (isCompact_range hA) hP
  refine ⟨N, L, hL, ?_, ?_, fun _ _ _ => rfl⟩
  · intro t
    apply ContinuousMap.ext
    intro x
    change P (A₀ (t, x), 0) = 0
    exact hZero _
  · intro t u v hu hv
    refine (ContinuousMap.norm_le _ (mul_nonneg hL (norm_nonneg _))).2 fun x => ?_
    let ev (z : Y) : Z₀ × Z₁ := (z.1 x, z.2 x)
    have hev (z : Y) : ‖ev z‖ ≤ ‖z‖ :=
      max_le_max (z.1.norm_coe_le_norm x) (z.2.norm_coe_le_norm x)
    have hsub : ev (u - v) = ev u - ev v := rfl
    have hDiff : ‖ev u - ev v‖ ≤ ‖u - v‖ := by
      rw [← hsub]
      exact hev (u - v)
    change ‖P (A₀ (t, x), ev u) - P (A₀ (t, x), ev v)‖ ≤ _
    exact (hBound _ ⟨(t, x), rfl⟩ _ _ ((hev u).trans hu) ((hev v).trans hv)).trans
      (mul_le_mul_of_nonneg_left hDiff hL)

/-- The first- and zeroth-order terms of the curvature heat operator plus
the quadratic and cubic DeTurck force, in the flat heat mild equation. -/
@[expose] noncomputable def backgroundFlatForcing (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) : OneFormVal 𝔤 :=
  (∑ j, covLapCurvFirstOrder S.bracket.toContinuousBilinearMap B j x
    (torusPartial j u x)) +
    covLapCurvZerothOrder S S.bracket.toContinuousBilinearMap B x (u x) +
    backgroundDeturckForce S B u x

omit [FiniteDimensional ℝ 𝔤] in
private theorem jet_partial_component_eq (J : torusC1Submodule (OneFormVal 𝔤))
    (j i : Fin 2) (x : Torus2) :
    J.1.2 x (Pi.single j 1) i = torusPartial j (fun y => J.1.1 y i) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have h := L.hasFDerivAt.comp y (J.2 y)
  change HasFDerivAt ((fun x => J.1.1 x i) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

private theorem normalizedBackgroundPolynomial_weighted (S : YMHSetting n 𝔤 V)
    {t γ : ℝ} (ht : 0 < t) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (J : torusC1Submodule (OneFormVal 𝔤)) (x : Torus2) :
    let v := roughJetWeight γ t J
    normalizedBackgroundPolynomial S (normalizedBackgroundParameters S γ B t x) (v.1 x, v.2 x) =
      t ^ (2 * γ + 1 / 2) • backgroundFlatForcing S (B t) J.1.1 x := by
  let a := normalizedBackgroundParameters S γ B t x
  let δ := γ + 1 / 2
  let b := 2 * γ + 1 / 2
  let z : BackgroundPointJet 𝔤 := (t ^ γ • J.1.1 x, t ^ δ • J.1.2 x)
  have hz : ((roughJetWeight γ t J).1 x, (roughJetWeight γ t J).2 x) = z := by
    simp only [roughJetWeight, ContinuousMap.smul_apply, z, δ]
  dsimp only
  rw [hz]
  have hPower : t ^ γ * t ^ δ = t ^ b := by
    rw [← Real.rpow_add ht]
    congr 1
    dsimp only [δ, b]
    ring
  have hPower' : t ^ δ * t ^ γ = t ^ b := (mul_comm _ _).trans hPower
  have hHalf : t ^ (1 / 2 : ℝ) * t ^ γ = t ^ δ := by
    rw [← Real.rpow_add ht, add_comm]
  have hCube : t ^ (1 / 2 - γ) * (t ^ γ * (t ^ γ * t ^ γ)) = t ^ b := by
    rw [← Real.rpow_add ht γ γ, ← Real.rpow_add ht γ (γ + γ),
      ← Real.rpow_add ht (1 / 2 - γ) (γ + (γ + γ))]
    congr 1
    dsimp only [b]
    ring
  have hCube' : t ^ (1 / 2 - γ) * (t ^ γ * t ^ γ * t ^ γ) = t ^ b := by
    rw [mul_assoc (t ^ γ) (t ^ γ) (t ^ γ), hCube]
  have hD (j i : Fin 2) : normalizedCovPartial S a z j i =
      t ^ δ • covD S.bracket (B t) j (fun y => J.1.1 y i) x := by
    change (t ^ δ • J.1.2 x) (Pi.single j 1) i +
      t ^ (1 / 2 : ℝ) • S.bracket (B t x j) ((t ^ γ • J.1.1 x) i) = _
    simp only [smul_apply, PiLp.smul_apply, map_smul, smul_smul, hHalf]
    rw [← smul_add, covD, jet_partial_component_eq]
  have hLin₁ : a.2.2.2 0 • (∑ j, a.1 j (z.2 (Pi.single j 1))) =
      t ^ b • ∑ j, covLapCurvFirstOrder S.bracket.toContinuousBilinearMap (B t) j x
        (torusPartial j J.1.1 x) := by
    change t ^ γ • (∑ j, a.1 j ((t ^ δ • J.1.2 x) (Pi.single j 1))) = _
    simp only [smul_apply, map_smul]
    rw [← Finset.smul_sum, smul_smul, hPower]
    simp only [torusPartial_eq_torusC1Submodule_snd]
    rfl
  have hLin₀ : a.2.2.2 1 • a.2.1 z.1 =
      t ^ b • covLapCurvZerothOrder S S.bracket.toContinuousBilinearMap (B t) x (J.1.1 x) := by
    change t ^ δ • a.2.1 (t ^ γ • J.1.1 x) = _
    rw [map_smul, smul_smul, hPower']
    rfl
  have hNL : (WithLp.toLp 2 fun i => ∑ j,
      ((2 : ℝ) • S.bracket (z.1 j) (normalizedCovPartial S a z j i) -
        S.bracket (z.1 j) (normalizedCovPartial S a z i j) +
        a.2.2.2 3 • S.bracket (z.1 j) (S.bracket (z.1 j) (z.1 i)))) =
      t ^ b • backgroundDeturckForce S (B t) J.1.1 x := by
    apply PiLp.ext
    intro i
    have hz₀ (j : Fin 2) : z.1 j = t ^ γ • J.1.1 x j := by
      change (t ^ γ • J.1.1 x) j = _
      rw [PiLp.smul_apply]
    have ha₃ : a.2.2.2 3 = t ^ (1 / 2 - γ) := rfl
    simp only [PiLp.smul_apply, backgroundDeturckForce, hz₀, hD, ha₃,
      map_smul, LinearMap.smul_apply, smul_smul, hPower', hCube', Finset.smul_sum, smul_add,
      smul_sub, mul_comm (2 : ℝ) (t ^ b)]
  change normalizedBackgroundPolynomial S a z = t ^ b • backgroundFlatForcing S (B t) J.1.1 x
  rw [normalizedBackgroundPolynomial, hLin₁, hLin₀, hNL, backgroundFlatForcing, smul_add, smul_add]

/-- The genuine background polynomial has a time-uniform Lipschitz bound
on the unit ball of the weighted first-jet space. Its value at a genuine
weighted jet is the exact flat-coordinate forcing with its source weight. -/
theorem exists_normalizedBackgroundForce (S : YMHSetting n 𝔤 V)
    {γ T : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 2) (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T ×ˢ univ)) :
    ∃ N : C(Icc (0 : ℝ) T × TorusJetFields (OneFormVal 𝔤), C(Torus2, OneFormVal 𝔤)),
      ∃ L : ℝ, 0 ≤ L ∧
        (∀ t, N (t, 0) = 0) ∧
        (∀ t u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖N (t, u) - N (t, v)‖ ≤ L * ‖u - v‖) ∧
        ∀ (t : Icc (0 : ℝ) T), 0 < (t : ℝ) → ∀ (J : torusC1Submodule (OneFormVal 𝔤)) x,
          N (t, roughJetWeight γ t J) x =
            t.val ^ (2 * γ + 1 / 2) • backgroundFlatForcing S (B t) J.1.1 x := by
  let I := Icc (0 : ℝ) T
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hA := continuous_normalizedBackgroundParameters S hγ hγ₁ hT hB
  obtain ⟨N, L, hL, hN₀, hLip, hEq⟩ := exists_polynomialTorusField
    hA (contDiff_normalizedBackgroundPolynomial S) (normalizedBackgroundPolynomial_zero S)
  refine ⟨N, L, hL, hN₀, hLip, ?_⟩
  intro t ht J x
  rw [hEq]
  exact normalizedBackgroundPolynomial_weighted S ht B J x

/-- The flat leading part with the exact lower terms is the covariant
curvature heat operator and DeTurck perturbation force. -/
theorem flatLap_add_backgroundFlatForcing_eq (S : YMHSetting n 𝔤 V)
    {B u : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    flatLap u x + backgroundFlatForcing S B u x =
      covLapCurv S S.bracket B u x + backgroundDeturckForce S B u x := by
  let act := S.bracket.toContinuousBilinearMap
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap = S.bracket := by
    ext X Y
    exact S.bracket.toContinuousBilinearMap_apply X Y
  have h := covLapCurv_eq_sum_torusPartial_add S act hB hu x
  rw [hAct, Finset.sum_add_distrib] at h
  rw [h, flatLap, backgroundFlatForcing]
  abel

/-- On a short initial slab the actual background DeTurck perturbation
has a flat heat mild solution with a compatible spatial first jet and its
little negative Hölder datum as the initial trace. The unweighted forcing
in Duhamel is the exact lower-order forcing of the background equation. -/
theorem exists_backgroundDeturck_roughMild (S : YMHSetting n 𝔤 V)
    {κ T₀ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2)
    (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ 1) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T₀) B) {u₀ : TestDual (OneFormVal 𝔤)}
    (hu₀ : u₀ ∈ negHolderSpace (-κ)) :
    ∃ T : Ioc (0 : ℝ) T₀,
      ∃ U : C(Icc (0 : ℝ) (T : ℝ), TorusJetFields (OneFormVal 𝔤)),
      ∃ f : C(Icc (0 : ℝ) (T : ℝ), C(Torus2, OneFormVal 𝔤)),
      ∃ J : Icc (0 : ℝ) (T : ℝ) → torusC1Submodule (OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤),
        U ⟨0, le_rfl, T.property.1.le⟩ = 0 ∧
        (∀ t : Icc (0 : ℝ) (T : ℝ), U t = roughJetWeight (κ / 2) t (J t)) ∧
        (∀ t : Ioc (0 : ℝ) (T : ℝ), ∀ x : Torus2,
          let qt : Icc (0 : ℝ) (T : ℝ) := ⟨t, t.property.1.le, t.property.2⟩
          ((t : ℝ) ^ (-(κ + 1 / 2)) • f qt) x = backgroundFlatForcing S (B t) (J qt).1.1 x ∧
          (J qt).1.1 x = heatFlow t u₀ x +
            (roughFlatJetDuhamel T.property.1.le (κ + 1 / 2) f t).1.1 x) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ∀ t : Ioc (0 : ℝ) (T : ℝ),
          IsRepresentedBy (W t) (J ⟨t, t.property.1.le, t.property.2⟩).1.1 := by
  have hγ : 0 ≤ κ / 2 := div_nonneg hκ.le (by norm_num)
  have hγ₁ : κ / 2 ≤ 1 / 2 := by linarith only [hκ₁]
  obtain ⟨N, L, hL, hN₀, hLip, hEval⟩ :=
    exists_normalizedBackgroundForce S hγ hγ₁ hT₀ (hB.1.of_le (by simp))
  have hb : κ + 1 / 2 < 1 := by linarith only [hκ₁]
  obtain ⟨T, U, f, J, W, hU₀, _, hU, hEq, hW, hW₀, hRep⟩ :=
    exists_roughFlatMild_of_lipschitz hκ hb hT₀ hT₁ hL hu₀ N hN₀ hLip
  refine ⟨T, U, f, J, W, hU₀, fun t => (hU t).1, ?_, hW, hW₀, hRep⟩
  intro t x
  refine ⟨?_, hEq t x⟩
  let qt : Icc (0 : ℝ) (T : ℝ) := ⟨t, t.property.1.le, t.property.2⟩
  let q₀ : Icc (0 : ℝ) T₀ := ⟨t, t.property.1.le, t.property.2.trans T.property.2⟩
  change ((t : ℝ) ^ (-(κ + 1 / 2)) • f qt) x =
    backgroundFlatForcing S (B t) (J qt).1.1 x
  have hq : f qt = N (q₀, U qt) := (hU qt).2
  rw [ContinuousMap.smul_apply, hq, (hU qt).1, hEval q₀ t.property.1]
  have he : 2 * (κ / 2) + 1 / 2 = κ + 1 / 2 := by ring
  rw [he, smul_smul, ← Real.rpow_add t.property.1, neg_add_cancel, Real.rpow_zero, one_smul]

end YangMillsGlobal

end
