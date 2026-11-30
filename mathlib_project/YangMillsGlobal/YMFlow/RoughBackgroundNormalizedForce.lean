/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.DeTurck.MildLocal
public import YangMillsGlobal.YMFlow.RoughBackground
public import YangMillsGlobal.YMFlow.RoughBackgroundMild
public import YangMillsGlobal.Heat.PositiveTimeEvolution
public import YangMillsGlobal.YMFlow.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Heat.PositiveTimeKernel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import YangMillsGlobal.YMFlow.AdmissibleTimeScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normalized force and uniform positive-time restart for rough backgrounds -/

public section

section

open Set
open scoped ContDiff

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev BackgroundPointJet (𝔤 : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] :=
  OneFormVal 𝔤 × ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤)

/-- The drift, potential, background value, and time weights of the pointwise force. -/
abbrev BackgroundForceParameters (𝔤 : Type*)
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

private theorem contDiff_normalizedBackgroundPolynomial (S : YMHSetting n 𝔤 V)
    {m : ℕ∞ω} :
    ContDiff ℝ m (fun q : BackgroundForceParameters 𝔤 × BackgroundPointJet 𝔤 =>
      normalizedBackgroundPolynomial S q.1 q.2) := by
  let P := BackgroundForceParameters 𝔤 × BackgroundPointJet 𝔤
  let component (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hU : ContDiff ℝ m (fun q : P => q.2.1) := contDiff_fst.comp contDiff_snd
  have hG : ContDiff ℝ m (fun q : P => q.2.2) := contDiff_snd.comp contDiff_snd
  have hGAt (j : Fin 2) : ContDiff ℝ m (fun q : P => q.2.2 (Pi.single j (1 : ℝ))) := by
    let e : Fin 2 → ℝ := Pi.single j 1
    let L := ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) e
    change ContDiff ℝ m (L ∘ fun q : P => q.2.2)
    exact L.contDiff.comp hG
  have hUAt (i : Fin 2) : ContDiff ℝ m (fun q : P => q.2.1 i) :=
    (component i).contDiff.comp hU
  have hA (j : Fin 2) : ContDiff ℝ m (fun q : P => q.1.1 j) := by fun_prop
  have hC : ContDiff ℝ m (fun q : P => q.1.2.1) := by fun_prop
  have hB (j : Fin 2) : ContDiff ℝ m (fun q : P => q.1.2.2.1 j) :=
    (component j).contDiff.comp (by fun_prop)
  have hWeight (k : Fin 4) : ContDiff ℝ m (fun q : P => q.1.2.2.2 k) := by fun_prop
  have hBr {f g : P → 𝔤} (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
      ContDiff ℝ m (fun q => S.bracket (f q) (g q)) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp hf).clm_apply hg
  have hD (j i : Fin 2) :
      ContDiff ℝ m (fun q : P => normalizedCovPartial S q.1 q.2 j i) :=
    ((component i).contDiff.comp (hGAt j)).add ((hWeight 2).smul (hBr (hB j) (hUAt i)))
  have hLin₁ : ContDiff ℝ m (fun q : P => q.1.2.2.2 0 •
      ∑ j, q.1.1 j (q.2.2 (Pi.single j 1))) := by
    apply (hWeight 0).smul
    apply ContDiff.sum (s := Finset.univ)
    intro j _
    exact (hA j).clm_apply (hGAt j)
  have hLin₀ : ContDiff ℝ m (fun q : P => q.1.2.2.2 1 • q.1.2.1 q.2.1) :=
    (hWeight 1).smul (hC.clm_apply hU)
  have hnl (i : Fin 2) : ContDiff ℝ m (fun q : P => ∑ j,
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
    {K : Set A} (hK : IsCompact K) {P : A × Z → W} (hP : ContDiff ℝ 1 P) (R : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ a ∈ K, ∀ z w : Z, ‖z‖ ≤ R → ‖w‖ ≤ R →
      ‖P (a, z) - P (a, w)‖ ≤ L * ‖z - w‖ := by
  let B := Metric.closedBall (0 : Z) R
  have hB : IsCompact B := isCompact_closedBall _ _
  have hD : Continuous (fderiv ℝ P) := (contDiff_one_iff_fderiv.mp hP).2
  obtain ⟨L₀, hL₀⟩ := (hK.prod hB).exists_bound_of_continuousOn hD.continuousOn
  let L := max L₀ 1
  refine ⟨L, zero_lt_one.trans_le (le_max_right ..), ?_⟩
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

/-- The actual background force parameters at time `t`, with every time weight one. -/
private noncomputable def unitBackgroundParameters (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (t : ℝ) (x : Torus2) : BackgroundForceParameters 𝔤 :=
  normalizedBackgroundParameters S 0 (fun _ : ℝ => B t) 1 x

private theorem continuous_unitBackgroundParameters (S : YMHSetting n 𝔤 V)
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T ×ˢ univ)) :
    Continuous (fun p : Icc (0 : ℝ) T × Torus2 => unitBackgroundParameters S B p.1 p.2) := by
  let I := Icc (0 : ℝ) T
  let act := S.bracket.toContinuousBilinearMap
  have hDrift (j : Fin 2) : Continuous (fun p : I × Torus2 =>
      covLapCurvFirstOrder act (B p.1) j p.2) :=
    continuous_torusLift_slab (f := fun t x => covLapCurvFirstOrder act (B t) j x)
      (contDiffOn_covLapCurvFirstOrder_lift act hB j).continuousOn
  have hPot : Continuous (fun p : I × Torus2 => covLapCurvZerothOrder S act (B p.1) p.2) :=
    continuous_torusLift_slab (f := fun t x => covLapCurvZerothOrder S act (B t) x)
      (contDiffOn_covLapCurvZerothOrder_lift S act (m := 0) hT
        (by simpa only [zero_add] using hB)).continuousOn
  exact (continuous_pi hDrift).prodMk
    (hPot.prodMk ((continuous_torusLift_slab hB.continuousOn).prodMk continuous_const))

private theorem exists_polynomialTorusField_of_lipschitz {I A Z₀ Z₁ W : Type*}
    [TopologicalSpace I] [TopologicalSpace A]
    [NormedAddCommGroup Z₀] [NormedAddCommGroup Z₁] [NormedAddCommGroup W]
    {A₀ : I × Torus2 → A} (hA : Continuous A₀) {K : Set A} (hAK : ∀ p, A₀ p ∈ K)
    {P : A × (Z₀ × Z₁) → W} (hP : Continuous P) (hZero : ∀ p, P (p, 0) = 0)
    {R L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ a ∈ K, ∀ z w : Z₀ × Z₁, ‖z‖ ≤ R → ‖w‖ ≤ R →
      ‖P (a, z) - P (a, w)‖ ≤ L * ‖z - w‖) :
    ∃ N : C(I × (C(Torus2, Z₀) × C(Torus2, Z₁)), C(Torus2, W)),
      (∀ t, N (t, 0) = 0) ∧
      (∀ t u v, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖N (t, u) - N (t, v)‖ ≤ L * ‖u - v‖) ∧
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
    exact hP.comp (h₀.prodMk (h₁.prodMk h₂))
  let N₀ (p : I × Y) : C(Torus2, W) :=
    ⟨φ p, hφ.comp (continuous_const.prodMk continuous_id)⟩
  have hN : Continuous N₀ := ContinuousMap.continuous_of_continuous_uncurry N₀ hφ
  let N : C(I × Y, C(Torus2, W)) := ⟨N₀, hN⟩
  refine ⟨N, ?_, ?_, fun _ _ _ => rfl⟩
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
    exact (hLip _ (hAK (t, x)) _ _ ((hev u).trans hu) ((hev v).trans hv)).trans
      (mul_le_mul_of_nonneg_left hDiff hL)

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
  obtain ⟨L, hL, hBound⟩ := exists_uniform_polynomial_lipschitz (isCompact_range hA) hP 1
  obtain ⟨N, hN₀, hLip, hEq⟩ := exists_polynomialTorusField_of_lipschitz hA
    (fun p => mem_range_self (f := A₀) p) hP.continuous hZero hL.le hBound
  exact ⟨N, L, hL.le, hN₀, hLip, hEq⟩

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

/-- The flat background force is a smooth pointwise function of the background
parameters and the value and differential of the perturbation. -/
theorem exists_smooth_backgroundFlatForcing_factorization (S : YMHSetting n 𝔤 V)
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc 0 T ×ˢ univ)) :
    ∃ (bg : ℝ → Torus2 → BackgroundForceParameters 𝔤)
      (Ψ : BackgroundForceParameters 𝔤 ×
        (OneFormVal 𝔤 × ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤)) → OneFormVal 𝔤),
      ContDiff ℝ ∞ Ψ ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => bg q.1 (torusProj q.2))
        (Icc 0 T ×ˢ univ) ∧
      ∀ t (J : torusC1Submodule (OneFormVal 𝔤)) x,
        Ψ (bg t x, (J.1.1 x, J.1.2 x)) = backgroundFlatForcing S (B t) J.1.1 x := by
  refine ⟨unitBackgroundParameters S B, fun a => normalizedBackgroundPolynomial S a.1 a.2,
    contDiff_normalizedBackgroundPolynomial S, ?_, ?_⟩
  · let act := S.bracket.toContinuousBilinearMap
    have hDrift (j : Fin 2) := contDiffOn_covLapCurvFirstOrder_lift act hB j
    have hPot : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) =>
        covLapCurvZerothOrder S act (B q.1) (torusProj q.2)) (Icc 0 T ×ˢ univ) := by
      apply contDiffOn_infty.mpr
      intro k
      exact contDiffOn_covLapCurvZerothOrder_lift S act hT
        (by simpa only [Nat.cast_succ] using contDiffOn_infty.mp hB (k + 1))
    have hWeights : ContDiffOn ℝ ∞ (fun _ : ℝ × (Fin 2 → ℝ) =>
        (![1, 1, 1, 1] : Fin 4 → ℝ)) (Icc 0 T ×ˢ univ) := contDiffOn_const
    simpa only [unitBackgroundParameters, normalizedBackgroundParameters, Real.one_rpow] using
      (contDiffOn_pi.mpr hDrift).prodMk (hPot.prodMk (hB.prodMk hWeights))
  · intro t J x
    have h := normalizedBackgroundPolynomial_weighted S (t := 1) (γ := 0) one_pos
      (fun _ => B t) J x
    simpa only [unitBackgroundParameters, roughJetWeight, ContinuousMap.smul_apply,
      Real.one_rpow, one_smul] using h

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

/-- For each radius `R`, one constant `L > 0` serves every window
`[t₁, t₁ + τ] ⊆ [0, T₀]`, closed at both ends; `t₁ = 0`, `τ = 0` and
`t₁ + τ = T₀` are all allowed. On each window there is a jointly continuous
field on `[0, τ] × C¹` that vanishes at the zero jet and is `L`-Lipschitz on the
radius-`R` ball of the unweighted first-jet space. At every `s ∈ [0, τ]`,
`s = 0` included, it equals the actual lower-order background forcing at time
`t₁ + s`. -/
theorem exists_backgroundFlatForcing_restartFamily (S : YMHSetting n 𝔤 V) {T₀ : ℝ}
    (hT₀ : 0 < T₀) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T₀ ×ˢ univ)) (R : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {t₁ τ : ℝ}, 0 ≤ t₁ → t₁ + τ ≤ T₀ →
      ∃ N : C(Icc (0 : ℝ) τ × torusC1Submodule (OneFormVal 𝔤), C(Torus2, OneFormVal 𝔤)),
        (∀ s, N (s, 0) = 0) ∧
        (∀ s u v, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖N (s, u) - N (s, v)‖ ≤ L * ‖u - v‖) ∧
        ∀ (s : Icc (0 : ℝ) τ) (J : torusC1Submodule (OneFormVal 𝔤)) x,
          N (s, J) x = backgroundFlatForcing S (B (t₁ + s)) J.1.1 x := by
  let : CompactSpace (Icc (0 : ℝ) T₀) := isCompact_iff_compactSpace.mp isCompact_Icc
  let β : Icc (0 : ℝ) T₀ × Torus2 → BackgroundForceParameters 𝔤 :=
    fun p => unitBackgroundParameters S B p.1 p.2
  have hβ : Continuous β := continuous_unitBackgroundParameters S hT₀ hB
  obtain ⟨L, hL, hBound⟩ := exists_uniform_polynomial_lipschitz (isCompact_range hβ)
    (contDiff_normalizedBackgroundPolynomial S) R
  refine ⟨L, hL, ?_⟩
  intro t₁ τ ht₁ hτ
  let shift : Icc (0 : ℝ) τ → Icc (0 : ℝ) T₀ := fun s =>
    ⟨t₁ + s, add_nonneg ht₁ s.2.1, by linarith [s.2.2]⟩
  have hShift : Continuous shift :=
    (continuous_const.add continuous_subtype_val).subtype_mk _
  let A₀ : Icc (0 : ℝ) τ × Torus2 → BackgroundForceParameters 𝔤 :=
    fun p => β (shift p.1, p.2)
  have hA : Continuous A₀ := hβ.comp ((hShift.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨N₁, hN₀, hLip, hEq⟩ := exists_polynomialTorusField_of_lipschitz hA
    (fun p => mem_range_self (f := β) (shift p.1, p.2))
    (contDiff_normalizedBackgroundPolynomial S (m := 1)).continuous
    (normalizedBackgroundPolynomial_zero S) hL.le hBound
  let N : C(Icc (0 : ℝ) τ × torusC1Submodule (OneFormVal 𝔤), C(Torus2, OneFormVal 𝔤)) :=
    ⟨fun p => N₁ (p.1, p.2.1),
      N₁.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  refine ⟨N, fun s => hN₀ s, fun s u v hu hv => hLip s u.1 v.1 hu hv, ?_⟩
  intro s J x
  have hw := normalizedBackgroundPolynomial_weighted S (t := 1) (γ := 0) one_pos
    (fun _ => B (t₁ + s)) J x
  simp only [roughJetWeight, Real.one_rpow, one_smul] at hw
  exact (hEq s J.1 x).trans hw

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

section

namespace YangMillsGlobal

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance restartJetSpace :
    NormedSpace ℝ (torusC1Submodule E) :=
  instNormedSpaceTorusC1
noncomputable local instance restartInputSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, C(Torus2, E)) := inferInstance
noncomputable local instance restartOutputSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, torusC1Submodule E) := inferInstance

/-- The first-jet Duhamel operator for a restart with C¹ data.
Its gradient has the same unweighted continuity at the initial time as its value. -/
theorem exists_flatJetDuhamelC1CLM :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ 1 →
      ∃ Q : C(Icc (0 : ℝ) T, C(Torus2, E)) →L[ℝ] C(Icc (0 : ℝ) T, torusC1Submodule E),
        ‖Q‖ ≤ C * T ^ (1 / 2 : ℝ) ∧ ∀ f t, Q f t = roughFlatJetDuhamel hT 0 f t := by
  obtain ⟨A, hA, hK⟩ := exists_norm_flatHeatSmoothing_le E
  obtain ⟨C, hC, hVol⟩ := exists_norm_volterraIntegral_le
    (a := 1 / 2) (b := 0) (by norm_num) (by norm_num)
  have hA' : 0 ≤ 1 + A := by positivity
  refine ⟨(1 + A) * C, mul_nonneg hA' hC, ?_⟩
  intro T hT hT₁
  let I := Icc (0 : ℝ) T
  let X := C(I, C(Torus2, E))
  let F (f : X) (q : ℝ × ℝ) :=
    flatHeatSmoothing E (q.1 - q.2) (IccExtend hT f q.2)
  have hF (f : X) : ContinuousOn (F f) {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T} := by
    apply ContinuousOn.clm_apply
    · exact (continuousOn_flatHeatSmoothing E).comp
        (continuous_fst.sub continuous_snd).continuousOn (fun q hq => sub_pos.mpr hq.2.1)
    · exact ((f.continuous.Icc_extend' (h := hT)).comp continuous_snd).continuousOn
  have hK₁ {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
      ‖flatHeatSmoothing E r‖ ≤ (1 + A) * r ^ (-(1 / 2 : ℝ)) := by
    have hrp : 1 ≤ r ^ (-(1 / 2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr₁ (by norm_num)
    calc
      _ ≤ 1 + A * r ^ (-(1 : ℝ) / 2) := hK r hr
      _ ≤ _ := by rw [neg_div]; linarith
  have hBound (f : X) (t s : ℝ) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
      ‖F f (t, s)‖ ≤ ((1 + A) * ‖f‖) *
        (s ^ (-(0 : ℝ)) * (t - s) ^ (-(1 / 2 : ℝ))) := by
    have hK' := hK₁ (sub_pos.mpr hst) ((sub_le_self t hs.le).trans (ht.trans hT₁))
    have hI : ‖IccExtend hT f s‖ ≤ ‖f‖ := f.norm_coe_le_norm _
    calc
      _ ≤ ‖flatHeatSmoothing E (t - s)‖ * ‖IccExtend hT f s‖ :=
        (flatHeatSmoothing E (t - s)).le_opNorm _
      _ ≤ ((1 + A) * (t - s) ^ (-(1 / 2 : ℝ))) * ‖f‖ :=
        mul_le_mul hK' hI (norm_nonneg _) (by positivity)
      _ = _ := by simp only [neg_zero, Real.rpow_zero, one_mul]; ring
  let R (f : X) (t : ℝ) := ∫ s in 0..t, F f (t, s)
  have hR_eq (f : X) (t : ℝ) : R f t = roughFlatJetDuhamel hT 0 f t := by
    simp only [R, F, roughFlatJetDuhamel, neg_zero, Real.rpow_zero, one_smul]
  have hR_cont (f : X) : ContinuousOn (R f) I := by
    have h := continuousOn_weightedVolterraIntegral_of_norm_le
      (a := 1 / 2) (b := 0) (c := 0) (by norm_num) (by norm_num) (by norm_num)
      (mul_nonneg hA' (norm_nonneg f)) (hF f) (hBound f)
    refine h.congr fun t ht => ?_
    rcases ht.1.eq_or_lt with he | hp
    · have : t = 0 := he.symm
      simp [R, this]
    · simp [R, hp]
  have hR_bound (f : X) (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s => F f (t, s)) volume 0 t ∧
        ‖R f t‖ ≤ ((1 + A) * C * T ^ (1 / 2 : ℝ)) * ‖f‖ := by
    rcases ht.1.eq_or_lt with hzero | hpos
    · have ht' : t = 0 := hzero.symm
      subst t
      refine ⟨IntervalIntegrable.refl, ?_⟩
      have hz : R f 0 = 0 := intervalIntegral.integral_same
      calc
        ‖R f 0‖ = 0 := congrArg (fun u : torusC1Submodule E => ‖u‖) hz |>.trans
          (norm_zero : ‖(0 : torusC1Submodule E)‖ = 0)
        _ ≤ _ := mul_nonneg (mul_nonneg (mul_nonneg hA' hC) (Real.rpow_nonneg hT _))
          (norm_nonneg _)
    have hF' : ContinuousOn (fun s => F f (t, s)) (Ioo (0 : ℝ) t) :=
      (hF f).comp (continuousOn_const.prodMk continuousOn_id)
        (show MapsTo (fun s : ℝ => (t, s)) (Ioo (0 : ℝ) t)
          {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T} from
          fun s hs => ⟨hs.1, hs.2, ht.2⟩)
    obtain ⟨hInt, hn⟩ := hVol hpos hF' (fun s hs => hBound f t s hs.1 hs.2 ht.2)
    refine ⟨hInt, hn.trans ?_⟩
    rw [show (1 : ℝ) - 1 / 2 - 0 = 1 / 2 by norm_num]
    have hpower := Real.rpow_le_rpow hpos.le ht.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc
      _ ≤ ((1 + A) * ‖f‖) * C * T ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hpower (by positivity)
      _ = _ := by ring
  let L : X →ₗ[ℝ] C(I, torusC1Submodule E) :=
    { toFun := fun f => ⟨fun t => R f t, (hR_cont f).domRestrict⟩
      map_add' := by
        intro f g
        apply ContinuousMap.ext
        intro t
        change R (f + g) t = R f t + R g t
        have he : (fun s => F (f + g) (t, s)) = fun s => F f (t, s) + F g (t, s) := by
          funext s
          change flatHeatSmoothing E (t - s)
            (f (projIcc 0 T hT s) + g (projIcc 0 T hT s)) = _
          rw [map_add]
          rfl
        unfold R
        rw [he, intervalIntegral.integral_add (hR_bound f t t.2).1 (hR_bound g t t.2).1]
      map_smul' := by
        intro a f
        apply ContinuousMap.ext
        intro t
        change R (a • f) t = a • R f t
        have he : (fun s => F (a • f) (t, s)) = fun s => a • F f (t, s) := by
          funext s
          change flatHeatSmoothing E (t - s) (a • f (projIcc 0 T hT s)) = _
          rw [map_smul]
          rfl
        let P := a • ContinuousLinearMap.id ℝ (torusC1Submodule E)
        have hS := P.intervalIntegral_comp_comm (hR_bound f t t.2).1
        change (∫ s in 0..(t : ℝ), a • F f (t, s)) = a • ∫ s in 0..(t : ℝ), F f (t, s) at hS
        unfold R
        rw [he, hS] }
  have hL : ∀ f, ‖L f‖ ≤ (((1 + A) * C) * T ^ (1 / 2 : ℝ)) * ‖f‖ := fun f =>
    (ContinuousMap.norm_le _ (by positivity)).2 fun t => (hR_bound f t t.2).2
  let Q := L.mkContinuous (((1 + A) * C) * T ^ (1 / 2 : ℝ)) hL
  refine ⟨Q, L.mkContinuous_norm_le (by positivity) hL, fun f t => ?_⟩
  exact hR_eq f t

end YangMillsGlobal

end

section

namespace YangMillsGlobal

open Set
open scoped ContDiff

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance restartContractionDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance restartContractionDerivativeSpace :
    NormedSpace ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) := inferInstance

noncomputable local instance restartContractionJetFieldsSpace :
    NormedSpace ℝ (TorusJetFields (OneFormVal 𝔤)) := inferInstance

noncomputable local instance restartContractionJetGroup :
    NormedAddCommGroup (torusC1Submodule (OneFormVal 𝔤)) := inferInstance
noncomputable local instance restartContractionJetSpace :
    NormedSpace ℝ (torusC1Submodule (OneFormVal 𝔤)) := instNormedSpaceTorusC1
noncomputable local instance restartContractionValueSpace :
    NormedSpace ℝ C(Torus2, OneFormVal 𝔤) := inferInstance
noncomputable local instance restartContractionInputSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)) := inferInstance
noncomputable local instance restartContractionOutputSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)) := inferInstance

/-- On windows of one uniform length, the actual shifted mild equation has a
solution from each first jet in the prescribed ball. -/
theorem exists_backgroundFlatMild_restart (S : YMHSetting n 𝔤 V) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T₀ ×ˢ univ)) (M : ℝ) (hM : 0 ≤ M) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ ∀ {t₁ τ : ℝ} (_ht₁ : 0 ≤ t₁) (hτ : 0 ≤ τ),
      τ ≤ τ₀ → t₁ + τ ≤ T₀ →
      ∀ J₀ : torusC1Submodule (OneFormVal 𝔤), ‖J₀‖ ≤ M →
      ∃ u : C(Icc (0 : ℝ) τ, torusC1Submodule (OneFormVal 𝔤)),
      ∃ f : C(Icc (0 : ℝ) τ, C(Torus2, OneFormVal 𝔤)),
        ‖u‖ ≤ M + 1 / 2 ∧
        (∀ s x, f s x = backgroundFlatForcing S (B (t₁ + s)) (u s).1.1 x) ∧
        (∀ s, u s = flatHeatC1 (s : ℝ) J₀ + roughFlatJetDuhamel hτ 0 f s) ∧
        ∀ (v : C(Icc (0 : ℝ) τ, torusC1Submodule (OneFormVal 𝔤)))
          (g : C(Icc (0 : ℝ) τ, C(Torus2, OneFormVal 𝔤))), ‖v‖ ≤ M + 1 →
          (∀ s x, g s x = backgroundFlatForcing S (B (t₁ + s)) (v s).1.1 x) →
          (∀ s, v s = flatHeatC1 (s : ℝ) J₀ + roughFlatJetDuhamel hτ 0 g s) → v = u := by
  obtain ⟨C, hC, hQ⟩ := exists_flatJetDuhamelC1CLM (E := OneFormVal 𝔤)
  obtain ⟨L, hL, hN⟩ := exists_backgroundFlatForcing_restartFamily S hT₀ hB (M + 1)
  have hR : 0 ≤ M + 1 := by linarith
  let K := C * L * (M + 1)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC hL.le) hR
  have hden : 0 < 2 * (K + 1) := by positivity
  let ε := 1 / (2 * (K + 1))
  have hε : 0 < ε := one_div_pos.mpr hden
  have hε₁ : ε ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have hε₂ : ε ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
  refine ⟨ε ^ 2, sq_pos_of_pos hε, hε₂, ?_⟩
  intro t₁ τ ht₁ hτ hτ₀ hend J₀ hJ
  obtain ⟨Q, hQnorm, hQeval⟩ := hQ hτ (hτ₀.trans hε₂)
  obtain ⟨N, hzero, hLip, hNeval⟩ := hN ht₁ hend
  have hp : τ ^ (1 / 2 : ℝ) ≤ ε := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hτ₀).trans_eq (Real.sqrt_sq hε.le)
  have hQR : ‖Q‖ * L * (M + 1) ≤ 1 / 2 := by
    calc
      _ ≤ C * τ ^ (1 / 2 : ℝ) * L * (M + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQnorm hL.le) hR
      _ ≤ C * ε * L * (M + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC) hL.le) hR
      _ = K * ε := by dsimp only [K]; ring
      _ = K / (2 * (K + 1)) := by simp only [ε, div_eq_mul_inv, one_mul]
      _ ≤ _ := (div_le_iff₀ hden).2 (by linarith)
  let a := freeHeatPath τ J₀
  have ha : ‖a‖ ≤ M := (norm_freeHeatPath_le τ J₀).trans hJ
  have hBall : ‖a‖ + (‖Q‖ * L) * (M + 1) ≤ M + 1 := by linarith
  have hSmall : ‖Q‖ * L < 1 := by
    have h := le_mul_of_one_le_right (mul_nonneg (ContinuousLinearMap.opNorm_nonneg Q) hL.le)
      (show 1 ≤ M + 1 by linarith)
    exact (h.trans hQR).trans_lt (by norm_num)
  have hComplete : CompleteSpace (torusC1Submodule (OneFormVal 𝔤)) :=
    instCompleteSpaceTorusC1Submodule _
  obtain ⟨u, ⟨hu, hueq⟩, hUni⟩ :=
    @existsUnique_slabMildPath_of_lipschitz (C(Torus2, OneFormVal 𝔤))
      (torusC1Submodule (OneFormVal 𝔤)) _ restartContractionValueSpace
      restartContractionJetGroup restartContractionJetSpace hComplete τ (M + 1) L
      hR hL.le Q a N hzero hLip hBall hSmall
  let f := N.comp ((ContinuousMap.id _).prodMk u)
  have hFnorm : ‖f‖ ≤ L * (M + 1) := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hL.le hR)).2
    intro s
    have hs := (u.norm_coe_le_norm s).trans hu
    have hZero : ‖(0 : torusC1Submodule (OneFormVal 𝔤))‖ = 0 := norm_zero
    have h := hLip s (u s) 0 hs (hZero.le.trans hR)
    rw [hzero, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hs hL.le)
  have heq : u = a + Q f := hueq
  have hQf : ‖Q f‖ ≤ ‖Q‖ * ‖f‖ := ContinuousLinearMap.le_opNorm Q f
  have hQ₀ : 0 ≤ ‖Q‖ := ContinuousLinearMap.opNorm_nonneg Q
  have hQf' : ‖Q f‖ ≤ 1 / 2 := by
    calc
      _ ≤ ‖Q‖ * ‖f‖ := hQf
      _ ≤ ‖Q‖ * (L * (M + 1)) := mul_le_mul_of_nonneg_left hFnorm hQ₀
      _ = (‖Q‖ * L) * (M + 1) := (mul_assoc _ _ _).symm
      _ ≤ _ := hQR
  have hu' : ‖u‖ ≤ M + 1 / 2 := by
    rw [heq]
    exact (norm_add_le a (Q f)).trans (add_le_add ha hQf')
  refine ⟨u, f, hu', fun s x => hNeval s (u s) x, ?_, ?_⟩
  · intro s
    have h := congrArg (fun p : C(Icc (0 : ℝ) τ, torusC1Submodule (OneFormVal 𝔤)) => p s) heq
    change u s = a s + Q f s at h
    simpa only [a, freeHeatPath_apply, hQeval] using h
  · intro v g hv hg hMild
    have hgEq : g = N.comp ((ContinuousMap.id _).prodMk v) := by
      apply ContinuousMap.ext
      intro s
      apply ContinuousMap.ext
      intro x
      exact (hg s x).trans (hNeval s (v s) x).symm
    have hvEq : v = a + Q g := by
      apply ContinuousMap.ext
      intro s
      change v s = a s + Q g s
      simpa only [a, freeHeatPath_apply, hQeval] using hMild s
    have hCompose := congrArg
      (fun p : C(Icc (0 : ℝ) τ, C(Torus2, OneFormVal 𝔤)) => a + Q p) hgEq
    exact hUni v ⟨hv, hvEq.trans hCompose⟩

end YangMillsGlobal

end

end
