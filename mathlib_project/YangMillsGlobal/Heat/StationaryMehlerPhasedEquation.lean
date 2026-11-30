/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerPhased
import Mathlib.Tactic.Module

/-!
# Real vector equation for the phased stationary Mehler kernel

Realification of each spectral mode transfers the scalar magnetic heat equation to the
arbitrary-pole vector kernel. The rotation and quadratic terms act through the same
skew operator as in the kernel construction.
-/

public section

open scoped Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E}
  (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v))

/-- ∂_θ for F-valued functions (`planeAngular` with a normed target). -/
@[expose] noncomputable def planeAngularV {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin 2 → ℝ) → F) (x : Fin 2 → ℝ) : F :=
  deriv (fun r : ℝ => f (x + r • planeRot x)) 0

/-- Λ_u(c) = Re c • u − Im c • J u. -/
@[expose] noncomputable def modeCLM (u : OneFormVal E) : ℂ →L[ℝ] OneFormVal E :=
  Complex.reCLM.smulRight u - Complex.imCLM.smulRight (blockJ u)

@[expose] noncomputable def modeL (u : OneFormVal E) (κ : ℝ) : ℂ →L[ℝ] OneFormVal E :=
  κ • modeCLM u

omit [FiniteDimensional ℝ E] in
theorem modeCLM_apply [FiniteDimensional ℝ E] (u : OneFormVal E) (c : ℂ) :
    modeCLM u c = c.re • u - c.im • blockJ u := by
  simp only [modeCLM, sub_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply]

theorem modeCLM_ofReal_mul (u : OneFormVal E) (r : ℝ) (c : ℂ) :
    modeCLM u ((r : ℂ) * c) = r • modeCLM u c := by
  simp only [modeCLM_apply, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  module

section ModeAlgebra

variable {T : E →ₗ[ℝ] E}

theorem rotBlock_modeCLM {u : OneFormVal E} {ν : ℝ} (hu : rotBlock T u = ν • u) (c : ℂ) :
    rotBlock T (modeCLM u c) = ν • modeCLM u c := by
  have hJ : rotBlock T (blockJ u) = ν • blockJ u := by
    rw [rotBlock_blockJ, hu, blockJ_smul]
  have h := map_sub (rotBlockLin T) (c.re • u) (c.im • blockJ u)
  simp only [rotBlockLin_apply] at h
  rw [modeCLM_apply, h, rotBlock_smul, rotBlock_smul, hu, hJ]
  module

theorem diagBlock_sq_modeCLM {u : OneFormVal E} {ν : ℝ} (hu : rotBlock T u = ν • u) (c : ℂ) :
    diagBlock (T ∘ₗ T) (modeCLM u c) = (-(ν ^ 2)) • modeCLM u c :=
  diagBlock_sq_of_rotBlock_eq (rotBlock_modeCLM hu c)

/-- diag X · Λ(c) = ν Λ(i c): the real form of X acting as iν on the conjugate pair. -/
theorem diagBlock_modeCLM {u : OneFormVal E} {ν : ℝ} (hu : rotBlock T u = ν • u) (c : ℂ) :
    diagBlock T (modeCLM u c) = ν • modeCLM u (Complex.I * c) := by
  have hJ : rotBlock T (blockJ u) = ν • blockJ u := by
    rw [rotBlock_blockJ, hu, blockJ_smul]
  have h1 := diagBlock_eq_neg_smul_blockJ hu
  have h2 := diagBlock_eq_neg_smul_blockJ hJ
  rw [blockJ_blockJ] at h2
  have hs := map_sub (diagBlockLin T) (c.re • u) (c.im • blockJ u)
  simp only [diagBlockLin_apply] at hs
  rw [modeCLM_apply, hs, diagBlock_smul, diagBlock_smul, h1, h2, modeCLM_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add]
  module

end ModeAlgebra

/-! ### Spatial operators commute with Λ -/

private theorem planeSingle_eq_smul' (j : Fin 2) (r : ℝ) :
    (Pi.single j r : Fin 2 → ℝ) = r • Pi.single j 1 := by
  ext i
  by_cases h : i = j <;> simp [h]

theorem differentiableAt_mehlerPhase_single (lam s0 : ℝ) (y : Fin 2 → ℝ) (t : ℝ)
    (x : Fin 2 → ℝ) (j : Fin 2) :
    DifferentiableAt ℝ (fun r : ℝ => mehlerPhase lam s0 y t (x + Pi.single j r)) 0 := by
  have hfun : (fun r : ℝ => mehlerPhase lam s0 y t (x + Pi.single j r)) =
      fun r : ℝ => mehlerPhase lam s0 y t (x + r • Pi.single j 1) :=
    funext fun r => by rw [planeSingle_eq_smul' j r]
  rw [hfun]
  exact (hasDerivAt_mehlerPhase_line lam s0 y t x _).differentiableAt

theorem differentiableAt_planePartialC_mehlerPhase_single (lam s0 : ℝ) (y : Fin 2 → ℝ) (t : ℝ)
    (x : Fin 2 → ℝ) (j : Fin 2) :
    DifferentiableAt ℝ
      (fun r : ℝ => planePartialC j (mehlerPhase lam s0 y t) (x + Pi.single j r)) 0 := by
  have hfun : (fun r : ℝ => planePartialC j (mehlerPhase lam s0 y t) (x + Pi.single j r)) =
      fun r : ℝ => mehlerGrad lam s0 y t (x + r • Pi.single j 1) (Pi.single j 1) *
        mehlerPhase lam s0 y t (x + r • Pi.single j 1) :=
    funext fun r => by rw [planePartialC_mehlerPhase, planeSingle_eq_smul' j r]
  rw [hfun]
  exact ((hasDerivAt_mehlerGrad_line lam s0 y t x (Pi.single j 1) (Pi.single j 1)).mul
    (hasDerivAt_mehlerPhase_line lam s0 y t x (Pi.single j 1))).differentiableAt

section SumCLM

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*}

theorem planePartialV_sum_clm (S : Finset ι) (L : ι → ℂ →L[ℝ] G)
    (g : ι → (Fin 2 → ℝ) → ℂ) (j : Fin 2) (x : Fin 2 → ℝ)
    (hg : ∀ i ∈ S, DifferentiableAt ℝ (fun r : ℝ => g i (x + Pi.single j r)) 0) :
    planePartialV j (fun z => ∑ i ∈ S, L i (g i z)) x =
      ∑ i ∈ S, L i (planePartialC j (g i) x) :=
  (HasDerivAt.fun_sum fun i hi =>
    (L i).hasFDerivAt.comp_hasDerivAt 0 (hg i hi).hasDerivAt).deriv

theorem planeAngularV_sum_clm (S : Finset ι) (L : ι → ℂ →L[ℝ] G)
    (g : ι → (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ)
    (hg : ∀ i ∈ S, DifferentiableAt ℝ (fun r : ℝ => g i (x + r • planeRot x)) 0) :
    planeAngularV (fun z => ∑ i ∈ S, L i (g i z)) x =
      ∑ i ∈ S, L i (planeAngular (g i) x) :=
  (HasDerivAt.fun_sum fun i hi =>
    (L i).hasFDerivAt.comp_hasDerivAt 0 (hg i hi).hasDerivAt).deriv

theorem planeLapV_sum_clm_mehlerPhase (S : Finset ι) (L : ι → ℂ →L[ℝ] G) (lam : ι → ℝ)
    (s : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    planeLapV (fun z => ∑ i ∈ S, L i (mehlerPhase (lam i) s y t z)) x =
      ∑ i ∈ S, L i (planeLapC (mehlerPhase (lam i) s y t) x) := by
  have h1 (j : Fin 2) :
      planePartialV j (fun z => ∑ i ∈ S, L i (mehlerPhase (lam i) s y t z)) =
        fun z => ∑ i ∈ S, L i (planePartialC j (mehlerPhase (lam i) s y t) z) :=
    funext fun z => planePartialV_sum_clm S L (fun i => mehlerPhase (lam i) s y t) j z
      fun i _ => differentiableAt_mehlerPhase_single (lam i) s y t z j
  have hrhs : (∑ i ∈ S, L i (planeLapC (mehlerPhase (lam i) s y t) x)) =
      ∑ j : Fin 2, ∑ i ∈ S,
        L i (planePartialC j (planePartialC j (mehlerPhase (lam i) s y t)) x) := by
    simp only [planeLapC, map_sum]
    exact Finset.sum_comm
  rw [planeLapV, hrhs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1 j]
  exact planePartialV_sum_clm S L (fun i => planePartialC j (mehlerPhase (lam i) s y t)) j x
    fun i _ => differentiableAt_planePartialC_mehlerPhase_single (lam i) s y t x j

theorem planeAngularV_sum_clm_mehlerPhase (S : Finset ι) (L : ι → ℂ →L[ℝ] G) (lam : ι → ℝ)
    (s : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    planeAngularV (fun z => ∑ i ∈ S, L i (mehlerPhase (lam i) s y t z)) x =
      ∑ i ∈ S, L i (planeAngular (mehlerPhase (lam i) s y t) x) :=
  planeAngularV_sum_clm S L (fun i => mehlerPhase (lam i) s y t) x
    fun i _ => (hasDerivAt_mehlerPhase_line (lam i) s y t x (planeRot x)).differentiableAt

end SumCLM

/-! ### Core mode lemma -/

section ModeEquation

variable {T : E →ₗ[ℝ] E}

/-- One real mode of 𝔰^{F,θ}: coefficient `c`, eigenvector `u` of Rot(X) with eigenvalue ν. -/
theorem hasDerivAt_phasedMode {u : OneFormVal E} {ν : ℝ} (hu : rotBlock T u = ν • u) (c : ℝ)
    {s t : ℝ} (hst : s < t) (y x : Fin 2 → ℝ) :
    HasDerivAt
      (fun τ => (c * Real.exp (2 * ν * (τ - s))) • modeCLM u (mehlerPhase ν s y τ x))
      (modeL u (c * Real.exp (2 * ν * (t - s))) (planeLapC (mehlerPhase ν s y t) x)
        + (2 : ℝ) • rotBlock T
            (modeL u (c * Real.exp (2 * ν * (t - s))) (mehlerPhase ν s y t x))
        + (planeSq x / 4) • diagBlock (T ∘ₗ T)
            (modeL u (c * Real.exp (2 * ν * (t - s))) (mehlerPhase ν s y t x))
        + diagBlock T
            (modeL u (c * Real.exp (2 * ν * (t - s)))
              (planeAngular (mehlerPhase ν s y t) x))) t := by
  have he : HasDerivAt (fun τ : ℝ => c * Real.exp (2 * ν * (τ - s)))
      (c * (Real.exp (2 * ν * (t - s)) * (2 * ν * 1))) t :=
    ((((hasDerivAt_id' (x := t)).sub_const s).const_mul (2 * ν)).exp).const_mul c
  have hΛ := (modeCLM u).hasFDerivAt.comp_hasDerivAt t
    (mehlerPhase_hasDerivAt_time ν s y hst x)
  refine (he.smul hΛ).congr_deriv ?_
  have hmul : Complex.I * (ν : ℂ) * planeAngular (mehlerPhase ν s y t) x =
      (ν : ℂ) * (Complex.I * planeAngular (mehlerPhase ν s y t) x) := by ring
  rw [hmul]
  simp only [modeL, smul_apply, Function.comp_apply, map_add, map_sub,
    modeCLM_ofReal_mul, diagBlock_smul, rotBlock_smul]
  rw [rotBlock_modeCLM hu, diagBlock_sq_modeCLM hu, diagBlock_modeCLM hu]
  module

/-- Finite sums of modes (any index type), with spatial operators on the actual sum. -/
theorem hasDerivAt_phasedModeSum {ι : Type*} (S : Finset ι) (u : ι → OneFormVal E)
    (ν c : ι → ℝ) (hu : ∀ i, rotBlock T (u i) = ν i • u i) {s t : ℝ} (hst : s < t)
    (y x : Fin 2 → ℝ) :
    HasDerivAt
      (fun τ => ∑ i ∈ S, (c i * Real.exp (2 * ν i * (τ - s))) •
        modeCLM (u i) (mehlerPhase (ν i) s y τ x))
      (planeLapV (fun z => ∑ i ∈ S,
          modeL (u i) (c i * Real.exp (2 * ν i * (t - s))) (mehlerPhase (ν i) s y t z)) x
        + (2 : ℝ) • rotBlock T (∑ i ∈ S,
          modeL (u i) (c i * Real.exp (2 * ν i * (t - s))) (mehlerPhase (ν i) s y t x))
        + (planeSq x / 4) • diagBlock (T ∘ₗ T) (∑ i ∈ S,
          modeL (u i) (c i * Real.exp (2 * ν i * (t - s))) (mehlerPhase (ν i) s y t x))
        + diagBlock T (planeAngularV (fun z => ∑ i ∈ S,
          modeL (u i) (c i * Real.exp (2 * ν i * (t - s))) (mehlerPhase (ν i) s y t z)) x)) t := by
  refine (HasDerivAt.fun_sum fun i _ => hasDerivAt_phasedMode (hu i) (c i) hst y x).congr_deriv ?_
  rw [planeLapV_sum_clm_mehlerPhase S
      (fun i => modeL (u i) (c i * Real.exp (2 * ν i * (t - s)))) ν s y t x,
    planeAngularV_sum_clm_mehlerPhase S
      (fun i => modeL (u i) (c i * Real.exp (2 * ν i * (t - s)))) ν s y t x,
    rotBlock_sum, diagBlock_sum, diagBlock_sum]
  simp only [Finset.smul_sum, Finset.sum_add_distrib]

end ModeEquation

theorem stationaryMehlerFTheta_apply_mode (s : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ)
    (w : OneFormVal E) :
    stationaryMehlerFTheta T hT s y t x w =
      ∑ i, (inner ℝ (rotEigBasis T hT i) w * Real.exp (2 * rotEigVal T hT i * (t - s))) •
        modeCLM (rotEigBasis T hT i) (mehlerPhase (rotEigVal T hT i) s y t x) := by
  rw [stationaryMehlerFTheta_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [modeCLM_apply, mehlerPhase_re, mehlerPhase_im]
  module

/-- (L5421) the variable-pole real vector equation, s < t, all real X skew. -/
theorem stationaryMehlerFTheta_hasDerivAt_time {s t : ℝ} (hst : s < t) (y x : Fin 2 → ℝ)
    (w : OneFormVal E) :
    HasDerivAt (fun τ => stationaryMehlerFTheta T hT s y τ x w)
      (planeLapV (fun z => stationaryMehlerFTheta T hT s y t z w) x
        + (2 : ℝ) • rotBlock T (stationaryMehlerFTheta T hT s y t x w)
        + (planeSq x / 4) • diagBlock (T ∘ₗ T) (stationaryMehlerFTheta T hT s y t x w)
        + diagBlock T (planeAngularV (fun z => stationaryMehlerFTheta T hT s y t z w) x)) t := by
  have hfun : (fun τ => stationaryMehlerFTheta T hT s y τ x w) = fun τ =>
      ∑ i, (inner ℝ (rotEigBasis T hT i) w * Real.exp (2 * rotEigVal T hT i * (τ - s))) •
        modeCLM (rotEigBasis T hT i) (mehlerPhase (rotEigVal T hT i) s y τ x) :=
    funext fun τ => stationaryMehlerFTheta_apply_mode hT s y τ x w
  have hKt (z : Fin 2 → ℝ) : stationaryMehlerFTheta T hT s y t z w =
      ∑ i, modeL (rotEigBasis T hT i)
        (inner ℝ (rotEigBasis T hT i) w * Real.exp (2 * rotEigVal T hT i * (t - s)))
        (mehlerPhase (rotEigVal T hT i) s y t z) :=
    (stationaryMehlerFTheta_apply_mode hT s y t z w).trans (Finset.sum_congr rfl fun i _ => rfl)
  rw [hfun]
  simp only [hKt]
  exact hasDerivAt_phasedModeSum Finset.univ (rotEigBasis T hT) (rotEigVal T hT)
    (fun i => inner ℝ (rotEigBasis T hT i) w) (fun i => rotBlock_rotEigBasis hT i) hst y x

/-- Time translation: the phased column depends on the source/target times only through `t - s`. -/
theorem stationaryMehlerFTheta_time_translate (s : ℝ) (y : Fin 2 → ℝ) (t : ℝ)
    (x : Fin 2 → ℝ) :
    stationaryMehlerFTheta T hT s y t x = stationaryMehlerFTheta T hT 0 y (t - s) x := by
  simp only [stationaryMehlerFTheta, sub_zero]

/-- Backward source-time equation for the adjoint column: for `s < t`,
`∂_s (𝔰^{F,θ}(s,y;t,x))^† e = -(L_y)(𝔰^{F,θ}(s,·;t,x))^† e`, where `L_y` is the full
stationary phased spatial operator acting on the adjoint field in `y`. -/
theorem adjoint_stationaryMehlerFTheta_hasDerivAt_source {s t : ℝ} (hst : s < t)
    (y x : Fin 2 → ℝ) (e : OneFormVal E) :
    HasDerivAt (fun σ => ContinuousLinearMap.adjoint (stationaryMehlerFTheta T hT σ y t x) e)
      (-(planeLapV (fun z => ContinuousLinearMap.adjoint (stationaryMehlerFTheta T hT s z t x) e) y
        + (2 : ℝ) • rotBlock T (ContinuousLinearMap.adjoint (stationaryMehlerFTheta T hT s y t x) e)
        + (planeSq y / 4) • diagBlock (T ∘ₗ T)
            (ContinuousLinearMap.adjoint (stationaryMehlerFTheta T hT s y t x) e)
        + diagBlock T (planeAngularV
            (fun z => ContinuousLinearMap.adjoint (stationaryMehlerFTheta T hT s z t x) e) y)))
      s := by
  have hf := stationaryMehlerFTheta_hasDerivAt_time hT (s := 0) (t := t - s)
    (sub_pos.2 hst) x y e
  have hc : HasDerivAt (fun σ : ℝ => t - σ) (-1) s := (hasDerivAt_id s).const_sub t
  have hcomp := hf.scomp s hc
  have hfun : (fun σ => ContinuousLinearMap.adjoint (stationaryMehlerFTheta T hT σ y t x) e) =
      (fun τ => stationaryMehlerFTheta T hT 0 x τ y e) ∘ (fun σ : ℝ => t - σ) :=
    funext fun σ => by
      simp only [Function.comp_apply, adjoint_stationaryMehlerFTheta,
        stationaryMehlerFTheta_time_translate hT σ x t y]
  have hfld (z : Fin 2 → ℝ) :
      ContinuousLinearMap.adjoint (stationaryMehlerFTheta T hT s z t x) e =
        stationaryMehlerFTheta T hT 0 x (t - s) z e := by
    rw [adjoint_stationaryMehlerFTheta, stationaryMehlerFTheta_time_translate hT s x t z]
  rw [hfun]
  refine hcomp.congr_deriv ?_
  simp only [hfld, neg_smul, one_smul]

end YangMillsGlobal

end
