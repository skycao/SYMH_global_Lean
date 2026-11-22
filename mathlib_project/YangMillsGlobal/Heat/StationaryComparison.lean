module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import YangMillsGlobal.Heat.MehlerModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# The stationary curvature Mehler kernel 𝔰_X^F (real spectral form)

Source: `Yang-Mills_Global.tex` Def `YMpert-operators` (L5380–5392), Def `s_B_eq`
(L5403–5408) and the spectral discussion L5430–5460.

Rot(X) is symmetric when X is skew (L5398–5399), so it has an orthonormal eigenbasis
(bᵢ, νᵢ). On an eigenvector, diag(X²) = −νᵢ², because Rot(X)² = −diag(X²). The kernel is
`𝔰_X^F(t, x) = Σᵢ e^{2νᵢ t} 𝔪_{νᵢ}(t, x) ⟨bᵢ, ·⟩ bᵢ`, which is L5456–5460
(`𝔰^F = exp(2t Rot X) 𝔰_X`, acting as `e^{±2λt} 𝔪_λ`, and as `𝔪_0 = p` on ker Rot).
This file proves the positive-time equation (∂_t − Δ − 2 Rot(X) − ¼|x|² X²) 𝔰_X^F = 0 for each
column. The initial trace and the phased operator kernel remain open.
-/

public section

namespace YangMillsGlobal

/-! ## Vector-valued plane derivatives -/

section PlaneV

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- ∂_j on ℝ² for F-valued functions (`planePartial` with a normed target). -/
@[expose] noncomputable def planePartialV (j : Fin 2) (f : (Fin 2 → ℝ) → F) (x : Fin 2 → ℝ) : F :=
  deriv (fun s : ℝ => f (x + Pi.single j s)) 0

/-- Δ on ℝ² for F-valued functions. -/
@[expose] noncomputable def planeLapV (f : (Fin 2 → ℝ) → F) (x : Fin 2 → ℝ) : F :=
  ∑ j : Fin 2, planePartialV j (planePartialV j f) x

theorem planePartialV_planeGaussSum {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (v : ι → F)
    (j : Fin 2) :
    planePartialV j (fun y => ∑ i ∈ S, (a i * Real.exp (-(b i * planeSq y))) • v i) =
      fun x => ∑ i ∈ S, (-(2 * b i * x j) * (a i * Real.exp (-(b i * planeSq x)))) • v i := by
  funext x
  unfold planePartialV
  exact (HasDerivAt.fun_sum fun i _ =>
    (hasDerivAt_planeGauss_line (a i) (b i) x j).smul_const (v i)).deriv

/-- Laplacian bridge: Δ of a finite sum of Gaussian amplitudes times fixed vectors is the
sum of the scalar Laplacians times those vectors. -/
theorem planeLapV_planeGaussSum {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (v : ι → F)
    (x : Fin 2 → ℝ) :
    planeLapV (fun y => ∑ i ∈ S, (a i * Real.exp (-(b i * planeSq y))) • v i) x =
      ∑ i ∈ S, planeLap (fun y => a i * Real.exp (-(b i * planeSq y))) x • v i := by
  have hj (j : Fin 2) :
      planePartialV j (planePartialV j
          (fun y => ∑ i ∈ S, (a i * Real.exp (-(b i * planeSq y))) • v i)) x =
        ∑ i ∈ S, ((4 * b i ^ 2 * x j ^ 2 - 2 * b i) *
          (a i * Real.exp (-(b i * planeSq x)))) • v i := by
    rw [planePartialV_planeGaussSum]
    unfold planePartialV
    exact (HasDerivAt.fun_sum fun i _ =>
      (hasDerivAt_planeGaussPartial_line (a i) (b i) x j).smul_const (v i)).deriv
  simp only [planeLapV, Fin.sum_univ_two, hj, planeLap_planeGauss, ← Finset.sum_add_distrib,
    ← add_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [planeSq]
  ring

end PlaneV

/-! ## Rot(X), diag(X) as linear maps, and the eigenbasis of Rot(X) -/

section Stationary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rot(X) as a linear endomorphism of E² (L5386). -/
@[expose] noncomputable def rotBlockLin (T : E →ₗ[ℝ] E) : OneFormVal E →ₗ[ℝ] OneFormVal E where
  toFun := rotBlock T
  map_add' w z := by
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp <;> abel
  map_smul' c w := by
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp

/-- X acting diagonally on E², as a linear map (L5392). -/
@[expose] noncomputable def diagBlockLin (T : E →ₗ[ℝ] E) : OneFormVal E →ₗ[ℝ] OneFormVal E where
  toFun := diagBlock T
  map_add' w z := by
    refine PiLp.ext fun i => ?_
    simp
  map_smul' c w := by
    refine PiLp.ext fun i => ?_
    simp

@[simp] theorem rotBlockLin_apply (T : E →ₗ[ℝ] E) (w : OneFormVal E) :
    rotBlockLin T w = rotBlock T w := rfl
@[simp] theorem diagBlockLin_apply (T : E →ₗ[ℝ] E) (w : OneFormVal E) :
    diagBlockLin T w = diagBlock T w := rfl

theorem rotBlock_smul (T : E →ₗ[ℝ] E) (c : ℝ) (w : OneFormVal E) :
    rotBlock T (c • w) = c • rotBlock T w := map_smul (rotBlockLin T) c w
theorem diagBlock_smul (T : E →ₗ[ℝ] E) (c : ℝ) (w : OneFormVal E) :
    diagBlock T (c • w) = c • diagBlock T w := map_smul (diagBlockLin T) c w
theorem rotBlock_sum (T : E →ₗ[ℝ] E) {ι : Type*} (S : Finset ι) (f : ι → OneFormVal E) :
    rotBlock T (∑ i ∈ S, f i) = ∑ i ∈ S, rotBlock T (f i) := map_sum (rotBlockLin T) f S
theorem diagBlock_sum (T : E →ₗ[ℝ] E) {ι : Type*} (S : Finset ι) (f : ι → OneFormVal E) :
    diagBlock T (∑ i ∈ S, f i) = ∑ i ∈ S, diagBlock T (f i) := map_sum (diagBlockLin T) f S

/-- On a ν-eigenvector of Rot(X), diag(X²) acts as −ν² (from Rot(X)² = −diag(X²)). -/
theorem diagBlock_sq_of_rotBlock_eq {T : E →ₗ[ℝ] E} {ν : ℝ} {w : OneFormVal E}
    (h : rotBlock T w = ν • w) : diagBlock (T ∘ₗ T) w = (-(ν ^ 2)) • w := by
  have h2 := rotBlock_rotBlock T w
  rw [h, rotBlock_smul, h, smul_smul] at h2
  rw [neg_smul, sq, h2, neg_neg]

/-- Rot(X) is symmetric when X is skew (L5398–5399). -/
theorem isSymmetric_rotBlockLin {T : E →ₗ[ℝ] E}
    (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v)) : (rotBlockLin T).IsSymmetric :=
  fun w z => inner_rotBlock_of_skew hT w z

variable [FiniteDimensional ℝ E]

/-- An orthonormal eigenbasis of Rot(X) on E² (L5444–5455, real spectral theorem). -/
@[expose] noncomputable def rotEigBasis (T : E →ₗ[ℝ] E)
    (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v)) :
    OrthonormalBasis (Fin (Module.finrank ℝ (OneFormVal E))) ℝ (OneFormVal E) :=
  (isSymmetric_rotBlockLin hT).eigenvectorBasis rfl

/-- The matching real eigenvalues of Rot(X). -/
@[expose] noncomputable def rotEigVal (T : E →ₗ[ℝ] E)
    (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v)) :
    Fin (Module.finrank ℝ (OneFormVal E)) → ℝ :=
  (isSymmetric_rotBlockLin hT).eigenvalues rfl

variable {T : E →ₗ[ℝ] E} (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v))

theorem rotBlock_rotEigBasis (i : Fin (Module.finrank ℝ (OneFormVal E))) :
    rotBlock T (rotEigBasis T hT i) = rotEigVal T hT i • rotEigBasis T hT i := by
  have h := (isSymmetric_rotBlockLin hT).apply_eigenvectorBasis rfl i
  simpa only [rotEigBasis, rotEigVal, rotBlockLin_apply, RCLike.ofReal_real_eq_id, id_eq] using h

theorem rotBlock_smul_rotEigBasis (i : Fin (Module.finrank ℝ (OneFormVal E))) (c : ℝ) :
    rotBlock T (c • rotEigBasis T hT i) = rotEigVal T hT i • (c • rotEigBasis T hT i) := by
  rw [rotBlock_smul, rotBlock_rotEigBasis, smul_comm]

/-! ## The kernel 𝔰_X^F -/

/-- Spectral formula for the candidate for 𝔰_X^F (L5456–5460). The sum is
Σᵢ e^{2νᵢt} 𝔪_{νᵢ}(t, x) ⟨bᵢ, ·⟩ bᵢ ∈ End(E²), where (bᵢ, νᵢ) is the
eigen-decomposition of Rot(X). -/
@[expose] noncomputable def stationaryMehlerF (T : E →ₗ[ℝ] E)
    (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v)) (t : ℝ) (x : Fin 2 → ℝ) :
    OneFormVal E →L[ℝ] OneFormVal E :=
  ∑ i, (Real.exp (2 * rotEigVal T hT i * t) * mehlerKernel (rotEigVal T hT i) t x) •
    (innerSL ℝ (rotEigBasis T hT i)).smulRight (rotEigBasis T hT i)

theorem stationaryMehlerF_apply (t : ℝ) (x : Fin 2 → ℝ) (w : OneFormVal E) :
    stationaryMehlerF T hT t x w =
      ∑ i, (Real.exp (2 * rotEigVal T hT i * t) * mehlerKernel (rotEigVal T hT i) t x) •
        (inner ℝ (rotEigBasis T hT i) w • rotEigBasis T hT i) := by
  simp only [stationaryMehlerF, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- Eigenvector action: on the νᵢ-eigenvector bᵢ of Rot(X), 𝔰_X^F acts as e^{2νᵢt} 𝔪_{νᵢ}
(L5456–5460; for νᵢ = 0 this is the heat kernel, `mehlerKernel_zero`). -/
theorem stationaryMehlerF_rotEigBasis (t : ℝ) (x : Fin 2 → ℝ)
    (i : Fin (Module.finrank ℝ (OneFormVal E))) :
    stationaryMehlerF T hT t x (rotEigBasis T hT i) =
      (Real.exp (2 * rotEigVal T hT i * t) * mehlerKernel (rotEigVal T hT i) t x) •
        rotEigBasis T hT i := by
  have hon := orthonormal_iff_ite.mp (rotEigBasis T hT).orthonormal
  rw [stationaryMehlerF_apply, Finset.sum_eq_single i]
  · rw [hon, ite_eq_left rfl, one_smul]
  · intro j _ hji
    rw [hon, ite_eq_right hji, zero_smul, smul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ## Time evolution -/

omit [FiniteDimensional ℝ E] in
/-- One spectral mode: for u with Rot(X)u = νu and t > 0,
∂_t (e^{2νt} 𝔪_ν(t, x) u) = e^{2νt} Δ𝔪_ν u + 2 Rot(X)(·) + ¼|x|² X²(·). -/
theorem hasDerivAt_stationaryMehler_mode {ν : ℝ} {u : OneFormVal E}
    (hu : rotBlock T u = ν • u) {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℝ) :
    HasDerivAt (fun s => (Real.exp (2 * ν * s) * mehlerKernel ν s x) • u)
      ((Real.exp (2 * ν * t) * planeLap (mehlerKernel ν t) x) • u
        + (2 : ℝ) • rotBlock T ((Real.exp (2 * ν * t) * mehlerKernel ν t x) • u)
        + (planeSq x / 4) • diagBlock (T ∘ₗ T)
            ((Real.exp (2 * ν * t) * mehlerKernel ν t x) • u)) t := by
  have he : HasDerivAt (fun s => Real.exp (2 * ν * s)) (Real.exp (2 * ν * t) * (2 * ν * 1)) t :=
    ((hasDerivAt_id' (x := t)).const_mul (2 * ν)).exp
  refine ((he.mul (mehlerKernel_hasDerivAt_time ν ht x)).smul_const u).congr_deriv ?_
  rw [rotBlock_smul, hu, diagBlock_smul, diagBlock_sq_of_rotBlock_eq hu]
  simp only [smul_smul, ← add_smul]
  congr 1
  ring

/-- Spectral intermediate Laplacian: Σᵢ e^{2νᵢt} (Δ𝔪_{νᵢ})(t, x) ⟨bᵢ, w⟩ bᵢ. -/
@[expose] noncomputable def stationaryMehlerLapSum (T : E →ₗ[ℝ] E)
    (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v)) (t : ℝ) (x : Fin 2 → ℝ)
    (w : OneFormVal E) : OneFormVal E :=
  ∑ i, (Real.exp (2 * rotEigVal T hT i * t) * planeLap (mehlerKernel (rotEigVal T hT i) t) x) •
    (inner ℝ (rotEigBasis T hT i) w • rotEigBasis T hT i)

/-- (∂_t − 𝓛_X^F) 𝔰_X^F = 0 for t > 0, with Δ written as the spectral sum of scalar
Laplacians. -/
theorem stationaryMehlerF_hasDerivAt_spectral {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℝ)
    (w : OneFormVal E) :
    HasDerivAt (fun s => stationaryMehlerF T hT s x w)
      (stationaryMehlerLapSum T hT t x w
        + (2 : ℝ) • rotBlock T (stationaryMehlerF T hT t x w)
        + (planeSq x / 4) • diagBlock (T ∘ₗ T) (stationaryMehlerF T hT t x w)) t := by
  simp only [stationaryMehlerF_apply]
  refine (HasDerivAt.fun_sum fun i _ =>
    hasDerivAt_stationaryMehler_mode (rotBlock_smul_rotEigBasis hT i _) ht x).congr_deriv ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, rotBlock_sum, diagBlock_sum,
    Finset.smul_sum, Finset.smul_sum, stationaryMehlerLapSum]

/-- Bridge: the spectral sum is the actual vector-valued Laplacian of the column. -/
theorem planeLapV_stationaryMehlerF (t : ℝ) (x : Fin 2 → ℝ) (w : OneFormVal E) :
    planeLapV (fun y => stationaryMehlerF T hT t y w) x = stationaryMehlerLapSum T hT t x w := by
  have hcol : (fun y => stationaryMehlerF T hT t y w) = fun y =>
      ∑ i, ((Real.exp (2 * rotEigVal T hT i * t) * mehlerAmp (rotEigVal T hT i) t) *
          Real.exp (-(mehlerRate (rotEigVal T hT i) t * planeSq y))) •
        (inner ℝ (rotEigBasis T hT i) w • rotEigBasis T hT i) := by
    funext y
    simp only [stationaryMehlerF_apply, mehlerKernel, mul_assoc]
  rw [hcol]
  refine (planeLapV_planeGaussSum Finset.univ
    (fun i => Real.exp (2 * rotEigVal T hT i * t) * mehlerAmp (rotEigVal T hT i) t)
    (fun i => mehlerRate (rotEigVal T hT i) t)
    (fun i => inner ℝ (rotEigBasis T hT i) w • rotEigBasis T hT i) x).trans ?_
  unfold stationaryMehlerLapSum
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hm : planeLap (mehlerKernel (rotEigVal T hT i) t) x =
      planeLap (fun y => mehlerAmp (rotEigVal T hT i) t *
        Real.exp (-(mehlerRate (rotEigVal T hT i) t * planeSq y))) x := rfl
  rw [hm, planeLap_planeGauss, planeLap_planeGauss]
  ring

/-- (∂_t − Δ − 2 Rot(X) − ¼|x|² X²) 𝔰_X^F = 0 on each column for t > 0, with the actual
vector-valued Laplacian (L5405–5408, L5456–5460). -/
theorem stationaryMehlerF_hasDerivAt_time {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℝ)
    (w : OneFormVal E) :
    HasDerivAt (fun s => stationaryMehlerF T hT s x w)
      (planeLapV (fun y => stationaryMehlerF T hT t y w) x
        + (2 : ℝ) • rotBlock T (stationaryMehlerF T hT t x w)
        + (planeSq x / 4) • diagBlock (T ∘ₗ T) (stationaryMehlerF T hT t x w)) t := by
  rw [planeLapV_stationaryMehlerF]
  exact stationaryMehlerF_hasDerivAt_spectral hT ht x w

end Stationary

end YangMillsGlobal

end
