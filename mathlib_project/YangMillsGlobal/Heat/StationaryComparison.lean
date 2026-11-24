module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import YangMillsGlobal.Heat.MehlerModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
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

/-! ## Gaussian operator bound -/

theorem norm_sq_orthonormalBasis_sum {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F) (a : ι → ℝ) :
    ‖∑ i, a i • b i‖ ^ 2 = ∑ i, a i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum a a Finset.univ]
  simp only [conj_trivial, sq]

/-- ‖Σᵢ cᵢ ⟨bᵢ, w⟩ bᵢ‖ ≤ M ‖w‖ when |cᵢ| ≤ M (Parseval). -/
theorem norm_spectral_apply_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F) (c : ι → ℝ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ i, |c i| ≤ M) (w : F) :
    ‖∑ i, c i • (inner ℝ (b i) w • b i)‖ ≤ M * ‖w‖ := by
  have hw : ‖w‖ ^ 2 = ∑ i, inner ℝ (b i) w ^ 2 := by
    conv_lhs => rw [← b.sum_repr' w]
    exact norm_sq_orthonormalBasis_sum b _
  have key : ‖∑ i, c i • (inner ℝ (b i) w • b i)‖ ^ 2 ≤ (M * ‖w‖) ^ 2 := by
    simp only [smul_smul]
    rw [norm_sq_orthonormalBasis_sum, mul_pow, hw, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_pow]
    have hci : c i ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (c i), sq_abs (c i), hM i]
    exact mul_le_mul_of_nonneg_right hci (sq_nonneg _)
  nlinarith [norm_nonneg (∑ i, c i • (inner ℝ (b i) w • b i)), mul_nonneg hM0 (norm_nonneg w)]

section StationaryOperatorNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E →ₗ[ℝ] E} (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v))

omit [FiniteDimensional ℝ E] in
theorem norm_sq_rotBlock_le {T : E →ₗ[ℝ] E} {K : ℝ} (hK : ∀ u : E, ‖T u‖ ≤ K * ‖u‖)
    (w : OneFormVal E) : ‖rotBlock T w‖ ^ 2 ≤ K ^ 2 * ‖w‖ ^ 2 := by
  have hsq : ∀ u : E, ‖T u‖ ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2 := fun u => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hK u) 2
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two,
    rotBlock_apply_zero, rotBlock_apply_one, norm_neg]
  linarith [hsq (w 0), hsq (w 1)]

/-- Every eigenvalue of Rot(X) is bounded by any operator bound K of X. -/
theorem abs_rotEigVal_le {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ u : E, ‖T u‖ ≤ K * ‖u‖)
    (i : Fin (Module.finrank ℝ (OneFormVal E))) : |rotEigVal T hT i| ≤ K := by
  have h1 : ‖rotEigBasis T hT i‖ = 1 := (rotEigBasis T hT).orthonormal.1 i
  have h2 := norm_sq_rotBlock_le hK (rotEigBasis T hT i)
  rw [rotBlock_rotEigBasis hT i] at h2
  simp only [norm_smul, h1, mul_one, one_pow, Real.norm_eq_abs] at h2
  nlinarith [abs_nonneg (rotEigVal T hT i)]

/-- Real stationary form of (L5464): ‖𝔰_X^F(t, x) w‖ ≤ e^{2Kt} p(t, x) ‖w‖. -/
theorem norm_stationaryMehlerF_apply_le {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℝ)
    (w : OneFormVal E) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ u : E, ‖T u‖ ≤ K * ‖u‖) :
    ‖stationaryMehlerF T hT t x w‖ ≤ Real.exp (2 * K * t) * mehlerKernel 0 t x * ‖w‖ := by
  rw [stationaryMehlerF_apply]
  refine norm_spectral_apply_le (rotEigBasis T hT) _
    (mul_pos (Real.exp_pos _) (mehlerKernel_pos 0 ht x)).le (fun i => ?_) w
  refine (abs_exp_mul_mehlerKernel_le _ ht x).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (mehlerKernel_pos 0 ht x).le)
  exact mul_le_mul_of_nonneg_right (by linarith [abs_rotEigVal_le hT hK0 hK i]) ht.le

/-- Operator-norm form, with K = ‖X‖_op. -/
theorem norm_stationaryMehlerF_le {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℝ) :
    ‖stationaryMehlerF T hT t x‖ ≤
      Real.exp (2 * ‖LinearMap.toContinuousLinearMap T‖ * t) * mehlerKernel 0 t x :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_pos (Real.exp_pos _) (mehlerKernel_pos 0 ht x)).le
    fun w => norm_stationaryMehlerF_apply_le hT ht x w (norm_nonneg _)
      fun u => (LinearMap.toContinuousLinearMap T).le_opNorm u

end StationaryOperatorNorm

/-- Upper bound on the Gaussian rate for λ > 0: λ coth(λt)/4 ≤ (1 + λt)/(4t). -/
theorem mehlerRate_le_of_pos {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    mehlerRate lam t ≤ (1 + lam * t) / (4 * t) := by
  have hz : 0 < lam * t := mul_pos hlam ht
  have hzs := mehler_self_le_sinh hz.le
  have hs : 0 < Real.sinh (lam * t) := hz.trans_le hzs
  have hc : Real.cosh (lam * t) = Real.sinh (lam * t) + Real.exp (-(lam * t)) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have he : Real.exp (-(lam * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he' : lam * t * Real.exp (-(lam * t)) ≤ lam * t :=
    (mul_le_mul_of_nonneg_left he hz.le).trans_eq (mul_one _)
  rw [mehlerRate_of_ne hlam.ne', div_le_div_iff₀ (mul_pos four_pos hs) (mul_pos four_pos ht), hc]
  nlinarith [he', hzs]

/-- Upper bound on the Gaussian rate, all real λ: λ coth(λt)/4 ≤ (1 + |λ|t)/(4t). -/
theorem mehlerRate_le (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    mehlerRate lam t ≤ (1 + |lam| * t) / (4 * t) := by
  rcases lt_trichotomy lam 0 with h | rfl | h
  · rw [← mehlerRate_neg lam t, abs_of_neg h]
    exact mehlerRate_le_of_pos (neg_pos.2 h) ht
  · rw [mehlerRate_zero, abs_zero, zero_mul, add_zero]
  · rw [abs_of_pos h]
    exact mehlerRate_le_of_pos h ht

/-- Bound one coefficient of the stationary kernel derivative when `|ν| ≤ K`. -/
theorem abs_exp_mul_mehlerKernel_partial_le {ν K t : ℝ} (hνK : |ν| ≤ K) (ht : 0 < t)
    (x : Fin 2 → ℝ) (j : Fin 2) :
    |-(2 * mehlerRate ν t * x j) *
        (Real.exp (2 * ν * t) * mehlerAmp ν t * Real.exp (-(mehlerRate ν t * planeSq x)))| ≤
      (1 + K * t) / (2 * t) * |x j| * (Real.exp (2 * K * t) * mehlerKernel 0 t x) := by
  have hb0 : 0 ≤ mehlerRate ν t :=
    (by rw [mehlerRate_zero]; positivity : 0 < mehlerRate 0 t).le.trans (mehlerRate_ge_heat ν ht)
  have h2b : 2 * mehlerRate ν t ≤ (1 + K * t) / (2 * t) := by
    have h1 := mehlerRate_le ν ht
    have h2 : (1 + |ν| * t) / (4 * t) ≤ (1 + K * t) / (4 * t) := by gcongr
    have h3 : (1 + K * t) / (2 * t) = 2 * ((1 + K * t) / (4 * t)) := by ring
    rw [h3]; linarith
  have hA : 0 ≤ (1 + K * t) / (2 * t) := (mul_nonneg zero_le_two hb0).trans h2b
  have hpos : 0 < Real.exp (2 * ν * t) * mehlerKernel ν t x :=
    mul_pos (Real.exp_pos _) (mehlerKernel_pos ν ht x)
  have hm : Real.exp (2 * ν * t) * mehlerKernel ν t x ≤
      Real.exp (2 * K * t) * mehlerKernel 0 t x :=
    (le_abs_self _).trans ((abs_exp_mul_mehlerKernel_le ν ht x).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (by linarith) ht.le)) (mehlerKernel_pos 0 ht x).le))
  have hk : Real.exp (2 * ν * t) * mehlerAmp ν t * Real.exp (-(mehlerRate ν t * planeSq x)) =
      Real.exp (2 * ν * t) * mehlerKernel ν t x := by
    simp only [mehlerKernel, mul_assoc]
  rw [hk, abs_mul, abs_of_pos hpos, abs_neg, abs_mul,
    abs_of_nonneg (mul_nonneg zero_le_two hb0)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h2b (abs_nonneg _)) hm hpos.le
    (mul_nonneg hA (abs_nonneg _))

/-- Gradient bound for the stationary kernel at pole 0 (internal helper for the R4 cutoff
commutator, L5955–5967): ‖∂_j 𝔰_X^F(t,·)w (x)‖ ≤ (1+Kt)/(2t) |xⱼ| e^{2Kt} p(t,x) ‖w‖. -/
theorem norm_planePartialV_stationaryMehlerF_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v))
    {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℝ) (j : Fin 2) (w : OneFormVal E)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ u : E, ‖T u‖ ≤ K * ‖u‖) :
    ‖planePartialV j (fun y => stationaryMehlerF T hT t y w) x‖ ≤
      (1 + K * t) / (2 * t) * |x j| * (Real.exp (2 * K * t) * mehlerKernel 0 t x) * ‖w‖ := by
  have hcol : (fun y => stationaryMehlerF T hT t y w) = fun y =>
      ∑ i, ((Real.exp (2 * rotEigVal T hT i * t) * mehlerAmp (rotEigVal T hT i) t) *
          Real.exp (-(mehlerRate (rotEigVal T hT i) t * planeSq y))) •
        (inner ℝ (rotEigBasis T hT i) w • rotEigBasis T hT i) := by
    funext y
    simp only [stationaryMehlerF_apply, mehlerKernel, mul_assoc]
  have hD : planePartialV j (fun y => stationaryMehlerF T hT t y w) x =
      ∑ i, (-(2 * mehlerRate (rotEigVal T hT i) t * x j) *
          (Real.exp (2 * rotEigVal T hT i * t) * mehlerAmp (rotEigVal T hT i) t *
            Real.exp (-(mehlerRate (rotEigVal T hT i) t * planeSq x)))) •
        (inner ℝ (rotEigBasis T hT i) w • rotEigBasis T hT i) := by
    rw [hcol]
    exact congrFun (planePartialV_planeGaussSum Finset.univ
      (fun i => Real.exp (2 * rotEigVal T hT i * t) * mehlerAmp (rotEigVal T hT i) t)
      (fun i => mehlerRate (rotEigVal T hT i) t)
      (fun i => inner ℝ (rotEigBasis T hT i) w • rotEigBasis T hT i) j) x
  have hA : 0 ≤ (1 + K * t) / (2 * t) :=
    div_nonneg (by linarith [mul_nonneg hK0 ht.le]) (by linarith)
  rw [hD]
  refine norm_spectral_apply_le (rotEigBasis T hT) _
    (mul_nonneg (mul_nonneg hA (abs_nonneg _))
      (mul_pos (Real.exp_pos _) (mehlerKernel_pos 0 ht x)).le) (fun i => ?_) w
  exact abs_exp_mul_mehlerKernel_partial_le (abs_rotEigVal_le hT hK0 hK i) ht x j

end YangMillsGlobal

end
