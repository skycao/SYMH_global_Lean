module

public import YangMillsGlobal.Heat.RayTransport
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

public section

open Set

namespace YangMillsGlobal

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Parallel transport preserves norms on the closed ray. -/
theorem norm_transportAlongRay_apply
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag r : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s)) (hr : r ∈ Icc (0 : ℝ) 1) (u : E) :
    ‖transportAlongRay act hSkew hB y lag δ r u‖ = ‖u‖ := by
  have hi := (transportAlongRay_spec act hSkew hB y δ hlag).2.2.1 r hr u u
  simp only [real_inner_self_eq_norm_sq] at hi
  nlinarith [norm_nonneg (transportAlongRay act hSkew hB y lag δ r u), norm_nonneg u]

/-- The adjoint of the actual transport is its inverse on both sides. -/
theorem transportAlongRay_adjoint_inverse
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag r : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (hlag : lag ∈ Icc 0 (T - s)) (hr : r ∈ Icc (0 : ℝ) 1) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P := transportAlongRay act hSkew hB y lag δ r
    P.adjoint.comp P = ContinuousLinearMap.id ℝ E ∧
      P.comp P.adjoint = ContinuousLinearMap.id ℝ E := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let P := transportAlongRay act hSkew hB y lag δ r
  change P.adjoint.comp P = ContinuousLinearMap.id ℝ E ∧
    P.comp P.adjoint = ContinuousLinearMap.id ℝ E
  have hleft (u : E) : P.adjoint (P u) = u := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (transportAlongRay_spec act hSkew hB y δ hlag).2.2.1 r hr u v
  have hinj : Function.Injective P := Function.LeftInverse.injective hleft
  have hsurj : Function.Surjective P :=
    LinearMap.surjective_of_injective (f := P.toLinearMap) hinj
  constructor
  · ext u
    exact hleft u
  · ext v
    obtain ⟨u, rfl⟩ := hsurj v
    change P (P.adjoint (P u)) = P u
    rw [hleft]

end YangMillsGlobal

end
