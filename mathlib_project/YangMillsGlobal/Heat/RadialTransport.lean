module

public import YangMillsGlobal.Heat.RayTransport
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Radial derivative of the based transport -/

public section

open Set
open scoped ContDiff

namespace YangMillsGlobal

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The ordinary directional derivative of the endpoint transport cancels
the connection action in the radial spacetime direction. -/
theorem fderiv_transportAlongRay_radial
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T lag : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y δ : Fin 2 → ℝ) (hlag : lag ∈ Ioo 0 (T - s)) :
    let P := fun z : ℝ × (Fin 2 → ℝ) =>
      transportAlongRay act hSkew hB.continuousOn y z.1 z.2 1
    fderiv ℝ P (lag, δ) (lag, δ) =
      (-act.toContinuousBilinearMap (connectionAlongRay B s y lag δ 1)).comp (P (lag, δ)) := by
  dsimp only
  let P := fun z : ℝ × (Fin 2 → ℝ) =>
    transportAlongRay act hSkew hB.continuousOn y z.1 z.2 1
  let v : ℝ × (Fin 2 → ℝ) := (lag, δ)
  have hv : v ∈ Ioo 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ)) := ⟨hlag, mem_univ δ⟩
  have hP : ContDiffAt ℝ (⊤ : ℕ∞) P v :=
    (contDiffOn_transportAlongRay act hSkew hB y v hv).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hv)
  have hF : HasFDerivAt P (fderiv ℝ P v) v :=
    (hP.differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun σ : ℝ => σ • v) v 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const v
  have hdir := hF.comp_hasDerivAt_of_eq (1 : ℝ) hline (one_smul ℝ v).symm
  have hr : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hODE := hasDerivWithinAt_transportAlongRay_endpoint act hSkew hB.continuousOn
    y δ ⟨hlag.1.le, hlag.2.le⟩ hr
  have hCurve : P ∘ (fun σ : ℝ => σ • v) =
      fun σ => transportAlongRay act hSkew hB.continuousOn y (σ * lag) (σ • δ) 1 := rfl
  rw [hCurve] at hdir
  have huniq := uniqueDiffOn_Icc_zero_one 1 hr
  exact (hdir.hasDerivWithinAt.derivWithin huniq).symm.trans (by
    simpa only [P, v] using hODE.derivWithin huniq)

end YangMillsGlobal

end
