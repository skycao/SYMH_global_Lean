module

public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleGeneral

import YangMillsGlobal.YMFlow.RoughBackgroundSameGaugeComparisonTwo

/-!
# Curvature-free heat comparison for orthogonal representations

Internal comparison for a fixed orthogonal representation on the same rough Yang–Mills
background (`Yang-Mills_Global.tex` L1052, L6343–6365). This prepares the author question
on the representation scope of issue #102.
-/

public section

open Filter Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V W : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

variable (S : YMHSetting n 𝔤 V)
  (ρW : S.G →* (W ≃ₗᵢ[ℝ] W))
  (hρW : Continuous fun g : S.G => ((ρW g : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W))
  (dρW : 𝔤 →ₗ[ℝ] W →L[ℝ] W)
  (hExp : ∀ (X : 𝔤) (t : ℝ) (g : S.G),
    ((g : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (t • S.ι X) →
    ((ρW g : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W) = NormedSpace.exp (t • dρW X))

/-- Internal. Keep the connection data of `S` and equip `W` with the given orthogonal
representation, its infinitesimal action, and zero mass. -/
@[expose] def _root_.YangMillsGlobal.YMHSetting.withRepresentation : YMHSetting n 𝔤 W where
  G := S.G
  isClosed_G := S.isClosed_G
  isConnected_G := S.isConnected_G
  ι := S.ι
  ι_injective := S.ι_injective
  mem_range_ι := S.mem_range_ι
  bracket := S.bracket
  ι_bracket := S.ι_bracket
  inner_Ad := S.inner_Ad
  ρ := ρW
  continuous_ρ := hρW
  ρStar := dρW
  ρ_exp := hExp
  mass := 0
  mass_symm := by simp
  mass_invariant := by simp

/-- Internal. The curvature uses the original Lie bracket. -/
theorem curvature_withRepresentation (A : Torus2 → OneFormVal 𝔤) :
    curvature (S.withRepresentation ρW hρW dρW hExp) A = curvature S A := rfl

/-- Internal. The two-form curvature norm uses the original connection data. -/
theorem curvNorm_withRepresentation (B : ℝ → Torus2 → OneFormVal 𝔤)
    (F : ℝ → Torus2 → Fin 2 → Fin 2 → 𝔤) (s₀ t₀ : ℝ) (k : ℕ) :
    curvNorm (S.withRepresentation ρW hρW dρW hExp) B F s₀ t₀ k =
      curvNorm S B F s₀ t₀ k := rfl

/-- Internal. The Gronwall perturbation loss uses the original curvature and its norm. -/
theorem gronwallPertLoss_withRepresentation (C₀ T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (k : ℕ) :
    gronwallPertLoss (S.withRepresentation ρW hρW dρW hExp) C₀ T B k =
      gronwallPertLoss S C₀ T B k := rfl

/-- Internal. The connection datum norm uses the curved propagation for the original bracket. -/
theorem covariantHeatJetOrderTwoNormCurv_withRepresentation (κ α T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (u₀ : TestDual (OneFormVal 𝔤)) :
    covariantHeatJetOrderTwoNormCurv (S.withRepresentation ρW hρW dρW hExp) κ α T B u₀ =
      covariantHeatJetOrderTwoNormCurv S κ α T B u₀ := rfl

/-- Internal. The Yang–Mills equation uses the original connection data. -/
theorem isYMFlowOn_withRepresentation (I : Set ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤) :
    IsYMFlowOn (S.withRepresentation ρW hρW dρW hExp) I B ↔ IsYMFlowOn S I B := Iff.rfl

/-- Internal. The admissibility predicate takes the same flow, datum, and gauge witnesses. -/
theorem roughAdmissibleWitness_withRepresentation (κ C₀ T K C : ℝ)
    (Bs : ℝ → Torus2 → OneFormVal 𝔤) (u₀ : TestDual (OneFormVal 𝔤))
    (B U L : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → S.G) (g₀ : Torus2 → S.G) :
    RoughAdmissibleWitness (S.withRepresentation ρW hρW dρW hExp) κ C₀ T K C Bs u₀ B U L g g₀ ↔
      RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀ := Iff.rfl

/-- Internal. The curvature-free comparison in the construction gauge for a fixed orthogonal
representation, including the first derivative on every positive prefix (TeX L6343–6355). -/
theorem eventually_exists_roughRepresentationSameGaugeComparison :
    let S' := S.withRepresentation ρW hρW dρW hExp
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, 0 < κ → κ < 1 / 2 → ∀ {C : ℝ}, 0 ≤ C →
    ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ C' : ℝ, 0 < C' ∧
      ∀ {T : ℝ}, T ∈ Ioc (0 : ℝ) 1 →
      ∀ {Bs : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) Bs →
      ∀ {K : ℝ}, 1 ≤ K →
      gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤
        ENNReal.ofReal c₀ →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)},
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K →
      ∀ {B U L : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G},
      RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀ →
      ∀ t₀ ∈ Ioc (0 : ℝ) T, ∀ α ∈ Icc (0 : ℝ) (1 / 2), ∀ p : ℝ≥0∞, 1 ≤ p →
      ∀ {v₀ w₀ : TestDual W} {v w : ℝ → Torus2 → W},
      IsGaugeActionHiggs S' κ g₀ v₀ w₀ →
      IsCovHeatPropagation (higgsAct S') κ t₀ Bs v₀ v →
      IsCovHeatPropagation (higgsAct S') κ t₀ B w₀ w →
      let act := higgsAct S'
      let pull := fun s x => S'.ρ (g s x)⁻¹ (w s x)
      let z := ENNReal.ofReal (t₀ ^ ((1 - κ) / 2) * K)
      let Q := 1 + curvNorm S Bs (fun t => curvature S (Bs t)) 0 t₀ 1
      let N := fun f (j : ℕ) => weightedDerivativeMixedNorm act B t₀ ⊤ p
        (fun s => s ^ (((j : ℝ) + α) / 2)) f j
      N (pull - v) 0 ≤ ENNReal.ofReal C' * Q * z * N v 0 ∧
      N w 0 + N w 1 ≤ ENNReal.ofReal C' * Q ^ 2 * (1 + z) * N v 0 :=
  eventually_exists_roughHiggsSameGaugeComparison (S.withRepresentation ρW hρW dρW hExp)

end YangMillsGlobal.Proofs

end
