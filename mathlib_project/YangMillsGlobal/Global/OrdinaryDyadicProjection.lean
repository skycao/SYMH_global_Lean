module

public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNorm
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNormCurv
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.YMFlow.TorusCalculus

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import YangMillsGlobal.Gauge.HolderMultiplierExtension
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Frozen.Initial.ExistsUniqueSmoothYMFlowFrom
import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.CovariantDuhamelIBP
import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
import YangMillsGlobal.Heat.KernelCurvGeneralExistence
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeHigherTimeSpaceRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelJointC1
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.Heat.TerminalCurvatureDifferenceBounds
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.RoughBackgroundRegularity
import YangMillsGlobal.YMFlow.RoughBackgroundAdjointRepresentation
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

/-! # Dyadic projection for ordinary restart data -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

/-- Internal (#100; TeX L13557–13569). A distribution represented by a dyadic tail
of smooth fields. -/
@[expose] def IsDyadicSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : ℕ) (f : ℕ → Torus2 → E) (u : TestDual E) : Prop :=
  (∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j ∘ torusProj)) ∧
  IsRepresentedBy u (fun x => ∑' j : ℕ, f (J + j) x)

/-- Internal (#100; TeX L13574–13577). The supremum of the two weighted initial
jet sizes over the dyadic tail. -/
@[expose] noncomputable def dyadicJetBound {E : Type*} [NormedAddCommGroup E]
    (D : Fin 2 → (Torus2 → E) → Torus2 → E) (J : ℕ) (ν : ℝ)
    (f : ℕ → Torus2 → E) : ℝ≥0∞ :=
  ⨆ j : ℕ, max (ENNReal.ofReal ((2 : ℝ) ^ ((J + j : ℕ) * ν)) *
      (⨆ x, ‖f (J + j) x‖ₑ))
    (ENNReal.ofReal ((2 : ℝ) ^ ((J + j : ℕ) * (ν - 1))) *
      ∑ i : Fin 2, ⨆ x, ‖D i (f (J + j)) x‖ₑ)

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; TeX L13557–13569). The two projection estimates on the
zero-Higgs admissible horizon. -/
@[expose] def heat_flow_norm_sol_norm_candidate (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε₁ > (0 : ℝ), ∀ β ν : ℝ, 2 * deltaLossOf ϰ ≤ β → β < ν → ν ≤ 1 →
      ∃ C > (0 : ℝ),
      ∀ {ε δ r γ₀ : ℝ} {A : Torus2 → Conn},
        0 < ε → ε ≤ ε₁ → 0 < δ → ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) →
        let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
        (∀ (J : ℕ) (f : ℕ → Torus2 → Conn) (u : TestDual Conn), IsDyadicSum J f u →
          let M := (2 : ℝ) ^ J
          globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (β - 2 * deltaLossOf ϰ) ε δ r γ₀ A u ≤
            ENNReal.ofReal (C * M ^ (-ν) * (M ^ β + T ^ (-β / 2))) *
              dyadicJetBound (covDOneForm S.bracket A) J ν f) ∧
        (∀ (J : ℕ) (h : ℕ → Torus2 → V) (v : TestDual V), IsDyadicSum J h v →
          let M := (2 : ℝ) ^ J
          globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (β - 2 * deltaLossOf ϰ) ε δ r γ₀ A v ≤
            ENNReal.ofReal (C * M ^ (β - ν)) * dyadicJetBound (covD (higgsAct S) A) J ν h)

section Summation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Internal (#100; TeX L13574–13592). The tail powers form a geometric series. -/
private theorem hasSum_dyadic_rpow (J : ℕ) {a : ℝ} (ha : a < 0) :
    HasSum (fun j : ℕ => (2 : ℝ) ^ (((J + j : ℕ) : ℝ) * a))
      (((2 : ℝ) ^ J) ^ a * (1 - (2 : ℝ) ^ a)⁻¹) := by
  have hr : (2 : ℝ) ^ a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha
  have heq (j : ℕ) : (2 : ℝ) ^ (((J + j : ℕ) : ℝ) * a) =
      (((2 : ℝ) ^ J) ^ a) * ((2 : ℝ) ^ a) ^ j := by
    rw [Nat.cast_add, add_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  simpa only [heq] using
    (hasSum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr).mul_left
      (((2 : ℝ) ^ J) ^ a)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Internal (#100; TeX L13574–13577). Both initial jet estimates follow by
dividing out the positive dyadic weights. -/
private theorem dyadicJetBound_block {D : Fin 2 → (Torus2 → E) → Torus2 → E}
    {J : ℕ} {ν : ℝ} {f : ℕ → Torus2 → E}
    (hQ : dyadicJetBound D J ν f ≠ ⊤) (j : ℕ) :
    let N : ℝ := (2 : ℝ) ^ (J + j)
    (∀ x, ‖f (J + j) x‖ ≤ N ^ (-ν) * (dyadicJetBound D J ν f).toReal) ∧
    (∀ x i, ‖D i (f (J + j)) x‖ ≤ N ^ (1 - ν) * (dyadicJetBound D J ν f).toReal) := by
  have aux {a b : ℝ} (x : E)
      (h : ENNReal.ofReal ((2 : ℝ) ^ (((J + j : ℕ) : ℝ) * a)) * ‖x‖ₑ ≤
        dyadicJetBound D J ν f) (hab : -a = b) :
      ‖x‖ ≤ ((2 : ℝ) ^ (J + j)) ^ b * (dyadicJetBound D J ν f).toReal := by
    have hp : 0 < (2 : ℝ) ^ (J + j) := by positivity
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] at h
    -- The weighted bound is finite, so it can be read in real numbers.
    have hn := ENNReal.toReal_mono hQ h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hp.le _),
      toReal_enorm] at hn
    rw [← hab, Real.rpow_neg hp.le, ← div_eq_inv_mul,
      le_div_iff₀ (Real.rpow_pos_of_pos hp _), mul_comm]
    exact hn
  intro N
  constructor
  · intro x
    refine aux (f (J + j) x) (le_iSup_of_le j (le_max_of_le_left ?_)) rfl
    exact mul_le_mul_right (le_iSup (fun y => ‖f (J + j) y‖ₑ) x) _
  · intro x i
    refine aux (a := ν - 1) (D i (f (J + j)) x)
      (le_iSup_of_le j (le_max_of_le_right ?_)) (by ring)
    refine mul_le_mul_right ((le_iSup (fun y => ‖D i (f (J + j)) y‖ₑ) x).trans ?_) _
    exact Finset.single_le_sum (f := fun k : Fin 2 => ⨆ y, ‖D k (f (J + j)) y‖ₑ)
      (fun _ _ => zero_le) (Finset.mem_univ i)

/-- Internal (#100; TeX L13557–13569). A finite tail bound guarantees convergence
in the uniform norm, and the uniform sum represents the given distribution. -/
theorem IsDyadicSum.exists_hasSum_continuous_internal
    {D : Fin 2 → (Torus2 → E) → Torus2 → E} {J : ℕ} {ν : ℝ}
    {f : ℕ → Torus2 → E} {u : TestDual E} (hu : IsDyadicSum J f u)
    (hν : 0 < ν) (hQ : dyadicJetBound D J ν f ≠ ⊤) :
    ∃ (g : ℕ → C(Torus2, E)) (F : C(Torus2, E)), (∀ j, ⇑(g j) = f (J + j)) ∧
      IsRepresentedBy u F ∧ HasSum g F := by
  obtain ⟨hSmooth, hRep⟩ := hu
  let g (j : ℕ) : C(Torus2, E) :=
    ⟨f (J + j), continuous_of_continuous_comp_torusProj (hSmooth (J + j)).continuous⟩
  have hnorm (j : ℕ) : ‖g j‖ ≤
      (2 : ℝ) ^ (((J + j : ℕ) : ℝ) * (-ν)) * (dyadicJetBound D J ν f).toReal := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    exact (ContinuousMap.norm_le _ (by positivity)).mpr (dyadicJetBound_block hQ j).1
  have hs : Summable g :=
    Summable.of_norm_bounded
      ((hasSum_dyadic_rpow J (neg_lt_zero.mpr hν)).mul_right _).summable hnorm
  refine ⟨g, ∑' j, g j, fun _ => rfl, ?_, hs.hasSum⟩
  have hF (x : Torus2) : (∑' j, g j) x = ∑' j, f (J + j) x :=
    ((ContinuousMap.evalCLM ℝ x).hasSum hs.hasSum).tsum_eq.symm
  change IsRepresentedBy u (fun x => (∑' j, g j) x)
  rw [funext hF]
  exact hRep

end Summation

section Evolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; TeX L13570–13596). A classical solution with a continuous
path to the initial face supplies the trace required by the frozen propagation. -/
private theorem isPropagationFrom_of_continuous_heatPath {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T)
    {L : ℝ → (Torus2 → E) → Torus2 → E} (U : C(Icc (0 : ℝ) T, C(Torus2, E)))
    {u : TestDual E} (hu : IsRepresentedBy u (U ⟨0, le_rfl, hT.le⟩))
    (hU : IsClassicalSolOn L (Ioc 0 T) (fun t x => IccExtend hT.le U t x)) :
    IsPropagationFrom L κ T u (fun t x => IccExtend hT.le U t x) := by
  let F := fun t => IccExtend hT.le U t
  let W := fun t => continuousFieldDual (F t)
  have hF : Continuous F := continuous_IccExtend_iff.mpr U.continuous
  have hRep (t : ℝ) : IsRepresentedBy (W t) (F t) := isRepresentedBy_continuousFieldDual _
  have hα := neg_lt_zero.mpr hκ
  refine ⟨hU, ⟨W, ⟨fun t _ => (hRep t).mem_negHolderSpace hα _, ?_⟩, ?_,
    fun t _ => hRep t⟩, ?_⟩
  · intro t _
    exact tendsto_negHolderNorm_sub_of_isRepresentedBy hα hF.continuousAt.continuousWithinAt
      hRep (hRep t)
  · have hzero := hRep 0
    rw [show F 0 = U ⟨0, le_rfl, hT.le⟩ from
      IccExtend_of_mem hT.le U ⟨le_rfl, hT.le⟩]
      at hzero
    exact hzero.testDual_eq hu
  · refine ⟨T ^ (κ / 2) * ‖U‖, fun t ht x => ?_⟩
    change t ^ (κ / 2) * ‖F t x‖ ≤ _
    rw [show F t = U ⟨t, ht.1.le, ht.2⟩ from
      IccExtend_of_mem hT.le U ⟨ht.1.le, ht.2⟩]
    exact mul_le_mul (Real.rpow_le_rpow ht.1.le ht.2 (by positivity))
      (((U ⟨t, ht.1.le, ht.2⟩).norm_coe_le_norm x).trans (U.norm_coe_le_norm _))
      (norm_nonneg _) (by positivity)

/-- Internal (#100; TeX L13570–13596). The closed-slab mild evolution is linear
in the continuous datum, including its spatial jet on every positive slice. -/
private theorem exists_dyadic_heatPath_internal {T : ℝ} (hT : 0 < T)
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hD : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => D j p.1 (torusProj p.2))
      (Icc 0 T ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc 0 T ×ˢ univ)) :
    ∃ U : C(Torus2, E) →L[ℝ] C(Icc (0 : ℝ) T, C(Torus2, E)),
      (∀ f, U f ⟨0, le_rfl, hT.le⟩ = f) ∧
      (∀ f, IsClassicalSolOn (torusDivergenceHeatOperator D c) (Ioc 0 T)
        (fun t x => IccExtend hT.le (U f) t x)) ∧
      (∀ f : C(Torus2, E), ContDiff ℝ ∞ (f ∘ torusProj) →
        IsClassicalSolOn (torusDivergenceHeatOperator D c) (Icc 0 T)
          (fun t x => IccExtend hT.le (U f) t x)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x i,
        ∃ P : C(Torus2, E) →L[ℝ] E,
          ∀ f, P f = torusPartial i (IccExtend hT.le (⇑(U f)) t : C(Torus2, E)) x) := by
  let hD₁ (j : Fin 2) := (hD j).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let hc₁ := hc.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let U := liftedHeatPathCLM hT D c hD₁ hc₁
  have hMild (f : C(Torus2, E)) := isLiftedHeatSlabMild_liftedHeatPathCLM hT D c hD₁ hc₁ f
  have hDerivative (f : C(Torus2, E)) (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Torus2) :
      HasDerivAt (fun r => IccExtend hT.le (⇑(U f)) r x)
        (torusDivergenceHeatOperator D c t
          (IccExtend hT.le (⇑(U f)) t : C(Torus2, E)) x) t := by
    obtain ⟨P, hP, hPx⟩ := exists_hasDerivAt_heatSlabMild hT D c
      (fun j => (hD j).of_le (by simp)) (hc.of_le (by simp)) f (U f) (hMild f) ht
    have hval := IccExtend_of_mem hT.le (U f) (Ioo_subset_Icc_self ht)
    refine ((ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt t hP).congr_deriv ?_
    change P x = _
    simpa only [hval, torusDivergenceHeatOperator] using hPx x
  refine ⟨U, fun f => (hMild f).initial, ?_, ?_, ?_⟩
  · intro f
    exact ⟨contDiffOn_infty_liftedDivergenceHeatSlabMild_positive hT D c hD hc f (U f) (hMild f),
      fun t ht => hDerivative f t (by simpa only [interior_Ioc] using ht)⟩
  · intro f hf
    exact ⟨contDiffOn_infty_liftedDivergenceHeatSlabMild hT D c hD hc f (U f) (hMild f) hf,
      fun t ht => hDerivative f t (by simpa only [interior_Icc] using ht)⟩
  · intro t ht x i
    obtain ⟨G, hG⟩ := exists_liftedHeatPathC1CLM_on_tail ht.1 ht.2 D c hD₁ hc₁
    let s : Icc t T := ⟨t, le_rfl, ht.2⟩
    let : NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1Submodule
    let P := (ContinuousMap.evalCLM ℝ x).comp
      ((torusFirstJetPartialCLM i).comp ((ContinuousMap.evalCLM ℝ s).comp G))
    refine ⟨P, fun f => ?_⟩
    change torusFirstJetPartialCLM i (G f s) x = _
    rw [torusFirstJetPartialCLM_apply, ← torusC1ValueCLM_apply, hG,
      IccExtend_of_mem hT.le (U f) ⟨ht.1.le, ht.2⟩]

end Evolution

section Covariant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; TeX L13570–13596). The continuous-data evolution for the
covariant Laplacian with a smooth potential, with bounded linear evaluation of
the covariant first jet at positive times. -/
theorem exists_ordinaryDyadic_covariantHeatPath_internal {T : ℝ} (hT : 0 < T)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → Conn}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T ×ˢ univ))
    (P : ℝ → Torus2 → E →L[ℝ] E)
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => P p.1 (torusProj p.2))
      (Icc 0 T ×ˢ univ)) :
    ∃ U : C(Torus2, E) →L[ℝ] C(Icc (0 : ℝ) T, C(Torus2, E)),
      let L := fun t f x => covLap act (B t) f x + P t x (f x)
      (∀ f, U f ⟨0, le_rfl, hT.le⟩ = f) ∧
      (∀ (f : C(Torus2, E)) {u : TestDual E} {κ : ℝ}, 0 < κ → IsRepresentedBy u f →
        IsPropagationFrom L κ T u (fun t x => IccExtend hT.le (U f) t x)) ∧
      (∀ f : C(Torus2, E), ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) →
        IsClassicalSolOn L (Icc 0 T) (fun t x => IccExtend hT.le (U f) t x)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x i,
        ∃ M : C(Torus2, E) →L[ℝ] E,
          ∀ f, M f = covD act (B t) i (IccExtend hT.le (⇑(U f)) t : C(Torus2, E)) x) := by
  let a := act.toContinuousBilinearMap
  let D (j : Fin 2) (s : ℝ) := covLapFirstOrder a (B s) j
  let c (s : ℝ) (x : Torus2) := covLapDivergencePotential a (B s) x + P s x
  have hD (j : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => D j z.1 (torusProj z.2))
        (Icc 0 T ×ˢ univ) := contDiffOn_covLapFirstOrder_lift a hB j
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => c z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ) := by
    apply ContDiffOn.add _ hP
    rw [contDiffOn_infty]
    intro k
    have hZ := contDiffOn_covLapZerothOrder_lift a hT (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hB) k.succ)
    have hPartial (j : Fin 2) := contDiffOn_torusPartial_lift (f := D j) hT (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp (hD j)) k.succ) j
    simpa only [D, covLapDivergencePotential, Fin.sum_univ_two] using
      hZ.sub ((hPartial 0).add (hPartial 1))
  obtain ⟨U, hInit, hOpen, hClosed, hJet⟩ := exists_dyadic_heatPath_internal hT D c hD hc
  let L (t : ℝ) (f : Torus2 → E) (x : Torus2) := covLap act (B t) f x + P t x (f x)
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp a.toLinearMap = act := by
    ext X v
    exact act.toContinuousBilinearMap_apply X v
  have hGenerator {t : ℝ} (ht : t ∈ Icc 0 T) {f : Torus2 → E}
      (hf : ContDiff ℝ 2 (f ∘ torusProj)) (x : Torus2) :
      torusDivergenceHeatOperator D c t f x = L t f x := by
    have hBs : ContDiff ℝ 1 (B t ∘ torusProj) :=
      (contDiff_torusLift_slice (f := B) hB ht).of_le (by simp)
    have h := covLap_eq_sum_torusPartial_add a hBs hf x
    rw [hAct] at h
    simp only [torusDivergenceHeatOperator, c, D, covLapDivergencePotential,
      add_comm _ (P t x), add_assoc, sub_add_cancel, add_apply]
    dsimp only [L]
    rw [h, Finset.sum_add_distrib]
    abel
  have hSolve (f : C(Torus2, E)) {I : Set ℝ} (hI : I ⊆ Icc 0 T)
      (hf : IsClassicalSolOn (torusDivergenceHeatOperator D c) I
        (fun t x => IccExtend hT.le (U f) t x)) :
      IsClassicalSolOn L I (fun t x => IccExtend hT.le (U f) t x) := by
    refine ⟨hf.1, fun t ht x => ?_⟩
    have hfs := contDiff_torusLift_slice (f := fun t x => IccExtend hT.le (U f) t x)
      hf.1 (interior_subset ht)
    exact (hf.2 t ht x).congr_deriv (hGenerator (hI (interior_subset ht))
      (hfs.of_le (by simp)) x)
  refine ⟨U, hInit, ?_, fun f hf => hSolve f Subset.rfl (hClosed f hf), ?_⟩
  · intro f u κ hκ hu
    apply isPropagationFrom_of_continuous_heatPath hκ hT (U f) _
      (hSolve f Ioc_subset_Icc_self (hOpen f))
    rw [hInit]
    exact hu
  · intro t ht x i
    obtain ⟨J, hJ⟩ := hJet t ht x i
    let V := (ContinuousMap.evalCLM ℝ x).comp
      ((ContinuousMap.evalCLM ℝ (⟨t, ht.1.le, ht.2⟩ : Icc 0 T)).comp U)
    refine ⟨J + (a (B t x i)).comp V, fun f => ?_⟩
    change J f + a (B t x i) (U f ⟨t, ht.1.le, ht.2⟩ x) = _
    rw [hJ, covD, IccExtend_of_mem hT.le (U f) ⟨ht.1.le, ht.2⟩]
    exact congrArg (_ + ·) (act.toContinuousBilinearMap_apply _ _)

end Covariant

section ScalarHeat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; TeX L13575–13578). Scalar covariant heat contracts
pointwise bounds on the smooth initial slab. -/
private theorem ordinaryDyadic_scalar_value_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} {B : ℝ → Torus2 → Conn} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T ×ˢ univ))
    (hu : IsClassicalSolOn (fun s => covLap act (B s)) (Icc 0 T) u)
    {M : ℝ} (hM : ∀ y, ‖u 0 y‖ ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Torus2) :
    ‖u t x‖ ≤ M := by
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  obtain ⟨U, -, hU, hClass⟩ := Proofs.kernel_bundle_classical ht.1
    (show IsClassicalSolOn (fun s => covLap act (B s)) (Icc 0 t) u from
      ⟨hu.1.mono (prod_mono hs Subset.rfl), fun r hr => hu.2 r (interior_mono hs hr)⟩)
  have h := Proofs.norm_le_flatHeatEvolution_of_isClassicalSolOn_covLap act hSkew ht.1
    (fun r hr => (contDiff_torusLift_slice (f := B) hB (hs (Ioo_subset_Icc_self hr))).of_le
      (by simp)) hClass x
  rw [congrFun (hU t ⟨ht.1, le_rfl⟩) x] at h
  refine h.trans ((Proofs.pointwise_flatHeat_mono _ (g := ContinuousMap.const Torus2 M)
    (fun y => ?_) x).trans_eq ?_)
  · change ‖U 0 y‖ ≤ M
    rw [hU 0 ⟨le_rfl, ht.1⟩]
    exact hM y
  · rw [flatHeatEvolution_const, ContinuousMap.const_apply]

/-- Internal (#100; TeX L13580–13590). The covariant gradient of scalar heat
obeys both the initial-gradient and the inverse square root smoothing bounds. -/
private theorem ordinaryDyadic_scalar_gradient_internal
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    {u : ℝ → Torus2 → E} (hu : IsClassicalSolOn (fun s => covLap act (B s)) (Icc 0 T) u)
    {t K M₀ M₁ : ℝ} (ht : t ∈ Ioc 0 T) (hK : 0 ≤ K)
    (hExp : ∀ r ∈ Ioo 0 t, Real.exp (∫ s in r..t, ⨆ z : Torus2,
      ‖Proofs.curvatureHeatPotential S act (B s) z‖) ≤ K)
    (hM₀ : ∀ y, ‖u 0 y‖ ≤ M₀)
    (hM₁ : ∀ y, ‖covariantGradient act (B 0) (u 0) y‖ ≤ M₁)
    (x : Torus2) :
    ‖covariantGradient act (B t) (u t) x‖ ≤ K * M₁ ∧
      ‖covariantGradient act (B t) (u t) x‖ ≤ K * M₀ * t ^ (-(1 / 2 : ℝ)) := by
  let g := fun s => covariantGradient act (B s) (u s)
  have hBpos : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun s hs => hB.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  have hRest {r b : ℝ} (hr : 0 ≤ r) (hb : b ≤ T) :
      IsClassicalSolOn (fun s => covLap act (B s)) (Icc r b) u :=
    ⟨hu.1.mono (prod_mono (Icc_subset_Icc hr hb) Subset.rfl),
      fun s hs => hu.2 s (interior_mono (Icc_subset_Icc hr hb) hs)⟩
  constructor
  · have hGc : Continuous (fun p : Icc (0 : ℝ) T × Torus2 => g p.1 p.2) := by
      apply continuous_torusLift_slab (f := g)
      have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ℝ × (Fin 2 → ℝ) => g p.1 (torusProj p.2)) (Icc 0 T ×ˢ univ) := by
        apply contDiffOn_piLp'
        intro i
        exact Proofs.contDiffOn_covariantDerivativeWord act (ht.1.trans_le ht.2) hB.1 hu.1 [i]
      exact hSmooth.continuousOn
    let G : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal E)) :=
      (⟨fun p => g p.1 p.2, hGc⟩ : C(Icc (0 : ℝ) T × Torus2, OneFormVal E)).curry
    let Gr := IccExtend (ht.1.trans_le ht.2).le G
    have hGr : Continuous Gr := G.continuous.Icc_extend'
    have hg (r : ℝ) (hr : r ∈ Icc 0 T) : ⇑(Gr r) = g r := by
      dsimp only [Gr]
      rw [IccExtend_of_mem _ _ hr]
      rfl
    have hBound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖g t x‖ ≤ K * ‖Gr r‖ := by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with r hr
      have hh := Proofs.covariantGradient_classical_eq_integral_isCovHeatKernelCurv
        S act hLie hSkew hBpos hq hr.1 le_rfl hr.2 ht.2 (hRest hr.1.le le_rfl) x
      change g t x = ∫ y, q r y t x (g r y) at hh
      rw [← hg r ⟨hr.1.le, hr.2.le.trans ht.2⟩] at hh
      rw [hh]
      have hi := (Proofs.integrable_and_norm_integral_isCovHeatKernelCurv_apply_le
        S act hSkew hBpos hq hr.1 hr.2 ht.2 (Gr r).continuous (Gr r).norm_coe_le_norm x).2
      exact hi.trans (mul_le_mul_of_nonneg_right (hExp r hr) (norm_nonneg _))
    have hl : Tendsto (fun r => K * ‖Gr r‖) (𝓝[>] (0 : ℝ)) (𝓝 (K * ‖Gr 0‖)) :=
      (hGr.norm.const_mul K).continuousAt.continuousWithinAt.tendsto
    exact (ge_of_tendsto (f := fun r => K * ‖Gr r‖) hl hBound).trans
      (mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _
        ((norm_nonneg (g 0 0)).trans (hM₁ 0))).mpr (fun y => by
          rw [hg 0 ⟨le_rfl, ht.1.le.trans ht.2⟩]
          exact hM₁ y)) hK)
  · let r := t / 2
    have hr : r ∈ Ioo 0 t := by constructor <;> dsimp only [r] <;> linarith [ht.1]
    have h := Proofs.two_mul_lag_mul_norm_covariantGradient_sq_le S act hLie hSkew
      hr.1 hr.2 ht.2 hBpos (hRest hr.1.le ht.2) x
    let K₀ (y : Torus2) := torusHeatKernel (t - r) (x - y)
    have hKc : Continuous K₀ :=
      (continuous_torusHeatKernel (sub_pos.mpr hr.2)).comp (continuous_const.sub continuous_id)
    have huC : Continuous (u r) := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hu.1 ⟨hr.1.le, hr.2.le.trans ht.2⟩).continuous
    have hM : 0 ≤ M₀ := (norm_nonneg (u 0 0)).trans (hM₀ 0)
    have hint : (∫ y, K₀ y * ‖u r y‖ ^ 2) ≤ M₀ ^ 2 := by
      refine (integral_mono
        ((hKc.mul (huC.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
        ((hKc.mul (continuous_const (y := M₀ ^ 2))).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        (fun y => ?_)).trans_eq ?_
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (ordinaryDyadic_scalar_value_internal act hSkew hB.1 hu hM₀
            ⟨hr.1.le, hr.2.le.trans ht.2⟩ y) 2)
          (torusHeatKernel_pos (sub_pos.mpr hr.2) _).le
      · change (∫ y, torusHeatKernel (t - r) (x - y) * M₀ ^ 2) = M₀ ^ 2
        let τ := Real.toNNReal (t - r)
        have hτ : (τ : ℝ) = t - r := Real.coe_toNNReal _ (sub_nonneg.mpr hr.2.le)
        have hb : 0 < τ := Real.toNNReal_pos.mpr (sub_pos.mpr hr.2)
        have hf := flatHeatEvolution_apply_pos_kernel_sub hb (ContinuousMap.const Torus2 (M₀ ^ 2)) x
        rw [flatHeatEvolution_const, ContinuousMap.const_apply, hτ] at hf
        simpa only [ContinuousMap.const_apply, smul_eq_mul] using hf.symm
    have he : Real.exp (2 * ∫ s in r..t, ⨆ z : Torus2,
        ‖Proofs.curvatureHeatPotential S act (B s) z‖) ≤ K ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) (hExp r hr) 2
    have hsq : (Real.sqrt t * ‖g t x‖) ^ 2 ≤ (K * M₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht.1.le, mul_pow]
      change 2 * (t - r) * ‖g t x‖ ^ 2 ≤ _ at h
      rw [show 2 * (t - r) = t by dsimp only [r]; ring] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hint (Real.exp_nonneg _)).trans
        (mul_le_mul_of_nonneg_right he (sq_nonneg _)))
    have hreal : Real.sqrt t * ‖g t x‖ ≤ K * M₀ :=
      (sq_le_sq₀ (by positivity) (mul_nonneg hK hM)).mp hsq
    rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.2 ht.1), mul_comm ‖g t x‖]
    exact hreal

end ScalarHeat

/-- Internal (#100; TeX L13585–13592). Interpolation of the two scalar
derivative bounds leaves the same horizon loss in both terms. -/
theorem ordinaryDyadic_scalar_interpolation_internal
    {β ν d t T N R Q X : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hd : 0 ≤ d)
    (ht : 0 < t) (htT : t ≤ T) (hN : 0 < N) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hDirect : X ≤ (R * Q * T ^ (-d)) * N ^ (1 - ν))
    (hSmooth : X ≤ (R * Q * T ^ (-d)) * (t ^ (-(1 / 2 : ℝ)) * N ^ (-ν))) :
    t ^ (d + (1 - β) / 2) * X ≤ R * Q * N ^ (β - ν) := by
  have hK : 0 ≤ R * Q * T ^ (-d) :=
    mul_nonneg (mul_nonneg hR hQ) (Real.rpow_nonneg (ht.trans_le htT).le _)
  have hmin := min_le_rpow_mul_rpow_one_sub
    (Real.rpow_nonneg hN.le (1 - ν))
    (show 0 ≤ t ^ (-(1 / 2 : ℝ)) * N ^ (-ν) by positivity) hβ hβ₁
  rw [Real.mul_rpow (by positivity : 0 ≤ t ^ (-(1 / 2 : ℝ))) (by positivity),
    ← Real.rpow_mul hN.le, ← Real.rpow_mul ht.le, ← Real.rpow_mul hN.le,
    mul_left_comm (N ^ _), ← Real.rpow_add hN] at hmin
  have hs : (1 - ν) * β + -ν * (1 - β) = β - ν := by ring
  have he : -(1 / 2 : ℝ) * (1 - β) = -((1 - β) / 2) := by ring
  rw [hs, he] at hmin
  have hX : X ≤ (R * Q * T ^ (-d)) * (t ^ (-((1 - β) / 2)) * N ^ (β - ν)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hmin hK)
    rcases le_total (N ^ (1 - ν)) (t ^ (-(1 / 2 : ℝ)) * N ^ (-ν)) with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      simpa only [mul_assoc] using hSmooth
  calc
    _ ≤ t ^ (d + (1 - β) / 2) *
        ((R * Q * T ^ (-d)) * (t ^ (-((1 - β) / 2)) * N ^ (β - ν))) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    _ = (t ^ d * T ^ (-d)) * (R * Q * N ^ (β - ν)) := by
      rw [show t ^ (d + (1 - β) / 2) *
          ((R * Q * T ^ (-d)) * (t ^ (-((1 - β) / 2)) * N ^ (β - ν))) =
          (t ^ (d + (1 - β) / 2) * t ^ (-((1 - β) / 2))) *
            (T ^ (-d) * (R * Q * N ^ (β - ν))) by ring,
        ← Real.rpow_add ht, add_neg_cancel_right]
      ring
    _ ≤ _ := by
      have hT := ht.trans_le htT
      have hw : t ^ d * T ^ (-d) ≤ 1 := by
        rw [Real.rpow_neg hT.le, ← div_eq_mul_inv,
          div_le_one (Real.rpow_pos_of_pos hT d)]
        exact Real.rpow_le_rpow ht.le htT hd
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (by positivity :
        0 ≤ R * Q * N ^ (β - ν))

/-- Internal (#100; TeX L13595–13606). A correction weighted by the time
power w/2 retains the full Hölder exponent when w ≤ 1 − β. -/
theorem ordinaryDyadic_curvature_weight_internal
    {β d w t T K X : ℝ} (hd : 0 ≤ d) (hw : w ≤ 1 - β)
    (ht : 0 < t) (htT : t ≤ T) (hX₀ : 0 ≤ X)
    (hX : t ^ (w / 2) * X ≤ K * T ^ (-d - (1 - w) / 2)) :
    t ^ (d + (1 - β) / 2) * X ≤ K * T ^ (-β / 2) := by
  let e := d + (1 - β - w) / 2
  have he : 0 ≤ e := by dsimp only [e]; linarith
  have hT := ht.trans_le htT
  calc
    _ = t ^ e * (t ^ (w / 2) * X) := by
      rw [← mul_assoc, ← Real.rpow_add ht]
      congr 2
      dsimp only [e]
      ring
    _ ≤ T ^ e * (K * T ^ (-d - (1 - w) / 2)) :=
      mul_le_mul (Real.rpow_le_rpow ht.le htT he) hX (by positivity) (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hT]
      congr 2
      dsimp only [e]
      ring

section WeightedSummation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal (#100; TeX L13592–13606). Summable majorants transfer through
bounded linear evaluations of the value and spatial derivative. -/
theorem ordinaryDyadic_covHolderNormOf_le_internal {α T A G : ℝ} (hT : 0 < T)
    {D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E}
    (U : C(Torus2, E) →L[ℝ] C(Icc (0 : ℝ) T, C(Torus2, E)))
    {g : ℕ → C(Torus2, E)} {f : C(Torus2, E)} (hg : HasSum g f)
    {a b : ℕ → ℝ} (ha : HasSum a A) (hb : HasSum b G)
    (hJet : ∀ t ∈ Ioc 0 T, ∀ x i, ∃ P : C(Torus2, E) →L[ℝ] E,
      ∀ F, P F = D t i (IccExtend hT.le (⇑(U F)) t : C(Torus2, E)) x)
    (hValue : ∀ j t, t ∈ Ioc 0 T → ∀ x,
      min (t ^ (-α / 2)) 1 * ‖IccExtend hT.le (U (g j)) t x‖ ≤ a j)
    (hGrad : ∀ j t, t ∈ Ioc 0 T → ∀ x i,
      t ^ ((-α + 1) / 2) *
        ‖D t i (IccExtend hT.le (⇑(U (g j))) t : C(Torus2, E)) x‖ ≤ b j) :
    covHolderNormOf D α T (fun t x => IccExtend hT.le (U f) t x) ≤
      max (ENNReal.ofReal A) (ENNReal.ofReal G + ENNReal.ofReal G) := by
  have hsum (P : C(Torus2, E) →L[ℝ] E) {k S : ℝ} (hk : 0 ≤ k)
      {c : ℕ → ℝ} (hc : HasSum c S) (h : ∀ j, k * ‖P (g j)‖ ≤ c j) :
      k * ‖P f‖ ≤ S := by
    have hMap := (k • P).hasSum hg
    have hnorm (j : ℕ) : ‖(k • P) (g j)‖ ≤ c j := by
      simpa only [smul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hk] using h j
    have hs := hc.summable.of_nonneg_of_le (fun j => norm_nonneg ((k • P) (g j))) hnorm
    have htotal := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hnorm hc.summable)
    rw [hMap.tsum_eq, hc.tsum_eq, smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hk] at htotal
    exact htotal
  unfold covHolderNormOf
  apply max_le_max
  · refine iSup₂_le fun t ht => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    have hk : 0 ≤ min (t ^ (-α / 2)) 1 := le_min (Real.rpow_nonneg ht.1.le _) zero_le_one
    let P := (ContinuousMap.evalCLM ℝ x).comp
      ((ContinuousMap.evalCLM ℝ (⟨t, ht.1.le, ht.2⟩ : Icc 0 T)).comp U)
    have hP (F : C(Torus2, E)) : P F = IccExtend hT.le (U F) t x := by
      rw [IccExtend_of_mem _ _ ⟨ht.1.le, ht.2⟩]
      rfl
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hk]
    change ENNReal.ofReal (min (t ^ (-α / 2)) 1 * ‖IccExtend hT.le (U f) t x‖) ≤ _
    rw [← hP]
    exact ENNReal.ofReal_le_ofReal (hsum P hk ha fun j => by
      rw [hP]
      exact hValue j t ht x)
  · refine iSup₂_le fun t ht => ?_
    rw [Fin.sum_univ_two, mul_add]
    have hDir (i : Fin 2) : ENNReal.ofReal (min (t ^ ((-α + 1) / 2)) 1) *
        (⨆ x : Torus2, ‖D t i (IccExtend hT.le (⇑(U f)) t : C(Torus2, E)) x‖ₑ) ≤
          ENNReal.ofReal G := by
      rw [ENNReal.mul_iSup]
      refine iSup_le fun x => ?_
      obtain ⟨P, hP⟩ := hJet t ht x i
      have hk := Real.rpow_nonneg ht.1.le ((-α + 1) / 2)
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (le_min hk zero_le_one), ← hP]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
          (hsum P hk hb fun j => by rw [hP]; exact hGrad j t ht x i))
    exact add_le_add (hDir 0) (hDir 1)

end WeightedSummation

section CurvedCorrection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; TeX L13595–13606). The polynomial in the logarithmic
curvature bound consumes only the prescribed half of the horizon loss. -/
private theorem exists_ordinaryDyadic_log_bound {d : ℝ} (hd : 0 < d) :
    ∃ C > (0 : ℝ), ∀ {ε T : ℝ}, ε ≤ 1 → 0 < T → T ≤ 1 →
      let u := 6 * Real.sqrt ε * |Real.log T|
      (1 + u) * u ≤ C * T ^ (-(d / 2)) := by
  let a := d / 4
  have ha : 0 < a := by dsimp only [a]; positivity
  refine ⟨(1 + 6 / a) ^ 2, by positivity, ?_⟩
  intro ε T hε hT hT₁ u
  let y := |Real.log T|
  have hy : 0 ≤ y := abs_nonneg _
  have hs := Real.sqrt_le_sqrt hε
  rw [Real.sqrt_one] at hs
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have h6 : u ≤ 6 * y := by
    change 6 * Real.sqrt ε * y ≤ _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hy) (by norm_num)
  have he₁ : 1 ≤ Real.exp (a * y) := Real.one_le_exp (by positivity)
  have he₂ : a * y ≤ Real.exp (a * y) := (le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp (a * y))
  have hbound : 1 + u ≤ (1 + 6 / a) * Real.exp (a * y) := by
    rw [add_mul, one_mul]
    apply add_le_add he₁ (h6.trans _)
    have h := mul_le_mul_of_nonneg_left he₂ (by positivity : 0 ≤ 6 / a)
    convert h using 1
    field_simp
  calc
    _ ≤ (1 + u) ^ 2 := by nlinarith
    _ ≤ ((1 + 6 / a) * Real.exp (a * y)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbound 2
    _ = _ := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, Real.rpow_def_of_pos hT]
      congr 2
      dsimp only [a, y]
      rw [abs_of_nonpos (Real.log_nonpos hT.le hT₁)]
      ring

/-- Internal (#100; TeX L13595–13606). On the smooth admissible horizon the
first derivative of the curved-minus-scalar heat solution obeys the full-range
correction estimate. The threshold is selected before the regularity exponent. -/
theorem exists_ordinaryDyadic_curvature_correction_internal
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {d : ℝ} (hd : 0 < d) :
    ∃ ε₁ > (0 : ℝ), ∀ {β : ℝ}, 0 < β → β < 1 →
      ∃ C > (0 : ℝ), ∀ {ε δ r γ₀ T : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn},
        0 < ε → ε ≤ ε₁ → IsSmoothYMFlowFrom S A B → 0 < T →
        T ≤ (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal →
        ∀ {p q : ℝ → Torus2 → OneFormVal E},
          IsClassicalSolOn (fun t => covLapOneForm act (B t)) (Icc 0 T) p →
          IsClassicalSolOn (fun t => covLapCurv S act (B t)) (Icc 0 T) q →
          p 0 = q 0 →
          ∀ t ∈ Ioc 0 T, ∀ x i,
            ENNReal.ofReal (t ^ (d + (1 - β) / 2) *
              ‖covD (oneFormAct act) (B t) i (q t - p t) x‖) ≤
              ENNReal.ofReal (C * T ^ (-β / 2)) * (⨆ y, ‖p 0 y‖ₑ) := by
  obtain ⟨C₀, hC₀, C₁, hC₁, hComparison⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (Proofs.eventually_exists_weighted_covariantGradient_heatDifference_le S act hLie hSkew)).exists
  obtain ⟨ε₀, hε₀, hLoss⟩ := IsSmoothYMFlowFrom.exists_gronwallPertLoss_toReal_le_rpow_neg
    S hC₀ (show 0 < d / 2 by positivity)
  obtain ⟨C₂, hC₂, hLog⟩ := exists_ordinaryDyadic_log_bound hd
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ one_half_pos, ?_⟩
  intro β hβ hβ₁
  let w := 1 - β
  have hw : 0 < w := sub_pos.mpr hβ₁
  have hw₁ : w < 1 := by dsimp only [w]; linarith
  obtain ⟨C₃, hC₃, hWeighted⟩ :=
    IsSmoothYMFlowFrom.exists_weightedCurvatureNorm_le_of_le_min_timeScale S hw
  refine ⟨C₁ * C₃ * C₂, by positivity, ?_⟩
  intro ε δ r γ₀ T A B hε hε₁ hB hT hTime p q hp hq hEq t ht x i
  let F := fun s => curvature S (B s)
  let b := (1 - w) / 2
  let W := fun s y i j => s ^ (-b) • F s y i j
  let u := 6 * Real.sqrt ε * |Real.log T|
  let G := gronwallFactor C₀ F 0 T
  let D := ⨆ y, ‖p 0 y‖ₑ
  let X := ‖covD (oneFormAct act) (B t) i (q t - p t) x‖
  have hClosed : IsYMFlowOn S (Icc 0 T) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  have hHalf := hε₁.trans (min_le_right _ _)
  have hT₁ : T ≤ 1 := hTime.trans (by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
      ((min_le_right _ _).trans (timeScale2_le_one_of_isSmoothYMFlowFrom S ε hB) :
        min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A) ≤ 1))
  have hG : G ≤ ENNReal.ofReal (T ^ (-(d / 2))) := by
    refine (gronwallFactor_le_gronwallPertLoss S C₀ T B 2).trans ?_
    rw [← ENNReal.ofReal_toReal (gronwallPertLoss_ne_top_of_isYMFlowOn S hT hClosed)]
    exact ENNReal.ofReal_le_ofReal
      (hLoss hB hε (hε₁.trans (min_le_left _ _)) hHalf hT hTime)
  have hW : curvNorm S B W 0 T 1 ≤ ENNReal.ofReal (C₃ * C₂ * T ^ (-b - d / 2)) := by
    have h := hWeighted (Φ := (0 : Torus2 → V)) hB hε hHalf hT hTime
    rw [show -(1 - w) / 2 = -b by dsimp only [b]; ring] at h
    change ENNReal.ofReal (T ^ b) * curvNorm S B W 0 T 1 ≤
      ENNReal.ofReal (C₃ * (1 + u) * u) at h
    have h' := mul_le_mul_right h (ENNReal.ofReal (T ^ (-b)))
    have hcancel : ENNReal.ofReal (T ^ (-b)) * ENNReal.ofReal (T ^ b) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT,
        neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)] at h'
    refine h'.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = C₃ * T ^ (-b) * ((1 + u) * u) := by ring
      _ ≤ C₃ * T ^ (-b) * (C₂ * T ^ (-(d / 2))) :=
        mul_le_mul_of_nonneg_left (hLog (hHalf.trans (by norm_num)) hT hT₁) (by positivity)
      _ = _ := by rw [sub_eq_add_neg (-b) (d / 2), Real.rpow_add hT]; ring
  have hRaw : ENNReal.ofReal (t ^ (w / 2) * X) ≤ ENNReal.ofReal C₁ *
      G * curvNorm S B W 0 T 1 * D := by
    have h := hComparison (α := w) hT ⟨hw.le, hw₁⟩ hClosed hp hq hEq
    simp only [ofReal_norm] at h
    apply le_trans _ h
    refine le_iSup_of_le (⟨t, ht⟩ : Ioc 0 T) (le_iSup_of_le x ?_)
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.1.le _)
    exact Finset.single_le_sum (f := fun j => ‖covD (oneFormAct act) (B t) j (q t - p t) x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hPoint : ENNReal.ofReal (t ^ (w / 2) * X) ≤
      ENNReal.ofReal (C₁ * C₃ * C₂ * T ^ (-d - b)) * D := by
    refine hRaw.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hG) hW) le_rfl).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hC₁.le,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₁ * T ^ (-(d / 2)))]
    congr 2
    rw [show -d - b = -(d / 2) + (-b - d / 2) by ring, Real.rpow_add hT]
    ring
  rw [show d + (1 - β) / 2 = d + w / 2 from rfl, Real.rpow_add ht.1, mul_assoc,
    ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.1.le ht.2 hd.le))
    hPoint).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
  congr 2
  rw [show T ^ d * (C₁ * C₃ * C₂ * T ^ (-d - b)) =
    (C₁ * C₃ * C₂) * (T ^ d * T ^ (-d - b)) by ring, ← Real.rpow_add hT,
    show d + (-d - b) = -β / 2 by dsimp only [b, w]; ring]

end CurvedCorrection

section ScalarProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; TeX L13580–13592). The weighted derivative estimate on a
single block of the scalar evolution. -/
private theorem ordinaryDyadic_scalar_block_gradient_internal
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    {u : ℝ → Torus2 → E} (hu : IsClassicalSolOn (fun s => covLap act (B s)) (Icc 0 T) u)
    {β ν d N Q t : ℝ} (hd : 0 ≤ d) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hN : 0 < N) (hQ : 0 ≤ Q) (ht : t ∈ Ioc 0 T)
    (hExp : ∀ r ∈ Ioo 0 t, Real.exp (∫ s in r..t, ⨆ z : Torus2,
      ‖Proofs.curvatureHeatPotential S act (B s) z‖) ≤ T ^ (-d))
    (hVal : ∀ x, ‖u 0 x‖ ≤ N ^ (-ν) * Q)
    (hDeriv : ∀ x i, ‖covD act (B 0) i (u 0) x‖ ≤ N ^ (1 - ν) * Q)
    (x : Torus2) (i : Fin 2) :
    t ^ ((-(β - 2 * d) + 1) / 2) * ‖covD act (B t) i (u t) x‖ ≤
      2 * Q * N ^ (β - ν) := by
  have h₁ (x : Torus2) : ‖covariantGradient act (B 0) (u 0) x‖ ≤ 2 * (N ^ (1 - ν) * Q) := by
    let k := N ^ (1 - ν) * Q
    have hk : 0 ≤ k := mul_nonneg (Real.rpow_nonneg hN.le _) hQ
    rw [covariantGradient, PiLp.norm_eq_of_L2]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    simp only [Fin.sum_univ_two]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hDeriv x 0) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hDeriv x 1) 2, sq_nonneg k]
  have he := ordinaryDyadic_scalar_gradient_internal S act hLie hSkew hB hq
    hu ht (Real.rpow_nonneg (ht.1.trans_le ht.2).le _) hExp hVal h₁ x
  have hi := PiLp.norm_apply_le (covariantGradient act (B t) (u t) x) i
  change ‖covD act (B t) i (u t) x‖ ≤ _ at hi
  rw [show (-(β - 2 * d) + 1) / 2 = d + (1 - β) / 2 by ring]
  exact ordinaryDyadic_scalar_interpolation_internal hβ hβ₁ hd ht.1 ht.2 hN zero_le_two hQ
    (hi.trans (he.1.trans_eq (by ring)))
    (hi.trans (he.2.trans (by
      rw [show 2 * Q * T ^ (-d) * (t ^ (-(1 / 2 : ℝ)) * N ^ (-ν)) =
        2 * (T ^ (-d) * (N ^ (-ν) * Q) * t ^ (-(1 / 2 : ℝ))) by ring]
      exact le_mul_of_one_le_left (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (ht.1.trans_le ht.2).le _)
          (mul_nonneg (Real.rpow_nonneg hN.le _) hQ))
        (Real.rpow_nonneg ht.1.le _)) (by norm_num))))

/-- Internal (#100; TeX L13575–13592). The scalar projection for any
Lie-compatible skew action, with the smallness threshold uniform in β and ν. -/
theorem exists_ordinaryDyadic_scalar_projection_internal
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {d : ℝ} (hd : 0 < d) :
    ∃ ε₁ > (0 : ℝ), ∀ {β ν : ℝ}, 2 * d ≤ β → β < ν → ν ≤ 1 →
      ∃ C > (0 : ℝ), ∀ {ε δ r γ₀ κ : ℝ} {A : Torus2 → Conn},
        0 < ε → ε ≤ ε₁ → 0 < δ → 0 < κ →
        ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) →
        ∀ (J : ℕ) (h : ℕ → Torus2 → E) (v : TestDual E), IsDyadicSum J h v →
        globalCovHolderNorm S act κ (β - 2 * d) ε δ r γ₀ A v ≤
          ENNReal.ofReal (C * ((2 : ℝ) ^ J) ^ (β - ν)) *
            dyadicJetBound (covD act A) J ν h := by
  let C₀ : ℝ := 2 * ‖act.toContinuousBilinearMap‖
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  obtain ⟨ε₀, hε₀, hLoss⟩ := IsSmoothYMFlowFrom.exists_gronwallPertLoss_toReal_le_rpow_neg
    S hC₀ hd
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ one_half_pos, ?_⟩
  intro β ν hβ hβν hν
  have hβ₀ : 0 ≤ β := by linarith
  have hν₀ : 0 < ν := hβ₀.trans_lt hβν
  let c := (1 - (2 : ℝ) ^ (β - ν))⁻¹
  have hc : 0 < c := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hβν)))
  refine ⟨4 * c, by positivity, ?_⟩
  intro ε δ r γ₀ κ A hε hε₁ hδ hκ hA J h v hv
  let Q := dyadicJetBound (covD act A) J ν h
  by_cases hQ : Q = ⊤
  · change _ ≤ ENNReal.ofReal (4 * c * ((2 : ℝ) ^ J) ^ (β - ν)) * Q
    rw [hQ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  obtain ⟨B, hB⟩ := (existsUnique_isSmoothYMFlowFrom S hA).1
  let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
  have hT : 0 < T := ENNReal.toReal_pos (timeScale_pos S r γ₀ hε hδ hA).ne'
    (AdmissibleRestart.min_timeScale_ne_top S ε δ r γ₀ A 0)
  have hBclosed : IsYMFlowOn S (Icc 0 T) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  have hBpos : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hBclosed.1.mono (prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun s hs => hBclosed.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  obtain ⟨q, hq⟩ := (Proofs.exists_isCovHeatKernelCurv_and_unique_on_of_smooth_skewAction
    S act hSkew hBpos.1).1
  obtain ⟨g, f, hg, hf, hsum⟩ := hv.exists_hasSum_continuous_internal hν₀ hQ
  obtain ⟨U, hInit, hProp, hSol, hJet⟩ :=
    exists_ordinaryDyadic_covariantHeatPath_internal hT act hBclosed.1
      (fun _ _ => 0) contDiffOn_const
  simp only [zero_apply, add_zero] at hProp hSol
  let p (f : C(Torus2, E)) (t : ℝ) (x : Torus2) := IccExtend hT.le (U f) t x
  have hGr : ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T →
      Real.exp (∫ a in s..t, ⨆ z : Torus2,
        ‖Proofs.curvatureHeatPotential S act (B a) z‖) ≤ T ^ (-d) := by
    intro s t hs hst ht
    let F := fun t => curvature S (B t)
    have he := ofReal_exp_curvatureHeatPotential_act_le_gronwallFactor S act B
      zero_le_one hst.le
    rw [one_mul, one_mul] at he
    refine (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hT.le _)).mp ?_
    refine he.trans ((gronwallFactor_mono_interval hC₀ F hs.le ht).trans
      ((gronwallFactor_le_gronwallPertLoss S C₀ T B 2).trans ?_))
    rw [← ENNReal.ofReal_toReal (gronwallPertLoss_ne_top_of_isYMFlowOn S hT hBclosed)]
    exact ENNReal.ofReal_le_ofReal (hLoss hB hε (hε₁.trans (min_le_left _ _))
      (hε₁.trans (min_le_right _ _)) hT (show T ≤ T from le_rfl))
  let a (j : ℕ) := (2 : ℝ) ^ (((J + j : ℕ) : ℝ) * (β - ν)) * (2 * Q.toReal)
  let C : ℝ := ((2 : ℝ) ^ J) ^ (β - ν) * c * (2 * Q.toReal)
  have ha : HasSum a C :=
    (hasSum_dyadic_rpow J (sub_neg.mpr hβν)).mul_right _
  have hBlock (j : ℕ) : IsClassicalSolOn (fun s => covLap act (B s)) (Icc 0 T) (p (g j)) :=
    hSol (g j) (by rw [hg j]; exact hv.1 (J + j))
  have hZero (j : ℕ) : p (g j) 0 = h (J + j) := by
    funext x
    dsimp only [p]
    rw [IccExtend_of_mem _ _ ⟨le_rfl, hT.le⟩, hInit, ← hg j]
  have hValue (j : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      min (t ^ (-(β - 2 * d) / 2)) 1 * ‖p (g j) t x‖ ≤ a j := by
    let N : ℝ := (2 : ℝ) ^ (J + j)
    have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
    have hPoint := ordinaryDyadic_scalar_value_internal act hSkew hBclosed.1 (hBlock j)
      (fun x => by rw [hZero]; exact (dyadicJetBound_block hQ j).1 x)
      (Ioc_subset_Icc_self ht) x
    refine (mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _)).trans (hPoint.trans ?_)
    dsimp only [a]
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hn := Real.rpow_le_rpow_of_exponent_le hN (show -ν ≤ β - ν by linarith)
    exact mul_le_mul hn (by linarith [show 0 ≤ Q.toReal from ENNReal.toReal_nonneg])
      ENNReal.toReal_nonneg (Real.rpow_nonneg (zero_le_one.trans hN) _)
  have hGrad (j : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) (i : Fin 2) :
      t ^ ((-(β - 2 * d) + 1) / 2) * ‖covD act (B t) i (p (g j) t) x‖ ≤ a j := by
    let N : ℝ := (2 : ℝ) ^ (J + j)
    have hN : 0 < N := by dsimp only [N]; positivity
    have h₀ (x : Torus2) : ‖p (g j) 0 x‖ ≤ N ^ (-ν) * Q.toReal := by
      rw [hZero]
      exact (dyadicJetBound_block hQ j).1 x
    have h₁ (x : Torus2) (i : Fin 2) : ‖covD act (B 0) i (p (g j) 0) x‖ ≤
        N ^ (1 - ν) * Q.toReal := by
      rw [hB.2, hZero]
      exact (dyadicJetBound_block hQ j).2 x i
    have hBound := ordinaryDyadic_scalar_block_gradient_internal S act hLie hSkew hBclosed hq
      (hBlock j) hd.le hβ₀ (hβν.le.trans hν) hN ENNReal.toReal_nonneg ht
      (fun s hs => hGr hs.1 hs.2 ht.2) h₀ h₁ x i
    dsimp only [a]
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    simpa only [N, mul_comm (2 * Q.toReal)] using hBound
  have hNorm := ordinaryDyadic_covHolderNormOf_le_internal hT U hsum ha ha hJet hValue hGrad
  have hGlobal : globalCovHolderNorm S act κ (β - 2 * d) ε δ r γ₀ A v ≤
      max (ENNReal.ofReal C) (ENNReal.ofReal C + ENNReal.ofReal C) := by
    unfold globalCovHolderNorm
    refine iInf_le_of_le B (iInf_le_of_le hB ?_)
    unfold covHolderNorm
    refine iInf_le_of_le (p f) (iInf_le_of_le (hProp f hκ hf) hNorm)
  refine hGlobal.trans ?_
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) hc.le)
    (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
  rw [← ENNReal.ofReal_add hC hC]
  change _ ≤ ENNReal.ofReal (4 * c * ((2 : ℝ) ^ J) ^ (β - ν)) * Q
  rw [← ENNReal.ofReal_toReal hQ, ← ENNReal.ofReal_mul (by positivity)]
  apply max_le
  · exact ENNReal.ofReal_le_ofReal (by dsimp only [C]; nlinarith [hC])
  · exact ENNReal.ofReal_le_ofReal (by dsimp only [C]; ring_nf; rfl)

end ScalarProjection

section ConnectionProjection

/-- Internal (#100; TeX L13580–13606). The coefficient of the curvature
in the Gronwall factor for an action. -/
private noncomputable def ordinaryDyadic_action_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) : ℝ :=
  2 * ‖act.toContinuousBilinearMap‖

/-- Internal (#100; TeX L13596–13606). Use the divergence-form evolution
for the curvature-coupled operator, including its continuous initial trace. -/
private theorem exists_ordinaryDyadic_curvedHeatPath_internal
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → Conn}
    (hB : IsYMFlowOn S (Icc 0 T) B) :
    ∃ U : C(Torus2, Conn) →L[ℝ] C(Icc (0 : ℝ) T, C(Torus2, Conn)),
      (∀ f, U f ⟨0, le_rfl, hT.le⟩ = f) ∧
      (∀ (f : C(Torus2, Conn)) {u : TestDual Conn} {κ : ℝ}, 0 < κ → IsRepresentedBy u f →
        IsCovHeatPropagationCurv S S.bracket κ T B u (fun t x => IccExtend hT.le (U f) t x)) ∧
      (∀ f : C(Torus2, Conn), ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) →
        IsClassicalSolOn (fun t => covLapCurv S S.bracket (B t)) (Icc 0 T)
          (fun t x => IccExtend hT.le (U f) t x)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x i,
        ∃ M : C(Torus2, Conn) →L[ℝ] Conn, ∀ f,
          M f = covD (oneFormAct S.bracket) (B t) i
            (IccExtend hT.le (⇑(U f)) t : C(Torus2, Conn)) x) := by
  let a := S.bracket.toContinuousBilinearMap
  let D (j : Fin 2) (t : ℝ) := covLapCurvFirstOrder a (B t) j
  let c (t : ℝ) := covLapCurvDivergencePotential S a (B t)
  have hD (j : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => D j z.1 (torusProj z.2))
        (Icc 0 T ×ˢ univ) := contDiffOn_covLapCurvFirstOrder_lift a hB.1 j
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => c z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ) := by
    rw [contDiffOn_infty]
    intro k
    have hZ := contDiffOn_covLapCurvZerothOrder_lift S a hT (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hB.1) k.succ)
    have hPartial (j : Fin 2) := contDiffOn_torusPartial_lift (f := D j) hT (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp (hD j)) k.succ) j
    simpa only [c, D, covLapCurvDivergencePotential, Fin.sum_univ_two] using
      hZ.sub ((hPartial 0).add (hPartial 1))
  obtain ⟨U, hInit, hOpen, hClosed, hJet⟩ := exists_dyadic_heatPath_internal hT D c hD hc
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp a.toLinearMap = S.bracket := by
    ext X v
    exact S.bracket.toContinuousBilinearMap_apply X v
  have hSolve (f : C(Torus2, Conn)) {I : Set ℝ} (hI : I ⊆ Icc 0 T)
      (hf : IsClassicalSolOn (torusDivergenceHeatOperator D c) I
        (fun t x => IccExtend hT.le (U f) t x)) :
      IsClassicalSolOn (fun t => covLapCurv S S.bracket (B t)) I
        (fun t x => IccExtend hT.le (U f) t x) := by
    refine ⟨hf.1, fun t ht x => ?_⟩
    have hBs : ContDiff ℝ 1 (B t ∘ torusProj) :=
      (contDiff_torusLift_slice (f := B) hB.1 (hI (interior_subset ht))).of_le (by simp)
    have hfs := contDiff_torusLift_slice (f := fun t x => IccExtend hT.le (U f) t x)
      hf.1 (interior_subset ht)
    refine (hf.2 t ht x).congr_deriv ?_
    simpa only [hAct, torusDivergenceHeatOperator, D, c, covLapCurvDivergencePotential,
      sub_add_cancel, Finset.sum_add_distrib, add_assoc] using
      (covLapCurv_eq_sum_torusPartial_add S a hBs (hfs.of_le (by simp)) x).symm
  refine ⟨U, hInit, ?_, fun f hf => hSolve f Subset.rfl (hClosed f hf), ?_⟩
  · intro f u κ hκ hu
    apply isPropagationFrom_of_continuous_heatPath hκ hT (U f) _
      (hSolve f Ioc_subset_Icc_self (hOpen f))
    rw [hInit]
    exact hu
  · intro t ht x i
    obtain ⟨J, hJ⟩ := hJet t ht x i
    let V := (ContinuousMap.evalCLM ℝ x).comp
      ((ContinuousMap.evalCLM ℝ (⟨t, ht.1.le, ht.2⟩ : Icc 0 T)).comp U)
    let act := oneFormAct S.bracket
    refine ⟨J + (act.toContinuousBilinearMap (B t x i)).comp V, fun f => ?_⟩
    change J f + act.toContinuousBilinearMap (B t x i) (U f ⟨t, ht.1.le, ht.2⟩ x) = _
    rw [hJ, covD, IccExtend_of_mem hT.le (U f) ⟨ht.1.le, ht.2⟩]
    exact congrArg (_ + ·) (act.toContinuousBilinearMap_apply _ _)

/-- Internal (#100; TeX L13580–13606). Turn the smooth horizon loss into a
bound for the exponential of the integrated curvature potential. -/
private theorem ordinaryDyadic_exp_bound_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {C₀ T d : ℝ}
    {B : ℝ → Torus2 → Conn} (hC₀ : 0 ≤ C₀) (hAct : ordinaryDyadic_action_rate act ≤ C₀)
    (hT : 0 < T) (hH : gronwallPertLoss S C₀ T B 2 ≤ ENNReal.ofReal (T ^ (-d)))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    Real.exp (∫ r in s..t, ⨆ z : Torus2, ‖Proofs.curvatureHeatPotential S act (B r) z‖) ≤
      T ^ (-d) := by
  have hh := ofReal_exp_curvatureHeatPotential_act_le_gronwallFactor S act B zero_le_one hst.le
  rw [one_mul, one_mul] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hT.le _)).mp
    (hh.trans ((gronwallFactor_mono_const hAct _ _ _).trans
      ((gronwallFactor_mono_interval hC₀ _ hs.le ht).trans
        ((gronwallFactor_le_gronwallPertLoss S C₀ T B 2).trans hH))))

/-- Internal (#100; TeX L13596–13606). Smooth-slice derivatives for the
componentwise action agree with the derivative in the frozen connection norm. -/
private theorem ordinaryDyadic_covDOneForm_eq_internal (S : YMHSetting n 𝔤 V)
    {A u : Torus2 → Conn} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (i : Fin 2) :
    covD (oneFormAct S.bracket) A i u = covDOneForm S.bracket A i u := by
  funext x
  exact PiLp.ext fun j => Proofs.covariantDerivativeWord_oneFormAct_apply S.bracket hA hu [i] x j

/-- Internal (#100; TeX L13596–13606). The representation of a classical
curvature heat solution extends the supremum bound to data at time zero. -/
private theorem ordinaryDyadic_curved_value_internal (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {u : ℝ → Torus2 → Conn} (hu : IsClassicalSolOn (fun s => covLapCurv S S.bracket (B s))
      (Icc 0 T) u) {t K M : ℝ} (ht : t ∈ Ioc 0 T) (hK : 0 ≤ K)
    (hExp : ∀ r ∈ Ioo 0 t, Real.exp (∫ s in r..t, ⨆ z : Torus2,
      ‖Proofs.curvatureHeatPotential S S.bracket (B s) z‖) ≤ K)
    (hM : ∀ y, ‖u 0 y‖ ≤ M) (x : Torus2) :
    ‖u t x‖ ≤ K * M := by
  obtain ⟨U, hU, hEq, -⟩ := Proofs.kernel_bundle_classical (ht.1.le.trans ht.2) hu
  have hPt : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖u t x‖ ≤ K * ‖U r‖ := by
    filter_upwards [Ioo_mem_nhdsGT ht.1] with r hr
    have hSub : Icc r T ⊆ Ioc 0 T :=
      fun _ hs => ⟨hr.1.trans_le hs.1, hs.2⟩
    have hRest := Icc_subset_Icc_left (b := T) hr.1.le
    have huz : IsClassicalSolOn (fun s => covLapCurv S S.bracket (B s)) (Icc r T) u :=
      ⟨hu.1.mono (prod_mono hRest Subset.rfl), fun s hs => hu.2 s (interior_mono hRest hs)⟩
    have h := Proofs.integral_covHeatKernelCurv_apply_classical_eq S S.bracket
      S.inner_bracket_left hq le_rfl hr.1 hr.2 ht.2
        (hB.1.mono (prod_mono hSub Subset.rfl)) huz x
    rw [← hEq r ⟨hr.1.le, hr.2.le.trans ht.2⟩] at h
    rw [← h]
    have hbound := (Proofs.integrable_and_norm_integral_isCovHeatKernelCurv_apply_le
      S S.bracket S.inner_bracket_left hB hq hr.1 hr.2 ht.2 (U r).continuous
      (U r).norm_coe_le_norm x).2
    exact hbound.trans (mul_le_mul_of_nonneg_right (hExp r hr) (norm_nonneg _))
  have hl : Tendsto (fun r => K * ‖U r‖) (𝓝[>] (0 : ℝ)) (𝓝 (K * ‖U 0‖)) :=
    (hU.norm.const_mul K).continuousAt.continuousWithinAt.tendsto
  refine (ge_of_tendsto hl hPt).trans (mul_le_mul_of_nonneg_left ?_ hK)
  refine (ContinuousMap.norm_le _ ((norm_nonneg (u 0 0)).trans (hM 0))).mpr fun y => ?_
  rw [hEq 0 ⟨le_rfl, ht.1.le.trans ht.2⟩]
  exact hM y

/-- Internal (#100; TeX L13596–13606). The curved value term costs at most
the inverse horizon power in the connection estimate. -/
private theorem ordinaryDyadic_curved_value_weight_internal {T d β D k X : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hβ : 2 * d ≤ β) (hD : 1 ≤ D) (hk : 0 ≤ k)
    (hX : X ≤ T ^ (-d) * k) : X ≤ D * T ^ (-β / 2) * k := by
  refine hX.trans (mul_le_mul_of_nonneg_right ?_ hk)
  exact (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith)).trans
    (le_mul_of_one_le_left (Real.rpow_nonneg hT.le _) hD)

/-- Internal (#100; TeX L13602–13606). Add the scalar derivative estimate to
the curvature correction on one dyadic block. -/
private theorem ordinaryDyadic_connection_block_gradient_internal
    (S : YMHSetting n 𝔤 V) {A p q : Torus2 → Conn}
    (hp : ContDiff ℝ 1 (p ∘ torusProj))
    (hq : ContDiff ℝ 1 (q ∘ torusProj))
    {t k L R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (x : Torus2) (i : Fin 2)
    (hScalar : t ^ k * ‖covD (oneFormAct S.bracket) A i p x‖ ≤ L)
    (hCurved : ENNReal.ofReal (t ^ k * ‖covD (oneFormAct S.bracket) A i (q - p) x‖) ≤
      ENNReal.ofReal R) :
    t ^ k * ‖covD (oneFormAct S.bracket) A i q x‖ ≤ L + R := by
  have h := (ENNReal.ofReal_le_ofReal_iff hR).mp hCurved
  rw [covD_sub_of_contDiff (oneFormAct S.bracket) A hq hp i, Pi.sub_apply] at h
  let x₁ := covD (oneFormAct S.bracket) A i q x
  let x₂ := covD (oneFormAct S.bracket) A i p x
  calc
    _ ≤ t ^ k * (‖x₁ - x₂‖ + ‖x₂‖) :=
      mul_le_mul_of_nonneg_left (norm_le_norm_sub_add x₁ x₂) (Real.rpow_nonneg ht.le _)
    _ = t ^ k * ‖x₂‖ + t ^ k * ‖x₁ - x₂‖ := by rw [mul_add, add_comm]
    _ ≤ _ := add_le_add hScalar h

/-- Internal (#100; TeX L13557–13606). On a fixed smooth slab, combine the
scalar estimate and curvature correction before summing the connection tail. -/
private theorem ordinaryDyadic_connection_projection_on_slab_internal
    (S : YMHSetting n 𝔤 V) {d β ν κ T C₁ : ℝ} (hd : 0 < d) (hβ : 2 * d ≤ β)
    (hβν : β < ν) (hν : ν ≤ 1) (hκ : 0 < κ) (hT : 0 < T) (hT₁ : T ≤ 1)
    {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn} (hB : IsSmoothYMFlowFrom S A B)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hH : gronwallPertLoss S
      (max (ordinaryDyadic_action_rate (oneFormAct S.bracket))
        (ordinaryDyadic_action_rate S.bracket)) T B 2 ≤ ENNReal.ofReal (T ^ (-d)))
    (hCorr : ∀ {p q : ℝ → Torus2 → Conn},
      IsClassicalSolOn (fun t => covLapOneForm S.bracket (B t)) (Icc 0 T) p →
      IsClassicalSolOn (fun t => covLapCurv S S.bracket (B t)) (Icc 0 T) q →
      p 0 = q 0 → ∀ t ∈ Ioc 0 T, ∀ x i,
        ENNReal.ofReal (t ^ (d + (1 - β) / 2) *
          ‖covD (oneFormAct S.bracket) (B t) i (q t - p t) x‖) ≤
          ENNReal.ofReal (C₁ * T ^ (-β / 2)) * (⨆ y, ‖p 0 y‖ₑ))
    (J : ℕ) (f : ℕ → Torus2 → Conn) (u : TestDual Conn) (hu : IsDyadicSum J f u) :
    let M := (2 : ℝ) ^ J
    let c := (1 - (2 : ℝ) ^ (β - ν))⁻¹
    let e := (1 - (2 : ℝ) ^ (-ν))⁻¹
    let D := max 1 C₁
    covHolderNormCurv S S.bracket κ (β - 2 * d) T B u ≤
      ENNReal.ofReal ((4 * c + 2 * D * e) * M ^ (-ν) * (M ^ β + T ^ (-β / 2))) *
        dyadicJetBound (covDOneForm S.bracket A) J ν f := by
  intro M c e D
  let act := oneFormAct S.bracket
  let C₀ := max (ordinaryDyadic_action_rate act) (ordinaryDyadic_action_rate S.bracket)
  have hC₀ : 0 ≤ C₀ := (by unfold ordinaryDyadic_action_rate; positivity :
    0 ≤ ordinaryDyadic_action_rate act).trans (le_max_left _ _)
  have hRate : ordinaryDyadic_action_rate S.bracket ≤ C₀ := le_max_right _ _
  have hRate₁ : ordinaryDyadic_action_rate act ≤ C₀ := le_max_left _ _
  have hLie := Proofs.oneFormAct_bracket S S.bracket S.bracket_act
  have hSkew := Proofs.oneFormAct_skew S.bracket S.inner_bracket_left
  have hβ₀ : 0 < β := (by linarith : 0 < 2 * d).trans_le hβ
  have hβ₁ := hβν.trans_le hν
  have hν₀ := hβ₀.trans hβν
  have hc : 0 < c := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hβν)))
  have he : 0 < e := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hν₀)))
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let Q := dyadicJetBound (covDOneForm S.bracket A) J ν f
  have hM : 0 < M := by dsimp only [M]; positivity
  by_cases hQ : Q = ⊤
  · change _ ≤ ENNReal.ofReal _ * Q
    rw [hQ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hBclosed : IsYMFlowOn S (Icc 0 T) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  have hBpos : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hBclosed.1.mono (prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun s hs => hBclosed.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  have hBs (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj) :=
    contDiff_torusLift_slice hBclosed.1 ht
  obtain ⟨g, G, hg, hRep, hSum⟩ := hu.exists_hasSum_continuous_internal hν₀ hQ
  obtain ⟨U, hU₀, hPr, hClass, hJet⟩ := exists_ordinaryDyadic_curvedHeatPath_internal S hT hBclosed
  obtain ⟨V, hV₀, -, hScalar, -⟩ :=
    exists_ordinaryDyadic_covariantHeatPath_internal hT act hBclosed.1
      (fun _ _ => 0) contDiffOn_const
  simp only [zero_apply, add_zero] at hScalar
  let q (f : C(Torus2, Conn)) (t : ℝ) (x : Torus2) := IccExtend hT.le (U f) t x
  let p (f : C(Torus2, Conn)) (t : ℝ) (x : Torus2) := IccExtend hT.le (V f) t x
  have hqblock (j : ℕ) : IsClassicalSolOn (fun t => covLapCurv S S.bracket (B t)) (Icc 0 T)
      (q (g j)) := hClass _ (by rw [hg]; exact hu.1 _)
  have hpblock (j : ℕ) : IsClassicalSolOn (fun t => covLap act (B t)) (Icc 0 T) (p (g j)) :=
    hScalar _ (by rw [hg]; exact hu.1 _)
  have hpform (j : ℕ) : IsClassicalSolOn (fun t => covLapOneForm S.bracket (B t)) (Icc 0 T)
      (p (g j)) := by
    refine ⟨(hpblock j).1, fun t ht x => ?_⟩
    have hs := contDiff_torusLift_slice (f := p (g j)) (hpblock j).1 (interior_subset ht)
    exact ((hpblock j).2 t ht x).congr_deriv (Proofs.covLap_oneFormAct_eq_covLapOneForm
      S.bracket ((hBs t (interior_subset ht)).of_le (by simp)) (hs.of_le (by simp)) x)
  have hp₀ (j : ℕ) : p (g j) 0 = f (J + j) := by
    funext x
    dsimp only [p]
    rw [IccExtend_of_mem _ _ ⟨le_rfl, hT.le⟩, hV₀, ← hg j]
  have hq₀ (j : ℕ) : q (g j) 0 = f (J + j) := by
    funext x
    dsimp only [q]
    rw [IccExtend_of_mem _ _ ⟨le_rfl, hT.le⟩, hU₀, ← hg j]
  obtain ⟨K, hK⟩ := (Proofs.exists_isCovHeatKernelCurv_and_unique_on_of_smooth_skewAction
    S S.bracket S.inner_bracket_left hBpos.1).1
  obtain ⟨K₁, hK₁⟩ := (Proofs.exists_isCovHeatKernelCurv_and_unique_on_of_smooth_skewAction
    S act hSkew hBpos.1).1
  let a (j : ℕ) := (2 : ℝ) ^ (((J + j : ℕ) : ℝ) * (β - ν)) * (2 * Q.toReal) +
    (2 : ℝ) ^ (((J + j : ℕ) : ℝ) * (-ν)) * (D * T ^ (-β / 2) * Q.toReal)
  let F := M ^ (β - ν) * c * (2 * Q.toReal) +
    M ^ (-ν) * e * (D * T ^ (-β / 2) * Q.toReal)
  have ha : HasSum a F :=
    ((hasSum_dyadic_rpow J (sub_neg.mpr hβν)).mul_right _).add
      ((hasSum_dyadic_rpow J (neg_lt_zero.mpr hν₀)).mul_right _)
  have hVal (j : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      min (t ^ (-(β - 2 * d) / 2)) 1 * ‖q (g j) t x‖ ≤ a j := by
    let N : ℝ := (2 : ℝ) ^ (J + j)
    have hN : 0 < N := by dsimp only [N]; positivity
    have hh : ‖q (g j) t x‖ ≤ T ^ (-d) * (N ^ (-ν) * Q.toReal) :=
      ordinaryDyadic_curved_value_internal S hBpos hK (hqblock j) ht
      (Real.rpow_nonneg hT.le (-d))
      (fun s hs => ordinaryDyadic_exp_bound_internal S S.bracket hC₀ hRate hT hH hs.1 hs.2 ht.2)
      (fun x => by rw [hq₀]; exact (dyadicJetBound_block hQ j).1 x) x
    have hR := ordinaryDyadic_curved_value_weight_internal hT hT₁ hβ (le_max_left 1 C₁)
      (mul_nonneg (Real.rpow_nonneg hN.le _) ENNReal.toReal_nonneg) hh
    refine (mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _)).trans (hR.trans ?_)
    dsimp only [a]
    simp only [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    change _ ≤ N ^ (β - ν) * (2 * Q.toReal) + N ^ (-ν) * (D * T ^ (-β / 2) * Q.toReal)
    rw [show D * T ^ (-β / 2) * (N ^ (-ν) * Q.toReal) =
      N ^ (-ν) * (D * T ^ (-β / 2) * Q.toReal) by ring]
    exact le_add_of_nonneg_left (by positivity)
  have hGrad (j : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) (i : Fin 2) :
      t ^ ((-(β - 2 * d) + 1) / 2) * ‖covD act (B t) i (q (g j) t) x‖ ≤ a j := by
    let N : ℝ := (2 : ℝ) ^ (J + j)
    have hN : 0 < N := by dsimp only [N]; positivity
    have h₀ (x : Torus2) : ‖p (g j) 0 x‖ ≤ N ^ (-ν) * Q.toReal := by
      rw [hp₀]
      exact (dyadicJetBound_block hQ j).1 x
    have h₁ (x : Torus2) (i : Fin 2) : ‖covD act (B 0) i (p (g j) 0) x‖ ≤
        N ^ (1 - ν) * Q.toReal := by
      rw [hB.2, hp₀, ordinaryDyadic_covDOneForm_eq_internal S hA (hu.1 _) i]
      exact (dyadicJetBound_block hQ j).2 x i
    have hpGrad := ordinaryDyadic_scalar_block_gradient_internal S act hLie hSkew hBclosed hK₁
      (hpblock j) hd.le hβ₀.le hβ₁.le hN ENNReal.toReal_nonneg ht
      (fun s hs => ordinaryDyadic_exp_bound_internal S act hC₀ hRate₁ hT hH hs.1 hs.2 ht.2)
      h₀ h₁ x i
    have hCorr' := hCorr (hpform j) (hqblock j) ((hp₀ j).trans (hq₀ j).symm) t ht x i
    have hDat : (⨆ y, ‖p (g j) 0 y‖ₑ) ≤ ENNReal.ofReal (N ^ (-ν) * Q.toReal) := by
      exact iSup_le fun y => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h₀ y)
    have hRem : ENNReal.ofReal (t ^ ((-(β - 2 * d) + 1) / 2) *
        ‖covD act (B t) i (q (g j) t - p (g j) t) x‖) ≤
        ENNReal.ofReal (N ^ (-ν) * (D * T ^ (-β / 2) * Q.toReal)) := by
      rw [show (-(β - 2 * d) + 1) / 2 = d + (1 - β) / 2 by ring]
      have hCoeff := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right 1 C₁) (Real.rpow_nonneg hT.le (-β / 2)))
      refine hCorr'.trans ((mul_le_mul' hCoeff hDat).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    have hBlock := ordinaryDyadic_connection_block_gradient_internal S
      ((contDiff_torusLift_slice (f := p (g j)) (hpblock j).1
        (Ioc_subset_Icc_self ht)).of_le (by simp))
      ((contDiff_torusLift_slice (f := q (g j)) (hqblock j).1
        (Ioc_subset_Icc_self ht)).of_le (by simp))
      ht.1 (by positivity) x i hpGrad hRem
    dsimp only [a]
    simp only [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    simpa only [N, mul_comm (2 * Q.toReal)] using hBlock
  have hNorm := ordinaryDyadic_covHolderNormOf_le_internal hT U hSum ha ha hJet hVal hGrad
  have hActual : IsCovHeatPropagationCurv S S.bracket κ T B u (q G) := hPr G hκ hRep
  have hQty : covHolderNormOf (fun t => covDOneForm S.bracket (B t)) (β - 2 * d) T (q G) ≤
      max (ENNReal.ofReal F) (ENNReal.ofReal F + ENNReal.ofReal F) := by
    unfold covHolderNormOf at hNorm ⊢
    apply le_trans _ hNorm
    apply max_le_max le_rfl
    refine iSup₂_le fun t ht => le_iSup_of_le t (le_iSup_of_le ht ?_)
    have hs := contDiff_torusLift_slice (f := q G) hActual.1.1 ht
    simp only [← ordinaryDyadic_covDOneForm_eq_internal S
      (hBs t (Ioc_subset_Icc_self ht)) hs]
    exact le_rfl
  have hCov : covHolderNormCurv S S.bracket κ (β - 2 * d) T B u ≤
      max (ENNReal.ofReal F) (ENNReal.ofReal F + ENNReal.ofReal F) := by
    unfold covHolderNormCurv
    exact iInf_le_of_le (q G) (iInf_le_of_le hActual hQty)
  refine hCov.trans ?_
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  rw [← ENNReal.ofReal_add hF hF, max_eq_right (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right hF))]
  change _ ≤ ENNReal.ofReal _ * Q
  rw [← ENNReal.ofReal_toReal hQ, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [F]
  rw [show β - ν = -ν + β by ring, Real.rpow_add hM]
  have hExtra : 0 ≤ (4 * c * T ^ (-β / 2) + 2 * D * e * M ^ β) * M ^ (-ν) * Q.toReal :=
    by positivity
  linarith only [show
    (4 * c + 2 * D * e) * M ^ (-ν) * (M ^ β + T ^ (-β / 2)) * Q.toReal =
      (M ^ (-ν) * M ^ β * c * (2 * Q.toReal) +
        M ^ (-ν) * e * (D * T ^ (-β / 2) * Q.toReal)) +
      (M ^ (-ν) * M ^ β * c * (2 * Q.toReal) +
        M ^ (-ν) * e * (D * T ^ (-β / 2) * Q.toReal)) +
      (4 * c * T ^ (-β / 2) + 2 * D * e * M ^ β) * M ^ (-ν) * Q.toReal by ring, hExtra]

/-- Internal (#100; TeX L13557–13606). The full-range connection projection
on the smooth zero-Higgs admissible horizon. -/
theorem exists_ordinaryDyadic_connection_projection_internal (S : YMHSetting n 𝔤 V)
    {d : ℝ} (hd : 0 < d) :
    ∃ ε₁ > (0 : ℝ), ∀ {β ν : ℝ}, 2 * d ≤ β → β < ν → ν ≤ 1 →
      ∃ C > (0 : ℝ), ∀ {ε δ r γ₀ κ : ℝ} {A : Torus2 → Conn},
        0 < ε → ε ≤ ε₁ → 0 < δ → 0 < κ →
        ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) →
        ∀ (J : ℕ) (f : ℕ → Torus2 → Conn) (u : TestDual Conn), IsDyadicSum J f u →
        let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
        let M := (2 : ℝ) ^ J
        globalCovHolderNormCurv S S.bracket κ (β - 2 * d) ε δ r γ₀ A u ≤
          ENNReal.ofReal (C * M ^ (-ν) * (M ^ β + T ^ (-β / 2))) *
            dyadicJetBound (covDOneForm S.bracket A) J ν f := by
  let C₀ := max (ordinaryDyadic_action_rate (oneFormAct S.bracket))
    (ordinaryDyadic_action_rate S.bracket)
  have hC₀ : 0 ≤ C₀ := (by unfold ordinaryDyadic_action_rate; positivity :
    0 ≤ ordinaryDyadic_action_rate S.bracket).trans (le_max_right _ _)
  obtain ⟨ε₀, hε₀, hLoss⟩ := IsSmoothYMFlowFrom.exists_gronwallPertLoss_toReal_le_rpow_neg
    S hC₀ hd
  let R := S.withRepresentation (Proofs.adjointRepresentation S)
    (Proofs.continuous_adjointRepresentation S) (Proofs.adjointRepresentationDeriv S)
    (Proofs.adjointRepresentation_exp S)
  have hAd : higgsAct R = S.bracket := by
    ext X Y
    exact Proofs.adjointRepresentationDeriv_apply S X Y
  obtain ⟨ε₂, hε₂, hCorrection⟩ := exists_ordinaryDyadic_curvature_correction_internal
    S (higgsAct R) R.ρStar_act R.inner_rhoStar_left hd
  rw [hAd] at hCorrection
  refine ⟨min (min ε₀ (1 / 2)) ε₂, lt_min (lt_min hε₀ one_half_pos) hε₂, ?_⟩
  intro β ν hβ hβν hν
  have hβ₀ : 0 < β := (by linarith : 0 < 2 * d).trans_le hβ
  have hβ₁ := hβν.trans_le hν
  have hν₀ := hβ₀.trans hβν
  obtain ⟨C₁, _, hCorr⟩ := hCorrection hβ₀ hβ₁
  let c := (1 - (2 : ℝ) ^ (β - ν))⁻¹
  let e := (1 - (2 : ℝ) ^ (-ν))⁻¹
  let D := max 1 C₁
  have hc : 0 < c := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hβν)))
  have he : 0 < e := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hν₀)))
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨4 * c + 2 * D * e, by positivity, ?_⟩
  intro ε δ r γ₀ κ A hε hSmall hδ hκ hA J f u hu T M
  obtain ⟨B, hB⟩ := (existsUnique_isSmoothYMFlowFrom S hA).1
  have hT : 0 < T := ENNReal.toReal_pos (timeScale_pos S r γ₀ hε hδ hA).ne'
    (AdmissibleRestart.min_timeScale_ne_top S ε δ r γ₀ A 0)
  have hT₁ : T ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
      ((min_le_right _ _).trans (timeScale2_le_one_of_isSmoothYMFlowFrom S ε hB) :
        min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A) ≤ 1)
  have hBclosed : IsYMFlowOn S (Icc 0 T) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  have hH : gronwallPertLoss S C₀ T B 2 ≤ ENNReal.ofReal (T ^ (-d)) := by
    rw [← ENNReal.ofReal_toReal (gronwallPertLoss_ne_top_of_isYMFlowOn S hT hBclosed)]
    exact ENNReal.ofReal_le_ofReal (hLoss hB hε (hSmall.trans (min_le_left _ _) |>.trans
      (min_le_left _ _)) (hSmall.trans (min_le_left _ _) |>.trans (min_le_right _ _))
      hT (show T ≤ T from le_rfl))
  rw [globalCovHolderNormCurv_eq_covHolderNormCurv_of_isSmoothYMFlowFrom S _ hB]
  exact ordinaryDyadic_connection_projection_on_slab_internal S hd hβ hβν hν hκ hT hT₁
    hB hA hH (hCorr hε (hSmall.trans (min_le_right _ _)) hB hT (show T ≤ T from le_rfl))
    J f u hu

end ConnectionProjection

/-- Internal (#100; TeX L13557–13606). The scalar Higgs and adjoint one-form
projections hold on the same zero-Higgs admissible horizon with one threshold. -/
theorem heat_flow_norm_sol_norm_internal (S : YMHSetting n 𝔤 V) :
    heat_flow_norm_sol_norm_candidate S := by
  unfold heat_flow_norm_sol_norm_candidate
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ϰ hϰ
  have hd : 0 < deltaLossOf ϰ := pow_pos hϰ 256
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ 64
  obtain ⟨ε₁, hε₁, hConn⟩ := exists_ordinaryDyadic_connection_projection_internal S hd
  obtain ⟨ε₂, hε₂, hHiggs⟩ := exists_ordinaryDyadic_scalar_projection_internal
    S (higgsAct S) S.ρStar_act S.inner_rhoStar_left hd
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro β ν hβ hβν hν
  obtain ⟨C₁, hC₁, hConn⟩ := hConn hβ hβν hν
  obtain ⟨C₂, hC₂, hHiggs⟩ := hHiggs hβ hβν hν
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro ε δ r γ₀ A hε hSmall hδ hA T
  constructor
  · intro J f u hu M
    refine (hConn hε (hSmall.trans (min_le_left _ _)) hδ hκ hA J f u hu).trans ?_
    have hT : 0 ≤ T := ENNReal.toReal_nonneg
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    gcongr
    exact le_max_left _ _
  · intro J h v hv M
    refine (hHiggs hε (hSmall.trans (min_le_right _ _)) hδ hκ hA J h v hv).trans ?_
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    gcongr
    exact le_max_right _ _

end YangMillsGlobal

end
