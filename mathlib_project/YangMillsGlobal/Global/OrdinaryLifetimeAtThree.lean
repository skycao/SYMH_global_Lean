/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module
public import YangMillsGlobal.Global.OrdinaryLifetimeAtTwo

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Topology.LocalAtTarget
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import YangMillsGlobal.Global.OrdinaryCertificateSizeTwo
import YangMillsGlobal.Global.OrdinaryCertificateClosure
import YangMillsGlobal.Global.OrdinaryCertificateMeasurability
import YangMillsGlobal.Global.OrdinaryRestartCausalKernel
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations
import YangMillsGlobal.Stochastic.CutoffPathwiseRegularityFour
import YangMillsGlobal.Stochastic.NoiseProjectionWick

/-! # Pathwise observations of individual cutoff levels -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace YangMillsGlobal.CertificateSize
variable {X : Type*} [mX : MeasurableSpace X]

local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
local notation "Path" => TestedWienerPath
local notation "Cover" => (Fin 2 → ℝ)

section FieldOperations
variable {Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]

/-- Internal (#100; C3). Finite sums of measured fields are measured. -/
private noncomputable def observe_sum_internal {ι : Type*} (s : Finset ι)
    (F : ι → Field X Y E) : Field X Y E := by
  borelize E
  exact ⟨fun p t x => ∑ j ∈ s, (F j).value p t x,
    Finset.measurable_sum _ (fun j _ => (F j).measured),
    fun b x x' r h t ht => funext fun z => Finset.sum_congr rfl fun j _ =>
      congrFun ((F j).causal b x x' r h ht) z⟩

/-- Internal (#100; C3). Scalar multiplication of measured fields. -/
private noncomputable def observe_smul_internal (c : ℝ) (F : Field X Y E) : Field X Y E := by
  borelize E
  exact F.map (c • ·) (continuous_const_smul c).measurable

/-- Internal (#100; C3). A finite tuple of measured fields is measured. -/
private noncomputable def observe_pi_internal {ι : Type*} [Fintype ι] (F : ι → Field X Y E) :
    Field X Y (ι → E) := by
  borelize E
  have hm : Measurable[_, (inferInstance : MeasurableSpace (ι → E))]
      (fun q : (X × Path Y) × ℝ × Torus2 => fun i => (F i).value q.1 q.2.1 q.2.2) :=
    Measurable.of_eval fun i => (F i).measured
  refine ⟨fun p t x i => (F i).value p t x, ?_, ?_⟩
  · rwa [← BorelSpace.measurable_eq (α := ι → E)]
  · intro b x x' r h t ht
    exact funext fun z => funext fun i => congrFun ((F i).causal b x x' r h ht) z

end FieldOperations

section Bands

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "XP" => (X × Path Noise)

/-- Internal (#100; C3). At one input the observed bands agree with the smooth raw bands. -/
@[expose] def OrdinaryBandAgreement_internal {S : YMHSetting n 𝔤 V} (d : X → Prepared S)
    (cap : X → ℝ≥0) (χ ρ : ℝ → ℝ)
    (A : ℕ → ℕ → Field X Noise Conn) (H : ℕ → ℕ → Field X Noise V)
    (x : XP) (w : ℝ → TestDual Noise) : Prop :=
  ∀ m j,
    EqOn ((A m j).value x) (cutoffLinearConn (d x.1).q χ ρ w m j) (Ioc 0 (cap x.1 : ℝ)) ∧
    EqOn ((H m j).value x) (cutoffLinearHiggs (d x.1).p χ ρ w m j) (Ioc 0 (cap x.1 : ℝ)) ∧
    Proofs.CutoffEnhancement.LiftSmooth (cap x.1) (cutoffLinearConn (d x.1).q χ ρ w m j) ∧
    Proofs.CutoffEnhancement.LiftSmooth (cap x.1) (cutoffLinearHiggs (d x.1).p χ ρ w m j)

end Bands

section Quadratic

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "XP" => (X × Path Noise)

/-- Internal (#100; C3). A finite sum of smooth lifted bands has smooth slices. -/
private theorem cutoffSum_slice_internal {m : ℕ} {T U : ℝ}
    {χ ρ : ℝ → ℝ} {q : Kernel Conn} {p : Kernel V} {w : ℝ → TestDual Noise}
    (ha : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ × (Fin 2 → ℝ) =>
        cutoffLinearConn q χ ρ w m j v.1 (torusProj v.2)) (Ioc 0 U ×ˢ univ))
    (hh : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ × (Fin 2 → ℝ) =>
        cutoffLinearHiggs p χ ρ w m j v.1 (torusProj v.2)) (Ioc 0 U ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioc 0 U) :
    ContDiff ℝ 1 (cutoffLinearSum T χ ρ q p w m t ∘ torusProj) := by
  change ContDiff ℝ 1 (fun ξ : Fin 2 → ℝ => ∑ j ∈ cappedScales T (m + 1),
    ((yInl : Conn →L[ℝ] Noise) (cutoffLinearConn q χ ρ w m j t (torusProj ξ)) +
      (yInr : V →L[ℝ] Noise) (cutoffLinearHiggs p χ ρ w m j t (torusProj ξ))))
  apply ContDiff.sum
  intro j _
  have hc : ContDiff ℝ 1 (cutoffLinearConn q χ ρ w m j t ∘ torusProj) :=
    (contDiff_torusLift_slice (f := cutoffLinearConn q χ ρ w m j) (ha j) ht).of_le (by simp)
  have hv : ContDiff ℝ 1 (cutoffLinearHiggs p χ ρ w m j t ∘ torusProj) :=
    (contDiff_torusLift_slice (f := cutoffLinearHiggs p χ ρ w m j) (hh j) ht).of_le (by simp)
  exact ((yInl : Conn →L[ℝ] Noise).contDiff.comp hc).add
    ((yInr : V →L[ℝ] Noise).contDiff.comp hv)

private noncomputable def connForcing (S : YMHSetting n 𝔤 V) (u : Noise)
    (v : Fin 2 → Noise) : Conn :=
  WithLp.toLp 2 fun a : Fin 2 => ∑ i : Fin 2,
    ((2 : ℝ) • S.bracket (u.fst i) ((v i).fst a) - S.bracket (u.fst i) ((v a).fst i))

/-- Internal (#100; C3). The Higgs current forcing on the linear field and jet. -/
private noncomputable def currentForcing (S : YMHSetting n 𝔤 V) (u : Noise)
    (v : Fin 2 → Noise) : Conn :=
  WithLp.toLp 2 fun a : Fin 2 => bil S (u.snd ⊗ₜ[ℝ] (v a).snd)

/-- Internal (#100; C3). The mixed forcing on the linear field and jet. -/
private noncomputable def mixedForcing (S : YMHSetting n 𝔤 V) (u : Noise)
    (v : Fin 2 → Noise) : V :=
  (2 : ℝ) • ∑ i : Fin 2, S.ρStar (u.fst i) (v i).snd

/-- Internal (#100; C3). The observed connection forcing is continuous. -/
private theorem continuous_connForcing (S : YMHSetting n 𝔤 V) :
    Continuous (Function.uncurry (connForcing S)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
  apply continuous_pi
  intro a
  apply continuous_finsetSum
  intro i _
  have hc (k : Fin 2) : Continuous (fun u : Noise => u.fst k) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).continuous.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ Conn V).continuous.fst)
  have hf : Continuous (Prod.fst : Noise × (Fin 2 → Noise) → Noise) := continuous_fst
  have hb (k l : Fin 2) := (S.bracket.toContinuousBilinearMap.continuous.comp
    ((hc i).comp hf)).clm_apply ((hc l).comp ((continuous_apply k).comp continuous_snd))
  exact ((hb i a).const_smul (2 : ℝ)).sub (hb a i)

/-- Internal (#100; C3). The observed Higgs current forcing is continuous. -/
private theorem continuous_currentForcing (S : YMHSetting n 𝔤 V) :
    Continuous (Function.uncurry (currentForcing S)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
  apply continuous_pi
  intro i
  have hh : Continuous (fun u : Noise => u.snd) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Conn V).continuous.snd
  exact (bil S).toContinuousLinearMap.continuous.comp
    (TensorProduct.continuous_tmul.comp
      ((hh.comp continuous_fst).prodMk (hh.comp ((continuous_apply i).comp continuous_snd))))

/-- Internal (#100; C3). The observed mixed forcing is continuous. -/
private theorem continuous_mixedForcing (S : YMHSetting n 𝔤 V) :
    Continuous (Function.uncurry (mixedForcing S)) := by
  apply Continuous.const_smul _ (2 : ℝ)
  apply continuous_finsetSum
  intro i _
  have hc : Continuous (fun u : Noise => u.fst i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ Conn V).continuous.fst)
  have hh : Continuous (fun u : Noise => u.snd) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Conn V).continuous.snd
  exact (S.ρStar.toContinuousLinearMap.continuous.comp (hc.comp continuous_fst)).clm_apply
    (hh.comp ((continuous_apply i).comp continuous_snd))

/-- Internal (#100; C3). Each of the three quadratic enhancement blocks is a
jointly measurable causal observation, with agreement on every positive slab up to the cap. -/
private theorem exists_ordinaryCutoffQuadratics_internal
    (S : YMHSetting n 𝔤 V) {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (cap : X → ℝ≥0) (d : X → Prepared S)
    (A : ℕ → ℕ → Field X Noise Conn) (H : ℕ → ℕ → Field X Noise V)
    (hBm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => (d p.1).B p.2.1 p.2.2))
    (hqm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).q p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hpm : Measurable[_, borel (V →L[ℝ] V)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).p p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    ∃ Q J : ℝ → ℕ → ℕ → Field X Noise Conn, ∃ M : ℝ → ℕ → ℕ → Field X Noise V,
      ∀ (x : XP) (w : ℝ → TestDual Noise),
        OrdinaryBandAgreement_internal d cap χ ρ A H x w →
        ∀ T : ℝ, ∀ m j,
          let b := x.1
          let B := (d b).B
          let q := (d b).q
          let p := (d b).p
          let I := Ioc 0 (cap b : ℝ)
          EqOn ((Q T m j).value x) (cutoffQuadraticConn S B T χ ρ q p w m j) I ∧
          EqOn ((J T m j).value x) (cutoffQuadraticHiggsCurrent S B T χ ρ q p w m j) I ∧
          EqOn ((M T m j).value x) (cutoffQuadraticMixed S B T χ ρ q p w m j) I := by
  borelize Conn
  borelize V
  borelize Noise
  let B : Field X Noise Conn := Field.deterministic (fun b => (d b).B) hBm
  let L (T : ℝ) (m : ℕ) : Field X Noise Noise := cutoffSum T m (A m) (H m)
  let D (T : ℝ) (m : ℕ) := observe_pi_internal fun i => Field.covariant (yAct S) B i (L T m)
  let FC (T : ℝ) (m : ℕ) := (L T m).zipContinuous (connForcing S)
    (continuous_connForcing S) (D T m)
  let FJ (T : ℝ) (m : ℕ) := (L T m).zipContinuous (currentForcing S)
    (continuous_currentForcing S) (D T m)
  let FM (T : ℝ) (m : ℕ) := (L T m).zipContinuous (mixedForcing S)
    (continuous_mixedForcing S) (D T m)
  have hχm : Measurable[borel ℝ, borel ℝ] χ := hχ.1.continuous.measurable
  refine ⟨fun T m j => (FC T m).duhamel (fun b => (d b).q) hqm χ hχm ((2 : ℝ) ^ j),
    fun T m j => (FJ T m).duhamel (fun b => (d b).q) hqm χ hχm ((2 : ℝ) ^ j),
    fun T m j => (FM T m).duhamel (fun b => (d b).p) hpm χ hχm ((2 : ℝ) ^ j), ?_⟩
  intro x w h T m j
  let b := x.1
  let u := cutoffLinearSum T χ ρ (d b).q (d b).p w m
  let v (i : Fin 2) (t : ℝ) := covD (yAct S) ((d b).B t) i (u t)
  have hu : EqOn ((L T m).value x) u (Ioc 0 (cap b : ℝ)) :=
    cutoffSum_eq (A m) (H m) (fun k => (h m k).1) (fun k => (h m k).2.1)
  have hv {t : ℝ} (ht : t ∈ Ioc 0 (cap b : ℝ)) (y : Torus2) :
      (D T m).value x t y = fun i => v i t y := by
    funext i
    have hDiff := cutoffSum_slice_internal (T := T) (fun k => (h m k).2.2.1)
      (fun k => (h m k).2.2.2) ht
    exact Field.covariant_eq (yAct S) B (L T m) rfl (hu ht) i y
      (differentiableAt_torusLine hDiff i y)
  refine ⟨Field.duhamel_eq _ hqm χ hχm _ _ (f := fun t y => connForcing S (u t y)
      (fun i => v i t y)) ?_,
    Field.duhamel_eq _ hqm χ hχm _ _ (f := fun t y => currentForcing S (u t y)
      (fun i => v i t y)) ?_,
    Field.duhamel_eq _ hpm χ hχm _ _ (f := fun t y => mixedForcing S (u t y)
      (fun i => v i t y)) ?_⟩
  · intro t ht
    funext y
    change connForcing S ((L T m).value x t y) ((D T m).value x t y) = _
    rw [hu ht, hv ht y]
  · intro t ht
    funext y
    change currentForcing S ((L T m).value x t y) ((D T m).value x t y) = _
    rw [hu ht, hv ht y]
  · intro t ht
    funext y
    change mixedForcing S ((L T m).value x t y) ((D T m).value x t y) = _
    rw [hu ht, hv ht y]


end Quadratic

section Powers

variable {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Noise₂" => (Noise ⊗[ℝ] Noise)
local notation "Noise₃" => (Noise₂ ⊗[ℝ] Noise)

/-- Internal (#100; C3). The Wick square is a continuous polynomial of the linear sum. -/
private noncomputable def wickTwo (σ : ℝ) (u : Noise) : Noise₂ :=
  u ⊗ₜ[ℝ] u - σ • noiseCovarianceTensor 𝔤 V

/-- Internal (#100; C3). The frozen Wick cube including all three contractions. -/
private noncomputable def wickThree (σ : ℝ) (u : Noise) : Noise₃ :=
  let e := stdOrthonormalBasis ℝ Noise
  (u ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] u - σ • ∑ a,
    ((e a ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] u + (e a ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] e a +
      (u ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] e a)

/-- Internal (#100; C3). Continuity of the square follows from tensor multiplication. -/
private theorem continuous_wickTwo (σ : ℝ) : Continuous (wickTwo (𝔤 := 𝔤) (V := V) σ) :=
  (TensorProduct.continuous_tmul.comp (continuous_id.prodMk continuous_id)).sub continuous_const

/-- Internal (#100; C3). Continuity of the cube follows from tensor multiplication. -/
private theorem continuous_wickThree (σ : ℝ) : Continuous (wickThree (𝔤 := 𝔤) (V := V) σ) := by
  let e := stdOrthonormalBasis ℝ Noise
  have hTwo : Continuous (fun u : Noise => u ⊗ₜ[ℝ] u) :=
    TensorProduct.continuous_tmul.comp (continuous_id.prodMk continuous_id)
  have hCube : Continuous (fun u : Noise => (u ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] u) :=
    TensorProduct.continuous_tmul.comp (hTwo.prodMk continuous_id)
  let contraction (u : Noise) : Noise₃ :=
    ∑ a, ((e a ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] u + (e a ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] e a +
      (u ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] e a)
  have hSum : Continuous contraction := by
    apply continuous_finsetSum
    intro a _
    have hLeft : Continuous (fun u : Noise => (e a ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] u) :=
      TensorProduct.continuous_tmul.comp (continuous_const.prodMk continuous_id)
    have hMid : Continuous (fun u : Noise => e a ⊗ₜ[ℝ] u) :=
      TensorProduct.continuous_tmul.comp (continuous_const.prodMk continuous_id)
    have hRight : Continuous (fun u : Noise => u ⊗ₜ[ℝ] e a) :=
      TensorProduct.continuous_tmul.comp (continuous_id.prodMk continuous_const)
    exact (hLeft.add (TensorProduct.continuous_tmul.comp (hMid.prodMk continuous_const))).add
      (TensorProduct.continuous_tmul.comp (hRight.prodMk continuous_const))
  let : NormedSpace ℝ Noise₃ :=
    (TensorProduct.instInnerProductSpace (𝕜 := ℝ) (E := Noise₂) (F := Noise)).toNormedSpace
  have hScale : Continuous (fun z : Noise₃ => σ • z) := continuous_const_smul σ
  exact hCube.sub (hScale.comp hSum)

/-- Internal (#100; C3). On every positive slab, the two measured Wick powers
agree pathwise with the corresponding fields of the frozen enhancement. -/
private theorem exists_ordinaryCutoffPowers_internal {n : ℕ}
    (S : YMHSetting n 𝔤 V) (ϰ : ℝ) (χ ρ : ℝ → ℝ)
    (cap : X → ℝ≥0) (d : X → Prepared S)
    (A : ℕ → ℕ → Field X Noise Conn) (H : ℕ → ℕ → Field X Noise V) :
    ∃ F₂ : ℝ → ℕ → Field X Noise Noise₂, ∃ F₃ : ℝ → ℕ → Field X Noise Noise₃,
      ∀ (x : X × Path Noise) (w : ℝ → TestDual Noise),
        OrdinaryBandAgreement_internal d cap χ ρ A H x w →
        ∀ T : ℝ, ∀ m,
          let b := x.1
          let A := cutoffEnhancedAnsatz S (d b).B T χ ρ (d b).q (d b).p w m
          let D := makeEnhancedData S (d b).B ϰ T (yKernel (d b).p' (d b).p) χ ρ m A
          EqOn ((F₂ T m).value x) D.powerTwo (Ioc 0 (cap b : ℝ)) ∧
          EqOn ((F₃ T m).value x) D.powerThree (Ioc 0 (cap b : ℝ)) := by
  let L (T : ℝ) (m : ℕ) : Field X Noise Noise := cutoffSum T m (A m) (H m)
  let σ (m : ℕ) := sigmaSq ρ ((2 : ℝ) ^ m)⁻¹
  refine ⟨fun T m => (L T m).mapContinuous (wickTwo (σ m)) (continuous_wickTwo (σ m)),
    fun T m => (L T m).mapContinuous (wickThree (σ m)) (continuous_wickThree (σ m)), ?_⟩
  intro x w h T m
  let b := x.1
  let u := cutoffLinearSum T χ ρ (d b).q (d b).p w m
  have hu : EqOn ((L T m).value x) u (Ioc 0 (cap b : ℝ)) :=
    cutoffSum_eq (A m) (H m) (fun k => (h m k).1) (fun k => (h m k).2.1)
  let A₀ := cutoffEnhancedAnsatz S (d b).B T χ ρ (d b).q (d b).p w m
  let A₁ : EnhancedAnsatz 𝔤 V := { A₀ with
    linearConn := fun k => if k ≤ m + 1 then A₀.linearConn k else 0
    linearHiggs := fun k => if k ≤ m + 1 then A₀.linearHiggs k else 0 }
  have hsum (t : ℝ) (y : Torus2) :
      (∑ k ∈ cappedScales T (m + 1), A₁.linear k t y) = u t y := by
    unfold u cutoffLinearSum linSum
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ m + 1 := by
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      omega
    simp only [A₁, A₀, EnhancedAnsatz.linear, cutoffEnhancedAnsatz, ite_eq_left hk']
  constructor
  · intro t ht
    funext y
    change wickTwo (σ m) ((L T m).value x t y) =
      wickTwo (σ m) (∑ k ∈ cappedScales T (m + 1), A₁.linear k t y)
    rw [hu ht, hsum]
  · intro t ht
    funext y
    change wickThree (σ m) ((L T m).value x t y) =
      wickThree (σ m) (∑ k ∈ cappedScales T (m + 1), A₁.linear k t y)
    rw [hu ht, hsum]


end Powers

section DerivativeRows

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "FC" => Field X Noise Conn
local notation "FH" => Field X Noise V
local notation "FG" => Field X Noise 𝔤
local notation "XP" => (X × Path Noise)

/-- Internal (#100; C3). Read a connection component in an observed field. -/
private noncomputable def component (F : FC) (i : Fin 2) : FG :=
  let L : Conn →L[ℝ] 𝔤 := PiLp.proj 2 (fun _ : Fin 2 => 𝔤) i
  F.mapContinuous L L.continuous

/-- Internal (#100; C3). Form the one-form from its observed components. -/
private noncomputable def oneForm (F : Fin 2 → FG) : FC :=
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm
  (observe_pi_internal F).mapContinuous L L.continuous

/-- Internal (#100; C3). The bracket of two measured fields. -/
private noncomputable def bracket (S : YMHSetting n 𝔤 V) (F G : FG) : FG :=
  F.zipContinuous (fun a b => S.bracket a b)
    ((S.bracket.toContinuousBilinearMap.continuous.comp continuous_fst).clm_apply continuous_snd) G

/-- Internal (#100; C3). The representation applied to measured fields. -/
private noncomputable def action (S : YMHSetting n 𝔤 V) (F : FG) (G : FH) : FH :=
  F.zipContinuous (fun a v => S.ρStar a v)
    (S.ρStar.toContinuousLinearMap.continuous.comp continuous_fst |>.clm_apply continuous_snd) G

/-- Internal (#100; C3). The Higgs pairing applied to measured fields. -/
private noncomputable def pairing (S : YMHSetting n 𝔤 V) (F G : FH) : FG :=
  F.zipContinuous (fun u v => bil S (u ⊗ₜ[ℝ] v))
    ((bil S).toContinuousLinearMap.continuous.comp TensorProduct.continuous_tmul) G

/-- Internal (#100; C3). Realize the cutoff derivative rows by their resonant sums. -/
private noncomputable def derivativeRows (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (ρ : ℝ → ℝ)
    (m : ℕ) (A : ℕ → FC) (H : ℕ → FH) (Q J : ℕ → FC) (M : ℕ → FH)
    (DA : Fin 2 → ℕ → FC) (DH : Fin 2 → ℕ → FH) : DerivativeFields X 𝔤 V := by
  let c := sigmaSq ρ ((2 : ℝ) ^ m)⁻¹ + cRho ρ ((2 : ℝ) ^ m)⁻¹
  let R := resonant ϰ T
  let I := cappedScales T (m + 1)
  let a (i : Fin 2) := observe_sum_internal I (fun k => component (A k) i)
  let h := observe_sum_internal I H
  let lb (C : ℕ → FC) (i : Fin 2) :=
    observe_smul_internal (2 : ℝ) (observe_sum_internal Finset.univ fun j =>
      Field.tsum fun v : R =>
      (bracket S (component (C v.1.1) j)
        ((component (DA j v.1.2) i).sub (component (DA i v.1.2) j))).add
        (bracket S (component (C v.1.1) i) (component (DA j v.1.2) j)))
  let la (C : ℕ → FC) := observe_sum_internal Finset.univ fun i =>
    Field.tsum fun v : R => action S (component (C v.1.1) i) (DH i v.1.2)
  let fGG := (casimirGG S (stdOrthonormalBasis ℝ 𝔤)).toContinuousLinearMap
  let fGV := (casimirGV S (stdOrthonormalBasis ℝ V)).toContinuousLinearMap
  let fVG := (casimirVG S (stdOrthonormalBasis ℝ 𝔤)).toContinuousLinearMap
  exact
    { connBracket := (oneForm (lb Q)).add (observe_smul_internal c (oneForm fun i =>
        (a i).mapContinuous fGG fGG.continuous))
      higgsCurrentBracket := oneForm (lb J)
      mixedCurrent := oneForm fun i =>
        (Field.tsum fun v : R => pairing S (M v.1.1) (DH i v.1.2)).add
          (observe_smul_internal (c / 2) ((a i).mapContinuous fGV fGV.continuous))
      connHiggs := la Q
      higgsCurrentHiggs := (la J).add
        (observe_smul_internal (c / 2) (h.mapContinuous fVG fVG.continuous))
      divConnMixed := observe_sum_internal Finset.univ fun i =>
        Field.tsum fun v : R => action S (component (DA i v.1.1) i) (M v.1.2) }

omit [FiniteDimensional ℝ V] in
/-- Internal (#100; C3). Finite differences recover the two capped families of
linear covariant derivatives needed in the six resonant rows. -/
private theorem cappedCovariant_eq_internal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : FC) (F : Field X Noise E) {x : XP} {T : ℝ}
    {b : ℝ → Torus2 → Conn} {f : ℝ → Torus2 → E} (hB : EqOn (B.value x) b (Ioc 0 T))
    (hf : EqOn (F.value x) f (Ioc 0 T))
    (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ × (Fin 2 → ℝ) => f v.1 (torusProj v.2))
      (Ioc 0 T ×ˢ univ)) (i : Fin 2) :
    EqOn ((Field.covariant act B i F).value x) (fun t => covD act (b t) i (f t)) (Ioc 0 T) := by
  intro t ht
  funext y
  exact Field.covariant_eq act B F (hB ht) (hf ht) i y
    (differentiableAt_torusLine ((contDiff_torusLift_slice (f := f) hSmooth ht).of_le (by simp))
      i y)

/-- Internal (#100; C3). The measured algebraic rows reproduce the frozen
renormalized expressions when their component observations agree on the slab. -/
private theorem derivativeRows_eq_internal (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ) (m : ℕ)
    (d : Prepared S) (w : ℝ → TestDual Noise) (A : ℕ → FC) (H : ℕ → FH)
    (Q J : ℕ → FC) (M : ℕ → FH) (DA : Fin 2 → ℕ → FC) (DH : Fin 2 → ℕ → FH)
    {x : XP} {U : ℝ}
    (ha : ∀ k, EqOn ((A k).value x)
      ((dataAt S ϰ T χ ρ d w m).ansatz.linearConn k) (Ioc 0 U))
    (hh : ∀ k, EqOn ((H k).value x) ((dataAt S ϰ T χ ρ d w m).ansatz.linearHiggs k)
      (Ioc 0 U))
    (hq : ∀ k, EqOn ((Q k).value x)
      ((dataAt S ϰ T χ ρ d w m).ansatz.quadraticConn k) (Ioc 0 U))
    (hj : ∀ k, EqOn ((J k).value x)
      ((dataAt S ϰ T χ ρ d w m).ansatz.quadraticHiggsCurrent k) (Ioc 0 U))
    (hm : ∀ k, EqOn ((M k).value x)
      ((dataAt S ϰ T χ ρ d w m).ansatz.quadraticMixed k) (Ioc 0 U))
    (hda : ∀ i k, EqOn ((DA i k).value x) (fun t => covD (oneFormAct S.bracket) (d.B t) i
      ((dataAt S ϰ T χ ρ d w m).ansatz.linearConn k t)) (Ioc 0 U))
    (hdh : ∀ i k, EqOn ((DH i k).value x) (fun t => covD (higgsAct S) (d.B t) i
      ((dataAt S ϰ T χ ρ d w m).ansatz.linearHiggs k t)) (Ioc 0 U)) :
    EnhancedDerivative.agreesOn ((derivativeRows S ϰ T ρ m A H Q J M DA DH).atInput x)
      (dataAt S ϰ T χ ρ d w m).derivative (Ioc 0 U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro t ht
    funext y
    simp only [DerivativeFields.atInput, derivativeRows, oneForm, bracket, component, action,
      pairing, Field.mapContinuous, Field.zipContinuous, Field.map, Field.zip, observe_pi_internal,
      observe_sum_internal, Field.tsum, Field.add, Field.sub, observe_smul_internal,
      ha _ ht, hh _ ht,
      hq _ ht, hj _ ht, hm _ ht, hda _ _ ht, hdh _ _ ht]
    rfl

/-- Internal (#100; C3). The six renormalized derivative fields have jointly
measurable and causal observations at each cutoff and horizon. -/
private theorem exists_ordinaryCutoffDerivative_internal
    (S : YMHSetting n 𝔤 V) (ϰ : ℝ) (χ ρ : ℝ → ℝ)
    (cap : X → ℝ≥0) (d : X → Prepared S)
    (A : ℕ → ℕ → Field X Noise Conn) (H : ℕ → ℕ → Field X Noise V)
    (hBm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => (d p.1).B p.2.1 p.2.2))
    (Q J : ℝ → ℕ → ℕ → FC) (M : ℝ → ℕ → ℕ → FH)
    (hQuad :
      ∀ (x : XP) (w : ℝ → TestDual Noise),
        OrdinaryBandAgreement_internal d cap χ ρ A H x w →
        ∀ T : ℝ, ∀ m j,
          let b := x.1
          let B := (d b).B
          let q := (d b).q
          let p := (d b).p
          let I := Ioc 0 (cap b : ℝ)
          EqOn ((Q T m j).value x) (cutoffQuadraticConn S B T χ ρ q p w m j) I ∧
          EqOn ((J T m j).value x) (cutoffQuadraticHiggsCurrent S B T χ ρ q p w m j) I ∧
          EqOn ((M T m j).value x) (cutoffQuadraticMixed S B T χ ρ q p w m j) I) :
    ∃ F : ℝ → ℕ → DerivativeFields X 𝔤 V,
      ∀ (x : XP) (w : ℝ → TestDual Noise),
        OrdinaryBandAgreement_internal d cap χ ρ A H x w →
        ∀ T : ℝ, ∀ m,
          let b := x.1
          EnhancedDerivative.agreesOn ((F T m).atInput x)
            (dataAt S ϰ T χ ρ (d b) w m).derivative
            (Ioc 0 (cap b : ℝ)) := by
  let a (m k : ℕ) : FC := if k ≤ m + 1 then A m k else Field.const 0
  let h (m k : ℕ) : FH := if k ≤ m + 1 then H m k else Field.const 0
  let B : FC := Field.deterministic (fun b => (d b).B) hBm
  let da (m : ℕ) (i : Fin 2) (k : ℕ) := Field.covariant (oneFormAct S.bracket) B i (a m k)
  let dh (m : ℕ) (i : Fin 2) (k : ℕ) := Field.covariant (higgsAct S) B i (h m k)
  refine ⟨fun T m => derivativeRows S ϰ T ρ m (a m) (h m) (Q T m) (J T m) (M T m)
    (da m) (dh m), ?_⟩
  intro x w hb T m
  let b := x.1
  have hq := hQuad x w hb
  let I := Ioc 0 (cap b : ℝ)
  let D := dataAt S ϰ T χ ρ (d b) w m
  have ha (k : ℕ) : EqOn ((a m k).value x) (D.ansatz.linearConn k) I := by
    by_cases hk : k ≤ m + 1
    · simpa only [a, D, dataAt, makeEnhancedData, cutoffEnhancedAnsatz,
        ite_eq_left hk] using (hb m k).1
    · intro t _ht
      simp only [a, D, dataAt, makeEnhancedData, ite_eq_right hk,
        Field.const, Field.deterministic]
      rfl
  have hh (k : ℕ) : EqOn ((h m k).value x) (D.ansatz.linearHiggs k) I := by
    by_cases hk : k ≤ m + 1
    · simpa only [h, D, dataAt, makeEnhancedData, cutoffEnhancedAnsatz,
        ite_eq_left hk] using (hb m k).2.1
    · intro t _ht
      simp only [h, D, dataAt, makeEnhancedData, ite_eq_right hk,
        Field.const, Field.deterministic]
      rfl
  refine derivativeRows_eq_internal S ϰ T χ ρ m (d b) w _ _ _ _ _ _ _ ha hh
    (fun k => (hq T m k).1) (fun k => (hq T m k).2.1) (fun k => (hq T m k).2.2) ?_ ?_
  · intro i k
    refine cappedCovariant_eq_internal (oneFormAct S.bracket) B _ (fun _ _ => rfl) (ha k) ?_ i
    by_cases hk : k ≤ m + 1
    · simpa only [D, dataAt, makeEnhancedData, cutoffEnhancedAnsatz,
        ite_eq_left hk] using (hb m k).2.2.1
    · simpa only [D, dataAt, makeEnhancedData, ite_eq_right hk, Pi.zero_apply]
        using contDiffOn_const (c := (0 : Conn))
  · intro i k
    refine cappedCovariant_eq_internal (higgsAct S) B _ (fun _ _ => rfl) (hh k) ?_ i
    by_cases hk : k ≤ m + 1
    · simpa only [D, dataAt, makeEnhancedData, cutoffEnhancedAnsatz,
        ite_eq_left hk] using (hb m k).2.2.2
    · simpa only [D, dataAt, makeEnhancedData, ite_eq_right hk, Pi.zero_apply]
        using contDiffOn_const (c := (0 : V))

end DerivativeRows


section TerminalDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E]

local notation "Source" => (ℝ × Torus2)

omit [CompleteSpace E] in
/-- Internal (#100; C3). A coordinate chart with a compact source has a
differentiable integral as soon as the terminal derivative is jointly continuous. -/
private theorem differentiableAt_integral_compact_internal {D : Set Source} (hD : IsCompact D)
    {F F' : ℝ → Source → E}
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ D))
    (hF' : ContinuousOn (Function.uncurry F') (univ ×ˢ D))
    (hd : ∀ a z, z ∈ D → HasDerivAt (fun u => F u z) (F' a z) a) :
    DifferentiableAt ℝ (fun a => ∫ z in D, F a z) 0 := by
  let S := Icc (-1 : ℝ) 1
  let μ := (volume : Measure Source).restrict D
  let : IsFiniteMeasure μ := ⟨by
    simpa [μ, Measure.restrict_apply_univ] using
      (hD.measure_lt_top (μ := (volume : Measure Source)))⟩
  have hCont (a : ℝ) : ContinuousOn (F a) D :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨mem_univ _, hz⟩)
  have hCont' : ContinuousOn (F' 0) D :=
    hF'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨mem_univ _, hz⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hD).bddAbove_image
    (hF'.mono (prod_mono (subset_univ S) Subset.rfl)).norm
  have hBound : ∀ᵐ z ∂μ, ∀ a ∈ S, ‖F' a z‖ ≤ M :=
    (ae_restrict_mem hD.measurableSet).mono fun z hz a ha =>
      hM (mem_image_of_mem _ (show (a, z) ∈ S ×ˢ D from ⟨ha, hz⟩))
  have hs : S ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    hs (Eventually.of_forall fun a => (hCont a).aestronglyMeasurable hD.measurableSet)
    ((hCont 0).integrableOn_compact hD)
    (hCont'.aestronglyMeasurable hD.measurableSet) hBound (integrable_const M)
    ((ae_restrict_mem hD.measurableSet).mono fun z hz a _ => hd a z hz)).2.differentiableAt

omit [CompleteSpace E] in
/-- Internal (#100; C3). At a fixed terminal time the dyadic cut removes the
moving diagonal, and a forcing vanishing near zero leaves a compact positive source slab. -/
private theorem differentiableAt_dyadicDuhamel_line_internal
    {K : Kernel E} {U t a N : ℝ} (hK : Proofs.IsPositiveGapSmooth K U)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hN : 0 < N) (ha : 0 < a)
    (ht : t ≤ U) {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (Function.uncurry f) (Ioc 0 U ×ˢ univ))
    (hf₀ : ∀ s ≤ a, ∀ y, f s y = 0) (i : Fin 2) (x : Torus2) :
    DifferentiableAt ℝ (fun v : ℝ => dyadicDuhamel K χ N f t
      (x + Pi.single i (v : AddCircle (2 * Real.pi)))) 0 := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let c (v : ℝ) := ξ + v • Pi.single i (1 : ℝ)
  let w := dyadicCutoffN χ N
  let δ := (1 / 32 : ℝ) / N ^ 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let F (v : ℝ) (z : Source) := Proofs.zeroExtendedLagKernel K w t (torusProj (c v)) z.1 z.2
  let G (z : ℝ × ℝ × Cover) := F z.1 (z.2.1, torusProj z.2.2)
  let L : Set (ℝ × ℝ × Cover) := univ ×ˢ (Ioi 0 ×ˢ univ)
  have hw₀ (s : ℝ) (hs : s ∈ Icc 0 δ) : w s = 0 := by
    by_contra hn
    have h₁ := (hχ.2.2.1 hn).1
    have h₂ := (le_div_iff₀ (pow_pos hN 2)).mp hs.2
    rw [mul_comm] at h₂
    linarith
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) G L := by
    let B : Set (ℝ × ℝ × Cover) := {z | z.2.1 < t}
    let C : Set (ℝ × ℝ × Cover) := {z | t - z.2.1 < δ}
    have hB : IsOpen B := isOpen_lt continuous_snd.fst continuous_const
    have hC : IsOpen C := isOpen_lt (continuous_const.sub continuous_snd.fst) continuous_const
    let j (z : ℝ × ℝ × Cover) := (z.2.1, z.2.2, t, c z.1)
    have hj : ContDiff ℝ (⊤ : ℕ∞) j := by dsimp [j, c]; fun_prop
    have hW : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ × Cover => w (t - z.2.1)) :=
      (hχ.1.comp (contDiff_const.mul contDiff_id)).comp (contDiff_const.sub contDiff_snd.fst)
    have hGB : ContDiffOn ℝ (⊤ : ℕ∞) G (L ∩ B) := by
      refine (hW.contDiffOn.smul (hK.comp hj.contDiffOn ?_)).congr ?_
      · exact fun z hz => ⟨hz.1.2.1, hz.2, ht⟩
      · exact fun z hz => ite_eq_left hz.2
    have hGC : ContDiffOn ℝ (⊤ : ℕ∞) G C := by
      refine (contDiffOn_const (c := (0 : E →L[ℝ] E))).congr fun z hz => ?_
      have hgap : t - z.2.1 < δ := hz
      by_cases hzt : z.2.1 < t
      · simp only [G, F, Proofs.zeroExtendedLagKernel, ite_eq_left hzt,
          hw₀ _ ⟨sub_nonneg.mpr hzt.le, hgap.le⟩, zero_smul]
      · simp only [G, F, Proofs.zeroExtendedLagKernel, ite_eq_right hzt]
    intro z hz
    by_cases hzB : z ∈ B
    · exact (hGB z ⟨hz, hzB⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hB.mem_nhds hzB)))
    · have hzC : z ∈ C := (sub_nonpos.mpr (le_of_not_gt hzB)).trans_lt hδ
      exact (hGC z hzC).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hC.mem_nhds hzC))
  have hL : IsOpen L := isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)
  let D : Set Source := Icc a U ×ˢ univ
  have hD : IsCompact D := isCompact_Icc.prod isCompact_univ
  let F' (v : ℝ) (z : Source) := deriv (fun v => F v z) v
  have hDer (v : ℝ) (s : ℝ) (y : Cover) (hs : 0 < s) :
      HasDerivAt (fun u => F u (s, torusProj y))
        (fderiv ℝ G (v, s, y) (1, 0, 0)) v := by
    have hz : (v, s, y) ∈ L := ⟨mem_univ _, hs, mem_univ _⟩
    have h := (hSmooth.differentiableOn (by simp) _ hz).differentiableAt (hL.mem_nhds hz)
    have hLine : HasDerivAt (fun u : ℝ => (u, s, y)) (1, 0, 0) v :=
      (hasDerivAt_id v).prodMk (hasDerivAt_const v (s, y))
    exact h.hasFDerivAt.comp_hasDerivAt v hLine
  have hFD : ∀ v z, z ∈ D → HasDerivAt (fun u => F u z) (F' v z) v := by
    intro v z hz
    obtain ⟨y, hy⟩ := torusProj_surjective z.2
    have h := hDer v z.1 y (ha.trans_le hz.1.1)
    simpa only [F', hy, Prod.eta] using h.differentiableAt.hasDerivAt
  let π : (ℝ × ℝ × Cover) → ℝ × Source := Prod.map id (Prod.map id torusProj)
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap
    (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap)
  have hDesc (A : ℝ → Source → E →L[ℝ] E)
      (h : ContinuousOn (Function.uncurry A ∘ π) (π ⁻¹' (univ ×ˢ D))) :
      ContinuousOn (Function.uncurry A) (univ ×ˢ D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hπ.restrictPreimage _).continuous_comp_iff.mp
      (continuousOn_iff_continuous_domRestrict.mp h)
  have hSub : π ⁻¹' (univ ×ˢ D) ⊆ L := fun z hz =>
    ⟨mem_univ _, ha.trans_le hz.2.1.1, mem_univ _⟩
  have hCont := hDesc F (hSmooth.continuousOn.mono hSub)
  have hCont' : ContinuousOn (Function.uncurry F') (univ ×ˢ D) := by
    apply hDesc
    have hApply : ContinuousOn (fun z => fderiv ℝ G z (1, 0, 0)) L :=
      (hSmooth.continuousOn_fderiv_of_isOpen hL (by simp)).clm_apply
        (continuousOn_const (c := ((1, 0, 0) : ℝ × ℝ × Cover)))
    refine (hApply.mono hSub).congr ?_
    intro z hz
    exact (hDer z.1 z.2.1 z.2.2 (hSub hz).2.1).deriv
  have hFc : ContinuousOn (fun z : ℝ × Source => f z.2.1 z.2.2) (univ ×ˢ D) :=
    hf.comp continuous_snd.continuousOn fun z hz => ⟨⟨ha.trans_le hz.2.1.1, hz.2.1.2⟩, hz.2.2⟩
  have hdiff := differentiableAt_integral_compact_internal hD
    (F := fun v z => F v z (f z.1 z.2)) (F' := fun v z => F' v z (f z.1 z.2))
    (hCont.clm_apply hFc)
    (hCont'.clm_apply hFc) (fun v z hz => by
      simpa only [ContinuousLinearMap.map_zero, add_zero] using
        (hFD v z hz).clm_apply (hasDerivAt_const v (f z.1 z.2)))
  convert hdiff using 1
  funext v
  have hcurve : torusProj (c v) = torusProj ξ + Pi.single i (v : AddCircle (2 * Real.pi)) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [c, torusProj]
    · simp [c, torusProj, hj]
  rw [← hcurve, dyadicDuhamel]
  let I := Ioo 0 t ×ˢ (univ : Set Torus2)
  have hI : MeasurableSet I := measurableSet_Ioo.prod MeasurableSet.univ
  calc
    _ = ∫ z in I, F v z (f z.1 z.2) := setIntegral_congr_fun hI fun z hz => by
      simp only [F, Proofs.zeroExtendedLagKernel, ite_eq_left hz.1.2, dyadicKernel, w]
    _ = ∫ z in I ∩ D, F v z (f z.1 z.2) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hI inter_subset_left
      intro z hz
      have hza : z.1 ≤ a := le_of_not_ge fun h =>
        hz.2 ⟨hz.1, ⟨⟨h, hz.1.1.2.le.trans ht⟩, mem_univ _⟩⟩
      rw [hf₀ _ hza, map_zero]
    _ = _ := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet inter_subset_right
      intro z hz
      have hzt : ¬ z.1 < t := fun h =>
        hz.2 ⟨⟨⟨ha.trans_le hz.1.1.1, h⟩, mem_univ _⟩, hz.1⟩
      simp only [F, Proofs.zeroExtendedLagKernel, ite_eq_right hzt, zero_apply]

end TerminalDerivative


section Paracontrolled

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Noise₂" => (Noise ⊗[ℝ] Noise)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal (#100; C3). A direct sum is continuous in its component operators. -/
private theorem continuous_yEndSum :
    Continuous (fun ab : (Conn →L[ℝ] Conn) × (V →L[ℝ] V) => yEndSum ab.1 ab.2) := by
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ Conn V
  let D := ContinuousLinearMap.prodMapL ℝ Conn Conn V V
  change Continuous (fun ab => P.symm.toContinuousLinearMap.comp
    ((D ab).comp P.toContinuousLinearMap))
  exact continuous_const.clm_comp (D.continuous.clm_comp continuous_const)

/-- Internal (#100; C3). A direct sum is measurable in its component operators. -/
private theorem measurable_yEndSum :
    Measurable[(borel (Conn →L[ℝ] Conn)).prod (borel (V →L[ℝ] V)), borel (Noise →L[ℝ] Noise)]
      (fun ab => yEndSum ab.1 ab.2) := by
  borelize (Conn →L[ℝ] Conn)
  borelize (V →L[ℝ] V)
  borelize (Noise →L[ℝ] Noise)
  let : Module.Finite ℝ (Conn →L[ℝ] Conn) := ContinuousLinearMap.finiteDimensional
  let : Module.Finite ℝ (V →L[ℝ] V) := ContinuousLinearMap.finiteDimensional
  exact continuous_yEndSum.measurable

/-- Internal (#100; C3). Apply the measurable direct sum to two kernel evaluations. -/
private theorem measurable_yEndSum_comp {A : Type*} [mA : MeasurableSpace A]
    (q : A → Conn →L[ℝ] Conn) (p : A → V →L[ℝ] V)
    (hq : Measurable[mA, borel (Conn →L[ℝ] Conn)] q)
    (hp : Measurable[mA, borel (V →L[ℝ] V)] p) :
    Measurable[mA, borel (Noise →L[ℝ] Noise)] (fun a => yEndSum (q a) (p a)) := by
  let C := Conn →L[ℝ] Conn
  let D := V →L[ℝ] V
  let mCD : MeasurableSpace (C × D) := (borel C).prod (borel D)
  let g (ab : C × D) : Noise →L[ℝ] Noise := yEndSum ab.1 ab.2
  let f (a : A) : C × D := (q a, p a)
  have hg : Measurable[mCD, borel (Noise →L[ℝ] Noise)] g := measurable_yEndSum
  have hf : Measurable[mA, mCD] f := hq.prodMk hp
  exact @Measurable.comp A (C × D) (Noise →L[ℝ] Noise) mA mCD _ g f hg hf

/-- Internal (#100; C3). The joint cutoff band uses the frozen upper index. -/
private noncomputable def jointBand (m k : ℕ)
    (A : Field X Noise Conn) (H : Field X Noise V) : Field X Noise Noise :=
  if k ≤ m + 1 then
    ((A.mapContinuous (yInl : Conn →L[ℝ] Noise) (yInl : Conn →L[ℝ] Noise).continuous).add
      (H.mapContinuous (yInr : V →L[ℝ] Noise) (yInr : V →L[ℝ] Noise).continuous))
  else Field.const 0

/-- Internal (#100; C3). Agreement of the component bands identifies the joint band. -/
private theorem jointBand_eq_internal (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ) (d :
  Prepared S)
    (w : ℝ → TestDual Noise) (m k : ℕ) (A : Field X Noise Conn) (H : Field X Noise V)
    {p : X × Path Noise} {t : ℝ}
    (hA : A.value p t = cutoffLinearConn d.q χ ρ w m k t)
    (hH : H.value p t = cutoffLinearHiggs d.p χ ρ w m k t) :
    (jointBand m k A H).value p t = (dataAt S ϰ T χ ρ d w m).ansatz.linear k t := by
  let a : Conn →L[ℝ] Noise := yInl
  let h : V →L[ℝ] Noise := yInr
  funext y
  change _ = a ((if k ≤ m + 1 then cutoffLinearConn d.q χ ρ w m k else 0) t y) +
    h ((if k ≤ m + 1 then cutoffLinearHiggs d.p χ ρ w m k else 0) t y)
  by_cases hk : k ≤ m + 1
  · simp only [jointBand, ite_eq_left hk, Field.add, Field.mapContinuous, Field.map, Field.zip,
      hA, hH]
    rfl
  · simp only [jointBand, ite_eq_right hk, Field.const, Field.deterministic, Pi.zero_apply,
      map_zero, add_zero]

/-- Internal (#100; C3). The capped band has a smooth spatial slice. -/
private theorem jointBand_slice_internal (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ) (d :
  Prepared S)
    (w : ℝ → TestDual Noise) (m k : ℕ) {t : ℝ}
    (ha : ContDiff ℝ 1 (cutoffLinearConn d.q χ ρ w m k t ∘ torusProj))
    (hh : ContDiff ℝ 1 (cutoffLinearHiggs d.p χ ρ w m k t ∘ torusProj)) :
    ContDiff ℝ 1 ((dataAt S ϰ T χ ρ d w m).ansatz.linear k t ∘ torusProj) := by
  let a : Conn →L[ℝ] Noise := yInl
  let h : V →L[ℝ] Noise := yInr
  change ContDiff ℝ 1 (fun y =>
    a ((if k ≤ m + 1 then cutoffLinearConn d.q χ ρ w m k else 0) t (torusProj y)) +
    h ((if k ≤ m + 1 then cutoffLinearHiggs d.p χ ρ w m k else 0) t (torusProj y)))
  by_cases hk : k ≤ m + 1
  · simp only [ite_eq_left hk]
    exact (a.contDiff.comp ha).add (h.contDiff.comp hh)
  · simp only [ite_eq_right hk, Pi.zero_apply, map_zero, add_zero]
    exact contDiff_const

/-- Internal (#100; C3). The capped linear sum is jointly continuous on the slab. -/
private theorem cutoffSum_continuous_internal {U T : ℝ} {χ ρ : ℝ → ℝ} {q : Kernel Conn} {p :
  Kernel V}
    {w : ℝ → TestDual Noise} {m : ℕ}
    (ha : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      cutoffLinearConn q χ ρ w m k z.1 (torusProj z.2)) (Ioc 0 U ×ˢ univ))
    (hh : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      cutoffLinearHiggs p χ ρ w m k z.1 (torusProj z.2)) (Ioc 0 U ×ˢ univ)) :
    ContinuousOn (Function.uncurry (cutoffLinearSum T χ ρ q p w m)) (Ioc 0 U ×ˢ univ) := by
  apply continuousOn_torus_slab_of_lift
  change ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => ∑ k ∈ cappedScales T (m + 1),
    ((yInl : Conn →L[ℝ] Noise) (cutoffLinearConn q χ ρ w m k z.1 (torusProj z.2)) +
      (yInr : V →L[ℝ] Noise) (cutoffLinearHiggs p χ ρ w m k z.1 (torusProj z.2))))
    (Ioc 0 U ×ˢ univ)
  apply continuousOn_finsetSum
  intro k _
  exact ((yInl : Conn →L[ℝ] Noise).continuous.comp_continuousOn (ha k).continuousOn).add
    ((yInr : V →L[ℝ] Noise).continuous.comp_continuousOn (hh k).continuousOn)

/-- Internal (#100; C3). The renormalized resonant tensor of two observed gradients. -/
private noncomputable def paracontrolledField (ϰ T c : ℝ)
    (U V' : ℕ → Field X Noise Noise) : Field X Noise Noise₂ :=
  (Field.tsum fun v : resonant ϰ T => (U v.1.1).zipContinuous (fun u v => u ⊗ₜ[ℝ] v)
    TensorProduct.continuous_tmul (V' v.1.2)).sub (Field.const (c • noiseCovarianceTensor 𝔤 V))

/-- Internal (#100; C3). Terminal gradient observations identify the resonant tensor. -/
private theorem paracontrolledField_eq_internal (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ)
    (d : Prepared S) (w : ℝ → TestDual Noise) (m : ℕ) (i l : Fin 2)
    (U V' : ℕ → Field X Noise Noise) (x : X × Path Noise) (t : ℝ) (y : Torus2)
    (hU : ∀ k, (U k).value x t y = covD (yAct S) (d.B t) i
      (dyadicDuhamel (yKernel d.p' d.p) χ ((2 : ℝ) ^ k) (cutoffLinearSum T χ ρ d.q d.p w m) t) y)
    (hV : ∀ k, (V' k).value x t y = covD (yAct S) (d.B t) l
      ((dataAt S ϰ T χ ρ d w m).ansatz.linear k t) y) :
    let c := sigmaSq ρ ((2 : ℝ) ^ m)⁻¹ + cRho ρ ((2 : ℝ) ^ m)⁻¹
    (paracontrolledField ϰ T (if i = l then c / 4 else 0) U V').value x t y =
      (dataAt S ϰ T χ ρ d w m).paracontrolled i l t y := by
  intro c
  let D := dataAt S ϰ T χ ρ d w m
  have hsum : (fun t y => ∑ k ∈ cappedScales T (m + 1), D.ansatz.linear k t y) =
      cutoffLinearSum T χ ρ d.q d.p w m := by
    funext t' y'
    unfold cutoffLinearSum linSum
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ m + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    simp only [D, dataAt, makeEnhancedData, cutoffEnhancedAnsatz,
      EnhancedAnsatz.linear, ite_eq_left hk']
  change ((∑' v : resonant ϰ T, (U v.1.1).value x t y ⊗ₜ[ℝ] (V' v.1.2).value x t y) -
    (if i = l then c / 4 else 0) • noiseCovarianceTensor 𝔤 V) = D.paracontrolled i l t y
  simp only [hU, hV, ← hsum]
  rfl

/-- Internal (#100; C3). Spatial differences identify the terminal Duhamel gradient. -/
private theorem observedDuhamelGradient_eq_internal (S : YMHSetting n 𝔤 V)
    (K : X → Kernel Noise)
    (hK : Measurable[_, borel (Noise →L[ℝ] Noise)]
      (fun p : X × ℝ × Torus2 × ℝ × Torus2 => K p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (χ : ℝ → ℝ) (hχ : χ ∈ dyadicCutoffClass) (k : ℕ)
    (B : Field X Noise Conn) (U : Field X Noise Noise) {x : X × Path Noise} {T a : ℝ}
    {b : ℝ → Torus2 → Conn} {u : ℝ → Torus2 → Noise}
    (hB : EqOn (B.value x) b (Ioc 0 T)) (hU : EqOn (U.value x) u (Ioc 0 T))
    (hk : Proofs.IsPositiveGapSmooth (K x.1) T)
    (hu : ContinuousOn (Function.uncurry u) (Ioc 0 T ×ˢ univ))
    (ha : 0 < a) (h₀ : ∀ t ≤ a, ∀ y, u t y = 0)
    (i : Fin 2) {t : ℝ} (ht : t ∈ Ioc 0 T) (y : Torus2) :
    (Field.covariant (yAct S) B i
      (U.duhamel K hK χ hχ.1.continuous.measurable ((2 : ℝ) ^ k))).value x t y =
      covD (yAct S) (b t) i (dyadicDuhamel (K x.1) χ ((2 : ℝ) ^ k) u t) y := by
  exact Field.covariant_eq (yAct S) B _ (hB ht)
    (Field.duhamel_eq _ hK χ hχ.1.continuous.measurable _ _ hU ht) i y
    (differentiableAt_dyadicDuhamel_line_internal hk hχ (by positivity) ha ht.2 hu h₀ i y)

/-- Internal (#100; C3). The regulated linear sum is zero on the initial strip. -/
private theorem cutoffSum_zero_before_cutoff_internal {T : ℝ} {χ ρ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (q : Kernel Conn) (p : Kernel V) (w : ℝ → TestDual Noise)
    (m : ℕ) (t : ℝ) (ht : t ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2) (y : Torus2) :
    cutoffLinearSum T χ ρ q p w m t y = 0 := by
  unfold cutoffLinearSum linSum
  exact Finset.sum_eq_zero fun j _ => by simp only [cutoffLinearConn, cutoffLinearHiggs,
    Proofs.CutoffEnhancement.cutoffLinearBlock_eq_zero_of_early _ _ hρ m j ht y, map_zero,
    add_zero]

/-- Internal (#100; C3). The terminal derivatives in the paracontrolled field
are measured by differences of the curvature-free direct-sum Duhamel integrals. -/
private theorem exists_ordinaryCutoffParacontrolled_internal
    (S : YMHSetting n 𝔤 V) (ϰ : ℝ) {χ ρ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (cap : X → ℝ≥0)
    (z : X → Split 𝔤 V) (d : X → Prepared S) (hPrep : ∀ b, IsPrepared S ϰ (cap b) (z b) (d b))
    (A : ℕ → ℕ → Field X Noise Conn) (H : ℕ → ℕ → Field X Noise V)
    (hBm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => (d p.1).B p.2.1 p.2.2))
    (hq'm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).p' p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hpm : Measurable[_, borel (V →L[ℝ] V)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).p p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    ∃ F : ℝ → ℕ → Fin 2 → Fin 2 → Field X Noise Noise₂,
      ∀ (x : X × Path Noise) (w : ℝ → TestDual Noise),
        OrdinaryBandAgreement_internal d cap χ ρ A H x w →
        ∀ T : ℝ, ∀ m i l,
          let b := x.1
          EqOn ((F T m i l).value x)
            ((dataAt S ϰ T χ ρ (d b) w m).paracontrolled i l)
            (Ioc 0 (cap b : ℝ)) := by
  let K (b : X) : Kernel Noise := yKernel (d b).p' (d b).p
  have hK : Measurable[_, borel (Noise →L[ℝ] Noise)]
      (fun p : X × ℝ × Torus2 × ℝ × Torus2 => K p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
    simp only [K, yKernel]
    exact measurable_yEndSum_comp
      (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
        (d p.1).p' p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
        (d p.1).p p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hq'm hpm
  let B : Field X Noise Conn := Field.deterministic (fun b => (d b).B) hBm
  let U (T : ℝ) (m : ℕ) := cutoffSum T m (A m) (H m)
  let a (m k : ℕ) := jointBand m k (A m k) (H m k)
  have hχm : Measurable[borel ℝ, borel ℝ] χ := hχ.1.continuous.measurable
  let V₁ (T : ℝ) (m : ℕ) (i : Fin 2) (k : ℕ) :=
    Field.covariant (yAct S) B i ((U T m).duhamel K hK χ hχm ((2 : ℝ) ^ k))
  let V₂ (m : ℕ) (l : Fin 2) (k : ℕ) := Field.covariant (yAct S) B l (a m k)
  let c (m : ℕ) := sigmaSq ρ ((2 : ℝ) ^ m)⁻¹ + cRho ρ ((2 : ℝ) ^ m)⁻¹
  refine ⟨fun T m i l => paracontrolledField ϰ T (if i = l then c m / 4 else 0)
    (V₁ T m i) (V₂ m l), ?_⟩
  intro x w hb T m i l
  let b := x.1
  let D := dataAt S ϰ T χ ρ (d b) w m
  let I := Ioc 0 (cap b : ℝ)
  let u := cutoffLinearSum T χ ρ (d b).q (d b).p w m
  have hu : EqOn ((U T m).value x) u I :=
    cutoffSum_eq (A m) (H m) (fun k => (hb m k).1) (fun k => (hb m k).2.1)
  have huc : ContinuousOn (Function.uncurry u) (I ×ˢ univ) :=
    cutoffSum_continuous_internal (fun k => (hb m k).2.2.1) (fun k => (hb m k).2.2.2)
  have hKernel : Proofs.IsPositiveGapSmooth (K b) (cap b) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp', hp⟩ := hPrep b
    exact Proofs.isPositiveGapSmooth_yKernel hp'.1 hp.1
  change EqOn ((paracontrolledField ϰ T (if i = l then c m / 4 else 0)
    (V₁ T m i) (V₂ m l)).value x) (D.paracontrolled i l) I
  intro t ht
  funext y
  have h₁ (k : ℕ) : (V₁ T m i k).value x t y =
      covD (yAct S) ((d b).B t) i (dyadicDuhamel (K b) χ ((2 : ℝ) ^ k) u t) y :=
    observedDuhamelGradient_eq_internal S K hK χ hχ k B (U T m) (fun _ _ => rfl) hu hKernel huc
      (a := (((2 : ℝ) ^ m)⁻¹) ^ 2) (by positivity)
      (cutoffSum_zero_before_cutoff_internal hρ (d b).q (d b).p w m) i ht y
  have h₂ (k : ℕ) : (V₂ m l k).value x t y =
      covD (yAct S) ((d b).B t) l (D.ansatz.linear k t) y := by
    have hEq : (a m k).value x t = D.ansatz.linear k t :=
      jointBand_eq_internal S ϰ T χ ρ (d b) w m k _ _ ((hb m k).1 ht) ((hb m k).2.1 ht)
    have hc : ContDiff ℝ 1 (cutoffLinearConn (d b).q χ ρ w m k t ∘ torusProj) :=
      (contDiff_torusLift_slice (hb m k).2.2.1 ht).of_le (by simp)
    have hh : ContDiff ℝ 1 (cutoffLinearHiggs (d b).p χ ρ w m k t ∘ torusProj) :=
      (contDiff_torusLift_slice (hb m k).2.2.2 ht).of_le (by simp)
    apply Field.covariant_eq (yAct S) B _ rfl hEq
    exact differentiableAt_torusLine (jointBand_slice_internal S ϰ T χ ρ (d b) w m k hc hh) l y
  exact paracontrolledField_eq_internal S ϰ T χ ρ (d b) w m i l _ _ x t y h₁ h₂

end Paracontrolled

section LevelSize

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Input" => (X × Path Noise)
local notation "mXP" => (MeasurableSpace.prod mX MeasurableSpace.pi)

/-- Internal (#100; C3). The certificate exponents are in the temporal primitive range. -/
private theorem size_exponents {ϰ : ℝ} (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2) :
    0 < thetaOf ϰ ∧ thetaOf ϰ ≤ 1 ∧ 0 < rOf ϰ := by
  have hϰ : ϰ ≠ 0 := fun h => by simp [kappaOf, h] at hκ
  have ha : 0 < |ϰ| := abs_pos.mpr hϰ
  have h₁ : |ϰ| < 1 := by
    by_contra! hn
    have h := one_le_pow₀ hn (n := 64)
    rw [(show Even (64 : ℕ) by decide).pow_abs] at h
    exact (not_le_of_gt (hκ'.trans (by norm_num))) h
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaOf, ← (show Even (16 : ℕ) by decide).pow_abs]
    exact pow_pos ha _
  · rw [thetaOf, ← (show Even (16 : ℕ) by decide).pow_abs]
    exact (pow_lt_one₀ ha.le h₁ (by decide)).le
  · rw [rOf, ← (show Even (-128 : ℤ) by decide).zpow_abs]
    exact zpow_pos ha _

/-- Internal (#100; C3). Clip at the horizon before reading any measured field. -/
private noncomputable def clipInput (T : ℝ≥0) (p : Input) : Input :=
  (p.1, restartResponseClip T p.2)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal (#100; C3). Clipping a tested path does not change any field
observations on the positive slab up to that horizon. -/
private theorem field_agrees_clipped_internal {Y' : Type*} [TopologicalSpace Y']
    (F : Field X Noise Y') (T : ℝ≥0) {p : Input} {cap : ℝ} (hT : (T : ℝ) ≤ cap)
    {f : ℝ → Torus2 → Y'} (hf : EqOn (F.value p) f (Ioc 0 cap)) :
    EqOn (F.value (clipInput T p)) f (Ioc 0 (T : ℝ)) := by
  intro t ht
  refine (F.causal p.1 _ p.2 T (fun i hi => ?_) ht).trans (hf ⟨ht.1, ht.2.trans hT⟩)
  exact ite_eq_left hi

/-- Internal (#100; C3). Select an observed field at a measurable dyadic index of the state. -/
private noncomputable def selectField_internal {E : Type*} [TopologicalSpace E]
    (i : X → ℕ) (hi : Measurable[mX] i) (F : ℕ → Field X Noise E) : Field X Noise E where
  value x := (F (i x.1)).value x
  measured := by
    have hf : Measurable[_, borel E]
        (fun p : (Input × ℝ × Torus2) × ℕ => (F p.2).value p.1.1 p.1.2.1 p.1.2.2) :=
      measurable_from_prod_countable_left fun n => (F n).measured
    exact hf.comp (measurable_id.prodMk (hi.comp measurable_fst.fst))
  causal b x x' r h := (F (i b)).causal b x x' r h

/-- Internal (#100; C3). Choose a measurable index and a representative for each
possible value of the lowest dyadic scale. -/
private theorem exists_ordinaryScaleIndex_internal (T : X → ℝ)
    (hTm : Measurable[mX, borel ℝ] T) (hT : ∀ b, T b ∈ Ioc (0 : ℝ) (1 / 128)) :
    ∃ (i : X → ℕ) (R : ℕ → ℝ), Measurable[mX] i ∧
      Measurable[mX, borel ℝ] (lowDyadicScale ∘ T) ∧
      ∀ b, lowDyadicScale (R (i b)) = lowDyadicScale (T b) := by
  classical
  let L (b : X) := ⨆ j : ℕ, if (2 : ℝ) ^ j ≤ (32 * T b) ^ (-(1 / 2 : ℝ))
    then ENNReal.ofReal ((2 : ℝ) ^ j) else 0
  have hLm : Measurable[mX, borel ℝ≥0∞] L := by
    exact Measurable.iSup fun j => measurable_const.ite
      (measurableSet_le measurable_const
        ((measurable_const.mul hTm).pow_const (-(1 / 2 : ℝ)))) measurable_const
  have hL (b : X) : L b = ENNReal.ofReal (lowDyadicScale (T b)) := by
    have hm := isGreatest_lowDyadicScale (hT b).1 (hT b).2
    apply le_antisymm
    · apply iSup_le
      intro j
      split_ifs with hj
      · exact ENNReal.ofReal_le_ofReal (hm.2 ⟨⟨j, rfl⟩, hj⟩)
      · exact zero_le
    · obtain ⟨j, hj⟩ := hm.1.1
      change (2 : ℝ) ^ j = lowDyadicScale (T b) at hj
      apply le_iSup_of_le j
      have hj' : (2 : ℝ) ^ j ≤ (32 * T b) ^ (-(1 / 2 : ℝ)) := by
        rw [hj]
        exact hm.1.2
      rw [ite_eq_left hj', hj]
  have hScale : Measurable[mX, borel ℝ] (lowDyadicScale ∘ T) := by
    have he (b : X) : (L b).toReal = lowDyadicScale (T b) := by
      rw [hL]
      obtain ⟨j, hj⟩ := exists_lowDyadicScale_eq_two_pow (hT b).1 (hT b).2
      rw [hj, ENNReal.toReal_ofReal (by positivity)]
    simpa only [he, Function.comp_def] using hLm.ennreal_toReal
  choose i hi using fun b => exists_lowDyadicScale_eq_two_pow (hT b).1 (hT b).2
  have hiM : Measurable[mX] i := by
    apply measurable_to_countable'
    intro j
    have he : i ⁻¹' {j} = (lowDyadicScale ∘ T) ⁻¹' {(2 : ℝ) ^ j} := by
      ext b
      simp only [mem_preimage, mem_singleton_iff, Function.comp_apply, hi b]
      exact (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective.eq_iff.symm
    rw [he]
    exact hScale (measurableSet_singleton _)
  let R (j : ℕ) : ℝ := if h : ∃ b, i b = j then T h.choose else 0
  refine ⟨i, R, hiM, hScale, fun b => ?_⟩
  have h : ∃ c, i c = i b := ⟨b, rfl⟩
  rw [show R (i b) = T h.choose from dite_eq_left h, hi, hi, h.choose_spec]

/-- Internal (#100; C3). The fields of one cutoff level depend on the horizon only
through its lowest dyadic scale. -/
private theorem dataAt_eq_of_scale_internal (S : YMHSetting n 𝔤 V) (ϰ T U : ℝ)
    (χ ρ : ℝ → ℝ) (d : Prepared S) (w : ℝ → TestDual Noise) (m : ℕ)
    (h : lowDyadicScale T = lowDyadicScale U) :
    dataAt S ϰ T χ ρ d w m = dataAt S ϰ U χ ρ d w m := by
  unfold dataAt cutoffEnhancedAnsatz cutoffQuadraticConn cutoffQuadraticHiggsCurrent
    cutoffQuadraticMixed cutoffLinearSum linSum cappedScales makeEnhancedData
  rw [h]

/-- Internal (#100; C3). Read the difference of two observed derivative tuples. -/
private noncomputable def subDerivativeFields_internal (F G : DerivativeFields X 𝔤 V) :
    DerivativeFields X 𝔤 V :=
  ⟨F.connBracket.sub G.connBracket, F.higgsCurrentBracket.sub G.higgsCurrentBracket,
    F.mixedCurrent.sub G.mixedCurrent, F.connHiggs.sub G.connHiggs,
    F.higgsCurrentHiggs.sub G.higgsCurrentHiggs, F.divConnMixed.sub G.divConnMixed⟩

/-- Internal (#100; C3). The fieldwise difference used by the frozen enhancement distance. -/
private noncomputable def subEnhancedData_internal (F G : EnhancedData 𝔤 V) :
    EnhancedData 𝔤 V :=
  ⟨⟨F.ansatz.linearConn - G.ansatz.linearConn, F.ansatz.linearHiggs - G.ansatz.linearHiggs,
      F.ansatz.quadraticConn - G.ansatz.quadraticConn,
      F.ansatz.quadraticHiggsCurrent - G.ansatz.quadraticHiggsCurrent,
      F.ansatz.quadraticMixed - G.ansatz.quadraticMixed⟩,
    ⟨F.derivative.connBracket - G.derivative.connBracket,
      F.derivative.higgsCurrentBracket - G.derivative.higgsCurrentBracket,
      F.derivative.mixedCurrent - G.derivative.mixedCurrent,
      F.derivative.connHiggs - G.derivative.connHiggs,
      F.derivative.higgsCurrentHiggs - G.derivative.higgsCurrentHiggs,
      F.derivative.divConnMixed - G.derivative.divConnMixed⟩,
    F.paracontrolled - G.paracontrolled, F.powerTwo - G.powerTwo, F.powerThree - G.powerThree⟩

/-- Internal (#100; C3). Agreement on a slab is preserved by observed differences. -/
private theorem fieldSub_eq_internal {Y E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    {F G : Field X Y E} {x : X × Path Y} {I : Set ℝ} {f g : ℝ → Torus2 → E}
    (hf : EqOn (F.value x) f I) (hg : EqOn (G.value x) g I) :
    EqOn ((F.sub G).value x) (f - g) I := by
  intro t ht
  funext y
  change F.value x t y - G.value x t y = f t y - g t y
  rw [hf ht, hg ht]

/-- Internal (#100; C3). Each cutoff level has measurable size and distance observations.
Agreement on the band event is pathwise, with no bound on any enhancement norm. -/
theorem exists_ordinaryCutoffLevelObservations_internal
    (S : YMHSetting n 𝔤 V) (ϰ : ℝ) (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (cap T : X → ℝ≥0) (hTm : Measurable[mX] T)
    (hT : ∀ b, (T b : ℝ) ∈ Ioc (0 : ℝ) (1 / 128))
    (z : X → Split 𝔤 V) (d : X → Prepared S)
    (hPrep : ∀ b, IsPrepared S ϰ (cap b) (z b) (d b))
    (hBm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => (d p.1).B p.2.1 p.2.2))
    (hqm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).q p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hq'm : Measurable[_, borel (Conn →L[ℝ] Conn)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).p' p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (hpm : Measurable[_, borel (V →L[ℝ] V)] (fun p : X × ℝ × Torus2 × ℝ × Torus2 =>
      (d p.1).p p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (A : ℕ → ℕ → Field X Noise Conn) (H : ℕ → ℕ → Field X Noise V) :
    ∃ (N : ℕ → Input → ℝ≥0∞) (D : ℕ × ℕ → Input → ℝ≥0∞),
      (∀ m, Measurable[mXP, borel ℝ≥0∞] (N m)) ∧
      (∀ mm, Measurable[mXP, borel ℝ≥0∞] (D mm)) ∧
      (∀ b (x x' : Path Noise),
        (∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ T b → x i = x' i) →
        ∀ m, N m (b, x) = N m (b, x')) ∧
      ∀ x w, OrdinaryBandAgreement_internal d cap χ ρ A H x w → T x.1 ≤ cap x.1 →
        (∀ m, N m x = enhancedDataSize S (d x.1).B ϰ (T x.1)
          (dataAt S ϰ (T x.1) χ ρ (d x.1) w m)) ∧
        (∀ mm, D mm x = distanceAt S ϰ (T x.1) χ ρ (d x.1) w mm) := by
  obtain ⟨hθ, hθ', hr⟩ := size_exponents hκ hκ'
  obtain ⟨Q, J, M, hQuad⟩ := exists_ordinaryCutoffQuadratics_internal S hχ cap d A H hBm hqm hpm
  obtain ⟨F, hDeriv⟩ := exists_ordinaryCutoffDerivative_internal S ϰ χ ρ cap d A H hBm Q J M hQuad
  obtain ⟨R, hPara⟩ :=
    exists_ordinaryCutoffParacontrolled_internal S ϰ hχ hρ cap z d hPrep A H hBm hq'm hpm
  obtain ⟨F₂, F₃, hPower⟩ := exists_ordinaryCutoffPowers_internal S ϰ χ ρ cap d A H
  let L (m j : ℕ) := jointBand m j (A m j) (H m j)
  have hTm' : Measurable[mX, borel ℝ] (fun b => (T b : ℝ)) :=
    measurable_coe_nnreal_real.comp hTm
  obtain ⟨i, R₀, hi, hScale, hR₀⟩ := exists_ordinaryScaleIndex_internal
    (fun b => (T b : ℝ)) hTm' hT
  let Q' (m j : ℕ) := selectField_internal i hi (fun k => Q (R₀ k) m j)
  let J' (m j : ℕ) := selectField_internal i hi (fun k => J (R₀ k) m j)
  let M' (m j : ℕ) := selectField_internal i hi (fun k => M (R₀ k) m j)
  let R' (m : ℕ) (i₁ i₂ : Fin 2) := selectField_internal i hi (fun k => R (R₀ k) m i₁ i₂)
  let F₂' (m : ℕ) := selectField_internal i hi (fun k => F₂ (R₀ k) m)
  let F₃' (m : ℕ) := selectField_internal i hi (fun k => F₃ (R₀ k) m)
  let F' (m : ℕ) : DerivativeFields X 𝔤 V :=
    ⟨selectField_internal i hi (fun k => (F (R₀ k) m).connBracket),
      selectField_internal i hi (fun k => (F (R₀ k) m).higgsCurrentBracket),
      selectField_internal i hi (fun k => (F (R₀ k) m).mixedCurrent),
      selectField_internal i hi (fun k => (F (R₀ k) m).connHiggs),
      selectField_internal i hi (fun k => (F (R₀ k) m).higgsCurrentHiggs),
      selectField_internal i hi (fun k => (F (R₀ k) m).divConnMixed)⟩
  have hT₁ (b : X) : (T b : ℝ) ∈ Ioc 0 1 := ⟨(hT b).1, (hT b).2.trans (by norm_num)⟩
  choose O hOm hO using fun m : ℕ =>
    exists_measurable_ordinaryLevelSizeAt_internal S (fun b => (d b).B) hBm (L m)
      (Q' m) (J' m) (M' m) (F' m) (R' m) (F₂' m) (F₃' m)
      ϰ (fun b => (T b : ℝ)) hTm' hScale hT₁ hr hκ hκ' hθ hθ'
  choose E hEm hE using fun mm : ℕ × ℕ =>
    exists_measurable_ordinaryLevelSizeAt_internal S (fun b => (d b).B) hBm
      (fun j => (L mm.1 j).sub (L mm.2 j)) (fun j => (Q' mm.1 j).sub (Q' mm.2 j))
      (fun j => (J' mm.1 j).sub (J' mm.2 j)) (fun j => (M' mm.1 j).sub (M' mm.2 j))
      (subDerivativeFields_internal (F' mm.1) (F' mm.2))
      (fun a l => (R' mm.1 a l).sub (R' mm.2 a l)) ((F₂' mm.1).sub (F₂' mm.2))
      ((F₃' mm.1).sub (F₃' mm.2)) ϰ (fun b => (T b : ℝ)) hTm' hScale hT₁ hr hκ hκ' hθ hθ'
  let N (m : ℕ) (x : Input) := O m (clipInput (T x.1) x)
  let D (mm : ℕ × ℕ) (x : Input) := E mm (clipInput (T x.1) x)
  have hClip : Measurable[mXP, mXP] (fun x : Input => clipInput (T x.1) x) :=
    measurable_fst.prodMk (measurable_restartResponseClip.comp
      ((hTm.comp measurable_fst).prodMk measurable_snd))
  refine ⟨N, D, fun m => (hOm m).comp hClip, fun mm => (hEm mm).comp hClip, ?_, ?_⟩
  · intro b x x' he m
    have h : clipInput (T b) (b, x) = clipInput (T b) (b, x') :=
      congrArg (Prod.mk b) (restartResponseClip_congr he)
    exact congrArg (O m) h
  · intro x w hb hTC
    let b := x.1
    let t := T b
    have htc := NNReal.coe_le_coe.mpr hTC
    let raw (m : ℕ) := dataAt S ϰ t χ ρ (d b) w m
    have hsmooth (m j : ℕ) :
        IsParabolicC10On (yAct S) (d b).B t ((raw m).ansatz.linear j) ∧
        IsParabolicC10On (oneFormAct S.bracket) (d b).B t ((raw m).ansatz.quadraticConn j) ∧
        IsParabolicC10On (oneFormAct S.bracket) (d b).B t
          ((raw m).ansatz.quadraticHiggsCurrent j) ∧
        IsParabolicC10On (higgsAct S) (d b).B t ((raw m).ansatz.quadraticMixed j) := by
      obtain ⟨_, _, _, _, _, _, _, _, hFlow, _, _, _, _, _, _, hKq, _, hKp⟩ := hPrep b
      have hB := hFlow.1.2.1.1
      have hsub : Ioc (0 : ℝ) (t : ℝ) ×ˢ (univ : Set Cover) ⊆
          Ioc 0 (cap b : ℝ) ×ˢ univ := prod_mono (Ioc_subset_Ioc_right htc) Subset.rfl
      have hlin : Proofs.CutoffEnhancement.LiftSmooth (cap b) ((raw m).ansatz.linear j) := by
        unfold Proofs.CutoffEnhancement.LiftSmooth raw dataAt
        by_cases hj : j ≤ m + 1
        · simp only [makeEnhancedData, EnhancedAnsatz.linear, cutoffEnhancedAnsatz, ite_eq_left hj]
          exact ((yInl : Conn →L[ℝ] Noise).contDiff.comp_contDiffOn (hb m j).2.2.1).add
            ((yInr : V →L[ℝ] Noise).contDiff.comp_contDiffOn (hb m j).2.2.2)
        · simp only [makeEnhancedData, EnhancedAnsatz.linear, ite_eq_right hj,
            Pi.zero_apply, map_zero, add_zero]
          exact contDiffOn_const
      have hsum : Proofs.CutoffEnhancement.LiftSmooth (cap b)
          (cutoffLinearSum t χ ρ (d b).q (d b).p w m) := by
        unfold Proofs.CutoffEnhancement.LiftSmooth cutoffLinearSum linSum
        apply ContDiffOn.sum
        intro k _
        exact ((yInl : Conn →L[ℝ] Noise).contDiff.comp_contDiffOn (hb m k).2.2.1).add
          ((yInr : V →L[ℝ] Noise).contDiff.comp_contDiffOn (hb m k).2.2.2)
      obtain ⟨hsQ, hsJ, hsM⟩ :=
        Proofs.CutoffEnhancement.liftSmooth_ordinaryQuadraticBlocks_internal
          S m j hχ hρ hB hsum hKq hKp
      exact ⟨isParabolicC10On_of_contDiffOn (yAct S) (hB.mono hsub) (hlin.mono hsub),
        isParabolicC10On_of_contDiffOn (oneFormAct S.bracket) (hB.mono hsub) (hsQ.mono hsub),
        isParabolicC10On_of_contDiffOn (oneFormAct S.bracket) (hB.mono hsub) (hsJ.mono hsub),
        isParabolicC10On_of_contDiffOn (higgsAct S) (hB.mono hsub) (hsM.mono hsub)⟩
    have hL (m j : ℕ) : EqOn ((L m j).value x) ((raw m).ansatz.linear j)
        (Ioc 0 (cap b : ℝ)) := by
      intro t ht
      exact jointBand_eq_internal S ϰ t χ ρ (d b) w m j _ _ ((hb m j).1 ht) ((hb m j).2.1 ht)
    let U := R₀ (i b)
    let I := Ioc 0 (cap b : ℝ)
    have hRaw (m : ℕ) : dataAt S ϰ U χ ρ (d b) w m = raw m :=
      dataAt_eq_of_scale_internal S ϰ U t χ ρ (d b) w m (hR₀ b)
    have hq (m j : ℕ) :
        EqOn ((Q' m j).value x) ((raw m).ansatz.quadraticConn j) I ∧
        EqOn ((J' m j).value x) ((raw m).ansatz.quadraticHiggsCurrent j) I ∧
        EqOn ((M' m j).value x) ((raw m).ansatz.quadraticMixed j) I := by
      rw [← hRaw]
      exact hQuad x w hb U m j
    have hw (m : ℕ) : EqOn ((F₂' m).value x) (raw m).powerTwo I ∧
        EqOn ((F₃' m).value x) (raw m).powerThree I := by
      rw [← hRaw]
      exact hPower x w hb U m
    have hp (m : ℕ) (i l : Fin 2) : EqOn ((R' m i l).value x) ((raw m).paracontrolled i l) I := by
      rw [← hRaw]
      exact hPara x w hb U m i l
    have hd (m : ℕ) : EnhancedDerivative.agreesOn ((F' m).atInput x) (raw m).derivative I := by
      rw [← hRaw]
      exact hDeriv x w hb U m
    constructor
    · intro m
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hd m
      have hD : EnhancedDerivative.agreesOn ((F' m).atInput (clipInput t x))
          (raw m).derivative (Ioc 0 (t : ℝ)) :=
        ⟨field_agrees_clipped_internal _ t htc h₁, field_agrees_clipped_internal _ t htc h₂,
          field_agrees_clipped_internal _ t htc h₃, field_agrees_clipped_internal _ t htc h₄,
          field_agrees_clipped_internal _ t htc h₅, field_agrees_clipped_internal _ t htc h₆⟩
      change O m (clipInput t x) = _
      exact hO m (clipInput t x) (raw m)
        (fun j => field_agrees_clipped_internal _ t htc (hL m j))
        (fun j => field_agrees_clipped_internal _ t htc (hq m j).1)
        (fun j => field_agrees_clipped_internal _ t htc (hq m j).2.1)
        (fun j => field_agrees_clipped_internal _ t htc (hq m j).2.2) hD
        (fun i l => field_agrees_clipped_internal _ t htc (hp m i l))
        (field_agrees_clipped_internal _ t htc (hw m).1) (field_agrees_clipped_internal _ t htc
          (hw m).2)
        (fun j _ => hsmooth m j)
    · rintro ⟨m, m'⟩
      let diff := subEnhancedData_internal (raw m) (raw m')
      have hlin (j : ℕ) : diff.ansatz.linear j =
          (raw m).ansatz.linear j - (raw m').ansatz.linear j := by
        funext t y
        simp only [diff, subEnhancedData_internal, EnhancedAnsatz.linear, Pi.sub_apply, map_sub]
        abel
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hd m
      obtain ⟨h₁', h₂', h₃', h₄', h₅', h₆'⟩ := hd m'
      have hD : EnhancedDerivative.agreesOn
          ((subDerivativeFields_internal (F' m) (F' m')).atInput (clipInput t x))
          diff.derivative (Ioc 0 (t : ℝ)) :=
        ⟨field_agrees_clipped_internal _ t htc (fieldSub_eq_internal h₁ h₁'),
          field_agrees_clipped_internal _ t htc (fieldSub_eq_internal h₂ h₂'),
          field_agrees_clipped_internal _ t htc (fieldSub_eq_internal h₃ h₃'),
          field_agrees_clipped_internal _ t htc (fieldSub_eq_internal h₄ h₄'),
          field_agrees_clipped_internal _ t htc (fieldSub_eq_internal h₅ h₅'),
          field_agrees_clipped_internal _ t htc (fieldSub_eq_internal h₆ h₆')⟩
      change D (m, m') x = enhancedDataSize S (d b).B ϰ t diff
      change E (m, m') (clipInput t x) = _
      refine hE (m, m') (clipInput t x) diff (fun j => ?_)
        (fun j => field_agrees_clipped_internal _ t htc (fieldSub_eq_internal (hq m j).1 (hq m'
          j).1))
        (fun j => field_agrees_clipped_internal _ t htc
          (fieldSub_eq_internal (hq m j).2.1 (hq m' j).2.1))
        (fun j => field_agrees_clipped_internal _ t htc
          (fieldSub_eq_internal (hq m j).2.2 (hq m' j).2.2)) hD
        (fun i l => field_agrees_clipped_internal _ t htc (fieldSub_eq_internal (hp m i l) (hp
          m' i l)))
        (field_agrees_clipped_internal _ t htc (fieldSub_eq_internal (hw m).1 (hw m').1))
        (field_agrees_clipped_internal _ t htc (fieldSub_eq_internal (hw m).2 (hw m').2)) ?_
      · rw [hlin]
        exact field_agrees_clipped_internal _ t htc (fieldSub_eq_internal (hL m j) (hL m' j))
      · intro j _hj
        obtain ⟨hl, hq, hj, hm⟩ := hsmooth m j
        obtain ⟨hl', hq', hj', hm'⟩ := hsmooth m' j
        exact ⟨hlin j ▸ IsParabolicC10On.sub hl hl', IsParabolicC10On.sub hq hq',
          IsParabolicC10On.sub hj hj', IsParabolicC10On.sub hm hm'⟩

end LevelSize

end YangMillsGlobal.CertificateSize

namespace YangMillsGlobal

open CertificateSize

universe uLaw

section JointCheckpoints

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Path" => TestedWienerPath

/-- Internal (#100; C3). Measurable rational checkpoints identify the raw certificate
on a common full event for the stopped-state transfer. -/
theorem ordinaryJointCheckpoints_internal_thm (S : YMHSetting n 𝔤 V) :
    ordinaryJointCheckpoints_internal.{uLaw, _, _} S := by
  intro χ hχ
  have hNear : ∀ᶠ ϰ : ℝ in 𝓝 (0 : ℝ), ϰ < 1 / 2 := Iio_mem_nhds (by norm_num)
  have hPos : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), 0 < ϰ := self_mem_nhdsWithin
  filter_upwards [ae_ordinaryCertificate_capEvent_internal S hχ] with C₀ hc
  filter_upwards [hc, hPos, hNear.filter_mono nhdsWithin_le_nhds] with ϰ hEvent hϰ hϰ'
  obtain ⟨T₀, hT₀, hEvent⟩ := hEvent
  refine ⟨T₀, hT₀, ?_⟩
  intro ρ hρ X mX cap hcap hCap z d Bext hCapPrep hMeas
  classical
  let Input := X × Path Noise
  let mInput : MeasurableSpace Input := MeasurableSpace.prod mX MeasurableSpace.pi
  by_cases hLaw : ∃ (Ω : Type uLaw) (mΩ : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := mΩ
    ∃ (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual Noise), IsCylindricalWiener 𝓕 P W
  swap
  · refine ⟨fun _ => ∅, ∅, fun _ => MeasurableSet.empty,
      fun _ _ _ _ _ _ _ _ => Iff.rfl, MeasurableSet.empty, ?_, ?_⟩
    · intro Ω mΩ P hP 𝓕 W hW
      exact False.elim (hLaw ⟨Ω, mΩ, P, hP, 𝓕, W, hW⟩)
    · exact fun _ _ _ _ hx => False.elim hx
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, 𝓕₀, W₀, hW₀⟩ := hLaw
  have hT (b : X) : (cap b : ℝ) ∈ Ioc (0 : ℝ) (1 / 128) :=
    ⟨(hCap b).1, (hCap b).2.trans hT₀.2⟩
  have hShort (b : X) : 0 < cap b ∧ (cap b : ℝ) ≤ 1 / 128 :=
    ⟨NNReal.coe_pos.mp (hT b).1, (hT b).2⟩
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ _
  have hκ' : kappaOf ϰ < 1 / 2 :=
    (pow_le_pow_left₀ hϰ.le hϰ'.le (64 : ℕ)).trans_lt (by norm_num)
  have hPrep (b : X) := (hCapPrep b).1
  have hBm := hMeas.2.1 Prepared.B (Or.inr (Or.inl rfl))
  have hBextm := hMeas.2.2.2.1
  have hqm := hMeas.2.2.2.2.2.1 Prepared.q (Or.inl rfl)
  have hq'm := hMeas.2.2.2.2.2.1 Prepared.p' (Or.inr rfl)
  have hpm := hMeas.2.2.2.2.2.2
  have hSection {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
      (hW : IsCylindricalWiener 𝓕 P W) (b : X) :=
    hEvent hW (hShort b).1 (hCap b).2 hρ (hPrep b) (hCapPrep b).2.2.2
  obtain ⟨A, H, EBand, hEBand, hBandFull, hBand⟩ :=
    exists_joint_ordinaryCutoffBands_internal S ϰ (hκ'.trans (by norm_num)) hχ hρ
      cap hcap hShort z d hPrep hqm hpm
  obtain ⟨R, hR, hRAll, hRaw⟩ :=
    exists_ordinaryRegularityEvent_internal.{_, uLaw, uLaw} (Y := Noise)
  have hAgreement {Ω : Type uLaw} (W : Ω → ℝ → TestDual Noise) (sample : Ω) (b : X)
      (hw : RegularNoisePath (W sample)) (hR : testedWienerPath W sample ∈ R)
      (hE : (b, testedWienerPath W sample) ∈ EBand) :
      OrdinaryBandAgreement_internal d cap χ ρ A H (b, testedWienerPath W sample) (W sample) := by
    obtain ⟨h0, hD⟩ := hRaw W sample hw.1 hw.2 hR
    let : MeasurableSpace Ω₀ := mΩ₀
    let : IsProbabilityMeasure P₀ := hP₀
    obtain ⟨F, W', hW', he⟩ :=
      exists_ordinaryWienerWithPath_internal hW₀ (W sample) hD h0 hw.2
    have hTest : testedWienerPath W' (Sum.inr ()) = testedWienerPath W sample := by
      funext i
      simp only [testedWienerPath, he]
    intro m j
    simpa only [hTest, he] using hBand hW' b (Sum.inr ()) (hTest.symm ▸ hE) m j
  obtain ⟨NA, NH, ELinear, hLm, hLc, hELinear, hLinearFull, hLinear⟩ :=
    exists_ordinaryJointLinearTests_internal S ϰ hχ hρ hκ hκ' cap hcap hShort z d hPrep
      Bext (fun b => (hCapPrep b).2.2.1.1.2.1) hBextm hqm hpm
      (fun hW b => (hSection hW b).mono fun _ ⟨_, U, Z, hL, _⟩ => ⟨U, Z, hL⟩)
  obtain ⟨Ncap, Dcap, hNcap, hDcap, _, hCapEq⟩ :=
    exists_ordinaryCutoffLevelObservations_internal S ϰ hκ hκ' hχ hρ cap cap hcap hT
      z d hPrep hBm hqm hq'm hpm A H
  let SCap : Set Input := {x | (⨆ m, Ncap m x) < ⊤}
  let CCap : Set Input := {x | Tendsto (fun mm => Dcap mm x) atTop (𝓝 0)}
  have hSCap : MeasurableSet[mInput] SCap :=
    measurableSet_lt (Measurable.iSup hNcap) measurable_const
  have hCCap : MeasurableSet[mInput] CCap := measurableSet_tendsto (𝓝 0) hDcap
  let Q := {q : ℚ // (q : ℝ) ∈ Ioc (0 : ℝ) (1 / 128)}
  let t (q : Q) := (q.val : ℝ).toNNReal
  have ht (q : Q) : (t q : ℝ) = q.val := Real.coe_toNNReal _ q.2.1.le
  choose N _D hNm _hDm hNc hEq using fun q : Q =>
    exists_ordinaryCutoffLevelObservations_internal S ϰ hκ hκ' hχ hρ
      cap (fun _ => t q) measurable_const (fun _ => (ht q).symm ▸ q.2)
      z d hPrep hBm hqm hq'm hpm A H
  let G (q : ℚ) : Set Input := if hq : (q : ℝ) ∈ Ioc 0 (1 / 128) then
    {x | t ⟨q, hq⟩ ≤ cap x.1 ∧
      (⨆ m, N ⟨q, hq⟩ m x) ≤ ENNReal.ofReal ((q : ℝ) ^ (-lambda1Of ϰ)) ∧
      max (NA (t ⟨q, hq⟩) x) (NH (t ⟨q, hq⟩) x) ≤
        ENNReal.ofReal (((q : ℝ) ^ (-lambda1Of ϰ)) / 2)} else ∅
  let E : Set Input := EBand ∩ (Prod.snd ⁻¹' R ∩ (ELinear ∩ (SCap ∩ CCap)))
  refine ⟨G, E, ?_, ?_,
    hEBand.inter ((hR.preimage measurable_snd).inter (hELinear.inter (hSCap.inter hCCap))),
    ?_, ?_⟩
  · intro q
    by_cases hq : (q : ℝ) ∈ Ioc 0 (1 / 128)
    · simp only [G, dite_eq_left hq]
      exact (measurableSet_le (measurable_const (a := t ⟨q, hq⟩))
        (hcap.comp measurable_fst)).inter
        ((measurableSet_le (Measurable.iSup (hNm ⟨q, hq⟩))
          (measurable_const (a := ENNReal.ofReal ((q : ℝ) ^ (-lambda1Of ϰ))))).inter
          (measurableSet_le ((hLm (t ⟨q, hq⟩)).1.max (hLm (t ⟨q, hq⟩)).2)
            (measurable_const (a := ENNReal.ofReal (((q : ℝ) ^ (-lambda1Of ϰ)) / 2)))))
    · simp only [G, dite_eq_right hq]
      exact MeasurableSet.empty
  · intro b x x' r he q _hqx hqr
    by_cases hq : (q : ℝ) ∈ Ioc 0 (1 / 128)
    · have hpre : ∀ i : ℝ≥0 × testFunctions × Noise, i.1 ≤ t ⟨q, hq⟩ → x i = x' i := by
        intro i hi
        exact he i (hi.trans (NNReal.coe_le_coe.mp ((ht ⟨q, hq⟩).trans_le hqr)))
      have hNq := iSup_congr (hNc ⟨q, hq⟩ b x x' hpre)
      have hLq := hLc b x x' _ hpre
      simp only [G, dite_eq_left hq]
      change (t ⟨q, hq⟩ ≤ cap b ∧ _ ≤ _ ∧ _ ≤ _) ↔
        (t ⟨q, hq⟩ ≤ cap b ∧ _ ≤ _ ∧ _ ≤ _)
      rw [hNq, hLq.1, hLq.2]
    · simp only [G, dite_eq_right hq]
      rfl
  · intro Ω mΩ P hP 𝓕 W hW b
    filter_upwards [hBandFull P 𝓕 W hW b, hLinearFull P 𝓕 W hW b, hSection hW b]
      with sample hb hl ⟨hs, U, Z, hL, hd⟩
    let x := (b, testedWienerPath W sample)
    have hb' : OrdinaryBandAgreement_internal d cap χ ρ A H x (W sample) :=
      hBand hW b sample hb
    obtain ⟨hs', hd'⟩ := hCapEq x (W sample) hb' le_rfl
    refine ⟨hb, hRAll hW sample, hl, ?_, ?_⟩
    · change (⨆ m, Ncap m x) < ⊤
      simpa only [hs', sizeAt, x] using hs
    · change Tendsto (fun mm => Dcap mm x) atTop (𝓝 0)
      simpa only [hd'] using hd
  · intro Ω W sample b hReg hE
    let x := (b, testedWienerPath W sample)
    have hb := hAgreement W sample b hReg hE.2.1 hE.1
    obtain ⟨hs, hd⟩ := hCapEq x (W sample) hb le_rfl
    have hs' : sizeAt S ϰ (cap b) χ ρ (d b) (W sample) < ⊤ := by
      have hx : (⨆ m, Ncap m x) < ⊤ := hE.2.2.2.1
      simpa only [hs, sizeAt, x] using hx
    have hd' : Tendsto (distanceAt S ϰ (cap b) χ ρ (d b) (W sample)) atTop (𝓝 0) := by
      have hx : Tendsto (fun mm => Dcap mm x) atTop (𝓝 0) := hE.2.2.2.2
      simpa only [hd] using hx
    obtain ⟨U, Z, hL, hOut⟩ := hLinear W sample b hReg hE.2.2.1 fun m =>
      cutoffSum_continuous_internal (fun k => (hb m k).2.2.1) (fun k => (hb m k).2.2.2)
    refine ⟨?_, hs', U, Z, hL, hd'⟩
    intro q hq hqc
    have hq' : (q : ℝ) ∈ Ioc 0 (1 / 128) := ⟨by exact_mod_cast hq, hqc.trans (hT b).2⟩
    let q' : Q := ⟨q, hq'⟩
    have htc : t q' ≤ cap b := NNReal.coe_le_coe.mp ((ht q').trans_le hqc)
    have ht₀ : 0 < t q' := NNReal.coe_pos.mp ((ht q').symm ▸ hq'.1)
    obtain ⟨hSize, _⟩ := hEq q' x (W sample) hb htc
    obtain ⟨ha, hh⟩ := hOut (t q') ht₀ htc
    change x ∈ G q ↔ certifiedAt S ϰ (cap b) (t q') χ ρ (d b) (Bext b) (W sample)
    rw [certifiedAt_iff_thresholds_of_capLimit_internal S (Bext b) ht₀ htc (hT b).2
      hχ (hPrep b) hL hd']
    simp only [G, dite_eq_left hq']
    change (t q' ≤ cap b ∧ (⨆ m, N q' m x) ≤ _ ∧
      max (NA (t q') x) (NH (t q') x) ≤ _) ↔ _
    have hSize' : (⨆ m, N q' m x) = sizeAt S ϰ (t q') χ ρ (d b) (W sample) := iSup_congr hSize
    change NA (t q') x = _ at ha
    change NH (t q') x = _ at hh
    simp only [htc, true_and, hSize', ha, hh, ht q']
    rfl

/-- Internal (#100; C3). The conditional tail and stopping property of the raw
ordinary lifetime at a stopped state. -/
theorem universalLifetimeAtSmallCap_internal_thm (S : YMHSetting n 𝔤 V) :
    universalLifetimeAtSmallCap_internal.{uLaw, _, _} S :=
  universalLifetimeAtSmallCap_of_jointCheckpoints_internal S
    (ordinaryJointCheckpoints_internal_thm S)

end JointCheckpoints

end YangMillsGlobal
