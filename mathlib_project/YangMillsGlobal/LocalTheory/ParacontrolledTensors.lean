/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize
public import YangMillsGlobal.Frozen.Section8.TensorNlSeminorm
public import YangMillsGlobal.LocalTheory.ParacontrolledStructure
public import YangMillsGlobal.LocalTheory.SchauderInterfaces

import YangMillsGlobal.LocalTheory.TemporalProduct
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.ProductEstimateInputs

/-!
# Paracontrolled tensors

The finite resonant expansion, covariance subtraction, and projected time-product bound
for `Yang-Mills_Global.tex` L9303–9341, L10078–10092 and L10431–10482.
-/


public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct InnerProductSpace

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)
local notation "Pt" => weightedPointwiseENorm

/-- Internal (L9303–9309, L10435–10439). Resonance is the complement of both low–high sectors. -/
abbrev ParacontrolledResonantPairs (T θ : ℝ) :=
  {v : ℕ × ℕ // lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2 ∧
    ¬ d v.1 ≤ (d v.2) ^ (1 - θ) ∧ ¬ d v.2 ≤ (d v.1) ^ (1 - θ)}

/-- Internal (L7861, L9303–9309, L10435–10439). One capped leg bounds both indices. -/
theorem paracontrolled_resonant_cap {T θ : ℝ} (hθ : θ ≤ 1 / 2)
    {J : ℕ} (v : ParacontrolledResonantPairs T θ) :
    (v.1.2 ≤ J → v.1.1 ≤ 2 * J) ∧ (v.1.1 ≤ J → v.1.2 ≤ 2 * J) := by
  have bound (a b : ℕ) (h : (d a) ^ (1 - θ) < d b) (hb : b ≤ J) : a ≤ 2 * J := by
    change ((2 : ℝ) ^ a) ^ (1 - θ) < (2 : ℝ) ^ b at h
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast] at h
    have hh := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hab : (a : ℝ) ≤ 2 * b := by nlinarith
    have hnat : a ≤ 2 * b := by exact_mod_cast hab
    omega
  exact ⟨bound _ _ (lt_of_not_ge v.property.2.2.2), bound _ _ (lt_of_not_ge v.property.2.2.1)⟩

/-- Internal (L9327–9341, L10455, L10479). The two entries used by the proof are bounded by
the size. -/
theorem enhancedDataSize_linear_and_para_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ) (D : EnhancedData 𝔤 V) (i l : Fin 2) :
    modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) D.ansatz.linear ≤ enhancedDataSize S B ϰ T D ∧
      timeRegLrENorm T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ)) (D.paracontrolled i l) ≤
        enhancedDataSize S B ϰ T D ^ 2 := by
  classical
  constructor
  · unfold enhancedDataSize
    exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans le_self_add)))))
  · let A := timeRegLrENorm T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ)) (D.paracontrolled i l)
    let P := ∑ i' : Fin 2, ∑ l' : Fin 2,
      timeRegLrENorm T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ)) (D.paracontrolled i' l')
    have hAP : A ≤ P := by
      calc
        A ≤ ∑ j : Fin 2,
          timeRegLrENorm T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ)) (D.paracontrolled i j) :=
          Finset.single_le_sum (f := fun j =>
            timeRegLrENorm T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ)) (D.paracontrolled i j))
            (fun _ _ => zero_le) (Finset.mem_univ l)
        _ ≤ P := by
          unfold P
          exact Finset.single_le_sum (f := fun k => ∑ j : Fin 2,
            timeRegLrENorm T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ)) (D.paracontrolled k j))
            (fun _ _ => zero_le) (Finset.mem_univ i)
    have hP : P ^ (1 / 2 : ℝ) ≤ enhancedDataSize S B ϰ T D := by
      unfold enhancedDataSize
      exact le_add_self.trans (le_self_add.trans le_self_add)
    have h := ENNReal.rpow_le_rpow hP (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      ENNReal.rpow_one, ENNReal.rpow_two] at h
    exact hAP.trans h

/-- Internal (L7861, L9252–9257, L9303–9309). Capping again and reconstructing use exactly the
linear blocks in the constructor. -/
theorem makeEnhancedData_linear_cap (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (ϰ T : ℝ) (K0 : OperatorKernel Y) (χ ρ : ℝ → ℝ) (m : ℕ) (input : EnhancedAnsatz 𝔤 V) :
    let g := (makeEnhancedData S B ϰ T K0 χ ρ m input).ansatz.linear
    g = xStructureCappedBlocks input.linear (m + 1) ∧
      xStructureCappedBlocks g (m + 1) = g := by
  dsimp only
  have hg : (makeEnhancedData S B ϰ T K0 χ ρ m input).ansatz.linear =
      xStructureCappedBlocks input.linear (m + 1) := by
    funext k t x
    by_cases hk : k ≤ m + 1
    · simp [makeEnhancedData, EnhancedAnsatz.linear, xStructureCappedBlocks, hk]
    · simp [makeEnhancedData, EnhancedAnsatz.linear, xStructureCappedBlocks, hk, yInl, yInr,
        ← Prod.zero_eq_mk]
  refine ⟨hg, ?_⟩
  rw [hg]
  funext k
  by_cases hk : k ≤ m + 1 <;> simp [xStructureCappedBlocks, hk]

/-- Internal (L10085, L10457–10461). The tensor contraction on the first two factors. -/
@[expose] noncomputable def paracontrolledContraction (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    Y →ₗ[ℝ] Y₂ →ₗ[ℝ] Y₂ :=
  TensorProduct.curry ((TensorProduct.map (TensorProduct.lift Q) (LinearMap.id : Y →ₗ[ℝ] Y)).comp
    (TensorProduct.assoc ℝ Y Y Y).symm.toLinearMap)

/-- Internal (L9258, L10085, L10457–10461). The contraction computes on tensors and on the
covariance. -/
theorem paracontrolledContraction_apply (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (u v w : Y) :
    paracontrolledContraction Q u (v ⊗ₜ[ℝ] w) = Q u v ⊗ₜ[ℝ] w ∧
      paracontrolledContraction Q u (noiseCovarianceTensor 𝔤 V) =
        ∑ a, Q u ((stdOrthonormalBasis ℝ Y) a) ⊗ₜ[ℝ] (stdOrthonormalBasis ℝ Y) a := by
  have h (a c e : Y) : paracontrolledContraction Q a (c ⊗ₜ[ℝ] e) =
      Q a c ⊗ₜ[ℝ] e := by
    simp [paracontrolledContraction, TensorProduct.curry_apply]
  refine ⟨h u v w, ?_⟩
  simp only [noiseCovarianceTensor, InnerProductSpace.canonicalCovariantTensor_eq_sum Y
    (stdOrthonormalBasis ℝ Y), map_sum, h]

/-- Internal (L10393, L10435–10439). The structure error at each output scale. -/
@[expose] noncomputable def paracontrolledStructureError (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (KF K0 : OperatorKernel Y) (χ : ℝ → ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (i : Fin 2) (U G F : ℝ → Torus2 → Y)
    (j : ℕ) (t : ℝ) (x : Torus2) : Y :=
  dyadicDuhamel KF χ (d j) F t x -
    Q (U t x) (covD (yAct S) (B t) i (dyadicDuhamel K0 χ (d j) G t) x)

/-- Internal (L9303–9309, L10431–10441). The pointwise resonant tensor of two block families. -/
@[expose] noncomputable def paracontrolledResonantTensor (T θ : ℝ)
    (u v : ℕ → ℝ → Torus2 → Y) (t : ℝ) (x : Torus2) : Y₂ :=
  ∑' j : ParacontrolledResonantPairs T θ, u j.1.1 t x ⊗ₜ[ℝ] v j.1.2 t x

/-- Internal (L10085–10090, L10431–10441). Resonant tensor with the covariance subtraction. -/
@[expose] noncomputable def paracontrolledRawTensor (T θ coefficient : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (Wsum : ℝ → Torus2 → Y) (u v : ℕ → ℝ → Torus2 → Y)
    (t : ℝ) (x : Torus2) : Y₂ :=
  paracontrolledResonantTensor T θ u v t x -
    coefficient • ∑ a, Q (Wsum t x) ((stdOrthonormalBasis ℝ Y) a) ⊗ₜ[ℝ]
      (stdOrthonormalBasis ℝ Y) a

/-- Internal. A cutoff of the right resonant input restricts the sum to a finite rectangle. -/
@[expose] noncomputable def paracontrolledResonantFinset (T θ : ℝ) (J : ℕ) :
    Finset (ParacontrolledResonantPairs T θ) :=
  ((Finset.range (2 * J + 1)) ×ˢ (Finset.range (J + 1))).preimage Subtype.val
    Subtype.val_injective.injOn

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal. Evaluate a resonant tensor with a capped right input as a finite sum. -/
theorem paracontrolledResonantTensor_eq_sum (T θ : ℝ) {J : ℕ}
    (hθ : θ ≤ 1 / 2) (u v : ℕ → ℝ → Torus2 → Y)
    (hcap : ∀ j, J < j → v j = 0) (t : ℝ) (x : Torus2) :
    paracontrolledResonantTensor T θ u v t x =
      ∑ j ∈ paracontrolledResonantFinset T θ J, u j.1.1 t x ⊗ₜ[ℝ] v j.1.2 t x := by
  classical
  unfold paracontrolledResonantTensor
  apply tsum_eq_sum
  intro j hj
  have hJ : J < j.1.2 := by
    by_contra! h
    have h' := (paracontrolled_resonant_cap hθ j).1 h
    exact hj (by
      simp [paracontrolledResonantFinset, Nat.lt_succ_of_le h, Nat.lt_succ_of_le h'])
  simp [hcap _ hJ]

/-- Internal (L10431–10461). The resonant split for a genuinely finitely supported right leg. -/
theorem paracontrolled_resonant_split
    (T θ coefficient : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (U : ℝ → Torus2 → Y)
    (V₁ V₂ dg : ℕ → ℝ → Torus2 → Y) {J : ℕ}
    (hθ : θ ≤ 1 / 2) (hcap : ∀ j, J < j → dg j = 0) (t : ℝ) (x : Torus2) :
    let commutator : ℕ → ℝ → Torus2 → Y := fun j s y => V₁ j s y - Q (U s y) (V₂ j s y)
    let para : Y₂ :=
      paracontrolledResonantTensor T θ V₂ dg t x - coefficient • noiseCovarianceTensor 𝔤 V
    paracontrolledRawTensor T θ coefficient Q U V₁ dg t x =
      paracontrolledResonantTensor T θ commutator dg t x + paracontrolledContraction Q (U t x) para
  := by
  classical
  dsimp only
  unfold paracontrolledRawTensor
  simp only [paracontrolledResonantTensor_eq_sum T θ hθ _ dg hcap, map_sub, map_smul, map_sum,
    (paracontrolledContraction_apply Q (U t x) 0 0).2]
  have h (j : ParacontrolledResonantPairs T θ) :=
    (paracontrolledContraction_apply Q (U t x) (V₂ j.1.1 t x) (dg j.1.2 t x)).1
  simp only [h, TensorProduct.sub_tmul, Finset.sum_sub_distrib]
  abel

/-- Internal (L10085–10090). Assemble the exact tensor field measured by the frozen estimate. -/
@[expose] noncomputable def paracontrolledEstimateSource
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (KF K0 : OperatorKernel Y) (χ ρ : ℝ → ℝ) (ϰ T : ℝ) (m : ℕ)
    (input : EnhancedAnsatz 𝔤 V) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (i l : Fin 2)
    (W : ℕ → ℝ → Torus2 → Y) : ℝ → Torus2 → Y₂ :=
  let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
  let coefficient : ℝ := if i = l then (sigmaSq ρ ε + cRho ρ ε) / 4 else 0
  let blocks := (makeEnhancedData S B ϰ T K0 χ ρ m input).ansatz.linear
  let forcing := xStructureLowSource S B T (thetaOf ϰ) (m + 1) Q i W blocks
  paracontrolledRawTensor T (thetaOf ϰ) coefficient Q (xStructureReconstruct T W)
    (fun k => dyadicDuhamel KF χ (d k) forcing)
    (fun k t x => covD (yAct S) (B t) l (blocks k t) x)

private noncomputable def estimateCoefficient (ρ : ℝ → ℝ) (m : ℕ) (i l : Fin 2) : ℝ :=
  if i = l then (sigmaSq ρ (((2 : ℝ) ^ m)⁻¹) + cRho ρ (((2 : ℝ) ^ m)⁻¹)) / 4 else 0

section Estimate

variable (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
  (KF K0 : OperatorKernel (NoiseSpace 𝔤 V))
  (χ ρ : ℝ → ℝ) (ϰ T : ℝ) (m : ℕ) (input : EnhancedAnsatz 𝔤 V)
  (Q : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V)
  (i l : Fin 2) (W : ℕ → ℝ → Torus2 → NoiseSpace 𝔤 V)

local notation "D" => makeEnhancedData S B ϰ T K0 χ ρ m input
local notation "g" => EnhancedAnsatz.linear (EnhancedData.ansatz D)
local notation "G" => xStructureLinearSum T (m + 1) g
local notation "F" => xStructureLowSource S B T (thetaOf ϰ) (m + 1) Q i W g
local notation "Wsum" => xStructureReconstruct T W
local notation "Res" => ParacontrolledResonantPairs T (thetaOf ϰ)
local notation "X" => enhancedDataSize S B ϰ T D
local notation "η₁" => (-1 + reg1Of ϰ - kappaOf ϰ)
local notation "Z" => solNorm (yAct S) B T (1 - reg1Of ϰ) η₁ W
local notation "dg" => (fun (k : ℕ) (t : ℝ) (x : Torus2) => covD (yAct S) (B t) l (g k t) x)
local notation "Xerr" => paracontrolledStructureError S B KF K0 χ Q i Wsum G F
local notation "para" => EnhancedData.paracontrolled D i l
local notation "p₁" => paracontrolledResonantTensor T (thetaOf ϰ) Xerr dg

local notation "rawField" => paracontrolledEstimateSource S B KF K0 χ ρ ϰ T m input Q i l W

local notation "coeff" => estimateCoefficient ρ m i l

local notation "forced" => (fun j : ℕ => dyadicDuhamel KF χ (d j) F)

include S B KF K0 χ ρ ϰ T m input Q i l W

private theorem paracontrolled_raw_eq_zero_of_W_eq_zero (hZ : Z = 0) :
    Function.uncurry rawField =ᵐ[schauderCylinder T] (0 : ℝ × Torus2 → Y₂) := by
  classical
  unfold paracontrolledEstimateSource
  have htime : ∀ᵐ z ∂schauderCylinder T, z.1 ∈ Ioc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [htime] with z hz
  have hW (j : {j : ℕ // lowDyadicScale T ≤ d j}) : W j z.1 = 0 := by
    have h := (solNorm_le_iff (act := yAct S) (B := B) (T := T) _ η₁ W).mp hZ.le
      j.val j.property
    exact (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (T := T) (α := 1 - reg1Of ϰ)
      (η := η₁) (M := d j.val) (by positivity) (W j)
      (le_antisymm h zero_le) z.1 hz).1
  have hU : Wsum z.1 z.2 = 0 := by
    unfold xStructureReconstruct
    simp only [hW, Pi.zero_apply, tsum_zero]
  have hF (j : ℕ) : dyadicDuhamel KF χ (d j) F z.1 z.2 = 0 := by
    have h := xStructure_capped_eq_zero_of_norm_eq_zero S B KF K0 χ
      (ϰ := ϰ) (T := T) (η := η₁) j (m + 1)
      Q i W g (Or.inl hZ) (x := z) ⟨hz, mem_univ _⟩
    simpa only [Function.uncurry, hU, map_zero, LinearMap.zero_apply, sub_zero, Pi.zero_apply]
      using h
  simp [Function.uncurry, paracontrolledRawTensor, paracontrolledResonantTensor, hU, hF]

private theorem paracontrolled_raw_eq_zero_of_data_eq_zero
    (hT : 0 < T) (hθ₀ : 0 < thetaOf ϰ) (hθ₁ : thetaOf ϰ < 1)
    (hr : 1 ≤ rOf ϰ) (hX : X = 0) :
    Function.uncurry rawField =ᵐ[schauderCylinder T] (0 : ℝ × Torus2 → Y₂) := by
  classical
  have htime : ∀ᵐ z ∂schauderCylinder T, z.1 ∈ Ioc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hD := enhancedDataSize_linear_and_para_le S B ϰ T D i l
  have hg0 : modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) g = 0 :=
    le_antisymm (hD.1.trans_eq hX) zero_le
  have hdg (j : ℕ) (hj : lowDyadicScale T ≤ d j) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T)
      (x : Torus2) : dg j t x = 0 := by
    have hb := (modSolNorm_le_iff (act := yAct S) (B := B) (T := T) ϰ (-kappaOf ϰ) g).mp
      hg0.le j hj
    have hs : solBlockNorm (yAct S) B T (-kappaOf ϰ) 0 (d j) (g j) ≤
        modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) (d j) (g j) := le_self_add
    have hd := (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (T := T) (α := -kappaOf ϰ)
      (η := 0) (M := d j) (by positivity) (g j)
      (le_antisymm (hs.trans hb) zero_le) t ht).2 l
    exact congrFun hd x
  have hp (z : ℝ × Torus2) (hz : z.1 ∈ Ioc (0 : ℝ) T) :
      para z.1 z.2 = -(coeff • noiseCovarianceTensor 𝔤 V) := by
    change (∑' v : Res, covD (yAct S) (B z.1) i
        (dyadicDuhamel K0 χ (d v.1.1) G z.1) z.2 ⊗ₜ[ℝ] dg v.1.2 z.1 z.2) -
        coeff • noiseCovarianceTensor 𝔤 V = _
    simp [fun v : Res => hdg v.1.2 v.property.2.1 z.1 hz z.2]
  have hpInt : Integrable (Function.uncurry para) (schauderCylinder T) :=
    (integrable_const (-(coeff • noiseCovarianceTensor 𝔤 V))).congr
      (htime.mono fun z hz => (hp z hz).symm)
  have hp0 : timeRegLrENorm T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ)) para = 0 := by
    apply le_antisymm _ zero_le
    simpa [hX] using hD.2
  have hzeroPara := schauderAeZero_of_timeReg_eq_zero hT (by linarith : -1 < -thetaOf ϰ)
    (by linarith : -thetaOf ϰ ≤ 0) (by simpa using ENNReal.ofReal_le_ofReal hr) hpInt hp0
  filter_upwards [htime, hzeroPara] with z hz heq
  have hc : coeff • noiseCovarianceTensor 𝔤 V = 0 := by
    simpa only [Function.uncurry, hp z hz, Pi.zero_apply, neg_eq_zero] using heq
  have h := congrArg (paracontrolledContraction Q (Wsum z.1 z.2)) hc
  rw [map_smul, (paracontrolledContraction_apply Q (Wsum z.1 z.2) 0 0).2, map_zero] at h
  change paracontrolledRawTensor T (thetaOf ϰ) coeff Q Wsum forced dg z.1 z.2 = 0
  simp only [paracontrolledRawTensor, paracontrolledResonantTensor,
    fun v : Res => hdg v.1.2 v.property.2.1 z.1 hz z.2,
    TensorProduct.tmul_zero, tsum_zero, h, sub_zero]

/-- Internal (L10085–10090, L10479). Zero data or zero W kills the tensor source on the positive
cylinder. The zero-data branch uses the renormalized entry, even for a nonsummable W family. -/
theorem paracontrolled_raw_eq_zero_of_norm_eq_zero
    (hT : 0 < T) (hθ₀ : 0 < thetaOf ϰ) (hθ₁ : thetaOf ϰ < 1)
    (hr : 1 ≤ rOf ϰ) (hzero : Z = 0 ∨ X = 0) :
    Function.uncurry rawField =ᵐ[schauderCylinder T] (0 : ℝ × Torus2 → Y₂) := by
  rcases hzero with hZ | hX
  · exact paracontrolled_raw_eq_zero_of_W_eq_zero S B KF K0 χ ρ ϰ T m input Q i l W hZ
  · exact paracontrolled_raw_eq_zero_of_data_eq_zero S B KF K0 χ ρ ϰ T m input Q i l W
      hT hθ₀ hθ₁ hr hX

end Estimate

/-- Internal (L10472–10481). Young multiplication after projecting the tensor contraction. -/
theorem paracontrolled_p2_temporal_le_of_regular (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (L : Y₂ →ₗ[ℝ] Y)
    {θ : ℝ} {r : ℝ≥0∞} (hθ : 0 < θ) (hθ' : θ ≤ 1 / 2) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T η : ℝ} {u : ℝ → Torus2 → Y} {v : ℝ → Torus2 → Y₂}, 0 < T → T ≤ 1 →
        let f : ℝ → Torus2 → Y := fun t x => if t = 0 then 0 else t ^ (-η / 2) • u t x
        ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ) →
        timeRegLrENorm T (2 * θ) ⊤ f < ⊤ →
        ContinuousOn (Function.uncurry v) (Ioc (0 : ℝ) T ×ˢ univ) →
        (∃ U : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, ‖v t x‖ ≤ U) →
        timeRegLrENorm T (-θ) r v < ⊤ →
        timeRegLrENorm T (-θ) r (fun t x =>
          t ^ (-η / 2) • L (paracontrolledContraction Q (u t x) (v t x))) ≤
          ENNReal.ofReal C * timeRegLrENorm T (2 * θ) ⊤ f * timeRegLrENorm T (-θ) r v := by
  let M : Y →ₗ[ℝ] Y₂ →ₗ[ℝ] Y :=
    (LinearMap.llcomp ℝ Y₂ Y₂ Y L).comp (paracontrolledContraction Q)
  obtain ⟨C, hC, hprod⟩ := exists_timeRegLrENorm_bilinear_le_of_bounded
    M.toContinuousBilinearMap (a := -θ) (b := 2 * θ) (r := r)
    (by linarith) (by linarith) (by positivity) (by linarith) (by linarith) hr
  refine ⟨C, hC, ?_⟩
  intro T η u v hT hT' f hf hff hv hvb hvf
  rw [timeRegLrENorm_congr_of_neg r (g := fun t x => M.toContinuousBilinearMap (f t x) (v t x))
    (by linarith)]
  · exact hprod hT hT' hf hv hvb hvf hff
  · intro t ht
    funext x
    simp [f, ht.1.ne', M, LinearMap.toContinuousBilinearMap_apply, map_smul]

/-- Internal (L10078–10082, L10431–10441, L10482). Projected nonlinear norms retain
subadditivity. -/
theorem paracontrolled_tensorNlSeminorm_add_le
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (KF : OperatorKernel Y) (χ : ℝ → ℝ) (T α ν : ℝ) {ι : Type*}
    (b : Module.Basis ι ℝ (equivariantTensorProjections S))
    (f₁ f₂ : ℝ → Torus2 → Y₂) :
    tensorNlSeminorm S B KF χ T α ν b (f₁ + f₂) ≤
      tensorNlSeminorm S B KF χ T α ν b f₁ + tensorNlSeminorm S B KF χ T α ν b f₂ := by
  unfold tensorNlSeminorm
  refine iSup_le fun j => ?_
  have h := nlNorm_add_le (act := yAct S) (B := B) (T := T) KF χ α ν
    (fun t x => (b j).val (f₁ t x)) (fun t x => (b j).val (f₂ t x))
  simp only [Pi.add_apply, map_add]
  exact h.trans (add_le_add (le_iSup (fun k => nlNorm (yAct S) B KF χ T α ν
    (fun t x => (b k).val (f₁ t x))) j) (le_iSup (fun k => nlNorm (yAct S) B KF χ T α ν
    (fun t x => (b k).val (f₂ t x))) j))

end YangMillsGlobal.Proofs

end
