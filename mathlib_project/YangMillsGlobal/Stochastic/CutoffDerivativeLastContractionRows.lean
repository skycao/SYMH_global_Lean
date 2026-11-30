/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
public import YangMillsGlobal.LocalTheory.ParacontrolledTensors
public import YangMillsGlobal.Stochastic.CutoffDerivativeWick
public import YangMillsGlobal.Stochastic.CutoffParaMeanDefect

import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import YangMillsGlobal.Frozen.Section8.ParacontrolledStructureLocalized
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations
import YangMillsGlobal.Stochastic.CutoffDerivativeWickThree

/-! # Tensor coefficient and commutator for the last derivative contraction -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y

/-- Internal. A covariance tensor acts on the last linear field via `Q` in the first slot. -/
@[expose] noncomputable def cutoffLastCoefficient (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    Y₂ →L[ℝ] Y →L[ℝ] Y₂ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    ((LinearMap.rTensorHom Y).comp Q).flip).toContinuousLinearMap

/-- Internal. On simple tensors the coefficient applies `Q` to the remaining input
and the first tensor factor. -/
theorem cutoffLastCoefficient_tmul (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (u v w : Y) :
    cutoffLastCoefficient Q (v ⊗ₜ[ℝ] w) u = Q u v ⊗ₜ[ℝ] w := rfl

/-- Internal. Applying the covariance tensor reproduces the basis sum in the counterterm. -/
theorem cutoffLastCoefficient_covariance (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (u : Y) :
    cutoffLastCoefficient Q (noiseCovarianceTensor 𝔤 V) u =
      ∑ a, Q u (stdOrthonormalBasis ℝ Y a) ⊗ₜ[ℝ] stdOrthonormalBasis ℝ Y a := by
  rw [noiseCovarianceTensor,
    InnerProductSpace.canonicalCovariantTensor_eq_sum Y (stdOrthonormalBasis ℝ Y), map_sum]
  simp only [sum_apply, cutoffLastCoefficient_tmul]

/-- Internal. The exact derivative-outside term after the diagonal subtraction. -/
@[expose] noncomputable def cutoffLastPrincipal (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  cutoffLastCoefficient Q (paraMeanDefect I ϰ k l m t x) (I.L ω m t x)

/-- Internal. The difference before taking the expectation in the two contracted inputs.
Adding the diagonal term back to the paracontrolled tensor gives the derivative-outside sum. -/
@[expose] noncomputable def cutoffLastCommutator (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  let ε := ((2 : ℝ) ^ m)⁻¹
  let c := if k = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0
  ∫ η, derivativeTriple I ϰ Q k l m ω η η t x -
    cutoffLastCoefficient Q ((I.D ϰ η m).paracontrolled k l t x +
      c • noiseCovarianceTensor 𝔤 V) (I.L ω m t x) ∂I.P

/-- Internal. The diagonal subtraction stays with the derivative-outside term when
the two pointwise expectations can be split. -/
theorem renorm23_eq_cutoffLastCommutator_add_principal (I : Inputs S χ Ω)
    [IsProbabilityMeasure I.P] (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2)
    (hTrip : Integrable (fun η => derivativeTriple I ϰ Q k l m ω η η t x) I.P)
    (hPara : Integrable (fun η => (I.D ϰ η m).paracontrolled k l t x) I.P) :
    renorm23 I ϰ Q k l ω m t x =
      cutoffLastCommutator I ϰ Q k l ω m t x + cutoffLastPrincipal I ϰ Q k l ω m t x := by
  let ε := ((2 : ℝ) ^ m)⁻¹
  let c := if k = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0
  let D := fun η => (I.D ϰ η m).paracontrolled k l t x
  let A := (ContinuousLinearMap.apply ℝ Y₂ (I.L ω m t x)).comp (cutoffLastCoefficient Q)
  have hD : Integrable (fun η => D η + c • noiseCovarianceTensor 𝔤 V) I.P :=
    hPara.add (integrable_const _)
  have hAD := A.integrable_comp hD
  unfold cutoffLastCommutator cutoffLastPrincipal renorm23 contraction23 paraMeanDefect
  change _ = (∫ η, derivativeTriple I ϰ Q k l m ω η η t x -
    A (D η + c • noiseCovarianceTensor 𝔤 V) ∂I.P) + A (∫ η, D η ∂I.P)
  rw [integral_sub hTrip hAD, A.integral_comp_comm hD,
    integral_add hPara (integrable_const _), integral_const, map_add]
  have hCov : A (noiseCovarianceTensor 𝔤 V) =
      ∑ a, Q (I.L ω m t x) (stdOrthonormalBasis ℝ Y a) ⊗ₜ[ℝ]
        stdOrthonormalBasis ℝ Y a := cutoffLastCoefficient_covariance Q (I.L ω m t x)
  have hP : I.P.real Set.univ = 1 := by simp [Measure.real]
  simp only [hP, one_smul, map_smul, hCov, D]
  dsimp only [c, ε]
  abel

local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

/-- Internal. The common noise lag forces both inner scales to be at least a fixed
multiple of the last scale whenever the three cutoff factors survive. -/
theorem cutoffLast_contracted_lag_scales {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K L N s r t : ℝ} (hK : 0 < K) (hN : 0 < N)
    (hKt : χ (K ^ 2 * (t - r)) ≠ 0) (hNr : χ (N ^ 2 * (r - s)) ≠ 0)
    (hLt : χ (L ^ 2 * (t - s)) ≠ 0) :
    L ≤ 16 * K ∧ L ≤ 16 * N := by
  have hKlag : K ^ 2 * (t - r) ∈ Icc (1 / 16 : ℝ) 16 := hχ.2.2.1 hKt
  have hNlag : N ^ 2 * (r - s) ∈ Icc (1 / 16 : ℝ) 16 := hχ.2.2.1 hNr
  have hLlag : L ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16 := hχ.2.2.1 hLt
  have htr : 0 < t - r := pos_of_mul_pos_left (by linarith [hKlag.1]) (sq_nonneg K)
  have hrs : 0 < r - s := pos_of_mul_pos_left (by linarith [hNlag.1]) (sq_nonneg N)
  have hts : 0 < t - s := by linarith
  have hCmp (X : ℝ) (hX : 0 < X) (hx : 1 / 16 ≤ X ^ 2 * (t - s)) :
      L ≤ 16 * X := by
    apply le_of_sq_le_sq _ (by positivity)
    apply (mul_le_mul_iff_left₀ hts).1
    calc
      L ^ 2 * (t - s) ≤ 16 := hLlag.2
      _ = 256 * (1 / 16 : ℝ) := by norm_num
      _ ≤ 256 * (X ^ 2 * (t - s)) := mul_le_mul_of_nonneg_left hx (by norm_num)
      _ = (16 * X) ^ 2 * (t - s) := by ring
  exact ⟨hCmp K hK (hKlag.1.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg K))),
    hCmp N hN (hNlag.1.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg N)))⟩

/-- Internal. The large-inner-band condition turns the first row's temporal gain into
a power of the highest scale, as in L12248. -/
theorem cutoffLast_largeInner_gain {K L M N a g : ℝ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hN : 1 ≤ N)
    (ha : 0 ≤ a) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hga : g * a ≤ 1)
    (hKL : L ≤ 16 * K) (hHigh : (min K N) ^ g ≤ M) :
    let H := max K (max L (max M N))
    (min K M) ^ (-a) * min L N / H ≤ (16 : ℝ) ^ (g * a) * H ^ (-(g * a)) := by
  intro H
  let u := min L N
  let v := min K N
  have hu : 0 < u := zero_lt_one.trans_le (le_min hL hN)
  have hH : 0 < H := zero_lt_one.trans_le (hK.trans (le_max_left _ _))
  have huH : u ≤ H := (min_le_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have huK : u / 16 ≤ K := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    rw [mul_comm]
    exact (min_le_left _ _).trans hKL
  have huN : u / 16 ≤ N := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    linarith [min_le_right L N]
  have hpow : (u / 16) ^ g ≤ min K M := by
    apply le_trans (Real.rpow_le_rpow (by positivity) (le_min huK huN : u / 16 ≤ v) hg)
    refine le_min ?_ hHigh
    refine (Real.rpow_le_rpow (zero_le_one.trans (le_min hK hN)) (min_le_left K N) hg).trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK hg₁
  have hp := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _)
    hpow (neg_nonpos.mpr ha)
  rw [← Real.rpow_mul (by positivity : 0 ≤ u / 16), mul_neg, Real.div_rpow hu.le (by norm_num),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), div_inv_eq_mul] at hp
  calc
    _ ≤ (u ^ (-(g * a)) * 16 ^ (g * a)) * u / H :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp hu.le) hH.le
    _ = 16 ^ (g * a) * u ^ (1 - g * a) / H := by
      rw [sub_eq_add_neg, Real.rpow_add hu, Real.rpow_one]
      ring
    _ ≤ 16 ^ (g * a) * H ^ (1 - g * a) / H :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu.le huH (sub_nonneg.mpr hga)) (by positivity)) hH.le
    _ = _ := by
      rw [sub_eq_add_neg, Real.rpow_add hH, Real.rpow_one]
      field_simp

/-- Internal. One four-band row of the derivative-inside minus derivative-outside comparison
before taking the expectation over the last two inputs. -/
@[expose] noncomputable def cutoffLastCommutatorBand (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m jK jL jM jN : ℕ) (ω η : Ω)
    (t : ℝ) (x : Torus2) : Y₂ :=
  let W := (I.D ϰ ω m).ansatz.linear jM
  let g := (I.D ϰ η m).ansatz.linear jN
  let h := (I.D ϰ η m).ansatz.linear jL
  (dyadicDuhamel (yKernel I.q I.p) χ (d jK)
      (fun s y => Q (W s y) (covD (yAct S) (I.B s) k (g s) y)) t x -
    Q (W t x) (covD (yAct S) (I.B t) k
      (dyadicDuhamel (yKernel I.p' I.p) χ (d jK) g t) x)) ⊗ₜ[ℝ]
    covD (yAct S) (I.B t) l (h t) x

/-- Internal. On the low side of the inner-band split, the localized structure estimate
compares the curvature Duhamel with the differentiated curvature-free Duhamel. -/
theorem cutoffLastCommutatorBand_low_bound (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (hQ : IsYEquivariant S Q) :
    UniformBound S χ (fun I ϰ C =>
      ∀ (k l : Fin 2) (m jK jL jM jN : ℕ),
        lowDyadicScale I.T ≤ d jK → lowDyadicScale I.T ≤ d jM →
        lowDyadicScale I.T ≤ d jN → d jM ≤ (min (d jK) (d jN)) ^ reg1Of ϰ →
        ∀ (ω η : _) (t : ℝ), t ∈ Ioc 0 I.T → ∀ x : Torus2,
          ‖cutoffLastCommutatorBand I ϰ Q k l m jK jL jM jN ω η t x‖ₑ ≤
            ENNReal.ofReal C * ENNReal.ofReal (I.T ^ ((1 - lambda1Of ϰ) / 2)) *
            ENNReal.ofReal ((d jK) ^ (-1 - 2 * thetaOf ϰ)) *
            ENNReal.ofReal ((d jN) ^ (-kappaOf ϰ)) *
            solBlockNorm (yAct S) I.B I.T (1 - reg1Of ϰ) 0 (d jM)
              ((I.D ϰ ω m).ansatz.linear jM) *
            modSolBlockNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ) (d jN)
              ((I.D ϰ η m).ansatz.linear jN) *
            (ENNReal.ofReal ((d jL) ^ (1 + kappaOf ϰ)) *
              modSolBlockNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ) (d jL)
                ((I.D ϰ η m).ansatz.linear jL))) := by
  unfold UniformBound
  filter_upwards [paracontrolled_structure_localized S] with C₀ hC₀
  filter_upwards [hC₀, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hStructure hϰ hϰ₁
  have hϰ₀ : 0 < ϰ := hϰ
  have hϰ₂ : ϰ ≤ 1 := by linarith
  have hReg₀ : 0 ≤ reg1Of ϰ := pow_nonneg hϰ₀.le _
  have hReg₁ : reg1Of ϰ ≤ ϰ := pow_le_of_le_one hϰ₀.le hϰ₂ (by decide)
  have hTheta : thetaOf ϰ ≤ ϰ := pow_le_of_le_one hϰ₀.le hϰ₂ (by decide)
  have hRegθ : reg1Of ϰ ≤ 1 - thetaOf ϰ := by linarith
  have hκ : 0 ≤ kappaOf ϰ := pow_nonneg hϰ₀.le _
  obtain ⟨T₀, hT₀, hT₀', hStructure⟩ := hStructure χ hχ
  obtain ⟨C, hC, hStructure⟩ :=
    hStructure 0 (by linarith) le_rfl (1 / 16) (by norm_num) Q hQ
  refine ⟨T₀, ⟨hT₀, hT₀'⟩, C, hC, ?_⟩
  intro Ω _ I hI k l m jK jL jM jN hK hM hN hLow ω η t ht x
  obtain ⟨_, _, ⟨hT, hT'⟩, hρ, hB, hLoss, hCurv, hOneForm, hHiggs⟩ := hI
  let W := (I.D ϰ ω m).ansatz.linear jM
  let g := (I.D ϰ η m).ansatz.linear jN
  let h := (I.D ϰ η m).ansatz.linear jL
  have hBand : d jM ≤ (d jN) ^ (1 - thetaOf ϰ) := by
    have hN₁ : 1 ≤ d jN := one_le_pow₀ (by norm_num)
    calc
      _ ≤ (min (d jK) (d jN)) ^ reg1Of ϰ := hLow
      _ ≤ (d jN) ^ reg1Of ϰ :=
        Real.rpow_le_rpow (by positivity) (min_le_right _ _) hReg₀
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN₁ hRegθ
  have hEarly (s : ℝ) (_ : s ∈ Ioc 0 I.T) (hs : s < (1 / 16) / (d jM) ^ 2) : W s = 0 := by
    have hs' : s < ((d jM) ^ 2)⁻¹ / 16 := by
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using hs
    funext y
    change (I.D ϰ ω m).ansatz.linear jM s y = 0
    rw [cutoffLinear_eq_raw I hχ hρ]
    simp only [cutoffLinearConn, cutoffLinearHiggs,
      cutoffLinearBlock_eq_zero_before_band _ _ hχ m jM hs', map_zero, add_zero]
  let F (s : ℝ) (y : Torus2) :=
    dyadicDuhamel (yKernel I.q I.p) χ (d jK)
      (fun u z => Q (W u z) (covD (yAct S) (I.B u) k (g u) z)) s y -
    Q (W s y) (covD (yAct S) (I.B s) k
      (dyadicDuhamel (yKernel I.p' I.p) χ (d jK) g s) y)
  have hF := hStructure (W := W) (g := g) hT hT' hB.1 hLoss hCurv hOneForm
    hHiggs hK hM hN hBand hEarly k
  change (⨆ s ∈ Ioc 0 I.T, ⨆ y : Torus2, ENNReal.ofReal (s ^ (-0 / 2)) * ‖F s y‖ₑ) ≤ _
    at hF
  simp only [neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hF
  have hFpt := (le_iSup_of_le t (le_iSup_of_le ht
    (le_iSup (fun y => ‖F t y‖ₑ) x))).trans hF
  have hh := weightedWordSup_le_scaled_solBlockNorm (yAct S) I.B (T := I.T)
    (α := -kappaOf ϰ) (η := 0) (M := d jL) (by positivity) h [some l] (by change 1 ≤ 10; decide)
  have hCov : ‖covD (yAct S) (I.B t) l (h t) x‖ₑ ≤
      ENNReal.ofReal ((d jL) ^ (1 + kappaOf ϰ)) *
        modSolBlockNorm (yAct S) I.B ϰ I.T (-kappaOf ϰ) (d jL) h := by
    have hWord : parabolicOrder [some l] = 1 := rfl
    have hSpt : ‖covD (yAct S) (I.B t) l (h t) x‖ₑ ≤
        weightedWordSup (yAct S) I.B I.T 0 h [some l] := by
      unfold weightedWordSup
      refine le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le x ?_))
      simp only [neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
        spaceTimeDerivativeWord, le_rfl]
    refine hSpt.trans (hh.trans ?_)
    rw [hWord, Nat.cast_one, neg_neg, add_comm (kappaOf ϰ)]
    exact mul_le_mul_of_nonneg_left le_self_add bot_le
  change ‖F t x ⊗ₜ[ℝ] covD (yAct S) (I.B t) l (h t) x‖ₑ ≤ _
  rw [TensorProduct.enorm_tmul]
  exact mul_le_mul' hFpt hCov

local notation "Point" => (ℝ × Torus2)

/-- Internal. The outer resonance cap and the two realized inner cutoffs. -/
@[expose] noncomputable def cutoffLastBandIndices (T ϰ : ℝ) (m : ℕ) :
    Finset (ParacontrolledResonantPairs T (thetaOf ϰ) × ℕ × ℕ) :=
  paracontrolledResonantFinset T (thetaOf ϰ) (m + 1) ×ˢ
    (cappedScales T (m + 1) ×ˢ cappedScales T (m + 1))

private theorem last_integrableTensorSource {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    {O : A → Y →L[ℝ] Y} (hO : StronglyMeasurable O) {C : ℝ} (hC : ∀ a, ‖O a‖ ≤ C)
    {X V L : A → Y} (hX : MemLp X 6 μ) (hV : MemLp V 6 μ) (hL : MemLp L 6 μ) :
    Integrable (fun a => O a (Q (X a) (V a)) ⊗ₜ[ℝ] L a) μ := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let x := hX.aestronglyMeasurable.mk X
  let v := hV.aestronglyMeasurable.mk V
  let l := hL.aestronglyMeasurable.mk L
  have hx := hX.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hv := hV.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hl := hL.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  obtain ⟨hm, D, hD⟩ := tensorTri_bound_and_measurable O hO hC Q
  have hM : StronglyMeasurable (fun a => O a (Q (x a) (v a)) ⊗ₜ[ℝ] l a) :=
    hm.comp_measurable (measurable_id.prodMk (hx.prodMk (hv.prodMk hl)))
  have hP := memLp_two_of_triple_bound hM
    (hX.ae_eq hX.aestronglyMeasurable.ae_eq_mk)
    (hV.ae_eq hV.aestronglyMeasurable.ae_eq_mk)
    (hL.ae_eq hL.aestronglyMeasurable.ae_eq_mk) (fun a => hD a (x a) (v a) (l a))
  refine (hP.integrable (by norm_num)).congr ?_
  filter_upwards [hX.aestronglyMeasurable.ae_eq_mk,
    hV.aestronglyMeasurable.ae_eq_mk, hL.aestronglyMeasurable.ae_eq_mk] with a ha hb hc
  change X a = x a at ha
  change V a = v a at hb
  change L a = l a at hc
  rw [← ha, ← hb, ← hc]

private theorem last_integral_finsetTensorSource {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    {O : A → Y →L[ℝ] Y} (hO : StronglyMeasurable O) {C : ℝ} (hC : ∀ a, ‖O a‖ ≤ C)
    (s : Finset ℕ) (X V : ℕ → A → Y) (L : Y)
    (hX : ∀ j, MemLp (X j) 6 μ) (hV : ∀ j, MemLp (V j) 6 μ) :
    (∫ a, O a (Q (∑ p ∈ s, X p a) (∑ q ∈ s, V q a)) ⊗ₜ[ℝ] L ∂μ) =
      ∑ p ∈ s, ∑ q ∈ s, ∫ a, O a (Q (X p a) (V q a)) ⊗ₜ[ℝ] L ∂μ := by
  let F (p q : ℕ) (a : A) := O a (Q (X p a) (V q a)) ⊗ₜ[ℝ] L
  have hF (p q : ℕ) : Integrable (F p q) μ :=
    last_integrableTensorSource Q hO hC (hX p) (hV q) (memLp_const L)
  calc
    _ = ∫ a, ∑ p ∈ s, ∑ q ∈ s, F p q a ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun a => by
        simp only [map_sum, LinearMap.sum_apply, TensorProduct.sum_tmul, F]
        exact Finset.sum_comm
    _ = ∑ p ∈ s, ∫ a, ∑ q ∈ s, F p q a ∂μ :=
      integral_finsetSum s (fun p _ => integrable_finsetSum s fun q _ => hF p q)
    _ = _ := Finset.sum_congr rfl fun p _ => integral_finsetSum s (fun q _ => hF p q)

private theorem last_integrableSourceSlab (t : ℝ) :
    IsFiniteMeasure ((volume : Measure Point).restrict (Ioo 0 t ×ˢ univ)) := by
  rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  infer_instance

/-- Internal. The inside band integrand with the common noise and source variables explicit. -/
@[expose] noncomputable def cutoffLastInsideSource (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m jK jL jM jN : ℕ)
    (ω : Ω) (t : ℝ) (x : Torus2) (z : Point) (η : Ω) : Y₂ :=
  dyadicKernel (yKernel I.q I.p) χ (d jK) t x z.1 z.2
    (Q ((I.D ϰ ω m).ansatz.linear jM z.1 z.2)
      (covD (yAct S) (I.B z.1) k ((I.D ϰ η m).ansatz.linear jN z.1) z.2)) ⊗ₜ[ℝ]
    covD (yAct S) (I.B t) l ((I.D ϰ η m).ansatz.linear jL t) x

/-- Internal. Each inside band admits a genuine product-integrable source and its two
contraction integrals commute. The same Wiener event gives the uncapped-to-finite identity. -/
theorem eventually_cutoffLastInside_expand (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
        I.Admissible C₀ ϰ T₀ → ∀ (k l : Fin 2) (m : ℕ),
          ∀ᵐ ω ∂I.P, ∀ t ∈ Ioc 0 I.T, ∀ x : Torus2,
            let s := cutoffLastBandIndices I.T ϰ m
            let R := ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ
            let G (i : R) (η : Ω) :=
              cutoffDerivativeTripleBand I ϰ Q k l m
                i.1.1.1 i.1.1.2 i.2.1 i.2.2 ω η η t x
            let F (i : R) := cutoffLastInsideSource I ϰ Q k l m
              i.1.1.1 i.1.1.2 i.2.1 i.2.2 ω t x
            let μ := (volume : Measure Point).restrict (Ioo 0 t ×ˢ univ)
            Integrable (fun η => derivativeTriple I ϰ Q k l m ω η η t x) I.P ∧
              (∀ i, Integrable (G i) I.P ∧ Integrable (Function.uncurry (F i)) (μ.prod I.P) ∧
                (∫ η, G i η ∂I.P) = ∫ z, ∫ η, F i z η ∂I.P ∂μ) ∧
              contraction23 I ϰ Q k l ω m t x = ∑ i ∈ s, ∫ η, G i η ∂I.P := by
  classical
  filter_upwards [eventually_exists_cutoffDerivative_bandSource_six S hχ,
    eventually_cutoffDerivative_bandPoint_six S hχ,
    eventually_exists_cutoffDerivative_dyadicOperator S hχ] with C₀ hJoint hMom hOp
  obtain ⟨_, _, hMom⟩ := hMom
  obtain ⟨_, _, hOp⟩ := hOp
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hθ hI k l m
  let : IsProbabilityMeasure I.P := hI.1
  let Pₛ := Ioc 0 I.T ×ˢ (univ : Set Torus2)
  let ν := (volume : Measure Point).restrict Pₛ
  let B := cappedScales I.T (m + 1)
  choose X V hXm hVm hX hV hPath using fun (j : ℕ) (i : Fin 2) =>
    hJoint I hT₀ hκ hκ₁ hI m j i
  let E : Set Ω := {ω |
    (∀ j i, MemLp (fun z => X j i (z, ω)) 6 ν ∧ MemLp (fun z => V j i (z, ω)) 6 ν ∧
      ∀ z ∈ Pₛ, X j i (z, ω) = (I.D ϰ ω m).ansatz.linear j z.1 z.2 ∧
        V j i (z, ω) = covD (yAct S) (I.B z.1) i ((I.D ϰ ω m).ansatz.linear j z.1) z.2) ∧
    (∀ z ∈ Pₛ, ∀ i, I.L ω m z.1 z.2 = ∑ j ∈ B, (I.D ϰ ω m).ansatz.linear j z.1 z.2 ∧
      covD (yAct S) (I.B z.1) i (I.L ω m z.1) z.2 =
        ∑ j ∈ B, covD (yAct S) (I.B z.1) i ((I.D ϰ ω m).ansatz.linear j z.1) z.2)}
  have hE : ∀ᵐ ω ∂I.P, ω ∈ E := by
    filter_upwards [ae_all_iff.2 (fun j => ae_all_iff.2 (hPath j)),
      ae_cutoffDerivative_fullSum_eq I hχ hT₀ hκ hκ₁ hI] with ω hp he
    exact ⟨hp, fun z hz i => he m z.1 hz.1 z.2 i⟩
  filter_upwards [hE] with ω hω t ht x s R G F μ
  let D := Ioo 0 t ×ˢ (univ : Set Torus2)
  let : IsFiniteMeasure μ := last_integrableSourceSlab t
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hsub : D ⊆ Pₛ := fun z hz => ⟨⟨hz.1.1, hz.1.2.le.trans ht.2⟩, hz.2⟩
  have hμν : μ ≤ ν := Measure.restrict_mono hsub le_rfl
  choose O hOm hOb hO using fun j : ℕ => hOp I hT₀ hI j ht x
  have he (i : R) (η : Ω) (hη : η ∈ E) :
      G i η = ∫ z, O i.1.1.1 z (Q (X i.2.1 k (z, ω)) (V i.2.2 k (z, η))) ⊗ₜ[ℝ]
        V i.1.1.2 l ((t, x), η) ∂μ :=
    cutoffDerivativeTripleBand_eq_integral_of_sections I ϰ Q k l m
      i.1.1.1 i.1.1.2 i.2.1 i.2.2 ω η η t x
      (fun z => X i.2.1 k (z, ω)) (fun z => V i.2.2 k (z, η))
      (V i.1.1.2 l ((t, x), η)) (O i.1.1.1) (hO _)
      (fun z hz => ((hω.1 i.2.1 k).2.2 z (hsub hz)).1)
      (fun z hz => ((hη.1 i.2.2 k).2.2 z (hsub hz)).2)
      ((hη.1 i.1.1.2 l).2.2 (t, x) ⟨ht, mem_univ _⟩).2
  have hRow (i : R) : Integrable (G i) I.P ∧ Integrable (Function.uncurry (F i)) (μ.prod I.P) ∧
      (∫ η, G i η ∂I.P) = ∫ z, ∫ η, F i z η ∂I.P ∂μ := by
    let U (η : Ω) := V i.1.1.2 l ((t, x), η)
    have hU : MemLp U 6 I.P := by
      apply memLp_iff.2
      rw [eLpNorm_congr_ae (hE.mono fun η hη =>
        ((hη.1 i.1.1.2 l).2.2 (t, x) ⟨ht, mem_univ _⟩).2)]
      exact (hMom I hT₀ hκ hκ₁ hI m i.1.1.2 (t, x) ht (some l)).trans_lt
        ENNReal.ofReal_lt_top
    have hProd := last_integrableTensorSource (μ := μ.prod I.P) Q
      ((hOm i.1.1.1).comp_measurable measurable_fst) (fun a => hOb i.1.1.1 a.1)
      (((hω.1 i.2.1 k).1.mono_measure hμν).comp_fst I.P)
      ((hV i.2.2 k).mono_measure (Measure.prod_mono hμν le_rfl)) (hU.comp_snd μ)
    have hInt (η : Ω) (hη : η ∈ E) : G i η = ∫ z, F i z η ∂μ := by
      rw [he i η hη]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) hD] with z hz
      dsimp only [F, cutoffLastInsideSource]
      rw [hO _ _ hz, ((hω.1 i.2.1 k).2.2 z (hsub hz)).1,
        ((hη.1 i.2.2 k).2.2 z (hsub hz)).2, ((hη.1 i.1.1.2 l).2.2 (t, x) ⟨ht, mem_univ _⟩).2]
    have hProd' : Integrable (Function.uncurry (F i)) (μ.prod I.P) := by
      apply hProd.congr
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := volume) hD),
        Measure.quasiMeasurePreserving_snd.ae hE] with p hp hη
      dsimp only [Function.uncurry, Function.comp_apply, F, U, cutoffLastInsideSource]
      rw [hO _ _ hp, ((hω.1 i.2.1 k).2.2 p.1 (hsub hp)).1,
        ((hη.1 i.2.2 k).2.2 p.1 (hsub hp)).2,
        ((hη.1 i.1.1.2 l).2.2 (t, x) ⟨ht, mem_univ _⟩).2]
    refine ⟨hProd'.integral_prod_right.congr (hE.mono fun η hη => (hInt η hη).symm),
      hProd', ?_⟩
    exact (integral_congr_ae (hE.mono hInt)).trans (integral_integral_swap hProd').symm
  have hSum (η : Ω) (hη : η ∈ E) :
      derivativeTriple I ϰ Q k l m ω η η t x = ∑ i ∈ s, G i η := by
    rw [derivativeTriple_eq_finsetSum I ϰ hθ Q k l m ω η η t x]
    change (∑ i ∈ paracontrolledResonantFinset I.T (thetaOf ϰ) (m + 1), _) = _
    simp only [s, cutoffLastBandIndices, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dyadicDuhamel, integral_tmul_const]
    let W := V i.1.2 l ((t, x), η)
    calc
      _ = ∫ z, O i.1.1 z (Q (∑ p ∈ B, X p k (z, ω)) (∑ q ∈ B, V q k (z, η))) ⊗ₜ[ℝ] W ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) hD] with z hz
        have hSX : I.L ω m z.1 z.2 = ∑ p ∈ B, X p k (z, ω) :=
          (hω.2 z (hsub hz) k).1.trans
            (Finset.sum_congr rfl fun j _ => ((hω.1 j k).2.2 z (hsub hz)).1.symm)
        have hSV : covD (yAct S) (I.B z.1) k (I.L η m z.1) z.2 =
            ∑ q ∈ B, V q k (z, η) :=
          (hη.2 z (hsub hz) k).2.trans
            (Finset.sum_congr rfl fun j _ => ((hη.1 j k).2.2 z (hsub hz)).2.symm)
        have hW : W = covD (yAct S) (I.B t) l ((I.D ϰ η m).ansatz.linear i.1.2 t) x :=
          ((hη.1 i.1.2 l).2.2 (t, x) ⟨ht, mem_univ _⟩).2
        rw [hO _ _ hz, hSX, hSV, hW]
      _ = _ := (last_integral_finsetTensorSource Q (hOm _) (hOb _) B
        (fun p z => X p k (z, ω)) (fun q z => V q k (z, η)) W
        (fun j => (hω.1 j k).1.mono_measure hμν)
        (fun j => (hη.1 j k).2.1.mono_measure hμν)).trans
          (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => (he (i, p, q) η hη).symm)
  have hSumAE : (fun η => derivativeTriple I ϰ Q k l m ω η η t x) =ᵐ[I.P]
      fun η => ∑ i ∈ s, G i η := hE.mono hSum
  refine ⟨(integrable_finsetSum s fun i _ => (hRow i).1).congr hSumAE.symm, hRow, ?_⟩
  rw [contraction23, integral_congr_ae hSumAE, integral_finsetSum s (fun i _ => (hRow i).1)]

private theorem last_integrableTensorRows {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] {O : A → Y →L[ℝ] Y}
    (hO : StronglyMeasurable O) {C : ℝ} (hC : ∀ a, ‖O a‖ ≤ C)
    {X L : A → Y} (hX : MemLp X 6 μ) (hL : MemLp L 6 μ) :
    Integrable (fun a => O a (X a) ⊗ₜ[ℝ] L a) μ := by
  have hx : MemLp (fun a => ‖X a‖) 2 μ :=
    hX.norm.mono_exponent (by norm_num)
  have hl : MemLp (fun a => ‖L a‖) 2 μ :=
    hL.norm.mono_exponent (by norm_num)
  have hB := (hx.integrable_mul hl).const_mul C
  have hEval : Continuous (fun w : (Y →L[ℝ] Y) × Y => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  have hOX : AEStronglyMeasurable (fun a => O a (X a)) μ :=
    hEval.comp_aestronglyMeasurable (hO.aestronglyMeasurable.prodMk hX.aestronglyMeasurable)
  have hT : AEStronglyMeasurable (fun a => O a (X a) ⊗ₜ[ℝ] L a) μ :=
    (TensorProduct.mk ℝ Y Y).toContinuousBilinearMap.continuous₂.comp_aestronglyMeasurable
      (hOX.prodMk hL.aestronglyMeasurable)
  refine hB.mono' hT (ae_of_all _ fun a => ?_)
  change ‖O a (X a) ⊗ₜ[ℝ] L a‖ ≤ C * (‖X a‖ * ‖L a‖)
  rw [TensorProduct.norm_tmul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (((O a).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC a) (norm_nonneg _))) (norm_nonneg _)

/-- Internal. The derivative-outside summand before contraction. -/
@[expose] noncomputable def cutoffLastOutsideBand (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m jK jL jM jN : ℕ) (ω η : Ω)
    (t : ℝ) (x : Torus2) : Y₂ :=
  Q ((I.D ϰ ω m).ansatz.linear jM t x) (covD (yAct S) (I.B t) k
      (dyadicDuhamel (yKernel I.p' I.p) χ (d jK) ((I.D ϰ η m).ansatz.linear jN) t) x) ⊗ₜ[ℝ]
    covD (yAct S) (I.B t) l ((I.D ϰ η m).ansatz.linear jL t) x

private theorem last_windowRowStronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E]
    {T t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) (R : ℝ → Torus2 → ℝ → Torus2 → E)
    (hR : Continuous (fun z : (Ioc (0 : ℝ) T × Torus2) × (Ioc (0 : ℝ) T × Torus2) =>
      R z.2.1 z.2.2 z.1.1 z.1.2)) :
    let D := Ioo 0 t ×ˢ (univ : Set Torus2)
    StronglyMeasurable (D.indicator fun z : Point => R t x z.1 z.2) := by
  classical
  intro D
  let O (a : Point) := R t x a.1 a.2
  have hC : ContinuousOn O D := by
    rw [continuousOn_iff_continuous_domRestrict]
    let F (a : D) : (Ioc 0 T × Torus2) × (Ioc 0 T × Torus2) :=
      ((⟨a.1.1, ⟨a.2.1.1, a.2.1.2.le.trans ht.2⟩⟩, a.1.2), (⟨t, ht⟩, x))
    have hF : Continuous F := ((continuous_fst.comp continuous_subtype_val).subtype_mk _
      |>.prodMk (continuous_snd.comp continuous_subtype_val)).prodMk continuous_const
    exact hR.comp hF
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  rw [← piecewise_eq_indicator]
  exact (hC.measurable_piecewise continuousOn_const
    (measurableSet_Ioo.prod MeasurableSet.univ)).stronglyMeasurable

private theorem last_outsideRows_bound (I : Inputs S χ Ω) {C₀ ϰ D c : ℝ} {j : ℕ}
    (hD : 0 < D) (hc : 0 < c) (hΛ : lossFactor S C₀ ϰ I.T I.B ≠ ⊤)
    (hrows : localizedRowBounds (yAct S) I.B (yKernel I.p' I.p) χ I.T (d j)
      (lossFactor S C₀ ϰ I.T I.B) 0 D c) :
    ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
      ∃ M ≥ (0 : ℝ), ∀ t ∈ Ioc 0 I.T, ∀ x s y, 0 < s → s < t →
        ‖schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T (d j) w t x s y‖ ≤ M := by
  let Λ := lossFactor S C₀ ϰ I.T I.B
  let N := d j
  intro w hw
  refine ⟨D * Λ.toReal * N ^ (parabolicOrder w + 2), by positivity, ?_⟩
  intro t ht x s y hs hst
  have h := hrows w hw [] (by simp) hs hst ht.2 y x
  change ‖schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T N w t x s y‖ₑ ≤ _ at h
  simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero, neg_zero, zero_div,
    Real.rpow_zero, one_mul] at h
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hΛ, ← ENNReal.ofReal_mul hD.le,
    ← ENNReal.ofReal_mul (mul_nonneg hD.le ENNReal.toReal_nonneg)] at h
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  simp only [← mul_assoc] at hreal
  exact hreal.trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

private theorem last_tensorOutside_split (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) {m : ℕ} (ω η : Ω)
    (t : ℝ) (x : Torus2) (hθ : thetaOf ϰ ≤ 1 / 2)
    (hLinear : I.L ω m t x = ∑ p ∈ cappedScales I.T (m + 1), (I.D ϰ ω m).ansatz.linear p t x)
    (hDeriv : ∀ i ∈ paracontrolledResonantFinset I.T (thetaOf ϰ) (m + 1),
      covD (yAct S) (I.B t) k (dyadicDuhamel (yKernel I.p' I.p) χ (d i.1.1)
        (paraCutoffDuhamelInput I ϰ m η) t) x =
      ∑ q ∈ cappedScales I.T (m + 1), covD (yAct S) (I.B t) k
        (dyadicDuhamel (yKernel I.p' I.p) χ (d i.1.1) ((I.D ϰ η m).ansatz.linear q) t) x) :
    let ε := ((2 : ℝ) ^ m)⁻¹
    let c := if k = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0
    cutoffLastCoefficient Q ((I.D ϰ η m).paracontrolled k l t x +
        c • noiseCovarianceTensor 𝔤 V) (I.L ω m t x) =
      ∑ i ∈ cutoffLastBandIndices I.T ϰ m, cutoffLastOutsideBand I ϰ Q k l m
        i.1.1.1 i.1.1.2 i.2.1 i.2.2 ω η t x := by
  intro ε c
  rw [paraCutoffTensor_eq_finset I hθ, sub_add_cancel, map_sum,
    cutoffLastBandIndices, Finset.sum_product]
  simp only [sum_apply, cutoffLastCoefficient_tmul, hLinear]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hDeriv i hi, Finset.sum_product]
  simp only [cutoffLastOutsideBand, map_sum, LinearMap.sum_apply, TensorProduct.sum_tmul]
  exact Finset.sum_comm

/-- Internal. The full derivative-outside contribution expands on the same finite
resonance set as the inside contribution, with every copy integrable. -/
theorem eventually_cutoffLastOutside_expand (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
        I.Admissible C₀ ϰ T₀ → ∀ (k l : Fin 2) (m : ℕ),
          ∀ᵐ ω ∂I.P, ∀ t ∈ Ioc 0 I.T, ∀ x : Torus2,
            let ε := ((2 : ℝ) ^ m)⁻¹
            let c := if k = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0
            let s := cutoffLastBandIndices I.T ϰ m
            let R := ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ
            let G (i : R) (η : Ω) :=
              cutoffLastOutsideBand I ϰ Q k l m i.1.1.1 i.1.1.2 i.2.1 i.2.2 ω η t x
            (∀ i, Integrable (G i) I.P) ∧
            (fun η => cutoffLastCoefficient Q ((I.D ϰ η m).paracontrolled k l t x +
              c • noiseCovarianceTensor 𝔤 V) (I.L ω m t x)) =ᵐ[I.P]
                fun η => ∑ i ∈ s, G i η := by
  classical
  filter_upwards [schauderBothKernels_localizedRows S 0 (by decide),
    eventually_exists_cutoffDerivative_bandSource_six S hχ,
    eventually_cutoffDerivative_bandPoint_six S hχ] with C₀ hRows hJoint hMom
  obtain ⟨_, _, hMom⟩ := hMom
  filter_upwards [hRows.2] with ϰ hRows
  obtain ⟨D₀, c₀, hD₀, hc₀, hRows⟩ := hRows χ hχ
  intro Ω _ I T₀ hT₀ hκ hκ₁ hθ hI k l m
  let : IsProbabilityMeasure I.P := hI.1
  let Pₛ := Ioc 0 I.T ×ˢ (univ : Set Torus2)
  let ν := (volume : Measure Point).restrict Pₛ
  let B := cappedScales I.T (m + 1)
  have hT := hI.2.2.1.1
  have hT' := hI.2.2.1.2.trans hT₀
  have hΛ := (hI.2.2.2.2.2.1.trans_lt ENNReal.ofReal_lt_top).ne
  have hB := hI.2.2.2.2.1.1
  choose X V hXm hVm hX hV hPath using fun (q : ℕ) (i : Fin 2) =>
    hJoint I hT₀ hκ hκ₁ hI m q i
  let E : Set Ω := {η | ∀ j i, MemLp (fun z => X j i (z, η)) 6 ν ∧
    ∀ z ∈ Pₛ, X j i (z, η) = (I.D ϰ η m).ansatz.linear j z.1 z.2 ∧
      V j i (z, η) = covD (yAct S) (I.B z.1) i ((I.D ϰ η m).ansatz.linear j z.1) z.2}
  have hE : ∀ᵐ η ∂I.P, η ∈ E :=
    (ae_all_iff.2 (fun j => ae_all_iff.2 (hPath j))).mono fun _ h j i =>
      ⟨(h j i).1, (h j i).2.2⟩
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 I.T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure ν := by
    dsimp only [ν, Pₛ]
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    infer_instance
  filter_upwards [ae_cutoffDerivative_fullSum_eq I hχ hT₀ hκ hκ₁ hI] with ω hω t ht x ε c s R G
  let D := Ioo 0 t ×ˢ (univ : Set Torus2)
  let μ := (volume : Measure Point).restrict D
  let : IsFiniteMeasure μ := last_integrableSourceSlab t
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hsub : D ⊆ Pₛ := fun z hz => ⟨⟨hz.1.1, hz.1.2.le.trans ht.2⟩, hz.2⟩
  have hμν : μ ≤ ν := Measure.restrict_mono hsub le_rfl
  let f (η : Ω) (j : ℕ) := (I.D ϰ η m).ansatz.linear j
  let K := yKernel I.p' I.p
  let O (j : ℕ) := D.indicator fun z : Point =>
    schauderTerminalRow (yAct S) I.B K χ I.T (d j) [some k] t x z.1 z.2
  let : SecondCountableTopology (Y →L[ℝ] Y) :=
    (Module.finBasis ℝ (Y →L[ℝ] Y)).equivFunL.toHomeomorph.secondCountableTopology
  have hOm (j : ℕ) : StronglyMeasurable (O j) :=
    last_windowRowStronglyMeasurable ht x _ (continuous_paraCutoffDuhamelRow I hχ hI j k)
  have hData (j : ℕ) (hj : lowDyadicScale I.T ≤ d j) :
      ∃ M ≥ (0 : ℝ), (∀ z, ‖O j z‖ ≤ M) ∧
        ∀ g : ℝ → Torus2 → Y, Integrable (Function.uncurry g) ν →
          covD (yAct S) (I.B t) k (dyadicDuhamel K χ (d j) g t) x =
            ∫ z, O j z (g z.1 z.2) ∂μ := by
    obtain ⟨hSmooth, hR⟩ := (hRows hT hT' hB hI.2.2.2.2.2.2.2.2 hj).2 I.p'
      hI.2.2.2.2.2.2.2.1
    have hBd := last_outsideRows_bound I hD₀ hc₀ hΛ hR
    have hk : parabolicOrder [some k] ≤ 10 := by change 1 ≤ 10; decide
    obtain ⟨M, hM, hm⟩ := hBd [some k] hk
    refine ⟨M, hM, ?_, ?_⟩
    · intro z
      by_cases hz : z ∈ D
      · rw [show O j z = _ from indicator_of_mem hz _]
        exact hm t ht x z.1 z.2 hz.1.1 hz.1.2
      · simp only [O, indicator_of_notMem hz, norm_zero]
        exact hM
    · intro g hg
      have hg' : Integrable (Function.uncurry g) (schauderCylinder I.T) := by
        rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
        exact hg
      have h := schauderDuhamel_words_of_uniform_rows (yAct S) I.B K hT (by positivity)
        hχ hB.2.1.1 hSmooth (fun w hw => (hBd w hw).imp fun _ h => h.2) g hg'
      refine (h.2.2 [some k] hk t ht x).trans ?_
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) hD] with z hz
      rw [show O j z = _ from indicator_of_mem hz _]
  have hf (η : Ω) (hη : η ∈ E) (j : ℕ) : Integrable (Function.uncurry (f η j)) ν :=
    (((hη j k).1).integrable (by norm_num)).congr
      ((ae_restrict_mem (μ := volume) (measurableSet_Ioc.prod MeasurableSet.univ)).mono
        fun z hz => ((hη j k).2 z hz).1)
  refine ⟨?_, ?_⟩
  · intro i
    let a := (Q (f ω i.2.1 t x)).toContinuousLinearMap
    let U (η : Ω) := V i.1.1.2 l ((t, x), η)
    obtain ⟨M, _, hM, hEq⟩ := hData i.1.1.1 i.1.2.1
    have hU : MemLp U 6 I.P := by
      apply memLp_iff.2
      rw [eLpNorm_congr_ae (hE.mono fun η hη => ((hη i.1.1.2 l).2 (t, x) ⟨ht, mem_univ _⟩).2)]
      exact (hMom I hT₀ hκ hκ₁ hI m i.1.1.2 (t, x) ht (some l)).trans_lt ENNReal.ofReal_lt_top
    let L (z : Point) := a.comp (O i.1.1.1 z)
    have hLm : StronglyMeasurable L :=
      (continuous_const.clm_comp continuous_id).comp_stronglyMeasurable (hOm _)
    have hLB (z : Point) : ‖L z‖ ≤ ‖a‖ * M :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hM z) (norm_nonneg a))
    have hProd := last_integrableTensorRows (μ := μ.prod I.P)
      (hLm.comp_measurable measurable_fst) (fun z => hLB z.1)
      ((hX i.2.2 k).mono_measure (Measure.prod_mono hμν le_rfl)) (hU.comp_snd μ)
    refine hProd.integral_prod_right.congr (hE.mono fun η hη => ?_)
    let J := ((TensorProduct.mk ℝ Y Y).flip (U η)).toContinuousLinearMap.comp a
    have hJ (z : Y) : J z = Q (f ω i.2.1 t x) z ⊗ₜ[ℝ] U η := rfl
    change (∫ z, J (O i.1.1.1 z (X i.2.2 k (z, η))) ∂μ) = G i η
    have hBound : Integrable (fun z => O i.1.1.1 z (X i.2.2 k (z, η))) μ := by
      have hh : Integrable (fun z => X i.2.2 k (z, η)) μ :=
        (((hη i.2.2 k).1).mono_measure hμν).integrable (by norm_num)
      have hEval : Continuous (fun w : (Y →L[ℝ] Y) × Y => w.1 w.2) :=
        continuous_fst.clm_apply continuous_snd
      refine (hh.norm.const_mul M).mono'
        (hEval.comp_aestronglyMeasurable ((hOm _).aestronglyMeasurable.prodMk
          hh.aestronglyMeasurable)) (ae_of_all _ fun z => ?_)
      exact ((O i.1.1.1 z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))
    rw [J.integral_comp_comm hBound, hJ]
    have hRow : (∫ z, O i.1.1.1 z (X i.2.2 k (z, η)) ∂μ) =
        covD (yAct S) (I.B t) k (dyadicDuhamel K χ (d i.1.1.1) (f η i.2.2) t) x := by
      rw [hEq _ (hf η hη _)]
      exact integral_congr_ae ((ae_restrict_mem (μ := volume) hD).mono
        fun z hz => congrArg (O i.1.1.1 z) ((hη i.2.2 k).2 z (hsub hz)).1)
    rw [hRow, show U η = _ from ((hη i.1.1.2 l).2 (t, x) ⟨ht, mem_univ _⟩).2]
    rfl
  · filter_upwards [hE] with η hη
    apply last_tensorOutside_split I ϰ Q k l ω η t x hθ (hω m t ht x k).1
    intro i _
    obtain ⟨M, _, hM, hEq⟩ := hData i.1.1 i.2.1
    have hInput : Integrable (Function.uncurry (paraCutoffDuhamelInput I ϰ m η)) ν :=
      integrable_finsetSum B fun j _ => hf η hη j
    rw [hEq _ hInput]
    have hEach (j : ℕ) : Integrable (fun z => O i.1.1 z (f η j z.1 z.2)) μ := by
      have hfμ := (hf η hη j).mono_measure hμν
      have hEval : Continuous (fun w : (Y →L[ℝ] Y) × Y => w.1 w.2) :=
        continuous_fst.clm_apply continuous_snd
      refine (hfμ.norm.const_mul M).mono'
        (hEval.comp_aestronglyMeasurable ((hOm i.1.1).aestronglyMeasurable.prodMk
          hfμ.aestronglyMeasurable)) (ae_of_all _ fun z => ?_)
      exact ((O i.1.1 z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))
    calc
      _ = ∫ z, ∑ j ∈ B, O i.1.1 z (f η j z.1 z.2) ∂μ := by
        simp only [paraCutoffDuhamelInput, cappedScales, B, f, map_sum]
      _ = ∑ j ∈ B, ∫ z, O i.1.1 z (f η j z.1 z.2) ∂μ :=
        integral_finsetSum B fun j _ => hEach j
      _ = _ := Finset.sum_congr rfl fun j _ => (hEq _ (hf η hη j)).symm

/-- Internal. The projected commutator at a fixed band. -/
@[expose] noncomputable def cutoffLastContractedBand (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m : ℕ)
    (i : ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ)
    (ω : Ω) (t : ℝ) (x : Torus2) : Y₂ :=
  ∫ η, cutoffLastCommutatorBand I ϰ Q k l m i.1.1.1 i.1.1.2 i.2.1 i.2.2 ω η t x ∂I.P

/-- Internal. Source threshold for the last contraction. -/
@[expose] def cutoffLastIsLow {T ϰ : ℝ}
    (i : ParacontrolledResonantPairs T (thetaOf ϰ) × ℕ × ℕ) : Prop :=
  d i.2.1 ≤ (min (d i.1.1.1) (d i.2.2)) ^ reg1Of ϰ

open Classical in
/-- Internal. The split at the source threshold is an exact equality of the
copy integrals at every positive terminal point. -/
theorem eventually_cutoffLastCommutator_expand (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
        I.Admissible C₀ ϰ T₀ → ∀ k l : Fin 2,
          ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T → ∀ x : Torus2,
            let s := cutoffLastBandIndices I.T ϰ m
            let G i := cutoffLastContractedBand I ϰ Q k l m i ω t x
            Integrable (fun η => derivativeTriple I ϰ Q k l m ω η η t x) I.P ∧
              (∀ i : ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ,
                Integrable (fun η => cutoffLastCommutatorBand I ϰ Q k l m
                  i.1.1.1 i.1.1.2 i.2.1 i.2.2 ω η t x) I.P) ∧
              cutoffLastCommutator I ϰ Q k l ω m t x =
                (∑ i ∈ s.filter cutoffLastIsLow, G i) +
                  ∑ i ∈ s.filter (fun i => ¬ cutoffLastIsLow i), G i := by
  filter_upwards [eventually_cutoffLastInside_expand S hχ Q,
    eventually_cutoffLastOutside_expand S hχ Q] with C₀ hIn hOut
  filter_upwards [hOut] with ϰ hOut
  intro Ω _ I T₀ hT₀ hκ hκ₁ hθ hI k l
  have hA := ae_all_iff.2 fun m => hIn I hT₀ hκ hκ₁ hθ hI k l m
  have hB := ae_all_iff.2 fun m => hOut I hT₀ hκ hκ₁ hθ hI k l m
  filter_upwards [hA, hB] with ω hA hB m t ht x s G
  obtain ⟨hTriple, hInRows, hInSum⟩ := hA m t ht x
  obtain ⟨hOutRows, hOutSum⟩ := hB m t ht x
  let R := ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ
  let F₁ (i : R) (η : Ω) :=
    cutoffDerivativeTripleBand I ϰ Q k l m i.1.1.1 i.1.1.2 i.2.1 i.2.2 ω η η t x
  let F₂ (i : R) (η : Ω) :=
    cutoffLastOutsideBand I ϰ Q k l m i.1.1.1 i.1.1.2 i.2.1 i.2.2 ω η t x
  let ε := ((2 : ℝ) ^ m)⁻¹
  let c := if k = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0
  let U (η : Ω) :=
    cutoffLastCoefficient Q ((I.D ϰ η m).paracontrolled k l t x +
      c • noiseCovarianceTensor 𝔤 V) (I.L ω m t x)
  have hUF : U =ᵐ[I.P] fun η => ∑ i ∈ s, F₂ i η := hOutSum
  have hU : Integrable U I.P :=
    (integrable_finsetSum s fun i _ => hOutRows i).congr hUF.symm
  have hG (i : R) (η : Ω) :
      cutoffLastCommutatorBand I ϰ Q k l m i.1.1.1 i.1.1.2 i.2.1 i.2.2 ω η t x =
        F₁ i η - F₂ i η := by
    simp only [cutoffLastCommutatorBand, cutoffDerivativeTripleBand, cutoffLastOutsideBand,
      F₁, F₂, TensorProduct.sub_tmul]
  refine ⟨hTriple, fun i => ?_, ?_⟩
  · simp_rw [hG i]
    exact (hInRows i).1.sub (hOutRows i)
  · change (∫ η, derivativeTriple I ϰ Q k l m ω η η t x - U η ∂I.P) = _
    rw [integral_sub hTriple hU, ← contraction23, hInSum, integral_congr_ae hUF,
      integral_finsetSum s (fun i _ => hOutRows i), ← Finset.sum_sub_distrib]
    rw [Finset.sum_filter_add_sum_filter_not]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold G cutoffLastContractedBand
    simp_rw [hG i]
    exact (integral_sub (f := F₁ i) (g := F₂ i) (hInRows i).1 (hOutRows i)).symm

private theorem last_joint_windowRow {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {T : ℝ} (R : ℝ → Torus2 → ℝ → Torus2 → E)
    (hR : Continuous (fun z : (Ioc (0 : ℝ) T × Torus2) × (Ioc (0 : ℝ) T × Torus2) =>
      R z.2.1 z.2.2 z.1.1 z.1.2)) :
    StronglyMeasurable ({p : Point × Point | 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 ≤ T}.indicator
      (fun p : Point × Point => R p.1.1 p.1.2 p.2.1 p.2.2)) := by
  let E₀ : Set (Point × Point) := {p | 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 ≤ T}
  have hE₀ : MeasurableSet E₀ :=
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      ((measurableSet_lt (measurable_fst.comp measurable_snd)
        (measurable_fst.comp measurable_fst)).inter
        (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const))
  have hC : ContinuousOn (fun p : Point × Point => R p.1.1 p.1.2 p.2.1 p.2.2) E₀ := by
    rw [continuousOn_iff_continuous_domRestrict]
    let F (p : E₀) : (Ioc 0 T × Torus2) × (Ioc 0 T × Torus2) :=
      ((⟨p.1.2.1, ⟨p.2.1, p.2.2.1.le.trans p.2.2.2⟩⟩, p.1.2.2),
        (⟨p.1.1.1, ⟨p.2.1.trans p.2.2.1, p.2.2.2⟩⟩, p.1.1.2))
    have ha : Continuous (fun p : E₀ => p.1.1) := continuous_fst.comp continuous_subtype_val
    have hb : Continuous (fun p : E₀ => p.1.2) := continuous_snd.comp continuous_subtype_val
    have hF : Continuous F :=
      (((continuous_fst.comp hb).subtype_mk _).prodMk (continuous_snd.comp hb)).prodMk
        (((continuous_fst.comp ha).subtype_mk _).prodMk (continuous_snd.comp ha))
    exact hR.comp hF
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  rw [← piecewise_eq_indicator]
  exact (hC.measurable_piecewise continuousOn_const hE₀).stronglyMeasurable

/-- Internal. The contracted commutator and its derivative-inside term have joint
representatives on the same event at every positive terminal point. -/
theorem eventually_exists_joint_cutoffLastInside_and_ContractedBand (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ (k l : Fin 2) (m : ℕ) (i : ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ),
          ∃ G F : Point × Ω → Y₂, StronglyMeasurable G ∧ StronglyMeasurable F ∧
            ∀ᵐ ω ∂I.P, ∀ z : Point, z.1 ∈ Ioc 0 I.T →
              G (z, ω) = cutoffLastContractedBand I ϰ Q k l m i ω z.1 z.2 ∧
              F (z, ω) = ∫ η, cutoffDerivativeTripleBand I ϰ Q k l m
                i.1.1.1 i.1.1.2 i.2.1 i.2.2 ω η η z.1 z.2 ∂I.P := by
  filter_upwards [schauderBothKernels_localizedRows S 0 (by decide),
    eventually_exists_cutoffDerivative_bandSource_six S hχ] with C₀ hRows hSource
  filter_upwards [hRows.2] with ϰ hRows
  obtain ⟨D₀, c₀, hD₀, hc₀, hRows⟩ := hRows χ hχ
  intro Ω _ I T₀ hT₀ hκ hκ₁ hI k l m i
  let : IsProbabilityMeasure I.P := hI.1
  let : SecondCountableTopology (Y →L[ℝ] Y) :=
    (Module.finBasis ℝ (Y →L[ℝ] Y)).equivFunL.toHomeomorph.secondCountableTopology
  let K := yKernel I.p' I.p
  let j := i.1.1.1
  let p := i.2.1
  let q := i.2.2
  let b := i.1.1.2
  let Pₛ := Ioc 0 I.T ×ˢ (univ : Set Torus2)
  let ν := (volume : Measure Point).restrict Pₛ
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 I.T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure ν := by
    dsimp only [ν, Pₛ]
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    infer_instance
  obtain ⟨X, _, hX, _, hXe⟩ := exists_joint_cutoffDerivativeLinearBand I hχ hT₀ hκ hκ₁ hI m p k
  obtain ⟨U, V, hUm, hVm, _, _, hUV⟩ := hSource I hT₀ hκ hκ₁ hI m q k
  obtain ⟨_, L, _, hL, hLe⟩ := exists_joint_cutoffDerivativeLinearBand I hχ hT₀ hκ hκ₁ hI m b l
  let A (z v : Point) := cutoffDerivativeSourceKernel I (j + 3) j none z v
  let E₀ : Set (Point × Point) := {s | 0 < s.2.1 ∧ s.2.1 < s.1.1 ∧ s.1.1 ≤ I.T}
  let R (z v : Point) := E₀.indicator
    (fun s : Point × Point => schauderTerminalRow (yAct S) I.B K χ I.T (d j) [some k]
      s.1.1 s.1.2 s.2.1 s.2.2) (z, v)
  let H := (Point × Ω) × Ω
  let Xs (z : H) (v : Point) := X (v, z.1.2)
  let Vs (z : H) (v : Point) := V (v, z.2)
  let Us (z : H) (v : Point) := U (v, z.2)
  let T₁ (z : H) := ∫ v : Point, A z.1.1 v (Q (Xs z v) (Vs z v))
  let T₂ (z : H) := ∫ v : Point, R z.1.1 v (Us z v)
  let G (z : H) := (T₁ z - Q (X z.1) (T₂ z)) ⊗ₜ[ℝ] L (z.1.1, z.2)
  let GIn (z : H) := T₁ z ⊗ₜ[ℝ] L (z.1.1, z.2)
  have hz : Measurable (fun s : H × Point => s.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hw : Measurable (fun s : H × Point => s.1.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have he : Measurable (fun s : H × Point => s.1.2) := measurable_snd.comp measurable_fst
  have hxm : StronglyMeasurable (fun s : H × Point => Xs s.1 s.2) :=
    hX.comp_measurable (measurable_snd.prodMk hw)
  have hvm : StronglyMeasurable (fun s : H × Point => Vs s.1 s.2) :=
    hVm.comp_measurable (measurable_snd.prodMk he)
  have ha : StronglyMeasurable (fun s : H × Point => A s.1.1.1 s.2) :=
    (stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI (j + 3) j none).comp_measurable
      (hz.prodMk measurable_snd)
  have hr : StronglyMeasurable (fun s : H × Point => R s.1.1.1 s.2) :=
    (last_joint_windowRow _ (continuous_paraCutoffDuhamelRow I hχ hI j k)).comp_measurable
      (hz.prodMk measurable_snd)
  have hEval : Continuous (fun w : (Y →L[ℝ] Y) × Y => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  have h₁ : StronglyMeasurable T₁ := (hEval.comp_stronglyMeasurable (ha.prodMk
    (Q.toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      (hxm.prodMk hvm)))).integral_prod_right'
  have h₂ : StronglyMeasurable T₂ := (hEval.comp_stronglyMeasurable (hr.prodMk
    (hUm.comp_measurable (measurable_snd.prodMk he)))).integral_prod_right'
  have hLast : StronglyMeasurable (fun z : H => L (z.1.1, z.2)) :=
    hL.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hG : StronglyMeasurable G :=
    (TensorProduct.mk ℝ Y Y).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      ((h₁.sub (Q.toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
        ((hX.comp_measurable measurable_fst).prodMk h₂))).prodMk hLast)
  have hGIn : StronglyMeasurable GIn :=
    (TensorProduct.mk ℝ Y Y).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      (h₁.prodMk hLast)
  refine ⟨(fun z => ∫ η, G (z, η) ∂I.P), (fun z => ∫ η, GIn (z, η) ∂I.P),
    hG.integral_prod_right', hGIn.integral_prod_right', ?_⟩
  suffices he : ∀ᵐ ω ∂I.P, ∀ z : Point, z.1 ∈ Ioc 0 I.T →
      ∀ᵐ η ∂I.P,
        G ((z, ω), η) = cutoffLastCommutatorBand I ϰ Q k l m
          i.1.1.1 i.1.1.2 i.2.1 i.2.2 ω η z.1 z.2 ∧
        GIn ((z, ω), η) = cutoffDerivativeTripleBand I ϰ Q k l m
          i.1.1.1 i.1.1.2 i.2.1 i.2.2 ω η η z.1 z.2 from
    he.mono fun _ h z hz => ⟨integral_congr_ae ((h z hz).mono fun _ h => h.1),
      integral_congr_ae ((h z hz).mono fun _ h => h.2)⟩
  filter_upwards [hXe] with ω hω z hzT
  filter_upwards [hUV, hLe] with η hη hLη
  let D := Ioo 0 z.1 ×ˢ (univ : Set Torus2)
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hD₀' (v : Point) : (z, v) ∈ E₀ ↔ v ∈ D :=
    ⟨fun h => ⟨⟨h.1, h.2.1⟩, mem_univ _⟩, fun h => ⟨h.1.1, h.1.2, hzT.2⟩⟩
  have hSub (v : D) : v.1 ∈ Pₛ := ⟨⟨v.2.1.1, v.2.1.2.le.trans hzT.2⟩, v.2.2⟩
  let w := (I.D ϰ ω m).ansatz.linear p
  let f := (I.D ϰ η m).ansatz.linear q
  let F (v : Point) := dyadicKernel (yKernel I.q I.p) χ (d j) z.1 z.2 v.1 v.2
    (Q (w v.1 v.2) (covD (yAct S) (I.B v.1) k (f v.1) v.2))
  have hInside : (fun v => A z v (Q (X (v, ω)) (V (v, η)))) = D.indicator F := by
    funext v
    by_cases hv : v ∈ D
    · have hv' : (z, v) ∈ {s : Point × Point | 0 < s.2.1 ∧ s.2.1 < s.1.1 ∧ s.1.1 ≤ I.T} :=
        (hD₀' v).2 hv
      simp only [A, cutoffDerivativeSourceKernel, indicator_of_mem hv', Option.elim_none,
        indicator_of_mem hv]
      rw [cutoffDerivativeWordKernel_empty_eq_dyadic I hχ hI.2.2.2.1 le_rfl,
        (hω v (hSub ⟨v, hv⟩).1).1, (hη.2.2 v (hSub ⟨v, hv⟩)).2]
    · have hv' : (z, v) ∉ {s : Point × Point | 0 < s.2.1 ∧ s.2.1 < s.1.1 ∧ s.1.1 ≤ I.T} :=
        fun h => hv ((hD₀' v).1 h)
      simp only [A, cutoffDerivativeSourceKernel, indicator_of_notMem hv', zero_apply,
        indicator_of_notMem hv]
  let F' (v : Point) := schauderTerminalRow (yAct S) I.B K χ I.T (d j) [some k]
    z.1 z.2 v.1 v.2 (f v.1 v.2)
  have hOutside : (fun v => R z v (U (v, η))) = D.indicator F' := by
    funext v
    by_cases hv : v ∈ D
    · simp only [R, indicator_of_mem ((hD₀' v).2 hv), indicator_of_mem hv,
        (hη.2.2 v (hSub ⟨v, hv⟩)).1, F', f]
    · simp only [R, indicator_of_notMem (fun h => hv ((hD₀' v).1 h)),
        indicator_of_notMem hv, zero_apply]
  have hT := hI.2.2.1.1
  have hB := hI.2.2.2.2.1.1
  have hΛ := (hI.2.2.2.2.2.1.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨hSmooth, hR⟩ := (hRows hT (hI.2.2.1.2.trans hT₀) hB
    hI.2.2.2.2.2.2.2.2 i.1.2.1).2 I.p' hI.2.2.2.2.2.2.2.1
  have hf : Integrable (Function.uncurry f) (schauderCylinder I.T) := by
    rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
    refine (hη.1.integrable (by norm_num)).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc.prod MeasurableSet.univ)]
      with v hv
    exact (hη.2.2 v hv).1
  have hk : parabolicOrder [some k] ≤ 10 := by change 1 ≤ 10; decide
  have hRow := (schauderDuhamel_words_of_uniform_rows (yAct S) I.B K hT (by positivity) hχ
    hB.2.1.1 hSmooth (fun u hu => (last_outsideRows_bound I hD₀ hc₀ hΛ hR u hu).imp
      fun _ h => h.2) f hf).2.2 [some k] hk z.1 hzT z.2
  have he₁ : T₁ ((z, ω), η) = ∫ v in D, F v := by
    change (∫ v : Point, A z v (Q (X (v, ω)) (V (v, η)))) = _
    rw [hInside, integral_indicator hD]
  have he₂ : T₂ ((z, ω), η) = covD (yAct S) (I.B z.1) k (dyadicDuhamel K χ (d j) f z.1) z.2 := by
    change (∫ v : Point, R z v (U (v, η))) = _
    rw [hOutside, integral_indicator hD]
    exact hRow.symm
  constructor
  · unfold G cutoffLastCommutatorBand
    rw [he₁, he₂, (hω z hzT).1, (hLη z hzT).2]
    rfl
  · unfold GIn cutoffDerivativeTripleBand
    rw [he₁, (hLη z hzT).2]
    rfl

/-- Internal. The exact contracted commutator band has a jointly measurable
representative, agreeing at every positive terminal point on a full-measure event. -/
theorem eventually_exists_joint_cutoffLastContractedBand (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ (k l : Fin 2) (m : ℕ) (i : ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ),
          ∃ G : Point × Ω → Y₂, StronglyMeasurable G ∧
            ∀ᵐ ω ∂I.P, ∀ z : Point, z.1 ∈ Ioc 0 I.T →
              G (z, ω) = cutoffLastContractedBand I ϰ Q k l m i ω z.1 z.2 := by
  filter_upwards [eventually_exists_joint_cutoffLastInside_and_ContractedBand S hχ Q] with C₀ h
  filter_upwards [h] with ϰ h
  intro Ω _ I T₀ hT₀ hκ hκ₁ hI k l m i
  obtain ⟨G, _, hG, _, he⟩ := h I hT₀ hκ hκ₁ hI k l m i
  exact ⟨G, hG, he.mono fun _ h z hz => (h z hz).1⟩

/-- Internal. The derivative-outside covariance of a pair of linear bands. -/
@[expose] noncomputable def cutoffLastOutsideTensor (I : Inputs S χ Ω) (ϰ : ℝ)
    (k l : Fin 2) (m i j q : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  ∫ η, covD (yAct S) (I.B t) k (dyadicDuhamel (yKernel I.p' I.p) χ (d i)
      ((I.D ϰ η m).ansatz.linear q) t) x ⊗ₜ[ℝ]
    covD (yAct S) (I.B t) l ((I.D ϰ η m).ansatz.linear j t) x ∂I.P

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem last_covariance_test_tmul (u v : Y) :
    ∃ ℓ : Y₂ →L[ℝ] ℝ, (∀ w, ℓ w = inner ℝ (u ⊗ₜ[ℝ] v) w) ∧
      ∀ a b : Y, ℓ (a ⊗ₜ[ℝ] b) = inner ℝ u a * inner ℝ v b := by
  refine ⟨(innerSL ℝ (u ⊗ₜ[ℝ] v)), fun _ => rfl, fun a b => ?_⟩
  exact TensorProduct.inner_tmul (𝕜 := ℝ) u a v b

private theorem last_strong_twice_integral {B A W E : Type*}
    [MeasurableSpace B] [MeasurableSpace A] [MeasurableSpace W] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : Measure A} {P : Measure W} [SFinite ν] [SFinite P]
    (F : B → A × W → E) (hF : StronglyMeasurable (Function.uncurry F)) :
    StronglyMeasurable (fun z => ∫ η, (∫ a, F z (a, η) ∂ν) ∂P) := by
  have hm : StronglyMeasurable (fun w : (B × W) × A => F w.1.1 (w.2, w.1.2)) := by
    let g (w : (B × W) × A) : B × A × W := (w.1.1, w.2, w.1.2)
    have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact hF.comp_measurable hg
  exact hm.integral_prod_right'.integral_prod_right'

/-- Internal. The actual derivative-outside tensor is jointly measurable on the slab.
Each of its tested coordinates is the genuine three-leg covariance integral. -/
theorem eventually_cutoffLastOutsideTensor_covariance (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ (k l : Fin 2) (m i j q : ℕ), lowDyadicScale I.T ≤ d i →
          ∃ E : Point → Y₂, StronglyMeasurable E ∧
            ∀ t ∈ Ioc 0 I.T, ∀ x : Torus2,
              let H (η : Ω) := covD (yAct S) (I.B t) k
                (dyadicDuhamel (yKernel I.p' I.p) χ (d i)
                  ((I.D ϰ η m).ansatz.linear q) t) x ⊗ₜ[ℝ]
                covD (yAct S) (I.B t) l ((I.D ϰ η m).ansatz.linear j t) x
              Integrable H I.P ∧ E (t, x) = cutoffLastOutsideTensor I ϰ k l m i j q t x ∧
              ∀ (ξ : Fin 2 → ℝ), torusProj ξ = x → ∀ u v : Y,
                inner ℝ (u ⊗ₜ[ℝ] v) (E (t, x)) =
                  ∫ a in Ioo 0 t ×ˢ (univ : Set Torus2),
                    paraCutoffMeanCovarianceEntry I m i q j k l (t, ξ) u v a := by
  filter_upwards [schauderBothKernels_localizedRows S 0 (by decide),
    eventually_exists_cutoffDerivative_bandSource_six S hχ,
    eventually_cutoffDerivative_bandPoint_six S hχ] with C₀ hRows hSource hMom
  obtain ⟨_, _, hMom⟩ := hMom
  filter_upwards [hRows.2] with ϰ hRows
  obtain ⟨D₀, c₀, hD₀, hc₀, hRows⟩ := hRows χ hχ
  intro Ω _ I T₀ hT₀ hκ hκ₁ hI k l m i j q hi
  let : IsProbabilityMeasure I.P := hI.1
  let : SecondCountableTopology (Y →L[ℝ] Y) :=
    (Module.finBasis ℝ (Y →L[ℝ] Y)).equivFunL.toHomeomorph.secondCountableTopology
  let : CompleteSpace Y₂ := FiniteDimensional.complete ℝ Y₂
  let Pₛ := Ioc 0 I.T ×ˢ (univ : Set Torus2)
  let ν := (volume : Measure Point).restrict Pₛ
  let K := yKernel I.p' I.p
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 I.T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure ν := by
    dsimp only [ν, Pₛ]
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    infer_instance
  obtain ⟨U, _, hU, _, hUp, _, hUe⟩ := hSource I hT₀ hκ hκ₁ hI m q k
  obtain ⟨_, L, _, hL, hLe⟩ := exists_joint_cutoffDerivativeLinearBand I hχ hT₀ hκ hκ₁ hI m j l
  let D : Set (Point × Point) := {w | 0 < w.2.1 ∧ w.2.1 < w.1.1 ∧ w.1.1 ≤ I.T}
  let A (z a : Point) := schauderTerminalRow (yAct S) I.B K χ I.T (d i) [some k]
    z.1 z.2 a.1 a.2
  let R (w : Point × Point) := D.indicator (Function.uncurry A) w
  let F (z : Point) (w : Point × Ω) := R (z, w.1) (U w) ⊗ₜ[ℝ] L (z, w.2)
  let E (z : Point) := ∫ η, (∫ a : Point, F z (a, η)) ∂I.P
  have hRm : StronglyMeasurable R :=
    last_joint_windowRow _ (continuous_paraCutoffDuhamelRow I hχ hI i k)
  have hEval : Continuous (fun w : (Y →L[ℝ] Y) × Y => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  have hF : StronglyMeasurable (Function.uncurry F) := by
    exact (TensorProduct.mk ℝ Y Y).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      ((hEval.comp_stronglyMeasurable ((hRm.comp_measurable
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hU.comp_measurable measurable_snd))).prodMk (hL.comp_measurable
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have hE : StronglyMeasurable E := last_strong_twice_integral (ν := volume) (P := I.P) F hF
  refine ⟨E, hE, ?_⟩
  intro t ht x H
  let z : Point := (t, x)
  let J := Ioo 0 t ×ˢ (univ : Set Torus2)
  let μ := (volume : Measure Point).restrict J
  let : IsFiniteMeasure μ := last_integrableSourceSlab t
  have hJ : MeasurableSet J := measurableSet_Ioo.prod MeasurableSet.univ
  have hSub : J ⊆ Pₛ := fun a ha => ⟨⟨ha.1.1, ha.1.2.le.trans ht.2⟩, ha.2⟩
  have hμν : μ ≤ ν := Measure.restrict_mono hSub le_rfl
  have hR (a : Point) : R (z, a) = J.indicator (A z) a := by
    have he : (z, a) ∈ D ↔ a ∈ J :=
      ⟨fun h => ⟨⟨h.1, h.2.1⟩, mem_univ _⟩, fun h => ⟨h.1.1, h.1.2, ht.2⟩⟩
    by_cases ha : a ∈ J <;> simp [R, indicator_of_mem, indicator_of_notMem, ha, he]
  have hT := hI.2.2.1.1
  have hB := hI.2.2.2.2.1.1
  have hΛ := (hI.2.2.2.2.2.1.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨hSmooth, hRows⟩ := (hRows hT (hI.2.2.1.2.trans hT₀) hB
    hI.2.2.2.2.2.2.2.2 hi).2 I.p' hI.2.2.2.2.2.2.2.1
  have hBd := last_outsideRows_bound I hD₀ hc₀ hΛ hRows
  have hk : parabolicOrder [some k] ≤ 10 := by change 1 ≤ 10; decide
  obtain ⟨M, hM, hm⟩ := hBd [some k] hk
  have hRbd (a : Point) : ‖R (z, a)‖ ≤ M := by
    rw [hR a]
    by_cases ha : a ∈ J
    · rw [indicator_of_mem ha]
      exact hm t ht x a.1 a.2 ha.1.1 ha.1.2
    · simpa only [indicator_of_notMem ha, norm_zero] using hM
  have hLp : MemLp (fun η => L (z, η)) 6 I.P := by
    apply memLp_iff.2
    rw [eLpNorm_congr_ae (hLe.mono fun η hη => (hη z ht).2)]
    exact (hMom I hT₀ hκ hκ₁ hI m j z ht (some l)).trans_lt ENNReal.ofReal_lt_top
  have hFi : Integrable (F z) (μ.prod I.P) := last_integrableTensorRows
    (hRm.comp_measurable (measurable_const.prodMk measurable_fst)) (fun w => hRbd w.1)
    (hUp.mono_measure (Measure.prod_mono hμν le_rfl)) (hLp.comp_snd μ)
  have hEq (η : Ω) : (∫ a : Point, F z (a, η)) = ∫ a, F z (a, η) ∂μ := by
    rw [← integral_indicator hJ]
    apply congrArg (fun f : Point → Y₂ => ∫ a, f a)
    funext a
    by_cases ha : a ∈ J
    · rw [indicator_of_mem ha]
    · simp only [F, hR a, indicator_of_notMem ha, zero_apply, TensorProduct.zero_tmul]
  have he : (fun η => ∫ a, F z (a, η) ∂μ) =ᵐ[I.P] H := by
    filter_upwards [hUe, hLe] with η hη hLη
    let f := (I.D ϰ η m).ansatz.linear q
    have hf : Integrable (Function.uncurry f) (schauderCylinder I.T) := by
      rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
      exact (hη.1.integrable (by norm_num)).congr
        ((ae_restrict_mem (μ := volume) (measurableSet_Ioc.prod MeasurableSet.univ)).mono
          fun a ha => (hη.2.2 a ha).1)
    have hRow := (schauderDuhamel_words_of_uniform_rows (yAct S) I.B K hT (by positivity) hχ
      hB.2.1.1 hSmooth (fun w hw => (hBd w hw).imp fun _ h => h.2) f hf).2.2 [some k] hk t ht x
    change covD (yAct S) (I.B t) k (dyadicDuhamel K χ (d i) f t) x =
      ∫ a, A z a (f a.1 a.2) ∂μ at hRow
    dsimp only [H]
    rw [hRow, ← (hLη z ht).2, integral_tmul_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) hJ] with a ha
    simp only [F, hR a, indicator_of_mem ha, (hη.2.2 a (hSub ha)).1, A, f, z]
  refine ⟨hFi.integral_prod_right.congr he, ?_, ?_⟩
  · exact integral_congr_ae (he.mono fun η hη => (hEq η).trans hη)
  intro ξ hξ u v
  obtain ⟨ℓ, hℓ, htm⟩ := last_covariance_test_tmul u v
  change inner ℝ (u ⊗ₜ[ℝ] v) (E z) = _
  rw [← hℓ]
  change ℓ (∫ η, (∫ a : Point, F z (a, η)) ∂I.P) = _
  rw [show (fun η => ∫ a : Point, F z (a, η)) = (fun η => ∫ a, F z (a, η) ∂μ) from funext hEq,
    ← integral_integral_swap hFi, ← ℓ.integral_comp_comm hFi.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) hJ, hFi.prod_right_ae] with a ha hFa
  rw [← ℓ.integral_comp_comm hFa]
  have hTest := (integrable_and_integral_mul_paraCutoffValue_covD I hχ hT₀ hκ hκ₁ hI
    m q j l (t, ξ) ht ⟨ha.1.1, ha.1.2.le⟩ a.2 ((A z a).adjoint u) v).2
  let g (η : Ω) := inner ℝ ((A z a).adjoint u) ((I.D ϰ η m).ansatz.linear q a.1 a.2) *
    inner ℝ v (covD (yAct S) (I.B t) l ((I.D ϰ η m).ansatz.linear j t) x)
  have hAe : (fun η => ℓ (F z (a, η))) =ᵐ[I.P] g := by
    filter_upwards [hUe, hLe] with η hη hLη
    simp only [F, htm, hR a, indicator_of_mem ha, (hη.2.2 a (hSub ha)).1, (hLη z ht).2,
      ContinuousLinearMap.adjoint_inner_left, g, z]
  refine (integral_congr_ae hAe).trans ?_
  simpa only [paraCutoffMeanCovarianceEntry, paraCutoffMeanCovarianceIntegrand, hξ, A, K, z]
    using hTest

end YangMillsGlobal.Proofs.CutoffEnhancement

end
