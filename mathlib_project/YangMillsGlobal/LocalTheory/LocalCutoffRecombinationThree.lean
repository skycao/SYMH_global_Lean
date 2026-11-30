/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.LocalTheory.LocalCutoffNonlinearity
public import YangMillsGlobal.LocalTheory.LocalCutoffRecombination
public import YangMillsGlobal.Frozen.Renorm.RenormA
public import YangMillsGlobal.Frozen.Renorm.RenormPhi

import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.LocalCutoffRecombinationTwo
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.LocalTheory.WeightedSpaces

/-!
# Removing the output dyadic partition in cutoff recombination

After identifying each corrected block with the dyadic Duhamel block of the full
cutoff nonlinearity, sum in the output scale to obtain the mild identity.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal. A blockwise Duhamel identity with the full cutoff nonlinearity implies
the mild identity after summing the admissible output scales. -/
theorem cutoffMildIdentity_of_dyadic_blocks (S : YMHSetting n 𝔤 V) {T : ℝ}
    (hT : 0 < T) (hShort : T ≤ 1 / 128) {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V)
    (v : ℝ → Torus2 → V) (L : ℝ → Torus2 → Y) (W : ℕ → ℝ → Torus2 → Y) :
    let U := fun t x => L t x + blockSum T W t x
    let K := yKernel q p
    let F := cutoffNonlinearity S B CA CΦ U
    (∀ t ∈ Ioc 0 T, ∀ x, IntegrableOn (fun z : ℝ × Torus2 => K z.1 z.2 t x (F z.1 z.2))
      (Ioo 0 t ×ˢ univ)) →
    (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc 0 T, ∀ x,
      W j t x = dyadicCutoffN χ ((2 : ℝ) ^ j) t • yInr (v t x) +
        dyadicDuhamel K χ ((2 : ℝ) ^ j) F t x) →
    CutoffMildIdentity S T B CA CΦ q p v L U := by
  intro U K F hInt hBlock t ht x
  have hD := hasSum_dyadicDuhamel_ge_lowDyadicScale K hχ hT hShort ht (hInt t ht x)
  have hInit : HasSum
      (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} =>
        dyadicCutoffN χ ((2 : ℝ) ^ (j : ℕ)) t) 1 :=
    hasSum_subtype_iff_indicator.mpr
      (hasSum_indicator_chi_sq_ge_lowScale hχ.2.2.1 hχ.2.2.2 hT hShort
        (isGreatest_lowDyadicScale hT hShort) ht)
  have hSum := (hInit.smul_const (yInr (𝔤 := 𝔤) (v t x))).add hD
  refine ⟨hInt t ht x, ?_⟩
  change L t x + blockSum T W t x - L t x = _
  rw [add_sub_cancel_left]
  have heq (j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}) :
      dyadicCutoffN χ ((2 : ℝ) ^ (j : ℕ)) t • yInr (v t x) +
        dyadicDuhamel K χ ((2 : ℝ) ^ (j : ℕ)) F t x = W j t x :=
    (hBlock j j.property t ht x).symm
  simpa only [one_smul, blockSum, heq] using hSum.tsum_eq

private theorem cutoff_quadratic_integrability (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T C₀ ϰ M : ℝ}
    {q : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V}
    (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    (hloss : lossFactor S C₀ ϰ T B < ⊤) (L : ℝ → Torus2 → Y)
    (hLc₀ : ContinuousOn (Function.uncurry L) (Ioc 0 T ×ˢ univ))
    (hLder : ∀ i : Fin 2, ContinuousOn
      (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i (L z.1) z.2) (Ioc 0 T ×ˢ univ))
    (hM : 0 ≤ M) (hbL : ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      ‖L t x‖ ≤ M * t ^ (-(1 / 16 : ℝ)) ∧
        ∀ i : Fin 2, ‖covD (yAct S) (B t) i (L t) x‖ ≤ M * t ^ (-(11 / 16 : ℝ))) :
    ∀ t ∈ Ioc 0 T, ∀ x, IntegrableOn (fun z : ℝ × Torus2 => yKernel q p z.1 z.2 t x
      (remainderPairProduct S B (fun _ => L) 0 0 z.1 z.2)) (Ioo 0 t ×ˢ univ) := by
  let FQ := remainderPairProduct S B (fun _ => L) 0 0
  let P := (cutoffDerivativeBilin S).toContinuousBilinearMap
  have hQeq (s : ℝ) (hs : s ∈ Ioc 0 T) (y : Torus2) :
      FQ s y = P (L s y) (fun i => covD (yAct S) (B s) i (L s) y) :=
    (cutoffDerivativeBilin_eq_pair S B (fun _ => L) (fun _ => L) 0 0 hs y).symm
  have hQc : ContinuousOn (Function.uncurry FQ) (Ioc 0 T ×ˢ univ) :=
    ((P.continuous.comp_continuousOn hLc₀).clm_apply (continuousOn_pi.mpr hLder)).congr
      (fun z hz => hQeq z.1 hz.1 z.2)
  have hQb (s : ℝ) (hs : s ∈ Ioc 0 T) (y : Torus2) :
      ‖FQ s y‖ ≤ (‖P‖ * M * M) * s ^ (-(3 / 4 : ℝ)) := by
    rw [hQeq s hs y]
    obtain ⟨hv, hd⟩ := hbL s hs y
    have hd' := (pi_norm_le_iff_of_nonneg
      (mul_nonneg hM (Real.rpow_nonneg hs.1.le (-(11 / 16 : ℝ))))).2 hd
    calc
      _ ≤ ‖P‖ * ‖L s y‖ * ‖fun i => covD (yAct S) (B s) i (L s) y‖ := P.le_opNorm₂ _ _
      _ ≤ ‖P‖ * (M * s ^ (-(1 / 16 : ℝ))) * (M * s ^ (-(11 / 16 : ℝ))) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) hd'
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg hM (Real.rpow_nonneg hs.1.le _)))
      _ = (‖P‖ * M * M) * (s ^ (-(1 / 16 : ℝ)) * s ^ (-(11 / 16 : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add hs.1]; norm_num
  intro t ht x
  exact cutoff_yKernel_integrableOn_of_rpow_bound S hC₀ hB hq hp hloss ht x
    (by norm_num) hQc hQb

/-- Internal. Analytic facts derived simultaneously from the fixed-point hypotheses. -/
structure CutoffFixedPointAnalysis (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T : ℝ) (K : OperatorKernel Y) (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V)
    (g W Wd Ws : ℕ → ℝ → Torus2 → Y) (L U : ℝ → Torus2 → Y) : Prop where
  jet : ∃ J : C(Ioc (0 : ℝ) T, torusC1Submodule Y),
    ∀ (t : Ioc (0 : ℝ) T) x, (J t).1.1 x = U t x
  envelope : ∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x,
    ‖cutoffNonlinearity S B CA CΦ U t x‖ ≤ M * t ^ (-(3 / 4 : ℝ))
  integrable : ∀ t ∈ Ioc 0 T, ∀ x, IntegrableOn
    (fun z : ℝ × Torus2 => K z.1 z.2 t x (cutoffNonlinearity S B CA CΦ U z.1 z.2))
    (Ioo 0 t ×ˢ univ)
  linearSeries : CutoffBlockSeries S B T g L
  remainderSeries : CutoffBlockSeries S B T W (blockSum T W)
  detSeries : CutoffBlockSeries S B T Wd (blockSum T Wd)
  linearSlice : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → schauderSliceC1 T (g j)
  remainderSlice : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → schauderSliceC1 T (W j)
  linearDiff : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc 0 T, ∀ (x : Torus2) (i : Fin 2),
    DifferentiableAt ℝ (fun r : ℝ => g j t (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0
  diff : ∀ G ∈ [L, blockSum T W, blockSum T Wd, U], ∀ t ∈ Ioc 0 T, ∀ (x : Torus2) (i : Fin 2),
    DifferentiableAt ℝ (fun r : ℝ => G t (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0
  integrableQuadraticDet : ∀ t ∈ Ioc 0 T, ∀ x,
    IntegrableOn (fun z : ℝ × Torus2 => K z.1 z.2 t x
      (remainderPairProduct S B (fun _ => L) 0 0 z.1 z.2)) (Ioo 0 t ×ˢ univ) ∧
    IntegrableOn (fun z : ℝ × Torus2 => K z.1 z.2 t x
      (cutoffNonlinearity S B 0 0 (blockSum T Wd) z.1 z.2)) (Ioo 0 t ×ˢ univ)
  pairMajorant : ∃ a : ℕ × ℕ → ℝ, Summable a ∧ (∀ j, 0 ≤ a j) ∧
    ∀ j : AdmissiblePairs T, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      ‖highHighPairForcing S B g Ws j.1.1 j.1.2 t x‖ ≤ a j * t ^ (-(3 / 4 : ℝ)) ∧
      ‖totalDerivativePairForcing S B g W j.1.1 j.1.2 t x‖ ≤ a j * t ^ (-(3 / 4 : ℝ)) ∧
      ‖stochasticLowPairForcing S B g W j.1.1 j.1.2 t x‖ ≤ a j * t ^ (-(3 / 4 : ℝ)) ∧
      ‖nonresonantPairForcing S B g W j.1.1 j.1.2 t x‖ ≤ a j * t ^ (-(3 / 4 : ℝ)) ∧
      ‖remainderPairForcing S B W Wd j.1.1 j.1.2 t x‖ ≤ a j * t ^ (-(3 / 4 : ℝ))

/-- Internal. Specialize the block estimates, raw forcing majorants and cutoff
nonlinearity envelope to the enhanced data of a fixed point. -/
theorem cutoff_fixedPoint_analysis (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T ϰ C₀ C c : ℝ} {χ ρ : ℝ → ℝ}
    (hϰ : 0 < ϰ) (hsmall : ϰ < 1 / 64) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hχ : χ ∈ dyadicCutoffClass) (hC : 0 < C) (hc : 0 < c)
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hloss : lossFactor S C₀ ϰ T B < ⊤)
    (q p' : OperatorKernel (OneFormVal 𝔤)) (p : OperatorKernel V) (m : ℕ)
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    (hrows : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      localizedRowBounds (yAct S) B (yKernel q p) χ T ((2 : ℝ) ^ j) (lossFactor S C₀ ϰ T B) 0 C c)
    (input : EnhancedAnsatz 𝔤 V) (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
    (hd : ℕ → ℝ → Torus2 → V) (u : LocalUnknowns 𝔤 V) {R : ℝ≥0∞}
    (hLc : VanishesEarly T (1 / 16) input.linearConn)
    (hLh : VanishesEarly T (1 / 16) input.linearHiggs)
    (hdet : detBlockSize S B T ϰ Sd hd < ⊤)
    (hR : R < ⊤) (hu : u ∈ localBall S B T ϰ R (1 / 16))
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V) :
    let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
    let g := D.ansatz.linear
    let L := linSum T (m + 1) g
    let W := localW Sd hd D u
    let Wd := localDetY Sd hd
    let Ws := localDetSmoothY Sd hd u
    let U := fun t x => L t x + blockSum T W t x
    enhancedDataSize S B ϰ T D < ⊤ →
    localMap S B T ϰ χ q p ρ m D Sd hd u = u →
    (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc 0 T, ∀ x,
      localRemY D LocalUnknowns.zero j t x = dyadicDuhamel (yKernel q p) χ ((2 : ℝ) ^ j)
        (remainderPairProduct S B (fun _ => L) 0 0) t x) →
    CutoffFixedPointAnalysis S B T (yKernel q p) CA CΦ g W Wd Ws L U := by
  intro D g L W Wd Ws U hD hfix hQ
  let κ := kappaOf ϰ
  let sol := solNorm (yAct S) B T
  have hκ : 0 < κ := pow_pos hϰ _
  have hCpos : 0 ≤ C₀ := (by positivity : 0 ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖).trans hC₀
  have hEarly := cutoff_linear_vanishesEarly S B ϰ T (yKernel p' p) χ ρ m input hLc hLh
  obtain ⟨hg, hnorm⟩ := cutoff_fixedPoint_block_norms S hϰ hsmall hT hT₁ hχ hC hc hB
    q p m (isPositiveGapSmooth_yKernel hq.1 hp.1) (one_le_lossFactor S hCpos ϰ T B) hloss
    hrows D Sd hd u hEarly hD hdet hR hu hfix hQ
  have hW := hnorm W (by simp [W])
  have hWd := hnorm Wd (by simp [Wd])
  have hWs := hnorm Ws (by simp [Ws])
  have hCap (j : ℕ) (hj : m + 1 < j) : g j = 0 :=
    cutoff_linear_zero_above S B ϰ T (yKernel p' p) χ ρ m input hj
  obtain ⟨ag, hags, hag₀, hgb⟩ := cutoff_linear_block_majorant S B (m + 1) g hCap hg
  obtain ⟨aw, haws, haw₀, hwb⟩ := cutoff_block_majorant_of_solNorm S B hκ W hW.1 hW.2
  obtain ⟨ad, hads, had₀, hdb⟩ := cutoff_block_majorant_of_solNorm S B hκ Wd hWd.1 hWd.2
  obtain ⟨as, hass, has₀, hsb⟩ := cutoff_block_majorant_of_solNorm S B hκ Ws hWs.1 hWs.2
  let a (j : ℕ) := ag j + aw j + ad j + as j
  have ha : Summable a := ((hags.add haws).add hads).add hass
  have ha₀ (j : ℕ) : 0 ≤ a j := add_nonneg
    (add_nonneg (add_nonneg (hag₀ j) (haw₀ j)) (had₀ j)) (has₀ j)
  have hpv : (-1 / 8 : ℝ) / 2 = -(1 / 16 : ℝ) := by norm_num
  have hpd : (-11 / 8 : ℝ) / 2 = -(11 / 16 : ℝ) := by norm_num
  simp only [hpv, hpd] at hwb hdb hsb
  have hCoeff (Z : ℕ → ℝ → Torus2 → Y) (hZ : Z ∈ [g, W, Wd, Ws])
      (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      ‖Z j t x‖ ≤ a j * t ^ (-(1 / 16 : ℝ)) ∧
        (∑ i : Fin 2, ‖covD (yAct S) (B t) i (Z j t) x‖) ≤ a j * t ^ (-(11 / 16 : ℝ)) := by
    have ht₁ := ht.2.trans hT₁
    have hv : 0 ≤ t ^ (-(1 / 16 : ℝ)) := Real.rpow_nonneg ht.1.le _
    have hder : 0 ≤ t ^ (-(11 / 16 : ℝ)) := Real.rpow_nonneg ht.1.le _
    have hmajor (b : ℝ)
        (h₁ : ‖Z j t x‖ ≤ b * t ^ (-(1 / 16 : ℝ)))
        (h₂ : (∑ i : Fin 2, ‖covD (yAct S) (B t) i (Z j t) x‖) ≤ b * t ^ (-(11 / 16 : ℝ)))
        (hab : b ≤ a j) :
        ‖Z j t x‖ ≤ a j * t ^ (-(1 / 16 : ℝ)) ∧
          (∑ i : Fin 2, ‖covD (yAct S) (B t) i (Z j t) x‖) ≤ a j * t ^ (-(11 / 16 : ℝ)) :=
      ⟨h₁.trans (mul_le_mul_of_nonneg_right hab hv),
        h₂.trans (mul_le_mul_of_nonneg_right hab hder)⟩
    have hone (β : ℝ) (hβ : β ≤ 0) : 1 ≤ t ^ β := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ hβ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
    rcases hZ with rfl | rfl | rfl | rfl
    · refine hmajor (ag j) ?_ ?_ (by dsimp [a]; linarith [haw₀ j, had₀ j, has₀ j])
      · exact (hgb j hj t ht x).1.trans
          (le_mul_of_one_le_right (hag₀ j) (hone _ (by norm_num)))
      · exact (hgb j hj t ht x).2.trans
          (le_mul_of_one_le_right (hag₀ j) (hone _ (by norm_num)))
    · exact hmajor _ (hwb j hj t ht x).1 (hwb j hj t ht x).2
        (by dsimp [a]; linarith [hag₀ j, had₀ j, has₀ j])
    · exact hmajor _ (hdb j hj t ht x).1 (hdb j hj t ht x).2
        (by dsimp [a]; linarith [hag₀ j, haw₀ j, has₀ j])
    · exact hmajor _ (hsb j hj t ht x).1 (hsb j hj t ht x).2
        (by dsimp [a]; linarith [hag₀ j, haw₀ j, had₀ j])
  have hPar (Z : ℕ → ℝ → Torus2 → Y) {α η : ℝ} (hZ : sol α η Z < ⊤)
      (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) : IsParabolicC10On (yAct S) B T (Z j) :=
    isParabolicC10On_of_solBlockNorm_ne_top
      (((solNorm_le_iff α η Z).1 le_rfl j hj).trans_lt hZ).ne
  have hSlice (Z : ℕ → ℝ → Torus2 → Y) {α η : ℝ} (hZ : sol α η Z < ⊤)
      (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) : schauderSliceC1 T (Z j) :=
    schauderSliceC1_of_parabolic S B hB (Z j) (hPar Z hZ j hj)
  have hPair := cutoff_rawPairForcing_summable_majorant S B g W Wd Ws a ha ha₀
    (hSlice g hg) (hSlice W hW.1) hCoeff
  obtain ⟨M, hM, hb⟩ := cutoff_recombined_firstJet_majorant S hB (m + 1) g W hκ
    hg hW.1 hW.2 a ha ha₀ (fun Z hZ => hCoeff Z (by simp at hZ ⊢; tauto))
  obtain ⟨Md, hMd, hbd⟩ := cutoff_recombined_firstJet_majorant S hB (m + 1) g Wd hκ
    hg hWd.1 hWd.2 a ha ha₀ (fun Z hZ => hCoeff Z (by simp at hZ ⊢; tauto))
  obtain ⟨⟨J, hJ⟩, hbU⟩ := hb U (by simp [U, L])
  obtain ⟨hU, hDer, hDiff⟩ := cutoff_firstJet_evaluation S hB (U := U) J hJ
  obtain ⟨hFc, A, hF⟩ := cutoffNonlinearity_continuousOn_and_bound S hT₁ B CA CΦ U
    hU hDer hDiff hM hbU
  let D₀ := blockSum T Wd
  let W₀ := blockSum T W
  obtain ⟨⟨JL, hJL⟩, hbL⟩ := hb L (by simp [L])
  obtain ⟨⟨JW, hJW⟩, _⟩ := hb W₀ (by simp [W₀])
  obtain ⟨⟨JD, hJD⟩, hbD⟩ := hbd D₀ (by simp [D₀])
  obtain ⟨hLc₀, hLder, hLD⟩ := cutoff_firstJet_evaluation S hB (U := L) JL hJL
  obtain ⟨_, _, hWD⟩ := cutoff_firstJet_evaluation S hB (U := W₀) JW hJW
  obtain ⟨hDc, hDder, hDD⟩ := cutoff_firstJet_evaluation S hB (U := D₀) JD hJD
  obtain ⟨hDc₀, _, hDenv⟩ := cutoffNonlinearity_continuousOn_and_bound S hT₁ B 0 0 D₀
    hDc hDder hDD hMd hbD
  have hIQ := cutoff_quadratic_integrability S hC₀ hB hq hp hloss L hLc₀ hLder hM hbL
  refine ⟨⟨J, hJ⟩, ⟨A, hF⟩, fun t ht x => ?_, cutoff_cappedBlockSeries S B _ g hCap (hPar g hg),
    cutoff_blockSeries_of_solNorm S hB hκ hW.1 hW.2,
    cutoff_blockSeries_of_solNorm S hB hκ hWd.1 hWd.2,
    hSlice g hg, hSlice W hW.1, ?_, ?_, ?_, hPair⟩
  · exact cutoff_yKernel_integrableOn_of_rpow_bound S hC₀ hB hq hp hloss ht x
      (by norm_num) hFc hF
  · intro j hj
    obtain ⟨Jg, hJg⟩ := cutoff_firstJet_of_parabolic S hB (hPar g hg j hj)
    exact (cutoff_firstJet_evaluation S hB (U := g j) Jg hJg).2.2
  · intro G hG
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with rfl | rfl | rfl | rfl
    · exact hLD
    · exact hWD
    · exact hDD
    · exact hDiff
  · intro t ht x
    exact ⟨hIQ t ht x, cutoff_yKernel_integrableOn_of_rpow_bound S hC₀ hB hq hp hloss ht x
      (by norm_num : -1 < -(3 / 4 : ℝ)) (F := cutoffNonlinearity S B 0 0 D₀) hDc₀ hDenv⟩

/-- Internal. A raw summable majorant and the per-pair guards allow the pair summation
to pass through each admissible Duhamel integral. -/
theorem cutoff_pairDuhamel_exchange (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T ϰ : ℝ} (K : OperatorKernel Y) (χ : ℝ → ℝ)
    {ι : Type*} [Countable ι] (ψ : ι → ℝ → Torus2 → Y) (a : ι → ℝ)
    (ha : Summable a) (ha₀ : ∀ j, 0 ≤ a j)
    (hbound : ∀ i s, s ∈ Ioc 0 T → ∀ y, ‖ψ i s y‖ ≤ a i * s ^ (-(3 / 4 : ℝ)))
    (hguard : localMapPairGuards S B T ϰ K χ ψ) {j : ℕ} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2)
    (hKernel : IntegrableOn (fun z : ℝ × Torus2 =>
      ‖dyadicKernel K χ ((2 : ℝ) ^ j) t x z.1 z.2‖ * z.1 ^ (-(3 / 4 : ℝ)))
      (Ioo 0 t ×ˢ univ)) :
    IntegrableOn (fun z : ℝ × Torus2 =>
      dyadicKernel K χ ((2 : ℝ) ^ j) t x z.1 z.2 (∑' i, ψ i z.1 z.2)) (Ioo 0 t ×ˢ univ) ∧
      pairDuhamel K χ ψ j t x =
        blockDuhamel K χ (fun s y => ∑' i, ψ i s y) j t x := by
  obtain ⟨hi, hs⟩ := hasSum_cutoffDyadicDuhamel_of_majorant K χ ((2 : ℝ) ^ j) ψ a
    (fun s => s ^ (-(3 / 4 : ℝ))) ha ha₀
    (fun i s hs => hbound i s ⟨hs.1, hs.2.le.trans ht.2⟩)
    (fun i => integrableOn_of_nlBlockNorm_ne_top (hguard j hj |>.1 i) t ht x) hKernel
  exact ⟨hi, hs.tsum_eq⟩

/-- Internal. The guarded fixed-point equations recover the three X projections and the
full smooth block on the positive cylinder. -/
theorem cutoff_fixedPoint_XY_eq (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {T ϰ : ℝ} {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (q : OperatorKernel (OneFormVal 𝔤)) (p : OperatorKernel V) (ρ : ℝ → ℝ) (m : ℕ)
    (D : EnhancedData 𝔤 V) (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
    (hd : ℕ → ℝ → Torus2 → V) (u : LocalUnknowns 𝔤 V)
    (hfix : localMap S B T ϰ χ q p ρ m D Sd hd u = u)
    {j : ℕ} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    let K := yKernel q p
    let W := localW Sd hd D u
    let g := D.ansatz.linear
    let θ := thetaOf ϰ
    let J := m + 1
    u.xWhite j t x = (blockDuhamel K χ (xWhiteForcing S B T θ J g W) j t x).fst ∧
    u.xBlack j t x = (blockDuhamel K χ (xBlackForcing S B T θ J g W) j t x).fst ∧
    u.xHiggs j t x = (blockDuhamel K χ (xHiggsForcing S B T θ J g W) j t x).snd ∧
    localSmoothY u j t x = localYBlocks S B T ϰ χ q p ρ m D Sd hd u j t x := by
  intro K W g θ J
  let I := lowDyadicScale T ≤ (2 : ℝ) ^ j ∧ (1 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2 < t ∧ t ≤ T
  have hw := congrArg (fun v : LocalUnknowns 𝔤 V => v.xWhite j t x) hfix
  have hb := congrArg (fun v : LocalUnknowns 𝔤 V => v.xBlack j t x) hfix
  have hh := congrArg (fun v : LocalUnknowns 𝔤 V => v.xHiggs j t x) hfix
  have hY := congrArg (fun v : LocalUnknowns 𝔤 V => localSmoothY v j t x) hfix
  change (if I then (blockDuhamel K χ (xWhiteForcing S B T θ J g W) j t x).fst else 0) =
    u.xWhite j t x at hw
  change (if I then (blockDuhamel K χ (xBlackForcing S B T θ J g W) j t x).fst else 0) =
    u.xBlack j t x at hb
  change (if I then (blockDuhamel K χ (xHiggsForcing S B T θ J g W) j t x).snd else 0) =
    u.xHiggs j t x at hh
  let V₀ := localYBlocks S B T ϰ χ q p ρ m D Sd hd u j t x
  change yInl (if I then V₀.fst else 0) + yInr (if I then V₀.snd else 0) =
    localSmoothY u j t x at hY
  by_cases h : I
  · have he : yInl V₀.fst + yInr V₀.snd = V₀ := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext (add_zero _) (zero_add _)
    exact ⟨by simpa only [ite_eq_left h] using hw.symm,
      by simpa only [ite_eq_left h] using hb.symm, by simpa only [ite_eq_left h] using hh.symm,
      by simpa only [ite_eq_left h, he, V₀] using hY.symm⟩
  · have ht' : t ≤ 1 / (16 * ((2 : ℝ) ^ j) ^ 2) := by
      rw [← div_div]
      exact le_of_not_gt fun he => h ⟨hj, he, ht.2⟩
    have hzero (F : ℝ → Torus2 → Y) :
        dyadicDuhamel (yKernel q p) χ ((2 : ℝ) ^ j) F t x = 0 :=
      dyadicDuhamel_eq_zero_of_le hχ K _ F ht' x
    have hp {ι : Type} (F : ι → ℝ → Torus2 → Y) :
        pairDuhamel (yKernel q p) χ F j t x = 0 := by
      simp only [pairDuhamel, hzero, tsum_zero]
    have hV : V₀ = 0 := by
      simp only [V₀, localYBlocks, blockDuhamel, hp, hzero, zero_add]
    rw [ite_eq_right h] at hw hb hh
    rw [ite_eq_right h, ite_eq_right h, map_zero, map_zero, zero_add] at hY
    refine ⟨hw.symm.trans ?_, hb.symm.trans ?_, hh.symm.trans ?_, hY.symm.trans hV.symm⟩
    · exact (congrArg WithLp.fst (hzero _)).symm
    · exact (congrArg WithLp.fst (hzero _)).symm
    · exact (congrArg WithLp.snd (hzero _)).symm

local notation "Forcing" => ℝ → Torus2 → Y

private theorem cutoff_pairProducts_tsum (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T : ℝ} (g W : ℕ → ℝ → Torus2 → Y)
    {L V₀ : Forcing} (hL : CutoffBlockSeries S B T g L) (hW : CutoffBlockSeries S B T W V₀)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    Summable (fun r : AdmissiblePairs T =>
      ‖nonresonantPairForcing S B g W r.1.1 r.1.2 t x‖) ∧
    HasSum (fun r : AdmissiblePairs T => nonresonantPairForcing S B g W r.1.1 r.1.2 t x)
      (cutoffDerivativeBilin S (L t x) (fun i => covD (yAct S) (B t) i (V₀ t) x)) := by
  let Scale := {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}
  let P := (cutoffDerivativeBilin S).toContinuousBilinearMap
  let e : Scale × Scale ≃ AdmissiblePairs T :=
    { toFun := fun r => ⟨(r.1, r.2), r.1.property, r.2.property⟩
      invFun := fun r => (⟨r.1.1, r.2.1⟩, ⟨r.1.2, r.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨hL₁, _, hL₂, _⟩ := hL t ht x
  obtain ⟨_, hW₁, _, hW₂⟩ := hW t ht x
  obtain ⟨h₁, h₂⟩ := cutoff_bilinear_hasSum_prod P hL₁ hW₁
  rw [hL₂.tsum_eq, hW₂.tsum_eq] at h₂
  have he (r : Scale × Scale) :
      P (g r.1 t x) (fun i => covD (yAct S) (B t) i (W r.2 t) x) =
        nonresonantPairForcing S B g W (e r).1.1 (e r).1.2 t x :=
    cutoffDerivativeBilin_eq_pair S B g W _ _ ht x
  exact ⟨e.summable_iff.mp (h₁.congr fun r => congrArg norm (he r)),
    e.hasSum_iff.mp (h₂.congr_fun fun r => (he r).symm)⟩

/-- Internal. The linear quadratic contribution and the derivative rows give the full
bilinear nonlinearity, after restoring the deterministic pair term. -/
theorem cutoff_derivativeRows_recombine (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T θ : ℝ}
    (hT : 0 < T) (hShort : T ≤ 1 / 128) (hθ : 0 < θ) (J : ℕ)
    (g W Wd : ℕ → ℝ → Torus2 → Y) (hcap : ∀ j, J < j → g j = 0)
    (hg : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → schauderSliceC1 T (g j))
    (hW : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → schauderSliceC1 T (W j))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    let L := linSum T J g
    let W₀ := blockSum T W
    let D₀ := blockSum T Wd
    let U := fun s y => L s y + W₀ s y
    CutoffBlockSeries S B T g L → CutoffBlockSeries S B T W W₀ → CutoffBlockSeries S B T Wd D₀ →
    (∀ i : Fin 2, DifferentiableAt ℝ
      (fun r : ℝ => L t (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0) →
    (∀ i : Fin 2, DifferentiableAt ℝ
      (fun r : ℝ => W₀ t (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0) →
    remainderPairProduct S B (fun _ => U) 0 0 t x =
      remainderPairProduct S B (fun _ => L) 0 0 t x +
      remainderPairProduct S B (fun _ => D₀) 0 0 t x +
      (xWhiteForcing S B T θ J g W t x + xBlackForcing S B T θ J g W t x +
        xHiggsForcing S B T θ J g W t x) +
      (∑' k : ResonantPairs T θ, (highHighPairForcing S B g W k.1.1 k.1.2 t x +
        totalDerivativePairForcing S B g W k.1.1 k.1.2 t x)) +
      (∑' k : LowHighPairs T θ, stochasticLowPairForcing S B g W k.1.1 k.1.2 t x) +
      (∑' k : NonresonantPairs T θ, nonresonantPairForcing S B g W k.1.1 k.1.2 t x) +
      (∑' k : AdmissiblePairs T, remainderPairForcing S B W Wd k.1.1 k.1.2 t x) := by
  intro L W₀ D₀ U hL hW₀ hD₀ hDL hDW
  let P := cutoffDerivativeBilin S
  let d (F : Forcing) (i : Fin 2) := covD (yAct S) (B t) i (F t) x
  have he (F : Forcing) : remainderPairProduct S B (fun _ => F) 0 0 t x = P (F t x) (d F) :=
    (cutoffDerivativeBilin_eq_pair S B (fun _ => F) (fun _ => F) 0 0 ht x).symm
  have hd : d U = d L + d W₀ := by
    funext i
    change covD (yAct S) (B t) i (U t) x = _ + _
    dsimp only [U, d, covD, torusPartial]
    have h : deriv (fun r : ℝ => L t (x + Pi.single i (r : AddCircle (2 * Real.pi))) +
        W₀ t (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0 = _ :=
      deriv_add (hDL i) (hDW i)
    rw [h, map_add]
    abel
  obtain ⟨hGD, hGD'⟩ := cutoff_pairProducts_tsum S B g W hL hW₀ ht x
  obtain ⟨hWG, hWG'⟩ := cutoff_pairProducts_tsum S B W g hW₀ hL ht x
  obtain ⟨_, hWW⟩ := cutoff_pairProducts_tsum S B W W hW₀ hW₀ ht x
  obtain ⟨_, hDD⟩ := cutoff_pairProducts_tsum S B Wd Wd hD₀ hD₀ ht x
  let e : AdmissiblePairs T ≃ AdmissiblePairs T :=
    { toFun := fun r => ⟨(r.1.2, r.1.1), r.2.2, r.2.1⟩
      invFun := fun r => ⟨(r.1.2, r.1.1), r.2.2, r.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hLow (r : AdmissiblePairs T) : stochasticLowPairForcing S B g W r.1.1 r.1.2 t x =
      nonresonantPairForcing S B W g (e r).1.1 (e r).1.2 t x := rfl
  have hLowS : Summable (fun r : AdmissiblePairs T =>
      ‖stochasticLowPairForcing S B g W r.1.1 r.1.2 t x‖) :=
    (e.summable_iff.mpr hWG).congr fun r => (congrArg norm (hLow r)).symm
  have hLowE := (e.hasSum_iff.mpr hWG').congr_fun hLow
  have hR := cutoff_mixedRows_recombine S B hT hShort hθ g W hg hW ht x hLowS hGD
  have hRem : (∑' k : AdmissiblePairs T, remainderPairForcing S B W Wd k.1.1 k.1.2 t x) =
      P (W₀ t x) (d W₀) - P (D₀ t x) (d D₀) :=
    (hWW.sub hDD).tsum_eq
  rw [hLowE.tsum_eq, hGD'.tsum_eq, ← cutoff_xRows_recombine S B hθ.le J g W hcap t x] at hR
  rw [he, he, he, hRem, hd]
  change P (L t x + W₀ t x) (d L + d W₀) = _
  simp only [map_add, LinearMap.add_apply]
  change P (W₀ t x) (d L) + P (L t x) (d W₀) = _ at hR
  calc
    _ = (P (W₀ t x) (d L) + P (L t x) (d W₀)) +
        (P (L t x) (d L) + P (W₀ t x) (d W₀)) := by abel
    _ = _ := by rw [hR]; abel

/-- Internal. The smooth local-map terms before applying the output Duhamel integral.
Each post-Duhamel pair series in the map is represented here by its raw forcing sum. -/
@[expose] noncomputable def cutoffMapYRows (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (K : OperatorKernel Y) (χ ρ : ℝ → ℝ)
    (m : ℕ) (D : EnhancedData 𝔤 V) (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
    (hd : ℕ → ℝ → Torus2 → V) (u : LocalUnknowns 𝔤 V) : List Forcing :=
  let θ := thetaOf ϰ
  let ε := ((2 : ℝ) ^ m)⁻¹
  let σ := sigmaSq ρ ε
  let b := σ + cRho ρ ε
  let g := D.ansatz.linear
  let W := localW Sd hd D u
  let Wd := localDetY Sd hd
  let Ws := localDetSmoothY Sd hd u
  let U := fun t x => linSum T (m + 1) g t x + blockSum T W t x
  [dataRowForcing D,
    paraRowOne S B T θ (m + 1) g W K χ b,
    paraRowTwo S B T θ (m + 1) g W K χ b,
    paraRowThree S B T θ (m + 1) g W K χ b,
    paraRowFour S B T θ (m + 1) g W K χ,
    (fun t x => ∑' r : ResonantPairs T θ, highHighPairForcing S B g Ws r.1.1 r.1.2 t x),
    (fun t x => ∑' r : ResonantPairs T θ, totalDerivativePairForcing S B g W r.1.1 r.1.2 t x),
    (fun t x => ∑' r : LowHighPairs T θ, stochasticLowPairForcing S B g W r.1.1 r.1.2 t x),
    (fun t x => ∑' r : NonresonantPairs T θ, nonresonantPairForcing S B g W r.1.1 r.1.2 t x),
    (fun t x => ∑' r : AdmissiblePairs T, remainderPairForcing S B W Wd r.1.1 r.1.2 t x),
    powerRowForcing S σ U (blockSum T Wd),
    countertermRowForcing S U]

private theorem cutoff_integrableOn_of_nlNorm_ne_top
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤} {T α ν : ℝ}
    {K : OperatorKernel Y} {χ : ℝ → ℝ} {F : Forcing}
    (h : nlNorm (yAct S) B K χ T α ν F ≠ ⊤)
    {j : ℕ} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ ((2 : ℝ) ^ j) t x z.1 z.2 (F z.1 z.2))
      (Ioo 0 t ×ˢ univ) :=
  integrableOn_of_nlBlockNorm_ne_top
    (((nlNorm_le_iff K χ α ν F).1 le_rfl j hj).trans_lt h.lt_top).ne t ht x

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem cutoff_dyadicDuhamel_list (K : OperatorKernel Y) (χ : ℝ → ℝ) (N t : ℝ)
    (x : Torus2) (rows : List Forcing)
    (h : ∀ F ∈ rows, IntegrableOn
      (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (F z.1 z.2)) (Ioo 0 t ×ˢ univ)) :
    IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (rows.sum z.1 z.2))
        (Ioo 0 t ×ˢ univ) ∧
      dyadicDuhamel K χ N rows.sum t x = (rows.map fun F => dyadicDuhamel K χ N F t x).sum := by
  induction rows with
  | nil => simp [dyadicDuhamel]
  | cons F rows ih =>
    obtain ⟨hrows, hsum⟩ := ih fun G hG => h G (List.mem_cons_of_mem _ hG)
    have hF := h F List.mem_cons_self
    refine ⟨?_, ?_⟩
    · rw [List.sum_cons]
      have he : (fun z : ℝ × Torus2 =>
            dyadicKernel K χ N t x z.1 z.2 ((F + rows.sum) z.1 z.2)) =
          (fun z => dyadicKernel K χ N t x z.1 z.2 (F z.1 z.2)) +
            (fun z => dyadicKernel K χ N t x z.1 z.2 (rows.sum z.1 z.2)) := by
        funext z
        exact map_add _ _ _
      exact he.symm ▸ hF.add hrows
    · rw [List.sum_cons, dyadicDuhamel_add K χ N hF hrows, List.map_cons, List.sum_cons, hsum]

/-- Internal. The guarded smooth block is the Duhamel integral of the sum of its raw
forcing rows. The summable pair majorant justifies all five exchanges. -/
theorem cutoff_localYBlocks_eq_dyadic (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T ϰ : ℝ} (χ : ℝ → ℝ)
    (q : OperatorKernel (OneFormVal 𝔤)) (p : OperatorKernel V) (ρ : ℝ → ℝ) (m : ℕ)
    (D : EnhancedData 𝔤 V) (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
    (hd : ℕ → ℝ → Torus2 → V) (u : LocalUnknowns 𝔤 V)
    (hguard : localMapGuards S B T ϰ χ q p ρ m D Sd hd u)
    {j : ℕ} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    let K := yKernel q p
    let g := D.ansatz.linear
    let W := localW Sd hd D u
    let Wd := localDetY Sd hd
    let Ws := localDetSmoothY Sd hd u
    let F := (cutoffMapYRows S B T ϰ K χ ρ m D Sd hd u).sum
    IntegrableOn (fun z : ℝ × Torus2 =>
      ‖dyadicKernel K χ ((2 : ℝ) ^ j) t x z.1 z.2‖ * z.1 ^ (-(3 / 4 : ℝ))) (Ioo 0 t ×ˢ univ) →
    (∃ a : ℕ × ℕ → ℝ, Summable a ∧ (∀ k, 0 ≤ a k) ∧
      ∀ k : AdmissiblePairs T, ∀ s ∈ Ioc 0 T, ∀ y : Torus2,
        ‖highHighPairForcing S B g Ws k.1.1 k.1.2 s y‖ ≤ a k * s ^ (-(3 / 4 : ℝ)) ∧
        ‖totalDerivativePairForcing S B g W k.1.1 k.1.2 s y‖ ≤ a k * s ^ (-(3 / 4 : ℝ)) ∧
        ‖stochasticLowPairForcing S B g W k.1.1 k.1.2 s y‖ ≤ a k * s ^ (-(3 / 4 : ℝ)) ∧
        ‖nonresonantPairForcing S B g W k.1.1 k.1.2 s y‖ ≤ a k * s ^ (-(3 / 4 : ℝ)) ∧
        ‖remainderPairForcing S B W Wd k.1.1 k.1.2 s y‖ ≤ a k * s ^ (-(3 / 4 : ℝ))) →
    IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ ((2 : ℝ) ^ j) t x z.1 z.2 (F z.1 z.2))
        (Ioo 0 t ×ˢ univ) ∧
      localYBlocks S B T ϰ χ q p ρ m D Sd hd u j t x = blockDuhamel K χ F j t x := by
  intro K g W Wd Ws F hweight ⟨a, ha, ha₀, hbound⟩
  rcases hguard with
    ⟨_, _, _, hdata, hOne, hTwo, hThree, hFour, hPow, hCT, hHH, hTD, hLow, hNon, hRem, _⟩
  let θ := thetaOf ϰ
  have hPair {ι : Type} [Countable ι] (idx : ι → AdmissiblePairs T)
      (hi : Function.Injective (fun k => (idx k).1)) (ψ : ι → Forcing)
      (hψ : localMapPairGuards S B T ϰ K χ ψ)
      (hb : ∀ k s, s ∈ Ioc 0 T → ∀ y : Torus2, ‖ψ k s y‖ ≤ a (idx k) * s ^ (-(3 / 4 : ℝ))) :=
    cutoff_pairDuhamel_exchange S B K χ ψ (fun k => a (idx k)) (ha.comp_injective hi)
      (fun k => ha₀ (idx k)) hb hψ hj ht x hweight
  obtain ⟨iHH, eHH⟩ := hPair
    (fun k : ResonantPairs T θ => ⟨k.1, k.2.1, k.2.2.1⟩) Subtype.val_injective _ hHH
    (fun k s hs y => (hbound ⟨k.1, k.2.1, k.2.2.1⟩ s hs y).1)
  obtain ⟨iTD, eTD⟩ := hPair
    (fun k : ResonantPairs T θ => ⟨k.1, k.2.1, k.2.2.1⟩) Subtype.val_injective _ hTD
    (fun k s hs y => (hbound ⟨k.1, k.2.1, k.2.2.1⟩ s hs y).2.1)
  obtain ⟨iLow, eLow⟩ := hPair
    (fun k : LowHighPairs T θ => ⟨k.1, k.2.1, k.2.2.1⟩) Subtype.val_injective _ hLow
    (fun k s hs y => (hbound ⟨k.1, k.2.1, k.2.2.1⟩ s hs y).2.2.1)
  obtain ⟨iNon, eNon⟩ := hPair
    (fun k : NonresonantPairs T θ => ⟨k.1, k.2.1, k.2.2.1⟩) Subtype.val_injective _ hNon
    (fun k s hs y => (hbound ⟨k.1, k.2.1, k.2.2.1⟩ s hs y).2.2.2.1)
  obtain ⟨iRem, eRem⟩ := hPair (fun k : AdmissiblePairs T => k) Subtype.val_injective _ hRem
    (fun k s hs y => (hbound k s hs y).2.2.2.2)
  have hRows : ∀ G ∈ cutoffMapYRows S B T ϰ K χ ρ m D Sd hd u, IntegrableOn
      (fun z : ℝ × Torus2 => dyadicKernel K χ ((2 : ℝ) ^ j) t x z.1 z.2 (G z.1 z.2))
      (Ioo 0 t ×ˢ univ) := by
    intro G hG
    simp only [cutoffMapYRows, List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cutoff_integrableOn_of_nlNorm_ne_top S hdata hj ht x
    · exact cutoff_integrableOn_of_nlNorm_ne_top S hOne hj ht x
    · exact cutoff_integrableOn_of_nlNorm_ne_top S hTwo hj ht x
    · exact cutoff_integrableOn_of_nlNorm_ne_top S hThree hj ht x
    · exact cutoff_integrableOn_of_nlNorm_ne_top S hFour hj ht x
    · exact iHH
    · exact iTD
    · exact iLow
    · exact iNon
    · exact iRem
    · exact cutoff_integrableOn_of_nlNorm_ne_top S hPow hj ht x
    · exact cutoff_integrableOn_of_nlNorm_ne_top S hCT hj ht x
  obtain ⟨hI, hE⟩ := cutoff_dyadicDuhamel_list K χ ((2 : ℝ) ^ j) t x _ hRows
  refine ⟨hI, ?_⟩
  change _ = dyadicDuhamel K χ ((2 : ℝ) ^ j) F t x
  rw [hE]
  simp only [K] at eHH eTD eLow eNon eRem
  simp only [localYBlocks, eHH, eTD, eLow, eNon, eRem, K, cutoffMapYRows,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    blockDuhamel, add_zero]
  abel

/-- Internal. The raw local-map rows, the linear quadratic forcing, and the deterministic
forcing sum pointwise to the cutoff nonlinearity. -/
theorem cutoff_pointwiseRows_eq (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T ϰ : ℝ}
    (hT : 0 < T) (hShort : T ≤ 1 / 128) (hθ : 0 < thetaOf ϰ) (hθ' : thetaOf ϰ ≤ 1 / 2)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (ρ : ℝ → ℝ) (m : ℕ)
    (K₀ : OperatorKernel Y) (q : OperatorKernel (OneFormVal 𝔤)) (p : OperatorKernel V)
    (input : EnhancedAnsatz 𝔤 V) (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
    (hd : ℕ → ℝ → Torus2 → V) (u : LocalUnknowns 𝔤 V)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    let K := yKernel q p
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let g := D.ansatz.linear
    let L := linSum T (m + 1) g
    let W := localW Sd hd D u
    let Wd := localDetY Sd hd
    let W₀ := blockSum T W
    let D₀ := blockSum T Wd
    let U := fun s y => L s y + W₀ s y
    let ε := ((2 : ℝ) ^ m)⁻¹
    localMap S B T ϰ χ q p ρ m D Sd hd u = u →
    CutoffBlockSeries S B T g L → CutoffBlockSeries S B T W W₀ → CutoffBlockSeries S B T Wd D₀ →
    (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → schauderSliceC1 T (g j)) →
    (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → schauderSliceC1 T (W j)) →
    (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ i : Fin 2, DifferentiableAt ℝ
      (fun r : ℝ => g j t (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0) →
    (∀ F ∈ [L, W₀, D₀, U], ∀ i : Fin 2, DifferentiableAt ℝ
      (fun r : ℝ => F t (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0) →
    Summable (fun r : ResonantPairs T (thetaOf ϰ) =>
      totalDerivativePairForcing S B g W r.1.1 r.1.2 t x) →
    cutoffNonlinearity S B (renormA S ρ ε) (renormPhi S ρ ε) U t x =
      remainderPairProduct S B (fun _ => L) 0 0 t x + cutoffNonlinearity S B 0 0 D₀ t x +
      (xWhiteForcing S B T (thetaOf ϰ) (m + 1) g W t x +
        xBlackForcing S B T (thetaOf ϰ) (m + 1) g W t x +
        xHiggsForcing S B T (thetaOf ϰ) (m + 1) g W t x) +
      (cutoffMapYRows S B T ϰ K χ ρ m D Sd hd u).sum t x := by
  intro K D g L W Wd W₀ D₀ U ε hfix hL hWS hDS hg hW hgDiff hDiff hTD
  let θ := thetaOf ϰ
  let J := m + 1
  let b := sigmaSq ρ ε + cRho ρ ε
  let Q := localRemY D LocalUnknowns.zero
  let Ws := localDetSmoothY Sd hd u
  let X : ℕ → ℝ → Torus2 → Y := fun j s y =>
    yInl (xOp S B T θ J g W K χ j s y).fst + yInr (xHiggsOp S B T θ J g W K χ j s y).snd
  have hcap (j : ℕ) (hj : J < j) : g j = 0 :=
    cutoff_linear_zero_above S B ϰ T K₀ χ ρ m input hj
  have hdec (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) :
      W j t x = Ws j t x + Q j t x + X j t x := by
    obtain ⟨hw, hb, hh, _⟩ := cutoff_fixedPoint_XY_eq S B hχ q p ρ m D Sd hd u hfix hj ht x
    have hx : X j t x = yInl (u.xWhite j t x + u.xBlack j t x) + yInr (u.xHiggs j t x) := by
      rw [hw, hb, hh]
      rfl
    rw [hx]
    simp only [W, Ws, Q, localW, localDetSmoothY, localRemY, localSmoothY, LocalUnknowns.zero,
      Pi.zero_apply, add_zero, map_add]
    abel
  have h₁ := cutoff_derivativeRows_recombine S B hT hShort hθ J g W Wd hcap hg hW ht x
    hL hWS hDS (hDiff L (by simp)) (hDiff W₀ (by simp))
  have h₂ := cutoff_resonantRows_recombine S B hθ' J g W Ws Q X hcap ht x hdec hTD
  have h₃ := cutoff_dataRow_recombine S B T ϰ hθ' K₀ χ ρ m input t x hgDiff
  have h₄ := cutoff_paraRows_recombine S B (T := T) hθ' J g W hcap K χ b t x
  have h₅ := cutoff_powerRows_recombine S ρ ε U D₀ t x
  have h₆ := cutoffNonlinearity_eq_pair_power_counterterms S B (renormA S ρ ε) (renormPhi S ρ ε)
    U t x (hDiff U (by simp))
  have h₇ := cutoffNonlinearity_eq_pair_power_counterterms S B 0 0 D₀ t x (hDiff D₀ (by simp))
  change cutoffNonlinearity S B (renormA S ρ ε) (renormPhi S ρ ε) U t x =
    _ + cutoffNonlinearity S B 0 0 D₀ t x + _ + _
  rw [h₆, h₇, h₁, h₂]
  have hCov : b • cutoffCasimir S (U t x) =
      b • cutoffCasimir S (L t x) + b • cutoffCasimir S (W₀ t x) := by
    change b • cutoffCasimir S (L t x + W₀ t x) = _
    rw [map_add, smul_add]
  have hzero : WithLp.toLp 2 (fun _ : Fin 2 => (0 : 𝔤)) = (0 : OneFormVal 𝔤) := rfl
  simp only [List.sum_cons, List.sum_nil, cutoffMapYRows, Pi.add_apply,
    LinearMap.zero_apply, hzero, map_zero, add_zero]
  rw [h₃]
  have hP := h₄
  change _ = (∑' r : ResonantPairs T θ, highHighPairForcing S B g X r.1.2 r.1.1 t x) +
    b • cutoffCasimir S (W₀ t x) at hP
  have h₅' : powerRowForcing S 0 U 0 t x - powerRowForcing S 0 D₀ 0 t x +
        cutoffLinearCorrection (renormA S ρ ε) (renormPhi S ρ ε) (U t x) =
      powerRowForcing S (sigmaSq ρ ε) U D₀ t x + countertermRowForcing S U t x +
        (b • cutoffCasimir S (L t x) + b • cutoffCasimir S (W₀ t x)) := by
    rw [← hCov]
    exact h₅.symm
  simp only [cutoffLinearCorrection, LinearMap.coe_mk, AddHom.coe_mk] at h₅'
  dsimp only [L, W, Wd, Ws, W₀, D₀, U, g, D, θ, J, K, b, ε, Q] at hP h₅' ⊢
  linear_combination (norm := abel) h₅' - hP

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem cutoff_dyadic_integrableOn (K : OperatorKernel Y) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (N t : ℝ) (x : Torus2) {F : Forcing}
    (hF : IntegrableOn (fun z : ℝ × Torus2 => K z.1 z.2 t x (F z.1 z.2)) (Ioo 0 t ×ˢ univ)) :
    IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (F z.1 z.2))
      (Ioo 0 t ×ˢ univ) := by
  have hχc : Continuous (fun z : ℝ × Torus2 => χ (N ^ 2 * (t - z.1))) :=
    hχ.1.continuous.comp (continuous_const.mul (continuous_const.sub continuous_fst))
  have hb : ∀ᵐ z : ℝ × Torus2 ∂volume.restrict (Ioo 0 t ×ˢ univ),
      ‖χ (N ^ 2 * (t - z.1))‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
    have hlag : 0 ≤ N ^ 2 * (t - z.1) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz.1.2.le)
    obtain ⟨hlo, hhi⟩ := hχ.2.1 _ hlag
    rwa [Real.norm_of_nonneg hlo]
  have he : (fun z : ℝ × Torus2 => dyadicKernel K χ N t x z.1 z.2 (F z.1 z.2)) =
      (fun z : ℝ × Torus2 => χ (N ^ 2 * (t - z.1))) • (fun z => K z.1 z.2 t x (F z.1 z.2)) := rfl
  rw [he]
  exact hF.bdd_smul 1 hχc.aestronglyMeasurable hb

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem cutoff_yInl_fst_add_yInr_snd (w : Y) : yInl w.fst + yInr w.snd = w := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (add_zero _) (zero_add _)

private theorem cutoff_dyadicDuhamel_project
    (q : OperatorKernel (OneFormVal 𝔤)) (p : OperatorKernel V) (χ : ℝ → ℝ) (N t : ℝ)
    (x : Torus2) (F : Forcing)
    (hF : IntegrableOn (fun z : ℝ × Torus2 =>
      dyadicKernel (yKernel q p) χ N t x z.1 z.2 (F z.1 z.2)) (Ioo 0 t ×ˢ univ)) :
    (dyadicDuhamel (yKernel q p) χ N F t x).fst =
      dyadicDuhamel q χ N (fun s y => (F s y).fst) t x ∧
    (dyadicDuhamel (yKernel q p) χ N F t x).snd =
      dyadicDuhamel p χ N (fun s y => (F s y).snd) t x := by
  have he : (fun s y => yInl (F s y).fst + yInr (F s y).snd) = F :=
    funext fun s => funext fun y => cutoff_yInl_fst_add_yInr_snd (F s y)
  have hi := he.symm ▸ hF
  have hf := dyadicDuhamel_yKernel_fst q p χ N (fun s y => (F s y).fst)
    (fun s y => (F s y).snd) t x hi
  have hg := dyadicDuhamel_yKernel_snd q p χ N (fun s y => (F s y).fst)
    (fun s y => (F s y).snd) t x hi
  rw [he] at hf hg
  exact ⟨hf, hg⟩

private theorem cutoff_localDetY_eq_dyadic (S : YMHSetting n 𝔤 V)
    {T : ℝ} (B C : ℝ → Torus2 → OneFormVal 𝔤) (H v : ℝ → Torus2 → V)
    {H₀ : TestDual V} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hSol : IsDeterministicSystemSol S T B C H H₀)
    (q : OperatorKernel (OneFormVal 𝔤)) (p : OperatorKernel V) (χ : ℝ → ℝ)
    (j : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    let Sd := deterministicConnBlocks S B q χ C H
    let hd := deterministicHiggsBlocks S B p χ C H v
    let D₀ := blockSum T (localDetY Sd hd)
    let K := yKernel q p
    let F := cutoffNonlinearity S B 0 0 D₀
    (∀ s ∈ Ioc 0 T, ∀ y : Torus2, D₀ s y = yInl (C s y) + yInr (H s y)) →
    IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel K χ ((2 : ℝ) ^ j) t x z.1 z.2 (F z.1 z.2))
      (Ioo 0 t ×ˢ univ) →
    localDetY Sd hd j t x = dyadicCutoffN χ ((2 : ℝ) ^ j) t • yInr (v t x) +
      dyadicDuhamel K χ ((2 : ℝ) ^ j) F t x := by
  intro Sd hd D₀ K F hD hInt
  let G (s : ℝ) := deterministicConnectionForce S (B s) (C s) (H s)
  let g (s : ℝ) (y : Torus2) := deterministicHiggsOperator S (B s) (C s) (H s) y -
    covLap (higgsAct S) (B s) (H s) y - higgsCube (H s y)
  have he (s : ℝ) (hs : s ∈ Ioo 0 t) :
      F s = fun y => yInl (G s y) + yInr (g s y) := by
    have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hB₁ : ContDiff ℝ 1 (B s ∘ torusProj) :=
      (contDiff_torusLift_slice hB.1 hsT).of_le (by simp)
    have hC₁ : ContDiff ℝ 1 (C s ∘ torusProj) :=
      (contDiff_torusLift_slice hSol.2.1.1 hsT).of_le (by simp)
    have hH₂ : ContDiff ℝ 2 (H s ∘ torusProj) :=
      (contDiff_torusLift_slice hSol.2.2.1.1 hsT).of_le (by simp)
    funext y
    have hD' : D₀ s = fun z => yInl (C s z) + yInr (H s z) := funext (hD s hsT)
    change cutoffNonlinearity S B 0 0 D₀ s y = _
    unfold cutoffNonlinearity
    rw [hD']
    exact (cutoff_deterministicForcing_eq S B C H s y hB₁ hC₁ hH₂).symm
  obtain ⟨hf, hg⟩ := cutoff_dyadicDuhamel_project q p χ ((2 : ℝ) ^ j) t x F hInt
  have hg₁ (s : ℝ) (hs : s ∈ Ioo 0 t) : (fun y => (F s y).fst) = G s := by
    rw [he s hs]
    funext y
    exact add_zero _
  have hg₂ (s : ℝ) (hs : s ∈ Ioo 0 t) : (fun y => (F s y).snd) = g s := by
    rw [he s hs]
    funext y
    exact zero_add _
  rw [dyadicDuhamel_congr_Ioo q χ _ hg₁ x] at hf
  rw [dyadicDuhamel_congr_Ioo p χ _ hg₂ x] at hg
  change yInl (dyadicDuhamel q χ ((2 : ℝ) ^ j) G t x) +
      yInr (dyadicCutoffN χ ((2 : ℝ) ^ j) t • v t x + dyadicDuhamel p χ ((2 : ℝ) ^ j) g t x) = _
  rw [← hf, ← hg, map_add, map_smul]
  linear_combination (norm := abel)
    cutoff_yInl_fst_add_yInr_snd (dyadicDuhamel K χ ((2 : ℝ) ^ j) F t x)

private theorem cutoff_localX_rows (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T ϰ : ℝ} {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (q : OperatorKernel (OneFormVal 𝔤)) (p : OperatorKernel V)
    (ρ : ℝ → ℝ) (m : ℕ) (D : EnhancedData 𝔤 V) (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
    (hd : ℕ → ℝ → Torus2 → V) (u : LocalUnknowns 𝔤 V)
    (hfix : localMap S B T ϰ χ q p ρ m D Sd hd u = u)
    (hguard : localMapGuards S B T ϰ χ q p ρ m D Sd hd u)
    {j : ℕ} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    let K := yKernel q p
    let g := D.ansatz.linear
    let W := localW Sd hd D u
    let f₁ := xWhiteForcing S B T (thetaOf ϰ) (m + 1) g W
    let f₂ := xBlackForcing S B T (thetaOf ϰ) (m + 1) g W
    let f₃ := xHiggsForcing S B T (thetaOf ϰ) (m + 1) g W
    (∀ F ∈ [f₁, f₂, f₃], IntegrableOn
      (fun z : ℝ × Torus2 => dyadicKernel K χ ((2 : ℝ) ^ j) t x z.1 z.2 (F z.1 z.2))
      (Ioo 0 t ×ˢ univ)) ∧
    W j t x = localDetY Sd hd j t x + localRemY D LocalUnknowns.zero j t x +
      (dyadicDuhamel K χ ((2 : ℝ) ^ j) f₁ t x + dyadicDuhamel K χ ((2 : ℝ) ^ j) f₂ t x +
        dyadicDuhamel K χ ((2 : ℝ) ^ j) f₃ t x) +
      localYBlocks S B T ϰ χ q p ρ m D Sd hd u j t x := by
  intro K g W f₁ f₂ f₃
  have hI₁ := cutoff_integrableOn_of_nlNorm_ne_top S hguard.1 hj ht x
  have hI₂ := cutoff_integrableOn_of_nlNorm_ne_top S hguard.2.1 hj ht x
  have hI₃ := cutoff_integrableOn_of_nlNorm_ne_top S hguard.2.2.1 hj ht x
  have hL (w : OneFormVal 𝔤) : WithLp.sndL 2 ℝ (OneFormVal 𝔤) V (yInl w) = 0 := rfl
  have hR (w : V) : WithLp.fstL 2 ℝ (OneFormVal 𝔤) V (yInr w) = 0 := rfl
  have hm₁ (s : ℝ) (y : Torus2) : (f₁ s y).snd = 0 := by
    change WithLp.sndL 2 ℝ (OneFormVal 𝔤) V (f₁ s y) = _
    simp only [f₁, xWhiteForcing, map_sum, hL, Finset.sum_const_zero]
  have hm₂ (s : ℝ) (y : Torus2) : (f₂ s y).snd = 0 := by
    change WithLp.sndL 2 ℝ (OneFormVal 𝔤) V (f₂ s y) = _
    simp only [f₂, xBlackForcing, map_sum, hL, Finset.sum_const_zero]
  have hm₃ (s : ℝ) (y : Torus2) : (f₃ s y).fst = 0 := by
    change WithLp.fstL 2 ℝ (OneFormVal 𝔤) V (f₃ s y) = _
    simp only [f₃, xHiggsForcing, map_sum, hR, Finset.sum_const_zero]
  let df (F : Forcing) := dyadicDuhamel K χ ((2 : ℝ) ^ j) F t x
  have hz₁ : (df f₁).snd = 0 := by
    have hh := (cutoff_dyadicDuhamel_project q p χ _ t x f₁ hI₁).2
    simpa only [df, K, dyadicDuhamel, hm₁, map_zero, integral_zero] using hh
  have hz₂ : (df f₂).snd = 0 := by
    have hh := (cutoff_dyadicDuhamel_project q p χ _ t x f₂ hI₂).2
    simpa only [df, K, dyadicDuhamel, hm₂, map_zero, integral_zero] using hh
  have hz₃ : (df f₃).fst = 0 := by
    have hh := (cutoff_dyadicDuhamel_project q p χ _ t x f₃ hI₃).1
    simpa only [df, K, dyadicDuhamel, hm₃, map_zero, integral_zero] using hh
  have he₁ : yInl (df f₁).fst = df f₁ := by
    simpa only [hz₁, map_zero, add_zero] using cutoff_yInl_fst_add_yInr_snd (df f₁)
  have he₂ : yInl (df f₂).fst = df f₂ := by
    simpa only [hz₂, map_zero, add_zero] using cutoff_yInl_fst_add_yInr_snd (df f₂)
  have he₃ : yInr (df f₃).snd = df f₃ := by
    simpa only [hz₃, map_zero, zero_add] using cutoff_yInl_fst_add_yInr_snd (df f₃)
  obtain ⟨hx₁, hx₂, hx₃, hy⟩ := cutoff_fixedPoint_XY_eq S B hχ q p ρ m D Sd hd u hfix hj ht x
  change u.xWhite j t x = (df f₁).fst at hx₁
  change u.xBlack j t x = (df f₂).fst at hx₂
  change u.xHiggs j t x = (df f₃).snd at hx₃
  refine ⟨?_, ?_⟩
  · intro F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl
    · exact hI₁
    · exact hI₂
    · exact hI₃
  · change _ = _ + _ + (df f₁ + df f₂ + df f₃) + _
    rw [← he₁, ← he₂, ← he₃, ← hx₁, ← hx₂, ← hx₃, ← hy]
    simp only [W, localW, localRemY, LocalUnknowns.zero, Pi.zero_apply, add_zero,
      localSmoothY, map_add]
    abel

private theorem cutoff_assemble_mild (S : YMHSetting n 𝔤 V)
    {T ϰ C₀ : ℝ} (B C : ℝ → Torus2 → OneFormVal 𝔤) (H v : ℝ → Torus2 → V)
    (hT : 0 < T) (hShort : T ≤ 1 / 128) (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (ρ : ℝ → ℝ) (m : ℕ)
    (q : OperatorKernel (OneFormVal 𝔤)) (p : OperatorKernel V)
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hloss : lossFactor S C₀ ϰ T B < ⊤)
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    {H₀ : TestDual V} (hSol : IsDeterministicSystemSol S T B C H H₀)
    (D : EnhancedData 𝔤 V) (u : LocalUnknowns 𝔤 V) (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V) :
    let Sd := deterministicConnBlocks S B q χ C H
    let hd := deterministicHiggsBlocks S B p χ C H v
    let K := yKernel q p
    let g := D.ansatz.linear
    let W := localW Sd hd D u
    let Wd := localDetY Sd hd
    let Ws := localDetSmoothY Sd hd u
    let L := linSum T (m + 1) g
    let D₀ := blockSum T Wd
    let U := fun t x => L t x + blockSum T W t x
    let F := cutoffNonlinearity S B CA CΦ U
    let FQ := remainderPairProduct S B (fun _ => L) 0 0
    let FD := cutoffNonlinearity S B 0 0 D₀
    let FY := (cutoffMapYRows S B T ϰ K χ ρ m D Sd hd u).sum
    let f₁ := xWhiteForcing S B T (thetaOf ϰ) (m + 1) g W
    let f₂ := xBlackForcing S B T (thetaOf ϰ) (m + 1) g W
    let f₃ := xHiggsForcing S B T (thetaOf ϰ) (m + 1) g W
    localMap S B T ϰ χ q p ρ m D Sd hd u = u →
    localMapGuards S B T ϰ χ q p ρ m D Sd hd u →
    (∀ s ∈ Ioc 0 T, ∀ y : Torus2, D₀ s y = yInl (C s y) + yInr (H s y)) →
    (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc 0 T, ∀ x,
      localRemY D LocalUnknowns.zero j t x = dyadicDuhamel K χ ((2 : ℝ) ^ j) FQ t x) →
    CutoffFixedPointAnalysis S B T K CA CΦ g W Wd Ws L U →
    (∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      F t x = FQ t x + FD t x + (f₁ t x + f₂ t x + f₃ t x) + FY t x) →
    CutoffMildIdentity S T B CA CΦ q p v L U := by
  intro Sd hd K g W Wd Ws L D₀ U F FQ FD FY f₁ f₂ f₃ hfix hguards hDetSum hQ
    hA hPoint
  refine cutoffMildIdentity_of_dyadic_blocks S hT hShort hχ B CA CΦ q p v L W hA.integrable ?_
  intro j hj t ht x
  have hw := cutoff_dyadicKernel_integrableOn_weight S hC₀ hB hq hp hloss ht x
    (by norm_num : -1 < -(3 / 4 : ℝ)) hχ (N := (2 : ℝ) ^ j)
  obtain ⟨hYint, hY⟩ :=
    cutoff_localYBlocks_eq_dyadic S B χ q p ρ m D Sd hd u hguards hj ht x hw hA.pairMajorant
  obtain ⟨hXint, hX⟩ := cutoff_localX_rows S B hχ q p ρ m D Sd hd u hfix hguards hj ht x
  obtain ⟨hQint', hDint'⟩ := hA.integrableQuadraticDet t ht x
  have hQint := cutoff_dyadic_integrableOn K hχ ((2 : ℝ) ^ j) t x (F := FQ) hQint'
  have hDint := cutoff_dyadic_integrableOn K hχ ((2 : ℝ) ^ j) t x (F := FD) hDint'
  have hD := cutoff_localDetY_eq_dyadic S B C H v hB hSol q p χ j ht x
    hDetSum hDint
  let rows := [FD, FQ, f₁, f₂, f₃, FY]
  have hRows (G : Forcing) (hG : G ∈ rows) : IntegrableOn
      (fun z : ℝ × Torus2 => dyadicKernel K χ ((2 : ℝ) ^ j) t x z.1 z.2 (G z.1 z.2))
      (Ioo 0 t ×ˢ univ) := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hDint
    · exact hQint
    · exact hXint f₁ List.mem_cons_self
    · exact hXint f₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hXint f₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hYint
  obtain ⟨_, hSum⟩ := cutoff_dyadicDuhamel_list K χ ((2 : ℝ) ^ j) t x rows hRows
  have he : dyadicDuhamel K χ ((2 : ℝ) ^ j) F t x =
      dyadicDuhamel K χ ((2 : ℝ) ^ j) rows.sum t x := by
    apply dyadicDuhamel_congr_Ioo _ _ _
    intro s hs
    funext y
    rw [hPoint s ⟨hs.1, hs.2.le.trans ht.2⟩ y]
    simp only [rows, List.sum_cons, List.sum_nil, Pi.add_apply, add_zero]
    abel
  change localW Sd hd D u j t x = dyadicCutoffN χ ((2 : ℝ) ^ j) t • yInr (v t x) +
    dyadicDuhamel K χ ((2 : ℝ) ^ j) F t x
  change Wd j t x = dyadicCutoffN χ ((2 : ℝ) ^ j) t • yInr (v t x) +
    dyadicDuhamel K χ ((2 : ℝ) ^ j) FD t x at hD
  change localDetY Sd hd j t x = _ at hD
  rw [hX, hD, hQ j hj t ht x, hY, he, hSum]
  simp only [rows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    blockDuhamel, add_zero, FQ, FD, FY, K, f₁, f₂, f₃, g, W]
  abel

private theorem cutoff_fixedPoint_recombine_at (S : YMHSetting n 𝔤 V)
    {T ϰ C₀ c₁ c₂ : ℝ} {m : ℕ} {R : ℝ≥0∞} {ρ χ : ℝ → ℝ} {H₀ : TestDual V}
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H v : ℝ → Torus2 → V}
    {q p' : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V}
    (input : EnhancedAnsatz 𝔤 V) (u : LocalUnknowns 𝔤 V)
    (hT : 0 < T) (hShort : T ≤ 1 / 128) (hϰ : ϰ ∈ Ioo 0 (1 / 64 : ℝ))
    (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hχ : χ ∈ dyadicCutoffClass) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hloss : lossFactor S C₀ ϰ T B < ⊤)
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    (hRow : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      localizedRowBounds (yAct S) B (yKernel q p) χ T ((2 : ℝ) ^ j)
        (lossFactor S C₀ ϰ T B) 0 c₁ c₂)
    (hSol : IsDeterministicSystemSol S T B C H H₀) :
    let ε := ((2 : ℝ) ^ m)⁻¹
    let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
    let Sd := deterministicConnBlocks S B q χ C H
    let hd := deterministicHiggsBlocks S B p χ C H v
    let L := linSum T (m + 1) D.ansatz.linear
    let Q := localRemY D LocalUnknowns.zero
    let U := fun t x => L t x + blockSum T (localW Sd hd D u) t x
    let CA := renormA S ρ ε
    let CΦ := renormPhi S ρ ε
    (∀ t ∈ Ioc 0 T, ∀ x,
      HasSum (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} => localDetY Sd hd j t x)
        (yInl (C t x) + yInr (H t x))) →
    (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc 0 T, ∀ x,
      Q j t x = dyadicDuhamel (yKernel q p) χ ((2 : ℝ) ^ j)
        (remainderPairProduct S B (fun _ => L) 0 0) t x) →
    VanishesEarly T (1 / 16) input.linearConn →
    VanishesEarly T (1 / 16) input.linearHiggs →
    enhancedDataSize S B ϰ T D < ⊤ → detBlockSize S B T ϰ Sd hd < ⊤ →
    R < ⊤ → u ∈ localBall S B T ϰ R (1 / 16) →
    localMap S B T ϰ χ q p ρ m D Sd hd u = u →
    localMapGuards S B T ϰ χ q p ρ m D Sd hd u →
    CutoffMildIdentity S T B CA CΦ q p v L U ∧
    (∃ J : C(Ioc (0 : ℝ) T, torusC1Submodule Y),
      ∀ (t : Ioc (0 : ℝ) T) x, (J t).1.1 x = U t x) ∧
    ∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x,
      ‖cutoffNonlinearity S B CA CΦ U t x‖ ≤ M * t ^ (-(3 / 4 : ℝ)) := by
  intro ε D Sd hd L Q U CA CΦ hDetSum hQ hLc hLh hSize hDet hR hu hfix hguards
  have hT₁ : T ≤ 1 := hShort.trans (by norm_num)
  have hθ : 0 < thetaOf ϰ := pow_pos hϰ.1 _
  have hθ' : thetaOf ϰ ≤ 1 / 2 := by
    have he : ϰ ^ (16 : ℕ) ≤ ϰ ^ (1 : ℕ) :=
      pow_le_pow_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide)
    rw [pow_one] at he
    exact he.trans (hϰ.2.le.trans (by norm_num))
  let K := yKernel q p
  let g := D.ansatz.linear
  let W := localW Sd hd D u
  let Wd := localDetY Sd hd
  let Ws := localDetSmoothY Sd hd u
  let D₀ := blockSum T Wd
  have hA : CutoffFixedPointAnalysis S B T K CA CΦ g W Wd Ws L U :=
    cutoff_fixedPoint_analysis S hϰ.1 hϰ.2 hT hT₁ hC₀ hχ hc₁ hc₂ hB hloss
      q p' p m hq hp hRow input Sd hd u hLc hLh hDet hR hu CA CΦ hSize hfix hQ
  let F := cutoffNonlinearity S B CA CΦ U
  let FQ := remainderPairProduct S B (fun _ => L) 0 0
  let FD := cutoffNonlinearity S B 0 0 D₀
  let FY := (cutoffMapYRows S B T ϰ K χ ρ m D Sd hd u).sum
  let f₁ := xWhiteForcing S B T (thetaOf ϰ) (m + 1) g W
  let f₂ := xBlackForcing S B T (thetaOf ϰ) (m + 1) g W
  let f₃ := xHiggsForcing S B T (thetaOf ϰ) (m + 1) g W
  have hTD (s : ℝ) (hs : s ∈ Ioc 0 T) (y : Torus2) :
      Summable (fun r : ResonantPairs T (thetaOf ϰ) =>
        totalDerivativePairForcing S B g W r.1.1 r.1.2 s y) := by
    obtain ⟨a, ha, _, hbound⟩ := hA.pairMajorant
    have he : Function.Injective (fun r : ResonantPairs T (thetaOf ϰ) => r.1) :=
      Subtype.val_injective
    exact ((ha.comp_injective he).mul_right (s ^ (-(3 / 4 : ℝ)))).of_norm_bounded
        (fun r => (hbound ⟨r.1, r.2.1, r.2.2.1⟩ s hs y).2.1)
  have hPoint (s : ℝ) (hs : s ∈ Ioc 0 T) (y : Torus2) :
      F s y = FQ s y + FD s y + (f₁ s y + f₂ s y + f₃ s y) + FY s y :=
    cutoff_pointwiseRows_eq S B hT hShort hθ hθ' hχ ρ m (yKernel p' p) q p input Sd hd u hs y
      hfix hA.linearSeries hA.remainderSeries hA.detSeries hA.linearSlice hA.remainderSlice
      (fun j hj => hA.linearDiff j hj s hs y) (fun G hG => hA.diff G hG s hs y) (hTD s hs y)
  have hDetEq (s : ℝ) (hs : s ∈ Ioc 0 T) (y : Torus2) :
      D₀ s y = yInl (C s y) + yInr (H s y) := (hDetSum s hs y).tsum_eq
  refine ⟨?_, hA.jet, hA.envelope⟩
  exact cutoff_assemble_mild S (ϰ := ϰ) B C H v hT hShort hC₀ hχ ρ m q p hB hloss
    hq hp hSol D u CA CΦ hfix hguards hDetEq hQ hA hPoint

/-- Internal (L10594–10608, L10688–10697; finding F-§8-rec). A guarded fixed point of the local
map at cutoff `m`, recombined with the capped linear part, satisfies the mild identity of the
SYMH-ε cutoff solution, with a continuous first jet and a `t^(-3/4)` bound on the nonlinearity. -/
theorem cutoffMildIdentity_of_localMap_fixedPoint (S : YMHSetting n 𝔤 V) :
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
    ∀ {T : ℝ} {m : ℕ} {R : ℝ≥0∞} {ρ χ : ℝ → ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V}
      {B C : ℝ → Torus2 → OneFormVal 𝔤} {H v : ℝ → Torus2 → V}
      {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
      (input : EnhancedAnsatz 𝔤 V) (u : LocalUnknowns 𝔤 V),
      let κ := kappaOf ϰ
      let ε := ((2 : ℝ) ^ m)⁻¹
      let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
      let Sd := deterministicConnBlocks S B q χ C H
      let hd := deterministicHiggsBlocks S B p χ C H v
      let L := linSum T (m + 1) D.ansatz.linear
      let Q := localRemY D LocalUnknowns.zero
      let U := fun t x => L t x + blockSum T (localW Sd hd D u) t x
      let CA := renormA S ρ ε
      let CΦ := renormPhi S ρ ε
      0 < T → T ≤ 1 / 128 → χ ∈ dyadicCutoffClass → ρ ∈ mollifierClass →
      IsYMFlowFrom S κ T A₀ B →
      lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
      IsCovHeatKernelCurv S S.bracket T B q →
      IsCovHeatKernel (oneFormAct S.bracket) T B p' →
      IsCovHeatKernel (higgsAct S) T B p →
      IsDeterministicSystemSol S T B C H H₀ →
      deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ →
      deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ →
      (∀ t ∈ Ioc 0 T, ∀ x,
        HasSum (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} => localDetY Sd hd j t x)
          (yInl (C t x) + yInr (H t x))) →
      (∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → ∀ t ∈ Ioc 0 T, ∀ x,
        Q j t x = dyadicDuhamel (yKernel q p) χ ((2 : ℝ) ^ j)
          (remainderPairProduct S B (fun _ => L) 0 0) t x) →
      VanishesEarly T (1 / 16) input.linearConn →
      VanishesEarly T (1 / 16) input.linearHiggs →
      enhancedDataSize S B ϰ T D < ⊤ → detBlockSize S B T ϰ Sd hd < ⊤ →
      R < ⊤ → u ∈ localBall S B T ϰ R (1 / 16) →
      localMap S B T ϰ χ q p ρ m D Sd hd u = u →
      localMapGuards S B T ϰ χ q p ρ m D Sd hd u →
      CutoffMildIdentity S T B CA CΦ q p v L U ∧
      (∃ J : C(Ioc (0 : ℝ) T, torusC1Submodule Y),
        ∀ (t : Ioc (0 : ℝ) T) x, (J t).1.1 x = U t x) ∧
      ∃ M : ℝ, ∀ t ∈ Ioc 0 T, ∀ x,
        ‖cutoffNonlinearity S B CA CΦ U t x‖ ≤ M * t ^ (-(3 / 4 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖),
    schauderBothKernels_localizedRows S 0 (by decide)] with C₀ hC₀ hRows
  filter_upwards [hRows.2, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 64)] with ϰ hRows hϰ
  intro T m R ρ χ A₀ H₀ B C H v q p' p input u κ ε D Sd hd L Q U CA CΦ
    hT hShort hχ _ hFlow hLoss hq _ hp hSol _ _ hDetSum hQ hLc hLh hSize hDet hR hu hfix hguards
  obtain ⟨c₁, c₂, hc₁, hc₂, hRows⟩ := hRows χ hχ
  have hloss : lossFactor S C₀ ϰ T B < ⊤ := hLoss.trans_lt ENNReal.ofReal_lt_top
  have hRow (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) :
      localizedRowBounds (yAct S) B (yKernel q p) χ T ((2 : ℝ) ^ j)
        (lossFactor S C₀ ϰ T B) 0 c₁ c₂ :=
    ((hRows hT hShort hFlow hp hj).1 q hq).2
  exact cutoff_fixedPoint_recombine_at S (q := q) (p' := p') (p := p) (v := v) (m := m)
    input u hT hShort hϰ hC₀ hχ hc₁ hc₂ hFlow.2.1 hloss hq hp hRow hSol
    hDetSum hQ hLc hLh hSize hDet hR hu hfix hguards

end YangMillsGlobal.Proofs

end
