/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.AdmissiblePairs
public import YangMillsGlobal.Frozen.Section8.BlockDuhamel
public import YangMillsGlobal.Frozen.Section8.BlockSum
public import YangMillsGlobal.Frozen.Section8.CappedScales
public import YangMillsGlobal.Frozen.Section8.CountertermRowForcing
public import YangMillsGlobal.Frozen.Section8.DataRowForcing
public import YangMillsGlobal.Frozen.Section8.DeterministicConnBlocks
public import YangMillsGlobal.Frozen.Section8.DeterministicHiggsBlocks
public import YangMillsGlobal.Frozen.Section8.HighHighPairForcing
public import YangMillsGlobal.Frozen.Section8.LinDeriv
public import YangMillsGlobal.Frozen.Section8.LinSum
public import YangMillsGlobal.Frozen.Section8.LocalBlockGuard
public import YangMillsGlobal.Frozen.Section8.LocalDetSmoothY
public import YangMillsGlobal.Frozen.Section8.LocalDetY
public import YangMillsGlobal.Frozen.Section8.LocalMap
public import YangMillsGlobal.Frozen.Section8.LocalRemY
public import YangMillsGlobal.Frozen.Section8.LocalSmoothY
public import YangMillsGlobal.Frozen.Section8.LocalW
public import YangMillsGlobal.Frozen.Section8.LocalYBlocks
public import YangMillsGlobal.Frozen.Section8.LowHighPairs
public import YangMillsGlobal.Frozen.Section8.LowScales
public import YangMillsGlobal.Frozen.Section8.NonresonantPairForcing
public import YangMillsGlobal.Frozen.Section8.NonresonantPairs
public import YangMillsGlobal.Frozen.Section8.PairDuhamel
public import YangMillsGlobal.Frozen.Section8.ParaRowFour
public import YangMillsGlobal.Frozen.Section8.ParaRowOne
public import YangMillsGlobal.Frozen.Section8.ParaRowThree
public import YangMillsGlobal.Frozen.Section8.ParaRowTwo
public import YangMillsGlobal.Frozen.Section8.PowerRowForcing
public import YangMillsGlobal.Frozen.Section8.RemainderPairForcing
public import YangMillsGlobal.Frozen.Section8.RemainderPairProduct
public import YangMillsGlobal.Frozen.Section8.ResonantPairs
public import YangMillsGlobal.Frozen.Section8.StochasticLowPairForcing
public import YangMillsGlobal.Frozen.Section8.TotalDerivativePairForcing
public import YangMillsGlobal.Frozen.Section8.VanishesEarly
public import YangMillsGlobal.Frozen.Section8.XBlackForcing
public import YangMillsGlobal.Frozen.Section8.XHiggsForcing
public import YangMillsGlobal.Frozen.Section8.XHiggsOp
public import YangMillsGlobal.Frozen.Section8.XOp
public import YangMillsGlobal.Frozen.Section8.XWhiteForcing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YInl
public import YangMillsGlobal.Frozen.Local.YInr
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Renorm.CasimirGG
public import YangMillsGlobal.Frozen.Renorm.CasimirGV
public import YangMillsGlobal.Frozen.Renorm.CasimirVG
public import YangMillsGlobal.Frozen.Renorm.CRho
public import YangMillsGlobal.Frozen.Renorm.SigmaSq
public import YangMillsGlobal.Frozen.Section5.DeterministicConnectionForce
public import YangMillsGlobal.Frozen.Section5.DeterministicHiggsOperator
public import YangMillsGlobal.Frozen.Section5.HiggsCube
public import YangMillsGlobal.Frozen.Section8.EnhancedData
public import YangMillsGlobal.Frozen.Section8.EnhancedAnsatzLinear
public import YangMillsGlobal.LocalTheory.LocalBall

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# The local fixed-point map

The five guarded outputs of the §8.5 map, its blockwise Duhamel rows, the §8.2 deterministic
blocks, and the carrier lemmas for their support and norms.

Source `Yang-Mills_Global.tex`, L10575–10625, L8115–8189, L7904–7914.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

@[expose] section

/-! ## (f) Norm quantities of the estimates -/

/-- Internal. The deterministic block size: the sum, over the seven `(α, η)` used by the row
estimates P1–P8 (all with `0 ≤ α ≤ 2`, `η ≤ 0`, `α + η ≤ −κ`, hence controlled by §8.2), of the
component norms of `S_⋆` and `h_⋆`. -/
noncomputable def detBlockSize (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V) : ℝ≥0∞ :=
  let κ := kappaOf ϰ
  let pairs : List (ℝ × ℝ) :=
    [(2 * κ, -3 * κ), (1 - 3 * κ, -1 + 2 * κ), (1 + 2 * κ, -1 - 3 * κ),
      (lambdaOf ϰ - κ, -lambdaOf ϰ), (1 - reg1Of ϰ, -1 + reg1Of ϰ - κ),
      (reg1Of ϰ + κ, -reg1Of ϰ - 2 * κ), (5 * κ, -lambdaOf ϰ)]
  (pairs.map fun αη =>
    solNorm (oneFormAct S.bracket) B T αη.1 αη.2 Sd +
      solNorm (higgsAct S) B T αη.1 αη.2 hd).sum

/-- Internal (R-046 (3)). `‖(R, φ_R)‖_{S^{1−ϱ₁,−λ}}` as a component sum (L9551–9553). -/
noncomputable def remainderNorm (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (D : EnhancedData 𝔤 V) (u : LocalUnknowns 𝔤 V) : ℝ≥0∞ :=
  solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) (-lambdaOf ϰ)
      (D.ansatz.quadraticConn + D.ansatz.quadraticHiggsCurrent + u.xWhite + u.xBlack +
        u.yConn) +
    solNorm (higgsAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ)
      (D.ansatz.quadraticMixed + u.xHiggs + u.yHiggs)

/-- Internal (R-046 (3)). `‖𝒴‖_{S^{1+ϱ₂,−λ}}` as a component sum. -/
noncomputable def smoothNorm (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (u : LocalUnknowns 𝔤 V) : ℝ≥0∞ :=
  solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) u.yConn +
    solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) u.yHiggs

/-- Internal (`local:eq-main-self-map`, L10611–10625, the six-term right-hand side) with
`ξ = |||Ξ|||`, `h` the deterministic size, `R = ‖𝓡‖`, `Y = ‖𝒴‖`. -/
noncomputable def mainSelfMapBound (T ϰ : ℝ) (ξ h R Yn : ℝ≥0∞) : ℝ≥0∞ :=
  let a := ENNReal.ofReal (T ^ ((1 / 2 : ℝ) - lambda1Of ϰ))
  let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
  let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  a * ξ ^ 3 + b * ξ * (h + r * R + r * Yn) + a * R * (h + r * R) +
    a * (ξ + r * R) * (h + ξ + r * R) ^ 2 + a * (h + ξ + r * R) + a * ξ ^ 2 * (h + r * R)

/-- Internal (the linearisation of `mainSelfMapBound` in the unknowns, L10610 "standard (but
tedious) modifications"): the contraction factor for two unknowns with remainder norms `R, R'`. -/
noncomputable def contractionFactor (T ϰ : ℝ) (ξ h R R' : ℝ≥0∞) : ℝ≥0∞ :=
  let a := ENNReal.ofReal (T ^ ((1 / 2 : ℝ) - lambda1Of ϰ))
  let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
  let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  b * ξ * r + a * (h + r * (R + R')) + 3 * a * r * (h + ξ + r * (R + R')) ^ 2 + a * r +
    a * ξ ^ 2 * r

end

/-! ## Support of the map -/

/-- Internal (L10586). The guard produces a supported block sequence. -/
private theorem isLocalBlockSupported_localBlockGuard {E : Type*} [Zero E]
    (T c : ℝ) (φ : ℕ → ℝ → Torus2 → E) :
    IsLocalBlockSupported T c (localBlockGuard T c φ) := by
  intro j t h
  refine funext fun x => ite_eq_right ?_
  rintro ⟨hj, ht, hT⟩
  exact h.elim (fun h' => h' hj) (fun h' => h'.elim (not_le_of_gt ht) (not_lt_of_ge hT))

section

variable (S : YMHSetting n 𝔤 V)

/-- Internal (T1; L10586). Every output of Γ_ε is normalised at `c = 1/16`. -/
theorem localMap_isLocalBlockSupported (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (χ : ℝ → ℝ) (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V) (ρ : ℝ → ℝ) (m : ℕ) (D : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) :
    let Γu := localMap S B T ϰ χ q p ρ m D Sd hd u
    IsLocalBlockSupported T (1 / 16) Γu.xWhite ∧ IsLocalBlockSupported T (1 / 16) Γu.xBlack ∧
      IsLocalBlockSupported T (1 / 16) Γu.xHiggs ∧
      IsLocalBlockSupported T (1 / 16) Γu.yConn ∧
      IsLocalBlockSupported T (1 / 16) Γu.yHiggs := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact isLocalBlockSupported_localBlockGuard _ _ _

end

/-! ## Duhamel guards and the deterministic blocks -/

section Guard

/-- Internal. On `(0, T]`, the guard leaves an admissible block unchanged if the block vanishes
up to time `c / N²`. -/
theorem localBlockGuard_eq_on_Ioc_of_early {E : Type*} [Zero E] {T c : ℝ} {j : ℕ}
    {φ : ℕ → ℝ → Torus2 → E} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j)
    (hφ : ∀ t ∈ Ioc (0 : ℝ) T, t ≤ c / ((2 : ℝ) ^ j) ^ 2 → φ j t = 0) :
    EqOn (localBlockGuard T c φ j) (φ j) (Ioc 0 T) := by
  intro t ht
  funext x
  by_cases hearly : t ≤ c / ((2 : ℝ) ^ j) ^ 2
  · exact (ite_eq_right (fun h => (not_lt_of_ge hearly) h.2.1)).trans
      (congrFun (hφ t ht hearly) x).symm
  · exact ite_eq_left ⟨hj, lt_of_not_ge hearly, ht.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal (L10586). The guard preserves the Duhamel block on the solution interval at an
admissible scale. -/
theorem localBlockGuard_dyadicDuhamel_eqOn [CompleteSpace E] {T : ℝ} {j : ℕ}
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j)
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (f : ℝ → Torus2 → E) :
    EqOn (localBlockGuard T (1 / 16) (fun k => dyadicDuhamel K χ ((2 : ℝ) ^ k) f) j)
      (dyadicDuhamel K χ ((2 : ℝ) ^ j) f) (Ioc 0 T) := by
  refine localBlockGuard_eq_on_Ioc_of_early hj fun t _ h => funext fun x => ?_
  exact dyadicDuhamel_eq_zero_of_le hχ K _ f (by simpa only [div_div] using h) x

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (L10586). Normalizing a Duhamel block at an admissible scale preserves its
solution block norm. -/
theorem solBlockNorm_localBlockGuard_dyadicDuhamel [CompleteSpace E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) {T : ℝ} (α η : ℝ)
    {j : ℕ} {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j)
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) (f : ℝ → Torus2 → E) :
    solBlockNorm act B T α η ((2 : ℝ) ^ j)
        (localBlockGuard T (1 / 16) (fun k => dyadicDuhamel K χ ((2 : ℝ) ^ k) f) j) =
      solBlockNorm act B T α η ((2 : ℝ) ^ j) (dyadicDuhamel K χ ((2 : ℝ) ^ j) f) :=
  solBlockNorm_congr_Ioc α η _ (localBlockGuard_dyadicDuhamel_eqOn hχ hj K f)

end Guard

/-- Internal (L7904–7907). The deterministic connection blocks vanish before the cutoff time. -/
theorem deterministicConnBlocks_vanishesEarly (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (C : ℝ → Torus2 → OneFormVal 𝔤)
    (H : ℝ → Torus2 → V) (T : ℝ) :
    VanishesEarly T (1 / 16) (deterministicConnBlocks S B q χ C H) := by
  intro j _ t _ ht
  have h := ht.le
  rw [div_div] at h
  exact funext fun x => dyadicDuhamel_eq_zero_of_le hχ q _
    (fun s => deterministicConnectionForce S (B s) (C s) (H s)) h x

/-- Internal (L7908–7914). Both terms of the deterministic Higgs blocks vanish before the cutoff
time. -/
theorem deterministicHiggsBlocks_vanishesEarly (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (C : ℝ → Torus2 → OneFormVal 𝔤)
    (H v : ℝ → Torus2 → V) (T : ℝ) :
    VanishesEarly T (1 / 16) (deterministicHiggsBlocks S B p χ C H v) := by
  intro j _ t _ ht
  have hN : 0 < ((2 : ℝ) ^ j) ^ 2 := by positivity
  have hcut : dyadicCutoffN χ ((2 : ℝ) ^ j) t = 0 := by
    rw [dyadicCutoffN]
    by_contra hne
    exact (not_lt_of_ge (hχ.2.2.1 hne).1)
      (by simpa only [mul_comm] using (lt_div_iff₀ hN).1 ht)
  have h := ht.le
  rw [div_div] at h
  funext x
  simp only [deterministicHiggsBlocks, hcut, zero_smul, zero_add, Pi.zero_apply]
  exact dyadicDuhamel_eq_zero_of_le hχ p _ _ h x

/-! ## Projections of the Duhamel integral -/

section DuhamelProjections

variable (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
  (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V) (χ : ℝ → ℝ) (N : ℝ)
  (f : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → V) (t : ℝ) (x : Torus2)

/-- Internal (L8218–8241). The connection projection of a joint Duhamel integral with
integrable block integrand is the connection Duhamel integral. -/
theorem dyadicDuhamel_yKernel_fst
    (h : IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel (yKernel q p) χ N t x z.1 z.2
      (yInl (f z.1 z.2) + yInr (g z.1 z.2))) (Ioo 0 t ×ˢ univ)) :
    (dyadicDuhamel (yKernel q p) χ N (fun s y => yInl (f s y) + yInr (g s y)) t x).fst =
      dyadicDuhamel q χ N f t x := by
  let L := WithLp.fstL 2 ℝ (OneFormVal 𝔤) V
  change L (dyadicDuhamel _ _ _ _ _ _) = _
  rw [dyadicDuhamel, ← L.integral_comp_comm h, dyadicDuhamel]
  congr 1
  funext z
  simp only [dyadicKernel, smul_apply, map_smul]
  change dyadicCutoffN χ N (t - z.1) • q z.1 z.2 t x (f z.1 z.2 + 0) = _
  rw [add_zero]

/-- Internal (L8218–8241). The Higgs projection of a joint Duhamel integral with
integrable block integrand is the Higgs Duhamel integral. -/
theorem dyadicDuhamel_yKernel_snd
    (h : IntegrableOn (fun z : ℝ × Torus2 => dyadicKernel (yKernel q p) χ N t x z.1 z.2
      (yInl (f z.1 z.2) + yInr (g z.1 z.2))) (Ioo 0 t ×ˢ univ)) :
    (dyadicDuhamel (yKernel q p) χ N (fun s y => yInl (f s y) + yInr (g s y)) t x).snd =
      dyadicDuhamel p χ N g t x := by
  let L := WithLp.sndL 2 ℝ (OneFormVal 𝔤) V
  change L (dyadicDuhamel _ _ _ _ _ _) = _
  rw [dyadicDuhamel, ← L.integral_comp_comm h, dyadicDuhamel]
  congr 1
  funext z
  simp only [dyadicKernel, smul_apply, map_smul]
  change dyadicCutoffN χ N (t - z.1) • p z.1 z.2 t x (0 + g z.1 z.2) = _
  rw [zero_add]

end DuhamelProjections

/-! ## Projections in the solution block norms -/

omit [FiniteDimensional ℝ 𝔤] in
private theorem solBlockNorm_actionProjection_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {act' : 𝔤 →ₗ[ℝ] F →ₗ[ℝ] F}
    (L : E →L[ℝ] F) (hAct : ∀ X v, act' X (L v) = L (act X v))
    (hL : ∀ v, ‖L v‖ₑ ≤ ‖v‖ₑ) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T α η M : ℝ) (φ : ℝ → Torus2 → E) :
    solBlockNorm act' B T α η M (fun t x => L (φ t x)) ≤ solBlockNorm act B T α η M φ := by
  by_cases hφ : IsParabolicC10On act B T φ
  · let W := spaceTimeDerivativeWord act B T φ
    let W' := spaceTimeDerivativeWord act' B T (fun t x => L (φ t x))
    have hWord (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
        ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, W' w t x = L (W w t x) := by
      induction w with
      | nil => intros; rfl
      | cons a w ih =>
        intro t ht x
        cases a with
        | none =>
          have h8 : parabolicOrder w ≤ 8 := by
            simp only [parabolicOrder_cons, Option.elim_none] at hw
            omega
          have h10 : parabolicOrder w ≤ 10 := by omega
          have heq : EqOn (fun s => W' w s x) (fun s => L (W w s x)) (Ioc 0 T) :=
            fun s hs => ih h10 s hs x
          have hd := (hφ w h10).2.1 h8 t ht x
          change derivWithin (fun s => W' w s x) (Ioc 0 T) t =
            L (derivWithin (fun s => W w s x) (Ioc 0 T) t)
          rw [derivWithin_congr heq (heq ht)]
          exact (L.hasFDerivAt.comp_hasDerivWithinAt t hd.hasDerivWithinAt).derivWithin
            (uniqueDiffOn_Ioc 0 T t ht)
        | some i =>
          have h9 : parabolicOrder w ≤ 9 := by
            simp only [parabolicOrder_cons, Option.elim_some] at hw
            omega
          have h10 : parabolicOrder w ≤ 10 := by omega
          have heq : W' w t = fun y => L (W w t y) := funext (ih h10 t ht)
          have hd := (hφ w h10).2.2 h9 t ht x i
          have hp := (L.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv
          change covD act' (B t) i (W' w t) x = L (covD act (B t) i (W w t) x)
          rw [heq, covD, covD, torusPartial, torusPartial, map_add, hAct]
          exact congrArg (fun u => u + L (act (B t x i) (W w t x))) hp
    have hClass : IsParabolicC10On act' B T (fun t x => L (φ t x)) := by
      intro w hw
      obtain ⟨hc, ht', hx⟩ := hφ w hw
      refine ⟨(L.continuous.comp_continuousOn hc).congr
        (fun z hz => hWord w hw z.1 hz.1 z.2), ?_, ?_⟩
      · intro h8 t ht x
        exact (L.differentiableAt.comp_differentiableWithinAt t (ht' h8 t ht x)).congr
          (fun s hs => hWord w hw s hs x) (hWord w hw t ht x)
      · intro h9 t ht x i
        change DifferentiableAt ℝ (fun s : ℝ => W' w t
          (x + Pi.single i (s : AddCircle (2 * Real.pi)))) 0
        rw [show W' w t = fun y => L (W w t y) from funext (hWord w hw t ht)]
        exact L.differentiableAt.comp 0 (hx h9 t ht x i)
    simp only [solBlockNorm, ite_eq_left hClass, ite_eq_left hφ, weightedSpaceTimeSup]
    refine iSup_mono fun m => mul_le_mul_right (List.sum_le_sum fun w hw => ?_) _
    have hw' : parabolicOrder w ≤ 10 := by
      rw [(mem_spaceTimeWords_iff _ _).mp hw]
      exact Nat.le_of_lt_succ m.isLt
    unfold weightedWordSup
    exact iSup_mono fun t => iSup_mono fun ht => iSup_mono fun x => by
      change ENNReal.ofReal (t ^ (-η / 2)) * ‖W' w t x‖ₑ ≤
        ENNReal.ofReal (t ^ (-η / 2)) * ‖W w t x‖ₑ
      rw [hWord w hw' t ht x]
      exact mul_le_mul_right (hL _) _
  · exact (le_top : _ ≤ ⊤).trans_eq (by simp only [solBlockNorm, ite_eq_right hφ])

/-- Internal (L8261). Projecting a joint solution block onto its connection component
does not increase the solution block norm. -/
theorem solBlockNorm_y_fst_le (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T α η M : ℝ) (φ : ℝ → Torus2 → Y) :
    solBlockNorm (oneFormAct S.bracket) B T α η M (fun t x => (φ t x).fst) ≤
      solBlockNorm (yAct S) B T α η M φ :=
  solBlockNorm_actionProjection_le (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V) (fun _ _ => rfl)
    (WithLp.enorm_fst_le (OneFormVal 𝔤)) B T α η M φ

/-- Internal (L8261). Projecting a joint solution block onto its Higgs component
does not increase the solution block norm. -/
theorem solBlockNorm_y_snd_le (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T α η M : ℝ) (φ : ℝ → Torus2 → Y) :
    solBlockNorm (higgsAct S) B T α η M (fun t x => (φ t x).snd) ≤
      solBlockNorm (yAct S) B T α η M φ :=
  solBlockNorm_actionProjection_le (WithLp.sndL 2 ℝ (OneFormVal 𝔤) V) (fun _ _ => rfl)
    (WithLp.enorm_snd_le (OneFormVal 𝔤)) B T α η M φ

end YangMillsGlobal.Proofs
