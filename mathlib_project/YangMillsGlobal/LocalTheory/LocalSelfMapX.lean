/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.LocalTheory.LocalMap

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.NonlinearXTerms
import YangMillsGlobal.LocalTheory.ParacontrolledSpecific
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# The X rows of the local self-map estimate

The three paracontrolled outputs are bounded by the second term of the self-map estimate.
Source: `Yang-Mills_Global.tex`, L8124–8135 and L10611–10625.
-/

public section

open Filter Set
open scoped ENNReal Topology TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Bilin" => Y →ₗ[ℝ] Y →ₗ[ℝ] Y

private noncomputable def localXRows_directionForcing (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y) (Q : Fin 2 → Bilin) (i : Fin 2) : ℝ → Torus2 → Y :=
  fun t x => ∑ k ∈ cappedScales T J, ∑ l ∈ lowScales T θ k,
    Q i (W l t x) (linDeriv S B g i k t x)

private theorem localXRows_forcings_eq_sum (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y) :
    let F := localXRows_directionForcing S B T θ J g W
    xWhiteForcing S B T θ J g W = (∑ i, F (specificWhite S) i) ∧
    xBlackForcing S B T θ J g W = (∑ i, F (specificBlack S) i) ∧
    xHiggsForcing S B T θ J g W = (∑ i, F (specificPhi S) i) := by
  classical
  have hsplit (Q : Fin 2 → Bilin) (t : ℝ) (x : Torus2) :
      (∑ i, localXRows_directionForcing S B T θ J g W Q i) t x =
        ∑ k ∈ cappedScales T J, ∑ l ∈ lowScales T θ k,
          ∑ i, Q i (W l t x) (linDeriv S B g i k t x) := by
    simp only [Finset.sum_apply, localXRows_directionForcing]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hslot (w : Y) (v : Fin 2 → Y) (a : Fin 2)
      (f : Y →ₗ[ℝ] Y →ₗ[ℝ] 𝔤) :
      (∑ i : Fin 2, ((if a = i then f else 0) w) (v i)) = f w (v a) := by
    have h (i : Fin 2) : ((if a = i then f else 0) w) (v i) =
        if i = a then f w (v a) else 0 := by
      by_cases hi : i = a
      · subst i
        simp
      · simp [hi, Ne.symm hi]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hExt {u v : Y} (hLie : ∀ i, specificLieSlot i u = specificLieSlot i v)
      (hHiggs : specificHiggsSlot u = specificHiggsSlot v) : u = v := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).injective
    exact Prod.ext (PiLp.ext hLie) hHiggs
  refine ⟨?_, ?_, ?_⟩
  · funext t x
    rw [hsplit]
    unfold xWhiteForcing
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    let w := W l t x
    let v := fun i => linDeriv S B g i k t x
    apply hExt
    · intro a
      change _ = specificLieSlot a (∑ i, specificWhite S i w (v i))
      simp only [map_sum, specificWhite, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificLieSlot (V := V) a (yInl z) = z a from fun _ => rfl,
        LinearMap.sub_apply, LinearMap.smul_apply, specificBracket_apply, Finset.sum_sub_distrib]
      rw [hslot]
      simp only [LinearMap.sum_apply, specificBracket_apply]
      rfl
    · change _ = specificHiggsSlot (∑ i, specificWhite S i w (v i))
      simp only [map_sum, specificWhite, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificHiggsSlot (V := V) (yInl z) = 0 from fun _ => rfl,
        Finset.sum_const_zero]
  · funext t x
    rw [hsplit]
    unfold xBlackForcing
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    let w := W l t x
    let v := fun i => linDeriv S B g i k t x
    apply hExt
    · intro a
      change _ = specificLieSlot a (∑ i, specificBlack S i w (v i))
      simp only [map_sum, specificBlack, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificLieSlot (V := V) a (yInl z) = z a from fun _ => rfl]
      rw [hslot, specificBil_apply]
    · change _ = specificHiggsSlot (∑ i, specificBlack S i w (v i))
      simp only [map_sum, specificBlack, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificHiggsSlot (V := V) (yInl z) = 0 from fun _ => rfl,
        Finset.sum_const_zero]
  · funext t x
    rw [hsplit]
    unfold xHiggsForcing
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [specificPhi, specificHiggs_apply, LinearMap.smul_apply, specificRho_apply]
    rw [← map_sum, ← Finset.smul_sum]

private theorem localXRows_solNorm_pair_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ)
    (v : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (w : ℕ → ℝ → Torus2 → V) :
    solNorm (yAct S) B T α η (fun j t x => yInl (v j t x) + yInr (w j t x)) ≤
      solNorm (oneFormAct S.bracket) B T α η v + solNorm (higgsAct S) B T α η w := by
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  refine (solBlockNorm_add_le α η ((2 : ℝ) ^ j)
    (fun t x => yInl (v j t x)) (fun t x => yInr (w j t x))).trans ?_
  rw [solBlockNorm_yInl, solBlockNorm_yInr]
  exact add_le_add ((solNorm_le_iff α η v).1 le_rfl j hj)
    ((solNorm_le_iff α η w).1 le_rfl j hj)

private theorem localXRows_guardedDuhamel_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (F : ℝ → Torus2 → Y)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (L : Y →L[ℝ] E)
    (hL : ∀ (N : ℝ) (φ : ℝ → Torus2 → Y),
      solBlockNorm act B T (1 - reg1Of ϰ) 0 N (fun t x => L (φ t x)) ≤
        solBlockNorm (yAct S) B T (1 - reg1Of ϰ) 0 N φ) :
    solNorm act B T (1 - reg1Of ϰ) 0 (localBlockGuard T (1 / 16) fun j t x =>
        L (dyadicDuhamel K χ ((2 : ℝ) ^ j) F t x)) ≤
      nlNorm (yAct S) B K χ T (-1 - reg1Of ϰ) 0 F := by
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  let φ := fun k t x => L (dyadicDuhamel K χ ((2 : ℝ) ^ k) F t x)
  have heq := localBlockGuard_eq_on_Ioc_of_early (φ := φ) hj (c := 1 / 16) (by
    intro t _ ht
    funext x
    exact (congrArg L (dyadicDuhamel_eq_zero_of_le hχ K _ F
      (by simpa only [div_div] using ht) x)).trans L.map_zero)
  rw [solBlockNorm_congr_Ioc _ _ _ heq]
  refine (hL _ _).trans (le_trans ?_ ((nlNorm_le_iff K χ _ _ F).1 le_rfl j hj))
  by_cases h : nlBlockNorm (yAct S) B K χ T (-1 - reg1Of ϰ) 0 ((2 : ℝ) ^ j) F = ⊤
  · rw [h]
    exact le_top
  · rw [nlBlockNorm_eq_of_integrableOn K χ _ _ _ (integrableOn_of_nlBlockNorm_ne_top h)]
    rw [show -1 - reg1Of ϰ + 2 = 1 - reg1Of ϰ by ring]

private theorem localXRows_timeWeight_le {T : ℝ} (ϰ : ℝ) (hT : 0 < T) (hT₁ : T ≤ 1)
    (ξ h R Yn : ℝ≥0∞) :
    let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
    let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
    let τ := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
    ξ * (h + τ * R) ≤ b * ξ * (h + r * R + r * Yn) := by
  intro b r τ
  have hLambda : 0 ≤ lambda1Of ϰ := sq_nonneg _
  have hb : 1 ≤ b := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      ((Real.rpow_zero T).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith)))
  have hτ : τ ≤ b * r := by
    change _ ≤ ENNReal.ofReal (T ^ (-lambda1Of ϰ)) * ENNReal.ofReal (T ^ (1 / 2 : ℝ))
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith))
  calc
    _ ≤ ξ * (b * h + (b * r) * R) :=
      mul_le_mul_right (add_le_add (le_mul_of_one_le_left' hb) (mul_le_mul_left hτ _)) _
    _ = b * ξ * (h + r * R) := by
      rw [mul_assoc b r R, ← mul_add, ← mul_assoc, mul_comm ξ b]
    _ ≤ _ := mul_le_mul_right le_self_add _

/-- Internal. The white, black, and Higgs X rows obey the second self-map bound. -/
theorem localMap_xRows_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ} (m : ℕ)
          (input : EnhancedAnsatz 𝔤 V)
          (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
          (u : LocalUnknowns 𝔤 V),
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) input.linearConn →
          VanishesEarly T (1 / 16) input.linearHiggs →
          VanishesEarly T (1 / 16) input.quadraticConn →
          VanishesEarly T (1 / 16) input.quadraticHiggsCurrent →
          VanishesEarly T (1 / 16) input.quadraticMixed →
          VanishesEarly T (1 / 16) Sd → VanishesEarly T (1 / 16) hd →
          IsLocalBlockSupported T (1 / 16) u.xWhite →
          IsLocalBlockSupported T (1 / 16) u.xBlack →
          IsLocalBlockSupported T (1 / 16) u.xHiggs →
          IsLocalBlockSupported T (1 / 16) u.yConn →
          IsLocalBlockSupported T (1 / 16) u.yHiggs →
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
          let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
          let ξ := enhancedDataSize S B ϰ T D
          let h := detBlockSize S B T ϰ Sd hd
          let R := remainderNorm S B T ϰ D u
          let Yn := smoothNorm S B T ϰ u
          let Γ := localMap S B T ϰ χ q p ρ m D Sd hd u
          solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 Γ.xWhite ≤
              ENNReal.ofReal C * (b * ξ * (h + r * R + r * Yn)) ∧
          solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 Γ.xBlack ≤
              ENNReal.ofReal C * (b * ξ * (h + r * R + r * Yn)) ∧
          solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0 Γ.xHiggs ≤
              ENNReal.ofReal C * (b * ξ * (h + r * R + r * Yn)) := by
  classical
  filter_upwards [nlXterms_bilinear_le S] with C₀ hP
  filter_upwards [hP] with ϰ hP
  intro χ hχ
  let Q : Fin 3 → Fin 2 → Bilin := ![specificWhite S, specificBlack S, specificPhi S]
  have hQ (a : Fin 3) : ∀ i, IsYEquivariant S (Q a i) := by
    fin_cases a
    · exact (specific_equivariant S).1
    · exact (specific_equivariant S).2.1
    · exact (specific_equivariant S).2.2.1
  choose C hC hP1 using fun (a : Fin 3 × Fin 2) =>
    hP (Q a.1 a.2) (hQ a.1 a.2) χ hχ (1 / 16) (by norm_num)
  let Csum := ∑ a, C a
  have hCsum : 0 < Csum := Finset.sum_pos (fun a _ => hC a) Finset.univ_nonempty
  refine ⟨1 / 128, by norm_num, le_rfl, Csum, hCsum, ?_⟩
  intro T A₀ B q p' p ρ m input Sd hd u _ hT hTmax hFlow hLoss hq _ hp
    hgConn hgHiggs hQuad hCurrent hMixed hSd hhd hWhite hBlack hHiggs hYConn hYHiggs
    D b r ξ h R Yn Γ
  let g := D.ansatz.linear
  let Wd := localDetY Sd hd
  let Wr := localRemY D u
  have hg : VanishesEarly T (1 / 16) g := by
    intro j hj t ht he
    by_cases hcap : j ≤ m + 1
    · funext x
      simp [g, D, makeEnhancedData, EnhancedAnsatz.linear, hcap,
        hgConn j hj t ht he, hgHiggs j hj t ht he]
    · funext x
      simp [g, D, makeEnhancedData, EnhancedAnsatz.linear, hcap]
  have hWd : VanishesEarly T (1 / 16) Wd := by
    intro j hj t ht he
    funext x
    simp [Wd, localDetY, hSd j hj t ht he, hhd j hj t ht he]
  have hWr : VanishesEarly T (1 / 16) Wr := by
    intro j hj t ht he
    have he' : ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨
        t ≤ (1 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2 ∨ T < t :=
      Or.inr (Or.inl he.le)
    funext x
    simp [Wr, localRemY, D, makeEnhancedData, hQuad j hj t ht he, hCurrent j hj t ht he,
      hMixed j hj t ht he, hWhite j t he', hBlack j t he', hHiggs j t he',
      hYConn j t he', hYHiggs j t he']
  have hgNorm : modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) g ≤ ξ := by
    change _ ≤ enhancedDataSize S B ϰ T D
    unfold enhancedDataSize
    exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans le_self_add)))))
  have hWdNorm :
      solNorm (yAct S) B T (2 * kappaOf ϰ) (-3 * kappaOf ϰ) Wd +
      solNorm (yAct S) B T (1 - 3 * kappaOf ϰ) (-1 + 2 * kappaOf ϰ) Wd ≤ h := by
    refine (add_le_add (localXRows_solNorm_pair_le S B T _ _ Sd hd)
      (localXRows_solNorm_pair_le S B T _ _ Sd hd)).trans ?_
    simp only [h, detBlockSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    exact add_le_add_right (le_self_add : (_ : ℝ≥0∞) ≤ _ + _) _
  have hWrNorm :
      solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr ≤ R :=
    localXRows_solNorm_pair_le S B T _ _ _ _
  have hWeight := localXRows_timeWeight_le ϰ hT (hTmax.trans (by norm_num)) ξ h R Yn
  let F := localXRows_directionForcing S B T (thetaOf ϰ) (m + 1) g (localW Sd hd D u)
  let K := yKernel q p
  let bound := b * ξ * (h + r * R + r * Yn)
  have hDir (a : Fin 3) (i : Fin 2) :
      nlNorm (yAct S) B K χ T (-1 - reg1Of ϰ) 0 (F (Q a) i) ≤
        ENNReal.ofReal (C (a, i)) * bound := by
    refine (hP1 (a, i) (m + 1) hT hTmax hFlow hLoss hp hq hg hWd hWr i).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right ((mul_le_mul' hgNorm
      (add_le_add hWdNorm (mul_le_mul_right hWrNorm _))).trans hWeight) _
  have hSum (a : Fin 3) :
      nlNorm (yAct S) B K χ T (-1 - reg1Of ϰ) 0 (∑ i, F (Q a) i) ≤
        ENNReal.ofReal Csum * bound := by
    rw [Fin.sum_univ_two]
    refine (nlNorm_add_le K χ _ _ _ _).trans ((add_le_add (hDir a 0) (hDir a 1)).trans ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (hC (a, 0)).le (hC (a, 1)).le]
    apply mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_)
    rw [← Fin.sum_univ_two (fun i => C (a, i))]
    change _ ≤ ∑ a, C a
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ => (hC (j, i)).le)
      (Finset.mem_univ a)
  obtain ⟨hWh, hBl, hHi⟩ :=
    localXRows_forcings_eq_sum S B T (thetaOf ϰ) (m + 1) g (localW Sd hd D u)
  refine ⟨?_, ?_, ?_⟩
  · refine (localXRows_guardedDuhamel_le S B T ϰ K hχ _
      (oneFormAct S.bracket) (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V)
      (solBlockNorm_y_fst_le S B T (1 - reg1Of ϰ) 0)).trans ?_
    rw [hWh]
    exact hSum 0
  · refine (localXRows_guardedDuhamel_le S B T ϰ K hχ _
      (oneFormAct S.bracket) (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V)
      (solBlockNorm_y_fst_le S B T (1 - reg1Of ϰ) 0)).trans ?_
    rw [hBl]
    exact hSum 1
  · refine (localXRows_guardedDuhamel_le S B T ϰ K hχ _
      (higgsAct S) (WithLp.sndL 2 ℝ (OneFormVal 𝔤) V)
      (solBlockNorm_y_snd_le S B T (1 - reg1Of ϰ) 0)).trans ?_
    rw [hHi]
    exact hSum 2

end YangMillsGlobal.Proofs
