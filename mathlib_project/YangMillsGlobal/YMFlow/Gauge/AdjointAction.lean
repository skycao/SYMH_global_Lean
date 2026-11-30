/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Gauge.TemporalGauge
public import YangMillsGlobal.YMFlow.Defs
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
import YangMillsGlobal.YMFlow.FlowCalculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The spacetime connection in temporal gauge -/

public section

namespace YangMillsGlobal.TemporalGauge

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

@[expose] noncomputable def transformedConnection (P : Torus2 → 𝔤 →L[ℝ] 𝔤)
    (q U : Torus2 → OneFormVal 𝔤) (x : Torus2) : OneFormVal 𝔤 :=
  WithLp.toLp 2 fun i => P x (U x i - q x i)

omit [FiniteDimensional ℝ 𝔤] in
private theorem partial_action {P : Torus2 → 𝔤 →L[ℝ] 𝔤} {u : Torus2 → 𝔤}
    (hP : Differentiable ℝ (P ∘ torusProj)) (hu : Differentiable ℝ (u ∘ torusProj))
    (i : Fin 2) (x : Torus2) : torusPartial i (fun y => P y (u y)) x =
      P x (torusPartial i u x) + torusPartial i P x (u x) := by
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  have hd := (hP z).hasFDerivAt.clm_apply (hu z).hasFDerivAt
  rw [torusPartial_torusProj (h := fun y => P y (u y)) hd.differentiableAt,
    torusPartial_torusProj (hu z), torusPartial_torusProj (hP z)]
  exact congrArg (fun D : (Fin 2 → ℝ) →L[ℝ] 𝔤 => D (Pi.single i 1)) hd.fderiv

omit [FiniteDimensional ℝ 𝔤] in
private theorem partial_difference {u v : Torus2 → 𝔤} (hu : Differentiable ℝ (u ∘ torusProj))
    (hv : Differentiable ℝ (v ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    torusPartial i (fun y => u y - v y) x = torusPartial i u x - torusPartial i v x := by
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  have hd := (hu z).hasFDerivAt.sub (hv z).hasFDerivAt
  rw [torusPartial_torusProj (h := fun y => u y - v y) hd.differentiableAt,
    torusPartial_torusProj (hu z), torusPartial_torusProj (hv z)]
  exact congrArg (fun D : (Fin 2 → ℝ) →L[ℝ] 𝔤 => D (Pi.single i 1)) hd.fderiv

variable (S : YMHSetting n 𝔤 V) (P : Torus2 → 𝔤 →L[ℝ] 𝔤) (q U : Torus2 → OneFormVal 𝔤)

omit [FiniteDimensional ℝ 𝔤] in
/-- The temporal coefficient of a classical DeTurck solution is smooth up to the time faces. -/
theorem contDiffOn_divFlat [FiniteDimensional ℝ 𝔤] {T : ℝ} (hT : 0 < T)
    {U : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2))
      (Set.Icc 0 T ×ˢ Set.univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => divFlat (U z.1) (torusProj z.2))
      (Set.Icc 0 T ×ˢ Set.univ) := by
  apply ContDiffOn.sum
  intro j _
  apply contDiffOn_torusPartial (f := fun s y => U s y j) hT
  simpa only [ENat.coe_top_add_one, Function.comp_apply, Function.comp_def, PiLp.proj_apply] using
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hU

private theorem action_partial (hP : Differentiable ℝ (P ∘ torusProj))
    {v : Torus2 → 𝔤} (hv : Differentiable ℝ (v ∘ torusProj)) (i : Fin 2) (x : Torus2)
    (hi : torusPartial i P x = (P x).comp (bracketCLM S (q x i))) :
    torusPartial i (fun y => P y (v y)) x = P x (torusPartial i v x + S.bracket (q x i) (v x)) := by
  rw [partial_action hP hv, hi, map_add]
  rfl

theorem transformed_covD (hP : Differentiable ℝ (P ∘ torusProj))
    {v : Torus2 → 𝔤} (hv : Differentiable ℝ (v ∘ torusProj)) (i : Fin 2) (x : Torus2)
    (hi : torusPartial i P x = (P x).comp (bracketCLM S (q x i)))
    (hbr : ∀ v w, P x (S.bracket v w) = S.bracket (P x v) (P x w)) :
    covD S.bracket (transformedConnection P q U) i (fun y => P y (v y)) x =
      P x (covD S.bracket U i v x) := by
  change torusPartial i (fun y => P y (v y)) x + S.bracket (P x (U x i - q x i)) (P x (v x)) = _
  rw [action_partial S P q hP hv i x hi, ← hbr, ← map_add]
  apply congrArg (P x)
  simp only [covD, map_sub, LinearMap.sub_apply]
  abel

theorem transformed_curvature (hP : Differentiable ℝ (P ∘ torusProj))
    (hq : Differentiable ℝ (q ∘ torusProj)) (hU : Differentiable ℝ (U ∘ torusProj))
    (x : Torus2) (i j : Fin 2)
    (hp : ∀ k, torusPartial k P x = (P x).comp (bracketCLM S (q x k)))
    (hbr : ∀ v w, P x (S.bracket v w) = S.bracket (P x v) (P x w))
    (hmc : torusPartial i (fun y => q y j) x - torusPartial j (fun y => q y i) x +
      S.bracket (q x i) (q x j) = 0) :
    curvature S (transformedConnection P q U) x i j = P x (curvature S U x i j) := by
  let c (k : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k
  have hd (k l : Fin 2) : torusPartial k (fun y => transformedConnection P q U y l) x =
      P x (torusPartial k (fun y => U y l) x - torusPartial k (fun y => q y l) x +
        S.bracket (q x k) (U x l - q x l)) := by
    have du : Differentiable ℝ ((fun y => U y l) ∘ torusProj) := (c l).differentiable.comp hU
    have dq : Differentiable ℝ ((fun y => q y l) ∘ torusProj) := (c l).differentiable.comp hq
    change torusPartial k (fun y => P y (U y l - q y l)) x = _
    rw [action_partial S P q hP (v := fun y => U y l - q y l) (du.sub dq) k x (hp k),
      partial_difference du dq]
  unfold curvature
  rw [hd, hd]
  change _ - _ + S.bracket (P x (U x i - q x i)) (P x (U x j - q x j)) = _
  rw [← hbr, ← map_sub, ← map_add]
  apply congrArg (P x)
  rw [show torusPartial i (fun y => q y j) x =
    torusPartial j (fun y => q y i) x - S.bracket (q x i) (q x j) by
      calc
        _ = (torusPartial i (fun y => q y j) x - torusPartial j (fun y => q y i) x +
            S.bracket (q x i) (q x j)) + (torusPartial j (fun y => q y i) x -
              S.bracket (q x i) (q x j)) := by abel
        _ = _ := by rw [hmc, zero_add]]
  simp only [map_sub, LinearMap.sub_apply]
  rw [S.bracket_swap (q x j) (U x i), S.bracket_swap (q x i) (q x j)]
  abel

theorem transformed_covDivCurvature (hP : Differentiable ℝ (P ∘ torusProj))
    (hq : Differentiable ℝ (q ∘ torusProj)) (hU : ContDiff ℝ 2 (U ∘ torusProj))
    (hp : ∀ x k, torusPartial k P x = (P x).comp (bracketCLM S (q x k)))
    (hbr : ∀ x v w, P x (S.bracket v w) = S.bracket (P x v) (P x w))
    (hmc : ∀ x i j, torusPartial i (fun y => q y j) x - torusPartial j (fun y => q y i) x +
      S.bracket (q x i) (q x j) = 0) (x : Torus2) (i : Fin 2) :
    covDivCurvature S (transformedConnection P q U) x i = P x (covDivCurvature S U x i) := by
  have hF (j k) : (fun y => curvature S (transformedConnection P q U) y j k) =
      fun y => P y (curvature S U y j k) := funext fun y =>
    transformed_curvature S P q U hP hq (hU.differentiable (by simp)) y j k
      (hp y) (hbr y) (hmc y j k)
  have hcov (j : Fin 2) : covD S.bracket (transformedConnection P q U) j
      (fun y => curvature S (transformedConnection P q U) y j i) x =
      P x (covD S.bracket U j (fun y => curvature S U y j i) x) := by
    rw [hF]
    exact transformed_covD S P q U hP ((contDiff_curvature S (m := 1) hU j i).differentiable
      (by simp)) j x (hp x j) (hbr x)
  change -(∑ j, covD S.bracket _ j (fun y => curvature S _ y j i) x) =
    P x (-(∑ j, covD S.bracket U j (fun y => curvature S U y j i) x))
  simp only [hcov, map_neg, map_sum]

private theorem time_action {P : ℝ → 𝔤 →L[ℝ] 𝔤} {q U : ℝ → 𝔤} {t : ℝ}
    (w dw v : 𝔤) (hP : HasDerivAt P ((P t).comp (bracketCLM S w)) t)
    (hq : HasDerivAt q (dw + S.bracket (q t) w) t)
    (hU : HasDerivAt U (v + (dw + S.bracket (U t) w)) t) :
    HasDerivAt (fun s => P s (U s - q s)) (P t v) t := by
  convert hP.clm_apply (hU.sub hq) using 1
  simp only [ContinuousLinearMap.comp_apply, bracketCLM_apply, Pi.sub_apply, map_sub, map_add,
    S.bracket_swap (U t) w, S.bracket_swap (q t) w, map_neg]
  abel

/-- The smooth right adjoint transport and its compatible logarithmic derivative remove
the DeTurck term from the time equation. -/
theorem transformed_isYMFlowOn {T : ℝ} {U : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsDeTurckOn S (Set.Icc 0 T) U)
    (P : ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤) (q : ℝ → Torus2 → OneFormVal 𝔤)
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => P z.1 (torusProj z.2))
      (Set.Icc 0 T ×ˢ Set.univ))
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => q z.1 (torusProj z.2))
      (Set.Icc 0 T ×ˢ Set.univ))
    (hPt : ∀ t ∈ interior (Set.Icc 0 T), ∀ x, HasDerivAt (fun s => P s x)
      ((P t x).comp (bracketCLM S (divFlat (U t) x))) t)
    (hqt : ∀ t ∈ interior (Set.Icc 0 T), ∀ x i, HasDerivAt (fun s => q s x i)
      (torusPartial i (divFlat (U t)) x + S.bracket (q t x i) (divFlat (U t) x)) t)
    (hp : ∀ t ∈ interior (Set.Icc 0 T), ∀ x k,
      torusPartial k (P t) x = (P t x).comp (bracketCLM S (q t x k)))
    (hbr : ∀ t ∈ interior (Set.Icc 0 T), ∀ x v w,
      P t x (S.bracket v w) = S.bracket (P t x v) (P t x w))
    (hmc : ∀ t ∈ interior (Set.Icc 0 T), ∀ x i j, torusPartial i (fun y => q t y j) x -
      torusPartial j (fun y => q t y i) x + S.bracket (q t x i) (q t x j) = 0) :
    IsYMFlowOn S (Set.Icc 0 T) (fun t => transformedConnection (P t) (q t) (U t)) := by
  constructor
  · apply (contDiffOn_piLp 2).2
    intro i
    exact hP.clm_apply (((contDiffOn_piLp 2).1 hU.1 i).sub ((contDiffOn_piLp 2).1 hq i))
  · intro t ht x
    have hts := interior_subset ht
    have hdiv := transformed_covDivCurvature S (P t) (q t) (U t)
      ((contDiff_torus_slice hP hts).differentiable (by simp))
      ((contDiff_torus_slice hq hts).differentiable (by simp))
      ((contDiff_torus_slice hU.1 hts).of_le (by simp)) (hp t ht) (hbr t ht) (hmc t ht) x
    let B := fun s => transformedConnection (P s) (q s) (U s)
    have hi (i : Fin 2) : HasDerivAt (fun s => B s x i) (-covDivCurvature S (B t) x i) t := by
      rw [hdiv, ← map_neg]
      apply time_action S _ _ _ (hPt t ht x) (hqt t ht x i)
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).hasFDerivAt.comp_hasDerivAt t
        (hU.2 t ht x)
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.toContinuousLinearMap
    have hvec : HasDerivAt (fun s i => B s x i) (fun i => -covDivCurvature S (B t) x i) t :=
      hasDerivAt_pi.2 hi
    exact L.hasFDerivAt.comp_hasDerivAt t hvec

end YangMillsGlobal.TemporalGauge

end
