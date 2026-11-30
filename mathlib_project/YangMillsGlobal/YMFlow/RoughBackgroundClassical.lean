/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundLinearGain
public import YangMillsGlobal.YMFlow.FlatHeat.TorusJet

import YangMillsGlobal.Heat.PositiveTimeKernel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Classical regularity of the rough background perturbation -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace YangMillsGlobal

section FirstJetMaps

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem continuous_firstJet_value_eval :
    Continuous (fun q : torusC1Submodule X × Torus2 => q.1.1.1 q.2) :=
  continuous_eval.comp
    (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)

private theorem continuous_firstJet_derivative_eval :
    Continuous (fun q : torusC1Submodule X × Torus2 => q.1.1.2 q.2) :=
  continuous_eval.comp
    (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)

private theorem continuous_firstJet_of_eval {P : Type*} [TopologicalSpace P]
    {f : P → torusC1Submodule X}
    (hv : Continuous (fun q : P × Torus2 => (f q.1).1.1 q.2))
    (hd : Continuous (fun q : P × Torus2 => (f q.1).1.2 q.2)) :
    Continuous f := by
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  exact (ContinuousMap.continuous_of_continuous_uncurry (fun p => (f p).1.1) hv).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry (fun p => (f p).1.2) hd)

private noncomputable def mapFirstJet (F : X → Y) (hF : ContDiff ℝ 1 F) (u : torusC1Submodule X) :
    torusC1Submodule Y :=
  torusFirstJet (fun x => F (u.1.1 x)) (hF.comp (contDiff_torusC1Value u))

private theorem mapFirstJet_derivative (F : X → Y) (hF : ContDiff ℝ 1 F)
    (u : torusC1Submodule X) (x : Torus2) :
    (mapFirstJet F hF u).1.2 x = (fderiv ℝ F (u.1.1 x)).comp (u.1.2 x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have h := (hF.differentiable (by simp) (u.1.1 (torusProj y))).hasFDerivAt.comp y (u.2 y)
  exact ((mapFirstJet F hF u).2 y).unique h

private theorem continuous_mapFirstJet (F : X → Y) (hF : ContDiff ℝ 1 F) :
    Continuous (mapFirstJet F hF) := by
  apply continuous_firstJet_of_eval
  · exact hF.continuous.comp continuous_firstJet_value_eval
  · have h := ((contDiff_one_iff_fderiv.mp hF).2.comp
        (continuous_firstJet_value_eval (X := X))).clm_comp
        (continuous_firstJet_derivative_eval (X := X))
    exact h.congr fun q => (mapFirstJet_derivative F hF q.1 q.2).symm

private noncomputable def pairFirstJet (u : torusC1Submodule X) (v : torusC1Submodule Y) :
    torusC1Submodule (X × Y) :=
  torusFirstJet (fun x => (u.1.1 x, v.1.1 x))
    ((contDiff_torusC1Value u).prodMk (contDiff_torusC1Value v))

private theorem pairFirstJet_derivative (u : torusC1Submodule X) (v : torusC1Submodule Y)
    (x : Torus2) : (pairFirstJet u v).1.2 x = (u.1.2 x).prod (v.1.2 x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  exact ((pairFirstJet u v).2 y).unique ((u.2 y).prodMk (v.2 y))

private theorem continuous_pairFirstJet :
    Continuous (fun p : torusC1Submodule X × torusC1Submodule Y => pairFirstJet p.1 p.2) := by
  apply continuous_firstJet_of_eval
  · exact (continuous_firstJet_value_eval.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_firstJet_value_eval.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  · let L := ContinuousLinearMap.prodL (𝕜 := ℝ) (S := ℝ) (E := Fin 2 → ℝ) (F := X) (G := Y)
    have h := L.continuous.comp ((continuous_firstJet_derivative_eval.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_firstJet_derivative_eval.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    exact h.congr fun q => (pairFirstJet_derivative q.1.1 q.1.2 q.2).symm

end FirstJetMaps

section Coefficients

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance backgroundClassicalEndGroup :
    NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance backgroundClassicalEndSpace :
    NormedSpace ℝ (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- Insert one component into the one-form carrier with its frozen norm. -/
@[expose] noncomputable def backgroundFormInsert (i : Fin 2) : 𝔤 →L[ℝ] OneFormVal 𝔤 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => 𝔤) i)

omit [FiniteDimensional ℝ 𝔤] in
private theorem backgroundFormInsert_apply (k i : Fin 2) (v : 𝔤) :
    backgroundFormInsert k v i = (Pi.single k v : Fin 2 → 𝔤) i := rfl

/-- The coefficient of the (k)-th ordinary spatial derivative in the
quadratic DeTurck term. The coefficient depends only on the value. -/
@[expose] noncomputable def deturckValueDrift (S : YMHSetting n 𝔤 V) (k : Fin 2)
    (v : OneFormVal 𝔤) : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
  let act := S.bracket.toContinuousBilinearMap
  let P (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  (2 : ℝ) • (∑ i, (backgroundFormInsert i).comp ((act (v k)).comp (P i))) -
    (backgroundFormInsert k).comp (∑ j, (act (v j)).comp (P j))

theorem deturckValueDrift_apply (S : YMHSetting n 𝔤 V) (k : Fin 2) (v w : OneFormVal 𝔤)
    (i : Fin 2) : deturckValueDrift S k v w i =
      (2 : ℝ) • S.bracket (v k) (w i) -
        (if i = k then ∑ j, S.bracket (v j) (w j) else 0) := by
  simp only [deturckValueDrift, sub_apply, smul_apply, PiLp.sub_apply, PiLp.smul_apply,
    sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply, backgroundFormInsert_apply,
    S.bracket.toContinuousBilinearMap_apply]
  fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_two, PiLp.add_apply, backgroundFormInsert_apply]

private theorem contDiff_deturckValueDrift (S : YMHSetting n 𝔤 V) (k : Fin 2) :
    ContDiff ℝ 1 (deturckValueDrift S k) := by
  let act := S.bracket.toContinuousBilinearMap
  let P (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hAct (j : Fin 2) : ContDiff ℝ 1 (fun v : OneFormVal 𝔤 => act (v j)) :=
    act.contDiff.comp (P j).contDiff
  have hFirst (i : Fin 2) : ContDiff ℝ 1 (fun v : OneFormVal 𝔤 =>
      (backgroundFormInsert i).comp ((act (v k)).comp (P i))) :=
    contDiff_const.clm_comp ((hAct k).clm_comp contDiff_const)
  have hSecond (j : Fin 2) : ContDiff ℝ 1 (fun v : OneFormVal 𝔤 => (act (v j)).comp (P j)) :=
    (hAct j).clm_comp contDiff_const
  exact ((ContDiff.sum fun i _ => hFirst i).const_smul (2 : ℝ)).sub
    (contDiff_const.clm_comp (ContDiff.sum fun j _ => hSecond j))

/-- The actual ordinary drift coefficient relative to the background. -/
@[expose] noncomputable def backgroundDriftField (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (k : Fin 2) (x : Torus2) :
    OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
  covLapCurvFirstOrder S.bracket.toContinuousBilinearMap B k x + deturckValueDrift S k (u x)

/-- The zeroth-order polynomial in the linear curvature potential and
the background and perturbation values. -/
@[expose] noncomputable def backgroundPotentialValue (S : YMHSetting n 𝔤 V)
    (a : (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) × OneFormVal 𝔤 × OneFormVal 𝔤) :
    OneFormVal 𝔤 :=
  a.1 a.2.2 + WithLp.toLp 2 (fun i => ∑ j,
    ((2 : ℝ) • S.bracket (a.2.2 j) (S.bracket (a.2.1 j) (a.2.2 i)) -
      S.bracket (a.2.2 j) (S.bracket (a.2.1 i) (a.2.2 j)) +
      S.bracket (a.2.2 j) (S.bracket (a.2.2 j) (a.2.2 i))))

private theorem contDiff_backgroundPotentialValue (S : YMHSetting n 𝔤 V) :
    ContDiff ℝ 1 (backgroundPotentialValue S) := by
  let A := (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) × OneFormVal 𝔤 × OneFormVal 𝔤
  let P (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hu : ContDiff ℝ 1 (fun a : A => a.2.2) := contDiff_snd.comp contDiff_snd
  have hB : ContDiff ℝ 1 (fun a : A => a.2.1) := contDiff_fst.comp contDiff_snd
  have hU (j : Fin 2) : ContDiff ℝ 1 (fun a : A => a.2.2 j) := (P j).contDiff.comp hu
  have hB' (j : Fin 2) : ContDiff ℝ 1 (fun a : A => a.2.1 j) := (P j).contDiff.comp hB
  have hBr {f g : A → 𝔤} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
      ContDiff ℝ 1 (fun a => S.bracket (f a) (g a)) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp hf).clm_apply hg
  have hPoly (i : Fin 2) : ContDiff ℝ 1 (fun a : A => ∑ j,
    ((2 : ℝ) • S.bracket (a.2.2 j) (S.bracket (a.2.1 j) (a.2.2 i)) -
      S.bracket (a.2.2 j) (S.bracket (a.2.1 i) (a.2.2 j)) +
      S.bracket (a.2.2 j) (S.bracket (a.2.2 j) (a.2.2 i)))) := by
    apply ContDiff.sum (s := Finset.univ)
    intro j _
    exact (((hBr (hU j) (hBr (hB' j) (hU i))).const_smul (2 : ℝ)).sub
      (hBr (hU j) (hBr (hB' i) (hU j)))).add (hBr (hU j) (hBr (hU j) (hU i)))
  exact (contDiff_fst.clm_apply hu).add
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.contDiff.comp
      (contDiff_pi.mpr hPoly))

/-- The actual potential depends on the perturbation value and the
background, with one spatial derivative of the background. -/
@[expose] noncomputable def backgroundPotentialField (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) : OneFormVal 𝔤 :=
  backgroundPotentialValue S
    (covLapCurvZerothOrder S S.bracket.toContinuousBilinearMap B x, B x, u x)

omit [FiniteDimensional ℝ 𝔤] in
private theorem torusPartial_firstJet_component (J : torusC1Submodule (OneFormVal 𝔤))
    (k i : Fin 2) (x : Torus2) :
    torusPartial k (fun y => J.1.1 y i) x = torusPartial k J.1.1 x i := by
  rw [torusPartial_eq_torusC1Submodule_snd]
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have h := L.hasFDerivAt.comp y (J.2 y)
  change HasFDerivAt ((fun x => J.1.1 x i) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

/-- Split the actual flat-coordinate forcing into ordinary drift and
potential on a genuine first jet. -/
theorem backgroundFlatForcing_eq_drift_add_potential (S : YMHSetting n 𝔤 V)
    (B : Torus2 → OneFormVal 𝔤) (J : torusC1Submodule (OneFormVal 𝔤)) (x : Torus2) :
    backgroundFlatForcing S B J.1.1 x =
      (∑ k, backgroundDriftField S B J.1.1 k x (torusPartial k J.1.1 x)) +
        backgroundPotentialField S B J.1.1 x := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [backgroundFlatForcing, backgroundDriftField, backgroundPotentialField,
      backgroundPotentialValue, backgroundDeturckForce, Fin.sum_univ_two, PiLp.add_apply,
      covLapCurvFirstOrder_apply, deturckValueDrift_apply, covD, map_add, smul_add,
      torusPartial_firstJet_component] <;> abel

/-- The actual drift and potential form continuous first-jet paths on
positive tails whenever the perturbation does. Their values are the
coefficients of the true flat-coordinate forcing. -/
theorem exists_backgroundDriftPotentialFirstJets (S : YMHSetting n 𝔤 V)
    {T T₀ : ℝ} (hT : 0 ≤ T) (hT₀ : 0 < T₀) (hTT : T ≤ T₀)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    (J : Icc (0 : ℝ) T → torusC1Submodule (OneFormVal 𝔤))
    (hJ : Continuous (fun t : Ioc (0 : ℝ) T => J ⟨t, t.property.1.le, t.property.2⟩)) :
    ∃ A : Fin 2 → ℝ → torusC1Submodule (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤),
      ∃ Q : ℝ → torusC1Submodule (OneFormVal 𝔤),
        (∀ j, ContinuousOn (A j) (Ioc 0 T)) ∧ ContinuousOn Q (Ioc 0 T) ∧
        ∀ s ∈ Ioc 0 T, ∀ x : Torus2,
          (∀ j, (A j s).1.1 x = backgroundDriftField S (B s) (J (projIcc 0 T hT s)).1.1 j x) ∧
          (Q s).1.1 x = backgroundPotentialField S (B s) (J (projIcc 0 T hT s)).1.1 x := by
  let I₀ := Icc (0 : ℝ) T₀
  let act := S.bracket.toContinuousBilinearMap
  have hB₁ : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (I₀ ×ˢ univ) := hB.1.of_le (by simp)
  have hB₂ : ContDiffOn ℝ (1 + 1) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (I₀ ×ˢ univ) := hB.1.of_le (by simp)
  have hD (j : Fin 2) : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) =>
      covLapCurvFirstOrder act (B p.1) j (torusProj p.2)) (I₀ ×ˢ univ) :=
    contDiffOn_covLapCurvFirstOrder_lift act hB₁ j
  have hC : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) =>
      covLapCurvZerothOrder S act (B p.1) (torusProj p.2)) (I₀ ×ˢ univ) :=
    contDiffOn_covLapCurvZerothOrder_lift S act hT₀ hB₂
  let B₁ := torusC1SlabOfContDiffOn hT₀ hB₁
  let D (j : Fin 2) := torusC1SlabOfContDiffOn hT₀
    (f := fun t x => covLapCurvFirstOrder act (B t) j x) (hD j)
  let C := torusC1SlabOfContDiffOn hT₀
    (f := fun t x => covLapCurvZerothOrder S act (B t) x) hC
  let ρ (s : ℝ) := projIcc 0 T hT s
  let ρ₀ (s : ℝ) : I₀ := ⟨ρ s, (ρ s).property.1, (ρ s).property.2.trans hTT⟩
  have hρ₀ : Continuous ρ₀ :=
    (continuous_subtype_val.comp (continuous_projIcc (h := hT))).subtype_mk _
  let u (s : ℝ) := J (ρ s)
  have hu : ContinuousOn u (Ioc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply hJ.congr
    intro s
    change J ⟨(s : ℝ), s.property.1.le, s.property.2⟩ = J (ρ s)
    rw [show ρ s = ⟨(s : ℝ), s.property.1.le, s.property.2⟩ from
      projIcc_of_mem hT ⟨s.property.1.le, s.property.2⟩]
  let A (j : Fin 2) (s : ℝ) := D j (ρ₀ s) +
    mapFirstJet (deturckValueDrift S j) (contDiff_deturckValueDrift S j) (u s)
  let Q (s : ℝ) := mapFirstJet (backgroundPotentialValue S) (contDiff_backgroundPotentialValue S)
    (pairFirstJet (C (ρ₀ s)) (pairFirstJet (B₁ (ρ₀ s)) (u s)))
  have hA (j : Fin 2) : ContinuousOn (A j) (Ioc 0 T) :=
    ((D j).continuous.comp hρ₀).continuousOn.add
      ((continuous_mapFirstJet _ (contDiff_deturckValueDrift S j)).comp_continuousOn hu)
  have hQ : ContinuousOn Q (Ioc 0 T) := by
    have hBU : ContinuousOn (fun s => pairFirstJet (B₁ (ρ₀ s)) (u s)) (Ioc 0 T) :=
      continuous_pairFirstJet.comp_continuousOn (((B₁.continuous.comp hρ₀).continuousOn).prodMk hu)
    have hAll : ContinuousOn (fun s => pairFirstJet (C (ρ₀ s)) (pairFirstJet (B₁ (ρ₀ s)) (u s)))
        (Ioc 0 T) :=
      continuous_pairFirstJet.comp_continuousOn (((C.continuous.comp hρ₀).continuousOn).prodMk hBU)
    exact (continuous_mapFirstJet _ (contDiff_backgroundPotentialValue S)).comp_continuousOn hAll
  refine ⟨A, Q, hA, hQ, ?_⟩
  intro s hs x
  have hρs : (ρ₀ s : ℝ) = s :=
    congrArg Subtype.val (projIcc_of_mem hT ⟨hs.1.le, hs.2⟩)
  constructor
  · intro j
    change (D j (ρ₀ s)).1.1 x + deturckValueDrift S j ((u s).1.1 x) = _
    have hVal := torusC1SlabOfContDiffOn_apply hT₀
      (f := fun t x => covLapCurvFirstOrder act (B t) j x) (hD j) (ρ₀ s) x
    change (D j (ρ₀ s)).1.1 x = covLapCurvFirstOrder act (B (ρ₀ s)) j x at hVal
    rw [hVal, hρs]
    rfl
  · change backgroundPotentialValue S ((C (ρ₀ s)).1.1 x, (B₁ (ρ₀ s)).1.1 x, (u s).1.1 x) = _
    have hV := torusC1SlabOfContDiffOn_apply hT₀
      (f := fun t x => covLapCurvZerothOrder S act (B t) x) hC (ρ₀ s) x
    have hW := torusC1SlabOfContDiffOn_apply hT₀ hB₁ (ρ₀ s) x
    change (C (ρ₀ s)).1.1 x = covLapCurvZerothOrder S act (B (ρ₀ s)) x at hV
    change (B₁ (ρ₀ s)).1.1 x = B (ρ₀ s) x at hW
    rw [hV, hW, hρs]
    rfl

end Coefficients

section SecondSpatialJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If each coordinate derivative of a first jet has a first jet, the
original periodic function has a twice continuously differentiable lift. -/
theorem contDiff_two_of_torusFirstJet_partials (u : torusC1Submodule E)
    (v : Fin 2 → torusC1Submodule E)
    (hv : ∀ j, (v j).1.1 = torusFirstJetPartialCLM j u) :
    ContDiff ℝ 2 (u.1.1 ∘ torusProj) := by
  have h0 := (contDiff_torusC1Value u).differentiable (by norm_num)
  have h1 (j : Fin 2) : ContDiff ℝ 1 (torusPartial j u.1.1 ∘ torusProj) := by
    have hEq : torusPartial j u.1.1 = ((v j).1.1 : Torus2 → E) := by
      funext x
      rw [hv j, torusFirstJetPartialCLM_apply]
    rw [hEq]
    exact contDiff_torusC1Value (v j)
  have hForm : fderiv ℝ (u.1.1 ∘ torusProj) = torusSpatialDerivative u.1.1 ∘ torusProj :=
    funext fun y => (torusSpatialDerivative_torusProj (h0 y)).symm
  have hD : ContDiff ℝ 1 (fderiv ℝ (u.1.1 ∘ torusProj)) := by
    rw [hForm]
    change ContDiff ℝ 1 (fun y : Fin 2 → ℝ => ∑ j : Fin 2,
      (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight
        (torusPartial j u.1.1 (torusProj y)))
    apply ContDiff.sum (s := Finset.univ)
    intro j _
    exact ((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E) _).contDiff.comp (h1 j)
  have h : ContDiff ℝ (1 + 1) (u.1.1 ∘ torusProj) :=
    contDiff_succ_iff_fderiv.mpr ⟨h0, by simp, hD⟩
  simpa only [one_add_one_eq_two] using h

/-- The continuous Laplacian is the sum of the matching coordinate
derivatives of the continuously lifted first derivatives. -/
theorem flatLaplacianMap_eq_sum_of_firstJets (u : torusC1Submodule E)
    (v : Fin 2 → torusC1Submodule E)
    (hv : ∀ j, (v j).1.1 = torusFirstJetPartialCLM j u)
    (hu : ContDiff ℝ 2 (u.1.1 ∘ torusProj)) :
    flatLaplacianMap u.1.1 hu = ∑ j, torusFirstJetPartialCLM j (v j) := by
  apply ContinuousMap.ext
  intro x
  change (∑ j, torusPartial j (torusPartial j u.1.1) x) =
    (∑ j, torusFirstJetPartialCLM j (v j) x)
  apply Finset.sum_congr rfl
  intro j _
  rw [torusFirstJetPartialCLM_apply]
  have hEq : ((v j).1.1 : Torus2 → E) = torusPartial j u.1.1 := by
    funext y
    rw [hv j, torusFirstJetPartialCLM_apply]
  rw [hEq]

end SecondSpatialJet

section ShortPositiveWindow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance classicalWindowEndGroup :
    NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance classicalWindowEndSpace :
    NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- A sufficiently short positive window of the restarted rough equation
admits continuous first jets of its spatial derivatives. The coefficient
bound is on the known drift and the corresponding spatial derivatives. -/
theorem exists_roughMildFirstJetPartials_short (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ {κ b T : ℝ}
      (_hκ : 0 < κ) (hT : 0 ≤ T), T ≤ 1 → b < 1 →
      ∀ {u₀ : TestDual E}, u₀ ∈ negHolderSpace (-κ) →
      ∀ (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (J : Icc (0 : ℝ) T → torusC1Submodule E),
        Continuous (fun t : Ioc (0 : ℝ) T => J ⟨t, t.property.1.le, t.property.2⟩) →
        (∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
          (J ⟨t, t.property.1.le, t.property.2⟩).1.1 x =
            heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x) →
        ∀ (A : Fin 2 → ℝ → torusC1Submodule (E →L[ℝ] E)) (Q : ℝ → torusC1Submodule E),
        (∀ j, ContinuousOn (A j) (Ioc 0 T)) → ContinuousOn Q (Ioc 0 T) →
        (∀ s ∈ Ioc 0 T, roughHeatUnweight hT b f s =
          (∑ j, torusFieldApply (A j s).1.1
            (torusFirstJetPartialCLM j (J (projIcc 0 T hT s)))) + (Q s).1.1) →
        ∀ {a c : ℝ}, 0 < a → a ≤ c → c ≤ T → c - a ≤ δ →
        (∀ j s, s ∈ Icc a c → ∀ x,
          ‖(A j s).1.1 x‖ ≤ M ∧ ‖torusFirstJetPartialCLM j (A j s) x‖ ≤ M) →
        ∃ W : Fin 2 → C(Ioc a c, torusC1Submodule E),
          ∀ i t, (W i t).1.1 = torusFirstJetPartialCLM i (J (projIcc 0 T hT t)) := by
  obtain ⟨δ, hδ, hGain⟩ := exists_positiveFirstJet_of_inhomogeneousDriftMild_short (E := E) M hM
  refine ⟨δ, hδ, ?_⟩
  intro κ b T hκ hT hT₁ hb u₀ hu₀ f J hJc hJ A Q hA hQ hF a c ha hac hcT hlen hBound
  let l := c - a
  let I := Icc (0 : ℝ) l
  have hl : 0 ≤ l := sub_nonneg.mpr hac
  let z : I := ⟨0, le_rfl, hl⟩
  have hClock (s : I) : a + (s : ℝ) ∈ Icc a c := by
    refine ⟨le_add_of_nonneg_right s.property.1, ?_⟩
    have he := s.property.2
    dsimp only [l] at he
    linarith only [he]
  let τ (s : I) : Ioc 0 T :=
    ⟨a + s, ha.trans_le (hClock s).1, (hClock s).2.trans hcT⟩
  have hτ : Continuous τ := (continuous_const.add continuous_subtype_val).subtype_mk _
  let K (s : I) := J (projIcc 0 T hT (a + (s : ℝ)))
  have hKval (s : I) : K s = J ⟨τ s, (τ s).property.1.le, (τ s).property.2⟩ := by
    change J (projIcc 0 T hT (a + (s : ℝ))) = _
    rw [projIcc_of_mem hT ⟨(τ s).property.1.le, (τ s).property.2⟩]
  have hK : Continuous K := (hJc.comp hτ).congr fun s => (hKval s).symm
  let A' (j : Fin 2) : C(I, torusC1Submodule (E →L[ℝ] E)) :=
    ⟨fun s => A j (a + (s : ℝ)), (hA j).comp_continuous
      (continuous_const.add continuous_subtype_val) (fun s => (τ s).property)⟩
  let Q' : C(I, torusC1Submodule E) :=
    ⟨fun s => Q (a + (s : ℝ)), hQ.comp_continuous (continuous_const.add continuous_subtype_val)
      (fun s => (τ s).property)⟩
  have h' (j : Fin 2) (s : I) (x : Torus2) :
      ‖(A' j s).1.1 x‖ ≤ M ∧ ‖torusFirstJetPartialCLM j (A' j s) x‖ ≤ M :=
    hBound j (a + s) (hClock s) x
  let w (i : Fin 2) : C(I, C(Torus2, E)) :=
    ⟨fun s => torusFirstJetPartialCLM i (K s), (torusFirstJetPartialCLM i).continuous.comp hK⟩
  let g (i : Fin 2) (s : I) :=
    (∑ j, torusFieldApply (torusFirstJetPartialCLM i (A' j s)) (w j s)) +
      torusFirstJetPartialCLM i (Q' s)
  have hg (i : Fin 2) : Continuous (g i) := by
    apply Continuous.add _ ((torusFirstJetPartialCLM i).continuous.comp Q'.continuous)
    apply continuous_finsetSum
    intro j _
    exact continuous_joint_torusFieldApply.comp
      (((torusFirstJetPartialCLM i).continuous.comp (A' j).continuous).prodMk (w j).continuous)
  let G (i : Fin 2) : C(I, C(Torus2, E)) := ⟨g i, hg i⟩
  have hEq (i : Fin 2) (s : I) : w i s =
      flatHeatOperator s (w i z) + inhomogeneousDriftDuhamel hl A' (G i) (w i) s := by
    have hτz : ((τ z : Ioc (0 : ℝ) T) : ℝ) = a := add_zero _
    have hsτ : ((τ s : Ioc (0 : ℝ) T) : ℝ) - a = s := by dsimp only [τ]; ring
    have hrel : ((τ z : Ioc (0 : ℝ) T) : ℝ) ≤ τ s := hτz ▸ (hClock s).1
    have hOrig := roughMildFirstJetPartial_restart_divergence hκ hT hT₁ hb hu₀ f J hJ A Q hF
      (τ z) (τ s) hrel i
    have hsub : ((τ s : Ioc (0 : ℝ) T) : ℝ) - τ z = s := by rw [hτz, hsτ]
    rw [← hKval s, ← hKval z, hsub, hτz] at hOrig
    let F (y : ℝ) : C(Torus2, E) :=
      (∑ j, flatHeatEvolutionPartial j (a + (s : ℝ) - y)
        (torusFieldApply (A j y).1.1 (torusFirstJetPartialCLM i (J (projIcc 0 T hT y))))) +
      flatHeatOperator (a + (s : ℝ) - y)
        ((∑ j, (torusFieldApply (torusFirstJetPartialCLM i (A j y))
              (torusFirstJetPartialCLM j (J (projIcc 0 T hT y))) -
            torusFieldApply (torusFirstJetPartialCLM j (A j y))
              (torusFirstJetPartialCLM i (J (projIcc 0 T hT y))))) +
          torusFirstJetPartialCLM i (Q y))
    change w i s = flatHeatOperator s (w i z) + ∫ y in a..a + (s : ℝ), F y at hOrig
    rw [hOrig, inhomogeneousDriftDuhamel]
    apply congrArg (fun p : C(Torus2, E) => flatHeatOperator s (w i z) + p)
    rw [← show (∫ y in 0..(s : ℝ), F (a + y)) = ∫ y in a..a + (s : ℝ), F y by
      simpa only [add_zero] using
        intervalIntegral.integral_comp_add_left (a := 0) (b := (s : ℝ)) (f := F) a]
    apply intervalIntegral.integral_congr_Ioo_of_le s.property.1
    intro y hy
    let q : I := ⟨y, hy.1.le, hy.2.le.trans s.property.2⟩
    have hq : projIcc 0 l hl y = q := projIcc_of_mem hl q.property
    have hdelay : a + (s : ℝ) - (a + y) = (s : ℝ) - y := by ring
    change F (a + y) = inhomogeneousDriftIntegrand hl A' (G i) (w i) s y
    rw [inhomogeneousDriftIntegrand, hq]
    simp only [F, hdelay, Finset.sum_sub_distrib]
    congr 1
    apply congrArg (flatHeatOperator ((s : ℝ) - y))
    change _ = g i q - _
    dsimp only [g, A', Q', w, K, q, ContinuousMap.coe_mk]
    abel
  have hJets (i : Fin 2) := hGain hl hlen A' h' (w i z) (G i) (w i) (hEq i)
  choose W hW using hJets
  let θ (t : Ioc a c) : Ioc (0 : ℝ) l :=
    ⟨(t : ℝ) - a, sub_pos.mpr t.property.1, sub_le_sub_right t.property.2 a⟩
  let θc : C(Ioc a c, Ioc (0 : ℝ) l) :=
    ⟨θ, (continuous_subtype_val.sub continuous_const).subtype_mk _⟩
  refine ⟨fun i => (W i).comp θc, ?_⟩
  intro i t
  have hθ : a + ((θ t : Ioc (0 : ℝ) l) : ℝ) = t := by dsimp only [θ]; ring
  change (W i (θ t)).1.1 = _
  rw [hW i (θ t)]
  change torusFirstJetPartialCLM i (J (projIcc 0 T hT (a + (θ t : ℝ)))) = _
  rw [hθ]

omit [CompleteSpace E] in
private theorem exists_bound_driftFirstJets_on_tail {a T : ℝ} (ha : 0 < a)
    (A : Fin 2 → ℝ → torusC1Submodule (E →L[ℝ] E))
    (hA : ∀ j, ContinuousOn (A j) (Ioc 0 T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j s, s ∈ Icc a T → ∀ x,
      ‖(A j s).1.1 x‖ ≤ M ∧ ‖torusFirstJetPartialCLM j (A j s) x‖ ≤ M := by
  let I := Icc a T
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hOne (j : Fin 2) : ∃ M : ℝ, ∀ (s : I) (x : Torus2),
      ‖(A j s).1.1 x‖ ≤ M ∧ ‖torusFirstJetPartialCLM j (A j s) x‖ ≤ M := by
    have hJ : Continuous (fun s : I => A j s) :=
      (hA j).comp_continuous continuous_subtype_val fun s =>
        ⟨ha.trans_le s.property.1, s.property.2⟩
    have hv : Continuous (fun p : I × Torus2 => (A j p.1).1.1 p.2) :=
      continuous_firstJet_value_eval.comp ((hJ.comp continuous_fst).prodMk continuous_snd)
    have hd : Continuous (fun p : I × Torus2 => torusFirstJetPartialCLM j (A j p.1) p.2) :=
      continuous_eval.comp
        ((((torusFirstJetPartialCLM j).continuous.comp hJ).comp continuous_fst).prodMk
          continuous_snd)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hv.prodMk hd).continuousOn
    refine ⟨M, fun s x => ?_⟩
    exact max_le_iff.mp (hM (s, x) (mem_univ _))
  choose M hM using hOne
  let L := max 0 (max (M 0) (M 1))
  refine ⟨L, le_max_left .., ?_⟩
  intro j s hs x
  have h : M j ≤ L := by
    apply le_trans _ (le_max_right _ _)
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact ⟨(hM j ⟨s, hs⟩ x).1.trans h, (hM j ⟨s, hs⟩ x).2.trans h⟩

/-- The continuous spatial first jets of the derivatives are compatible
on overlapping windows. They give continuous graph-valued paths on the
whole positive part of the original slab. -/
theorem exists_roughMildFirstJetPartials_positive {κ b T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T)
    (hT₁ : T ≤ 1) (hb : b < 1) {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hJc : Continuous (fun t : Ioc (0 : ℝ) T => J ⟨t, t.property.1.le, t.property.2⟩))
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.property.1.le, t.property.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
    (A : Fin 2 → ℝ → torusC1Submodule (E →L[ℝ] E)) (Q : ℝ → torusC1Submodule E)
    (hA : ∀ j, ContinuousOn (A j) (Ioc 0 T)) (hQ : ContinuousOn Q (Ioc 0 T))
    (hF : ∀ s ∈ Ioc 0 T, roughHeatUnweight hT b f s =
      (∑ j, torusFieldApply (A j s).1.1
        (torusFirstJetPartialCLM j (J (projIcc 0 T hT s)))) + (Q s).1.1) :
    ∃ W : Fin 2 → C(Ioc 0 T, torusC1Submodule E),
      ∀ i (t : Ioc (0 : ℝ) T), (W i t).1.1 =
        torusFirstJetPartialCLM i (J (projIcc 0 T hT t)) := by
  let I := Ioc (0 : ℝ) T
  have hLocal (t : I) : ∃ a c : ℝ, ∃ W : Fin 2 → C(Ioc a c, torusC1Submodule E),
      (t : ℝ) ∈ Ioc a c ∧ (fun p : I => (p : ℝ)) ⁻¹' Ioc a c ∈ 𝓝 t ∧
      ∀ i (s : Ioc a c), (W i s).1.1 = torusFirstJetPartialCLM i (J (projIcc 0 T hT s)) := by
    have hpos : 0 < (t : ℝ) := t.property.1
    obtain ⟨M, hM, hBound⟩ := exists_bound_driftFirstJets_on_tail (half_pos hpos) A hA
    obtain ⟨δ, hδ, hJets⟩ := exists_roughMildFirstJetPartials_short (E := E) M hM
    let ε := min ((t : ℝ) / 4) (δ / 4)
    have hε : 0 < ε := lt_min (div_pos hpos (by norm_num)) (div_pos hδ.1 (by norm_num))
    have hε₀ : ε ≤ (t : ℝ) / 4 := min_le_left _ _
    have hεδ : ε ≤ δ / 4 := min_le_right _ _
    let a := (t : ℝ) - ε
    let c := min T ((t : ℝ) + ε)
    have ha : 0 < a := by dsimp only [a]; linarith only [hpos, hε₀]
    have ha₀ : (t : ℝ) / 2 ≤ a := by dsimp only [a]; linarith only [hpos, hε₀]
    have hat : a < (t : ℝ) := sub_lt_self _ hε
    have htc : (t : ℝ) ≤ c := le_min t.property.2 (le_add_of_nonneg_right hε.le)
    have hcT : c ≤ T := min_le_left _ _
    have hlen : c - a ≤ δ := by
      have hc : c ≤ (t : ℝ) + ε := min_le_right _ _
      dsimp only [a]
      linarith only [hc, hεδ, hδ.1]
    obtain ⟨W, hW⟩ := hJets hκ hT hT₁ hb hu₀ f J hJc hJ A Q hA hQ hF ha
      (hat.le.trans htc) hcT hlen (fun j s hs x => hBound j s ⟨ha₀.trans hs.1, hs.2.trans hcT⟩ x)
    have hL : (fun p : I => (p : ℝ)) ⁻¹' Ioi a ∈ 𝓝 t :=
      (isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hat
    have hR : (fun p : I => (p : ℝ)) ⁻¹' Iio ((t : ℝ) + ε) ∈ 𝓝 t :=
      (isOpen_Iio.preimage continuous_subtype_val).mem_nhds (lt_add_of_pos_right _ hε)
    have hN : (fun p : I => (p : ℝ)) ⁻¹' Ioc a c ∈ 𝓝 t := by
      filter_upwards [hL, hR] with p hp₁ hp₂
      exact ⟨hp₁, le_min p.property.2 (le_of_lt hp₂)⟩
    exact ⟨a, c, W, ⟨hat, htc⟩, hN, hW⟩
  choose a c V hV₀ hVN hVE using hLocal
  let W (i : Fin 2) (t : I) := V t i ⟨t, hV₀ t⟩
  have hWc (i : Fin 2) : Continuous (W i) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let N := (fun p : I => (p : ℝ)) ⁻¹' Ioc (a t) (c t)
    have hOn : ContinuousOn (W i) N := by
      rw [continuousOn_iff_continuous_domRestrict]
      let e (p : N) : Ioc (a t) (c t) := ⟨(p.1 : ℝ), p.property⟩
      have he : Continuous e := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      apply ((V t i).continuous.comp he).congr
      intro p
      change V t i (e p) = V p.1 i ⟨(p.1 : ℝ), hV₀ p.1⟩
      apply torusC1_ext_value
      intro x
      exact congrArg (fun f : C(Torus2, E) => f x)
        ((hVE t i (e p)).trans (hVE p.1 i ⟨(p.1 : ℝ), hV₀ p.1⟩).symm)
    exact hOn.continuousAt (hVN t)
  exact ⟨fun i => ⟨W i, hWc i⟩, fun i t => hVE t i ⟨t, hV₀ t⟩⟩

end ShortPositiveWindow

section PositiveClassical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem roughMildFirstJet_value_restart' {κ b T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T)
    (hT₁ : T ≤ 1) (hb : b < 1) {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.property.1.le, t.property.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
    {r s : ℝ} (hr : r ∈ Ioc 0 T) (hs : s ∈ Ioc 0 T) (hrs : r ≤ s) :
    (J (projIcc 0 T hT s)).1.1 = flatHeatOperator (s - r) (J (projIcc 0 T hT r)).1.1 +
      ∫ v in r..s, flatHeatOperator (s - v) (roughHeatUnweight hT b f v) := by
  obtain ⟨_, _, _, g, _, hg⟩ := exists_contNegHolderOn_flatHeatTrace hκ hT hT₁ hu₀
  have hFree : flatHeatOperator (s - r) (g r) = g s :=
    flatHeatEvolution_heatFlow_restart hκ hr.1 hrs (hs.2.trans hT₁) hu₀
      (g r) (g s) (hg r hr).1 (hg s hs).1
  have hV (p : ℝ) (hp : p ∈ Ioc 0 T) :
      (J (projIcc 0 T hT p)).1.1 = g p + (roughFlatJetDuhamel hT b f p).1.1 := by
    rw [projIcc_of_mem _ (Ioc_subset_Icc_self hp)]
    apply ContinuousMap.ext
    intro x
    rw [ContinuousMap.add_apply, hJ ⟨p, hp⟩ x, (hg p hp).1 x]
  rw [hV s hs, hV r hr, map_add, hFree,
    roughFlatJetDuhamel_value_restart hT hT₁ hb f hr.1 hrs hs.2]
  abel

/-- Continuous graph lifts of the first derivatives give the actual
continuous Laplacian and the norm time derivative of a rough mild path on
its positive slab. The derivative is within the slab at the terminal time. -/
theorem exists_roughMildFirstJet_classical {κ b T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T)
    (hT₁ : T ≤ 1) (hb : b < 1) {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.property.1.le, t.property.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT b f t).1.1 x)
    (W : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule E))
    (hW : ∀ i (t : Ioc (0 : ℝ) T), (W i t).1.1 =
      torusFirstJetPartialCLM i (J (projIcc 0 T hT t))) :
    let u (t : ℝ) := (J (projIcc 0 T hT t)).1.1
    ∃ Δ : ℝ → C(Torus2, E), ContinuousOn Δ (Ioc 0 T) ∧
      ∃ hU₂ : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (u t ∘ torusProj),
        (∀ t (ht : t ∈ Ioc 0 T), Δ t = flatLaplacianMap (u t) (hU₂ t ht)) ∧
        ∀ t ∈ Ioc 0 T,
          HasDerivWithinAt u (Δ t + roughHeatUnweight hT b f t) (Ioc 0 T) t := by
  classical
  let u (t : ℝ) := (J (projIcc 0 T hT t)).1.1
  let Δ (t : ℝ) : C(Torus2, E) := if ht : t ∈ Ioc 0 T then
    ∑ j, torusFirstJetPartialCLM j (W j ⟨t, ht⟩) else 0
  have hΔ : ContinuousOn Δ (Ioc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h := continuous_finsetSum (s := Finset.univ) fun (j : Fin 2) _ =>
      (torusFirstJetPartialCLM j).continuous.comp (W j).continuous
    apply h.congr
    intro t
    change (∑ j, torusFirstJetPartialCLM j (W j t)) = Δ t
    simp only [Δ, dite_eq_left t.property]
  have hU₂ (t : ℝ) (ht : t ∈ Ioc 0 T) : ContDiff ℝ 2 (u t ∘ torusProj) :=
    contDiff_two_of_torusFirstJet_partials _ (fun j => W j ⟨t, ht⟩) (fun j => hW j ⟨t, ht⟩)
  have hLap (t : ℝ) (ht : t ∈ Ioc 0 T) : Δ t = flatLaplacianMap (u t) (hU₂ t ht) := by
    rw [show Δ t = ∑ j, torusFirstJetPartialCLM j (W j ⟨t, ht⟩) from dite_eq_left ht]
    exact (flatLaplacianMap_eq_sum_of_firstJets _ _ (fun j => hW j ⟨t, ht⟩) (hU₂ t ht)).symm
  have hF : ContinuousOn (roughHeatUnweight hT b f) (Ioc 0 T) :=
    (continuousOn_id.rpow_const (fun _ (ht : _ ∈ Ioc 0 T) => Or.inl ht.1.ne')).smul
      (f.continuous.Icc_extend' (h := hT)).continuousOn
  refine ⟨Δ, hΔ, hU₂, hLap, ?_⟩
  intro t ht
  have hat : t / 2 < t := half_lt_self ht.1
  have haT : t / 2 ≤ T := hat.le.trans ht.2
  have hsub : Icc (t / 2) T ⊆ Ioc 0 T := fun _ hs => ⟨(half_pos ht.1).trans_le hs.1, hs.2⟩
  have hD := hasDerivWithinAt_of_flatMild_restart haT
    (fun s hs => hU₂ s (hsub hs)) (fun s hs => hLap s (hsub hs))
    (hΔ.mono hsub) (hF.mono hsub)
    (fun r hr s hs hrs => roughMildFirstJet_value_restart' hκ hT hT₁ hb hu₀ f J hJ
      (hsub hr) (hsub hs) hrs) ⟨hat.le, ht.2⟩
  apply hD.mono_of_mem_nhdsWithin
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat), self_mem_nhdsWithin]
    with s hs hs'
  exact ⟨le_of_lt hs, hs'.2⟩

end PositiveClassical

section BackgroundClassical

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The short rough background perturbation has its little negative
Hölder initial trace, two spatial derivatives at positive times, and
the classical time equation. At the terminal slice the time derivative
is taken within the slab. -/
theorem exists_backgroundDeturck_roughClassical (S : YMHSetting n 𝔤 V)
    {κ T₀ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2)
    (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ 1) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T₀) B) {u₀ : TestDual (OneFormVal 𝔤)}
    (hu₀ : u₀ ∈ negHolderSpace (-κ)) :
    ∃ T ∈ Ioo (0 : ℝ) T₀, ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤), ∃ Δ : ℝ → C(Torus2, OneFormVal 𝔤),
        IsContNegHolderOn (-κ) (Icc 0 T) W ∧ W 0 = u₀ ∧ ContinuousOn Δ (Ioc 0 T) ∧
        ∀ t ∈ Ioc 0 T,
          IsRepresentedBy (W t) (u t) ∧ ContDiff ℝ 2 (u t ∘ torusProj) ∧
          (∀ x, Δ t x = flatLap (u t) x) ∧
          (∀ x, HasDerivWithinAt (fun s => B s x + u s x)
            (backgroundDeturckRhs S (B t) (u t) x) (Ioc 0 T) t) := by
  have hHalf : 0 < T₀ / 2 := half_pos hT₀
  have hhalfT : T₀ / 2 < T₀ := half_lt_self hT₀
  have hsub : Icc 0 (T₀ / 2) ⊆ Icc 0 T₀ := Icc_subset_Icc le_rfl hhalfT.le
  have hBHalf : IsYMFlowOn S (Icc 0 (T₀ / 2)) B :=
    ⟨hB.1.mono (Set.prod_mono hsub (fun _ hx => hx)),
      fun t ht => hB.2 t (interior_mono hsub ht)⟩
  obtain ⟨T, U, f, J, W, _, hU, hMild, hTrace, hTrace₀, hRep⟩ :=
    exists_backgroundDeturck_roughMild S hκ hκ₁ hHalf (hhalfT.le.trans hT₁) hBHalf hu₀
  have hT : 0 ≤ (T : ℝ) := T.property.1.le
  have hTT : (T : ℝ) < T₀ := T.property.2.trans_lt hhalfT
  have hT' : (T : ℝ) ≤ 1 := hTT.le.trans hT₁
  have hb : κ + 1 / 2 < 1 := by linarith only [hκ₁]
  have hJc := continuous_roughMildFirstJet U J hU
  have hJ (t : Ioc (0 : ℝ) (T : ℝ)) (x : Torus2) :
      (J ⟨t, t.property.1.le, t.property.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT (κ + 1 / 2) f t).1.1 x := (hMild t x).2
  let F := roughHeatUnweight hT (κ + 1 / 2) f
  let u (t : ℝ) := (J (projIcc 0 (T : ℝ) hT t)).1.1
  have hF (s : ℝ) (hs : s ∈ Ioc 0 (T : ℝ)) (x : Torus2) :
      F s x = backgroundFlatForcing S (B s) (u s) x := by
    have hs' := Ioc_subset_Icc_self hs
    change (s ^ (-(κ + 1 / 2)) • IccExtend hT f s) x =
      backgroundFlatForcing S (B s) (J (projIcc 0 (T : ℝ) hT s)).1.1 x
    rw [IccExtend_of_mem hT f hs', projIcc_of_mem hT hs']
    exact (hMild ⟨s, hs⟩ x).1
  obtain ⟨A, Q, hA, hQ, hAQ⟩ := exists_backgroundDriftPotentialFirstJets S
    hT hT₀ hTT.le hB J hJc
  have hDrift (s : ℝ) (hs : s ∈ Ioc 0 (T : ℝ)) :
      F s = (∑ j, torusFieldApply (A j s).1.1
        (torusFirstJetPartialCLM j (J (projIcc 0 (T : ℝ) hT s)))) + (Q s).1.1 := by
    apply ContinuousMap.ext
    intro x
    rw [hF s hs x, backgroundFlatForcing_eq_drift_add_potential, ContinuousMap.add_apply,
      ContinuousMap.sum_apply, (hAQ s hs x).2]
    apply congrArg (fun y : OneFormVal 𝔤 => y + backgroundPotentialField S (B s) (u s) x)
    apply Finset.sum_congr rfl
    intro j _
    change backgroundDriftField S (B s) (u s) j x (torusPartial j (u s) x) =
      (A j s).1.1 x (torusFirstJetPartialCLM j (J (projIcc 0 (T : ℝ) hT s)) x)
    rw [(hAQ s hs x).1 j, torusFirstJetPartialCLM_apply]
  obtain ⟨P, hP⟩ := exists_roughMildFirstJetPartials_positive hκ hT hT' hb hu₀ f J
    hJc hJ A Q hA hQ hDrift
  obtain ⟨Δ, hΔ, hU₂, hLap, hDeriv⟩ :=
    exists_roughMildFirstJet_classical hκ hT hT' hb hu₀ f J hJ P hP
  refine ⟨T, ⟨T.property.1, hTT⟩, u, W, Δ, hTrace, hTrace₀, hΔ, ?_⟩
  intro t ht
  have hB₂ : ContDiff ℝ 2 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 ⟨ht.1.le, ht.2.trans hTT.le⟩).of_le (by simp)
  have hΔx (x : Torus2) : Δ t x = flatLap (u t) x := by
    rw [hLap t ht]
    rfl
  refine ⟨?_, hU₂ t ht, hΔx, ?_⟩
  · dsimp only [u]
    rw [projIcc_of_mem hT (Ioc_subset_Icc_self ht)]
    exact hRep ⟨t, ht⟩
  · intro x
    have ht₀ : t ∈ interior (Icc 0 T₀) := by
      rw [interior_Icc]
      exact ⟨ht.1, ht.2.trans_lt hTT⟩
    have hPoint := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt t (hDeriv t ht)
    have hSum := (hB.2 t ht₀ x).hasDerivWithinAt.add hPoint
    change HasDerivWithinAt (fun s => B s x + u s x)
      (-covDivCurvature S (B t) x + (Δ t x + F t x)) (Ioc 0 (T : ℝ)) t at hSum
    rw [hΔx x, hF t ht x, flatLap_add_backgroundFlatForcing_eq S (hB₂.of_le (by simp)) (hU₂ t ht),
      ← add_assoc, ← backgroundDeturckRhs_eq S hB₂ (hU₂ t ht)] at hSum
    exact hSum

end BackgroundClassical

end YangMillsGlobal

end
