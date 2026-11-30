/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundPositiveRegularity

import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernel

/-! # Third spatial derivatives of the rough background perturbation -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval NNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private noncomputable local instance : NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

section GraphComposition

variable {P X Y : Type*} [TopologicalSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem continuous_jetEval :
    Continuous (fun q : torusC1Submodule X × Torus2 => q.1.1.1 q.2) :=
  ((continuous_fst.comp continuous_subtype_val).comp continuous_fst).eval continuous_snd

private theorem continuous_jetDerivativeEval :
    Continuous (fun q : torusC1Submodule X × Torus2 => q.1.1.2 q.2) :=
  ((continuous_snd.comp continuous_subtype_val).comp continuous_fst).eval continuous_snd

private theorem continuous_jetFamily_of_eval {f : P → torusC1Submodule X}
    (hv : Continuous (fun q : P × Torus2 => (f q.1).1.1 q.2))
    (hd : Continuous (fun q : P × Torus2 => (f q.1).1.2 q.2)) :
    Continuous f := by
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  exact (ContinuousMap.continuous_of_continuous_uncurry (fun p => (f p).1.1) hv).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry (fun p => (f p).1.2) hd)

private noncomputable def prodTorusJet (u : torusC1Submodule X) (v : torusC1Submodule Y) :
    torusC1Submodule (X × Y) :=
  torusFirstJet (fun x => (u.1.1 x, v.1.1 x))
    ((contDiff_torusC1Value u).prodMk (contDiff_torusC1Value v))

private theorem prodTorusJet_derivative (u : torusC1Submodule X) (v : torusC1Submodule Y)
    (x : Torus2) : (prodTorusJet u v).1.2 x = (u.1.2 x).prod (v.1.2 x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  exact ((prodTorusJet u v).2 y).unique ((u.2 y).prodMk (v.2 y))

private theorem continuous_prodTorusJet :
    Continuous (fun p : torusC1Submodule X × torusC1Submodule Y => prodTorusJet p.1 p.2) := by
  apply continuous_jetFamily_of_eval
  · exact (continuous_jetEval.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_jetEval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  · let L := ContinuousLinearMap.prodL (𝕜 := ℝ) (S := ℝ) (E := Fin 2 → ℝ) (F := X) (G := Y)
    have h := L.continuous.comp ((continuous_jetDerivativeEval.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_jetDerivativeEval.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    exact h.congr fun q => (prodTorusJet_derivative q.1.1 q.1.2 q.2).symm

private noncomputable def prodTorusJetPath (u : C(P, torusC1Submodule X))
    (v : C(P, torusC1Submodule Y)) : C(P, torusC1Submodule (X × Y)) :=
  ⟨fun t => prodTorusJet (u t) (v t), continuous_prodTorusJet.comp
    (u.continuous.prodMk v.continuous)⟩

private theorem prodTorusJetPath_value (u : C(P, torusC1Submodule X))
    (v : C(P, torusC1Submodule Y)) (t : P) (x : Torus2) :
    ((prodTorusJetPath u v) t).1.1 x = ((u t).1.1 x, (v t).1.1 x) :=
  rfl

private theorem firstJetPartial_prodTorusJetPath (u : C(P, torusC1Submodule X))
    (v : C(P, torusC1Submodule Y)) (i : Fin 2) (t : P) (x : Torus2) :
    torusFirstJetPartialCLM i (prodTorusJetPath u v t) x =
      (torusFirstJetPartialCLM i (u t) x, torusFirstJetPartialCLM i (v t) x) := by
  simp only [torusFirstJetPartialCLM_apply, torusPartial_eq_torusC1Submodule_snd]
  change (prodTorusJet (u t) (v t)).1.2 x (Pi.single i 1) = _
  rw [prodTorusJet_derivative]
  rfl

private theorem firstJetPartial_prodTorusJetPath_of_eq (u u' : C(P, torusC1Submodule X))
    (v v' : C(P, torusC1Submodule Y)) (i : Fin 2)
    (hu : ∀ t, (u' t).1.1 = torusFirstJetPartialCLM i (u t))
    (hv : ∀ t, (v' t).1.1 = torusFirstJetPartialCLM i (v t)) (t : P) :
    (prodTorusJetPath u' v' t).1.1 = torusFirstJetPartialCLM i (prodTorusJetPath u v t) := by
  apply ContinuousMap.ext
  intro x
  rw [prodTorusJetPath_value, firstJetPartial_prodTorusJetPath, hu, hv]

end GraphComposition

omit [CompleteSpace E] in
private theorem exists_torusJetPartials_of_contDiffOn_two {a b : ℝ} (hab : a < b)
    {f : ℝ → Torus2 → E}
    (hf : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ U : C(Icc a b, torusC1Submodule E), ∃ V : Fin 2 → C(Icc a b, torusC1Submodule E),
      (∀ t x, (U t).1.1 x = f t x) ∧
      ∀ i t, (V i t).1.1 = torusFirstJetPartialCLM i (U t) := by
  let hf₁ := hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  let U := torusC1SlabOfContDiffOn hab hf₁
  have hPart (i : Fin 2) : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) =>
      torusPartial i (f p.1) (torusProj p.2)) (Icc a b ×ˢ univ) :=
    contDiffOn_torusPartial_lift hab (f := f) (m := 1) (by norm_num; exact hf) i
  let V (i : Fin 2) := torusC1SlabOfContDiffOn hab (f := fun s => torusPartial i (f s)) (hPart i)
  have hU (t : Icc a b) (x : Torus2) : (U t).1.1 x = f t x :=
    torusC1SlabOfContDiffOn_apply hab (f := f) hf₁ t x
  refine ⟨U, V, hU, ?_⟩
  intro i t
  apply ContinuousMap.ext
  intro x
  have hV := torusC1SlabOfContDiffOn_apply hab (f := fun s => torusPartial i (f s))
    (hPart i) t x
  change (V i t).1.1 x = torusPartial i (f t) x at hV
  rw [hV, torusFirstJetPartialCLM_apply, show ((U t).1.1 : Torus2 → E) = f t from funext (hU t)]

section BackgroundJets

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance backgroundPositiveEndGroup :
    NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance backgroundPositiveEndSpace :
    NormedSpace ℝ (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

private theorem contDiff_two_deturckValueDrift (S : YMHSetting n 𝔤 V) (k : Fin 2) :
    ContDiff ℝ 2 (deturckValueDrift S k) := by
  let act := S.bracket.toContinuousBilinearMap
  let F := OneFormVal 𝔤
  let P (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hAct (j : Fin 2) : ContDiff ℝ 2 (fun v : F => act (v j)) :=
    act.contDiff.comp (P j).contDiff
  have hFirst (i : Fin 2) : ContDiff ℝ 2 (fun v : F =>
      (backgroundFormInsert i).comp ((act (v k)).comp (P i))) :=
    contDiff_const.clm_comp ((hAct k).clm_comp contDiff_const)
  have hSecond (j : Fin 2) : ContDiff ℝ 2 (fun v : F => (act (v j)).comp (P j)) :=
    (hAct j).clm_comp contDiff_const
  exact ((ContDiff.sum fun i _ => hFirst i).const_smul (2 : ℝ)).sub
    (contDiff_const.clm_comp (ContDiff.sum fun j _ => hSecond j))

private theorem contDiff_two_backgroundPotentialValue (S : YMHSetting n 𝔤 V) :
    ContDiff ℝ 2 (backgroundPotentialValue S) := by
  let F := OneFormVal 𝔤
  let A := (F →L[ℝ] F) × F × F
  let P (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hu : ContDiff ℝ 2 (fun a : A => a.2.2) := contDiff_snd.comp contDiff_snd
  have hB : ContDiff ℝ 2 (fun a : A => a.2.1) := contDiff_fst.comp contDiff_snd
  have hU (j : Fin 2) : ContDiff ℝ 2 (fun a : A => a.2.2 j) := (P j).contDiff.comp hu
  have hB' (j : Fin 2) : ContDiff ℝ 2 (fun a : A => a.2.1 j) := (P j).contDiff.comp hB
  have hBr {f g : A → 𝔤} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
      ContDiff ℝ 2 (fun a => S.bracket (f a) (g a)) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp hf).clm_apply hg
  have hPoly (i : Fin 2) : ContDiff ℝ 2 (fun a : A => ∑ j,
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

private noncomputable def connectionDriftValue (S : YMHSetting n 𝔤 V) (j : Fin 2)
    (A : OneFormVal 𝔤) : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
  ∑ i : Fin 2, (backgroundFormInsert i).comp
    (((2 : ℝ) • S.bracket.toContinuousBilinearMap (A j)).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i))

private theorem contDiff_two_connectionDriftValue (S : YMHSetting n 𝔤 V) (j : Fin 2) :
    ContDiff ℝ 2 (connectionDriftValue S j) := by
  unfold connectionDriftValue
  apply ContDiff.sum
  intro i _
  have h : ContDiff ℝ 2 (fun A : OneFormVal 𝔤 => S.bracket.toContinuousBilinearMap (A j)) :=
    S.bracket.toContinuousBilinearMap.contDiff.comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff
  exact contDiff_const.clm_comp ((h.const_smul (2 : ℝ)).clm_comp contDiff_const)

private theorem connectionDriftValue_eq (S : YMHSetting n 𝔤 V) (j : Fin 2)
    (B : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    connectionDriftValue S j (B x) =
      covLapCurvFirstOrder S.bracket.toContinuousBilinearMap B j x := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro k
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k
  change P (connectionDriftValue S j (B x) v) = _
  rw [covLapCurvFirstOrder_apply, covLapFirstOrder]
  simp only [connectionDriftValue, sum_apply, map_sum,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_apply]
  rw [Finset.sum_eq_single k]
  · change (Pi.single k ((2 : ℝ) • S.bracket.toContinuousBilinearMap (B x j) (v k)) :
      Fin 2 → 𝔤) k = _
    rw [Pi.single_eq_same]
  · intro i _ hi
    change (Pi.single i ((2 : ℝ) • S.bracket.toContinuousBilinearMap (B x j) (v i)) :
      Fin 2 → 𝔤) k = 0
    exact Pi.single_eq_of_ne (Ne.symm hi) _
  · simp

private noncomputable def backgroundDriftValue (S : YMHSetting n 𝔤 V) (j : Fin 2)
    (p : OneFormVal 𝔤 × OneFormVal 𝔤) : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
  connectionDriftValue S j p.1 + deturckValueDrift S j p.2

private theorem contDiff_two_backgroundDriftValue (S : YMHSetting n 𝔤 V) (j : Fin 2) :
    ContDiff ℝ 2 (backgroundDriftValue S j) :=
  ((contDiff_two_connectionDriftValue S j).comp contDiff_fst).add
    ((contDiff_two_deturckValueDrift S j).comp contDiff_snd)

private theorem backgroundDriftValue_eq (S : YMHSetting n 𝔤 V) (j : Fin 2)
    (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    backgroundDriftValue S j (B x, u x) = backgroundDriftField S B u j x := by
  change connectionDriftValue S j (B x) + deturckValueDrift S j (u x) = _
  rw [connectionDriftValue_eq]
  rfl

private theorem exists_backgroundDriftPairedJetPartials (S : YMHSetting n 𝔤 V) (j : Fin 2)
    {D : Type*} [TopologicalSpace D]
    (U : C(D, torusC1Submodule (OneFormVal 𝔤 × OneFormVal 𝔤)))
    (W : Fin 2 → C(D, torusC1Submodule (OneFormVal 𝔤 × OneFormVal 𝔤)))
    (hW : ∀ i t, (W i t).1.1 = torusFirstJetPartialCLM i (U t)) :
    ∃ A : C(D, torusC1Submodule (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)),
      ∃ DA : Fin 2 → C(D, torusC1Submodule (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)),
      (∀ t x, (A t).1.1 x = backgroundDriftValue S j ((U t).1.1 x)) ∧
      ∀ i t, (DA i t).1.1 = torusFirstJetPartialCLM i (A t) :=
  exists_composedTorusJetPartials (P := D) (X := OneFormVal 𝔤 × OneFormVal 𝔤)
    (Y := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (f := backgroundDriftValue S j)
    (contDiff_two_backgroundDriftValue S j) U W hW

omit [FiniteDimensional ℝ 𝔤] in
private theorem exists_backgroundValuePairedJetPartials {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (J : C(Icc a b, torusC1Submodule (OneFormVal 𝔤)))
    (W : Fin 2 → C(Icc a b, torusC1Submodule (OneFormVal 𝔤)))
    (hW : ∀ i t, (W i t).1.1 = torusFirstJetPartialCLM i (J t)) :
    ∃ U : C(Icc a b, torusC1Submodule (OneFormVal 𝔤 × OneFormVal 𝔤)),
      ∃ DU : Fin 2 → C(Icc a b, torusC1Submodule (OneFormVal 𝔤 × OneFormVal 𝔤)),
      (∀ t x, (U t).1.1 x = (B t x, (J t).1.1 x)) ∧
      ∀ i t, (DU i t).1.1 = torusFirstJetPartialCLM i (U t) := by
  obtain ⟨L, LD, hL, hLD⟩ := exists_torusJetPartials_of_contDiffOn_two hab (f := B) hB
  refine ⟨prodTorusJetPath L J, fun i => prodTorusJetPath (LD i) (W i), ?_, ?_⟩
  · intro t x
    rw [prodTorusJetPath_value, hL t x]
  · intro i
    exact firstJetPartial_prodTorusJetPath_of_eq L (LD i) J (W i) i (hLD i) (hW i)

/-- The actual drift of a perturbation with continuous second spatial jets
has the same spatial graph regularity on the closed slab. -/
theorem exists_backgroundDriftJetPartials (S : YMHSetting n 𝔤 V) (j : Fin 2)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (J : C(Icc a b, torusC1Submodule (OneFormVal 𝔤)))
    (W : Fin 2 → C(Icc a b, torusC1Submodule (OneFormVal 𝔤)))
    (hW : ∀ i t, (W i t).1.1 = torusFirstJetPartialCLM i (J t)) :
    ∃ A : C(Icc a b, torusC1Submodule (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)),
      ∃ DA : Fin 2 →
        C(Icc a b, torusC1Submodule (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)),
      (∀ t x, (A t).1.1 x = backgroundDriftField S (B t) (J t).1.1 j x) ∧
      ∀ i t, (DA i t).1.1 = torusFirstJetPartialCLM i (A t) := by
  have hPair := exists_backgroundValuePairedJetPartials (𝔤 := 𝔤) (B := B) hab hB J W hW
  obtain ⟨U, DU, hU, hDU⟩ := hPair
  have hCompose := exists_backgroundDriftPairedJetPartials (D := Icc a b) S j U DU hDU
  obtain ⟨A, DA, hA, hDA⟩ := hCompose
  refine ⟨A, DA, fun t x => ?_, hDA⟩
  calc
    (A t).1.1 x = backgroundDriftValue S j ((U t).1.1 x) := hA t x
    _ = backgroundDriftValue S j (B t x, (J t).1.1 x) := congrArg _ (hU t x)
    _ = backgroundDriftField S (B t) (J t).1.1 j x :=
      backgroundDriftValue_eq S j (B t) (J t).1.1 x

/-- The actual potential of a perturbation with continuous second spatial jets
has the same spatial graph regularity on the closed slab. -/
theorem exists_backgroundPotentialJetPartials (S : YMHSetting n 𝔤 V)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (J : C(Icc a b, torusC1Submodule (OneFormVal 𝔤)))
    (W : Fin 2 → C(Icc a b, torusC1Submodule (OneFormVal 𝔤)))
    (hW : ∀ i t, (W i t).1.1 = torusFirstJetPartialCLM i (J t)) :
    ∃ Q : C(Icc a b, torusC1Submodule (OneFormVal 𝔤)),
      ∃ DQ : Fin 2 → C(Icc a b, torusC1Submodule (OneFormVal 𝔤)),
      (∀ t x, (Q t).1.1 x = backgroundPotentialField S (B t) (J t).1.1 x) ∧
      ∀ i t, (DQ i t).1.1 = torusFirstJetPartialCLM i (Q t) := by
  let act := S.bracket.toContinuousBilinearMap
  have hB₂ := hB.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hQ := contDiffOn_covLapCurvZerothOrder_lift S act hab (m := 2) (by norm_num; exact hB)
  obtain ⟨L, LD, hL, hLD⟩ := exists_torusJetPartials_of_contDiffOn_two hab (f := B) hB₂
  obtain ⟨P, PD, hP, hPD⟩ := exists_torusJetPartials_of_contDiffOn_two hab
    (f := fun r => covLapCurvZerothOrder S act (B r)) hQ
  have hLW (i : Fin 2) := firstJetPartial_prodTorusJetPath_of_eq _ _ _ _ i (hLD i) (hW i)
  obtain ⟨Q, DQ, hQout, hDQ⟩ := exists_composedTorusJetPartials
    (contDiff_two_backgroundPotentialValue S) (prodTorusJetPath P (prodTorusJetPath L J))
      (fun i => prodTorusJetPath (PD i) (prodTorusJetPath (LD i) (W i)))
      (fun i => firstJetPartial_prodTorusJetPath_of_eq _ _ _ _ i (hPD i) (hLW i))
  refine ⟨Q, DQ, fun t x => ?_, hDQ⟩
  rw [hQout, prodTorusJetPath_value, prodTorusJetPath_value, hP, hL]
  rfl

end BackgroundJets

section BackgroundThird

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem backgroundDriftJet_bound_of_value_eq (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (j : Fin 2)
    (A : torusC1Submodule (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤))
    (hA : ∀ x, A.1.1 x = backgroundDriftField S B u j x) (x : Torus2) {M : ℝ}
    (hM : ‖backgroundDriftField S B u j x‖ ≤ M ∧
        ‖torusPartial j (backgroundDriftField S B u j) x‖ ≤ M) :
    ‖A.1.1 x‖ ≤ M ∧ ‖torusFirstJetPartialCLM j A x‖ ≤ M := by
  have hEq : (A.1.1 : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) =
      backgroundDriftField S B u j := funext hA
  constructor
  · rw [hA x]
    exact hM.1
  · rw [torusFirstJetPartialCLM_apply, hEq]
    exact hM.2

private theorem backgroundForce_eq_jetDrift_potential (S : YMHSetting n 𝔤 V)
    (B : Torus2 → OneFormVal 𝔤) (J : torusC1Submodule (OneFormVal 𝔤))
    (A : Fin 2 → torusC1Submodule (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤))
    (Q : torusC1Submodule (OneFormVal 𝔤))
    (W : Fin 2 → torusC1Submodule (OneFormVal 𝔤))
    (hA : ∀ j x, (A j).1.1 x = backgroundDriftField S B J.1.1 j x)
    (hQ : ∀ x, Q.1.1 x = backgroundPotentialField S B J.1.1 x)
    (hW : ∀ j, (W j).1.1 = torusFirstJetPartialCLM j J)
    (F : C(Torus2, OneFormVal 𝔤)) (hF : ∀ x, F x = backgroundFlatForcing S B J.1.1 x) :
    F = (∑ j, torusFieldApply (A j).1.1 (W j).1.1) + Q.1.1 := by
  apply ContinuousMap.ext
  intro x
  rw [hF x, backgroundFlatForcing_eq_drift_add_potential, ContinuousMap.add_apply,
    ContinuousMap.sum_apply, hQ x]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change backgroundDriftField S B J.1.1 j x (torusPartial j J.1.1 x) =
    (A j).1.1 x ((W j).1.1 x)
  rw [hA j x, hW j, torusFirstJetPartialCLM_apply]

/-- The actual restarted background DeTurck forcing gains third spatial
jets on short positive windows. The input second jets are those of the
same path, and the window depends only on a bound for the drift and its
diagonal spatial derivatives. -/
theorem exists_backgroundMildSecondJetPartials_short (S : YMHSetting n 𝔤 V)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ {T : ℝ} (hT : 0 < T), T ≤ δ →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤},
      ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
        (Icc 0 T ×ˢ univ) →
      ∀ (J : C(Icc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)))
        (W : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)))
        (F : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤))),
        (∀ j (t : Icc (0 : ℝ) T) x,
          ‖backgroundDriftField S (B t) (J t).1.1 j x‖ ≤ M ∧
            ‖torusPartial j (backgroundDriftField S (B t) (J t).1.1 j) x‖ ≤ M) →
        (∀ i t, (W i t).1.1 = torusFirstJetPartialCLM i (J t)) →
        (∀ t x, F t x = backgroundFlatForcing S (B t) (J t).1.1 x) →
        (∀ t : Icc (0 : ℝ) T, (J t).1.1 = flatHeatOperator t (J ⟨0, le_rfl, hT.le⟩).1.1 +
          ∫ s in (0 : ℝ)..(t : ℝ), flatHeatOperator ((t : ℝ) - s) (IccExtend hT.le F s)) →
        ∃ Z : Fin 2 → Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)),
          ∀ i j (t : Ioc (0 : ℝ) T), (Z i j t).1.1 =
            torusFirstJetPartialCLM j (W i ⟨t, t.property.1.le, t.property.2⟩) := by
  let E := OneFormVal 𝔤
  obtain ⟨δ, hδ, hGain⟩ := exists_secondJetPartials_of_flatMild_short (E := E) M hM
  refine ⟨δ, hδ, ?_⟩
  intro T hT hSmall B hB J W F hBound hW hF hMild
  have hDrift (j : Fin 2) := exists_backgroundDriftJetPartials S j hT
    (hB.of_le (by norm_num)) J W hW
  choose A DA hA hDA using hDrift
  obtain ⟨Q, DQ, hQ, hDQ⟩ := exists_backgroundPotentialJetPartials S hT hB J W hW
  have hBound' (j : Fin 2) (t : Icc (0 : ℝ) T) (x : Torus2) :
      ‖(A j t).1.1 x‖ ≤ M ∧ ‖torusFirstJetPartialCLM j (A j t) x‖ ≤ M :=
    backgroundDriftJet_bound_of_value_eq S (B t) (J t).1.1 j (A j t) (hA j t) x (hBound j t x)
  refine hGain hT.le hSmall J W A Q (fun i j => DA j i) DQ hBound' hW
    (fun i j => hDA j i) hDQ (fun t => ?_)
  rw [hMild]
  apply congrArg (fun w : C(Torus2, E) => flatHeatOperator t (J ⟨0, le_rfl, hT.le⟩).1.1 + w)
  apply intervalIntegral.integral_congr
  intro s _
  let p := projIcc 0 T hT.le s
  apply congrArg (flatHeatOperator ((t : ℝ) - s))
  exact backgroundForce_eq_jetDrift_potential S (B p) (J p)
    (fun j => A j p) (Q p) (fun j => W j p) (fun j => hA j p) (hQ p) (fun j => hW j p) (F p) (hF p)

end BackgroundThird

section ActualRoughThird

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [CompleteSpace E] in
private theorem exists_positive_driftBound {a T : ℝ} (ha : 0 < a)
    (A : Fin 2 → ℝ → torusC1Submodule (E →L[ℝ] E))
    (hA : ∀ j, ContinuousOn (A j) (Ioc 0 T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j s, s ∈ Icc a T → ∀ x,
      ‖(A j s).1.1 x‖ ≤ M ∧ ‖torusFirstJetPartialCLM j (A j s) x‖ ≤ M := by
  let I := Icc a T
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hOne (j : Fin 2) : ∃ M : ℝ, ∀ (s : I) x,
      ‖(A j s).1.1 x‖ ≤ M ∧ ‖torusFirstJetPartialCLM j (A j s) x‖ ≤ M := by
    have hJ : Continuous (fun s : I => A j s) :=
      (hA j).comp_continuous continuous_subtype_val fun s =>
        ⟨ha.trans_le s.property.1, s.property.2⟩
    have hv : Continuous (fun p : I × Torus2 => (A j p.1).1.1 p.2) :=
      continuous_jetEval.comp ((hJ.comp continuous_fst).prodMk continuous_snd)
    have hd : Continuous (fun p : I × Torus2 => torusFirstJetPartialCLM j (A j p.1) p.2) :=
      (((torusFirstJetPartialCLM j).continuous.comp hJ).comp continuous_fst).eval continuous_snd
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hv.prodMk hd).continuousOn
    exact ⟨M, fun s x => max_le_iff.mp (hM (s, x) (mem_univ _))⟩
  choose M hM using hOne
  let L := max 0 (max (M 0) (M 1))
  refine ⟨L, le_max_left .., fun j s hs x => ?_⟩
  have h : M j ≤ L := by
    apply le_trans _ (le_max_right _ _)
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact ⟨(hM j ⟨s, hs⟩ x).1.trans h, (hM j ⟨s, hs⟩ x).2.trans h⟩

private theorem flatHeatValueMild_shift_of_classical {a ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {u Δ F : ℝ → C(Torus2, E)}
    (hu : ContinuousOn u (Icc a (a + ℓ))) (hF : ContinuousOn F (Icc a (a + ℓ)))
    (hD : ∀ s ∈ Ioo a (a + ℓ), HasDerivAt u (Δ s + F s) s)
    (hU₂ : ∀ s ∈ Ioo a (a + ℓ), ContDiff ℝ 2 (u s ∘ torusProj))
    (hLap : ∀ s ∈ Ioo a (a + ℓ), ∀ y, Δ s y = flatLap (u s) y)
    (f : C(Icc (0 : ℝ) ℓ, C(Torus2, E))) (hf : ∀ s : Icc (0 : ℝ) ℓ, f s = F (a + s))
    (r : Icc (0 : ℝ) ℓ) :
    u (a + r) = flatHeatOperator r (u a) + ∫ s in (0 : ℝ)..(r : ℝ),
      flatHeatOperator ((r : ℝ) - s) (IccExtend hℓ f s) := by
  have har : a ≤ a + (r : ℝ) := le_add_of_nonneg_right r.property.1
  have hRight : a + (r : ℝ) ≤ a + ℓ := add_le_add le_rfl r.property.2
  have hSub : Icc a (a + (r : ℝ)) ⊆ Icc a (a + ℓ) := Icc_subset_Icc_right hRight
  have hSub' : Ioo a (a + (r : ℝ)) ⊆ Ioo a (a + ℓ) := Ioo_subset_Ioo le_rfl hRight
  have hRest := flatHeatEvolution_duhamel (u := u) (v := fun s => Δ s + F s) (F := F) har
    (hu.mono hSub) (hF.mono hSub) (fun s hs => hD s (hSub' hs))
    (fun s hs => hU₂ s (hSub' hs)) (fun s hs y => by
      rw [ContinuousMap.add_apply, hLap s (hSub' hs)]
      rfl)
  rw [hRest, add_sub_cancel_left]
  apply congrArg (fun w : C(Torus2, E) => flatHeatOperator r (u a) + w)
  let g (s : ℝ) := flatHeatOperator (a + (r : ℝ) - s) (F s)
  change (∫ s in a..a + (r : ℝ), g s) = _
  rw [← show (∫ s in 0..(r : ℝ), g (a + s)) = ∫ s in a..a + (r : ℝ), g s by
    simpa only [add_zero] using
      intervalIntegral.integral_comp_add_left (a := 0) (b := (r : ℝ)) (f := g) a]
  apply intervalIntegral.integral_congr_Ioo_of_le r.property.1
  intro s hs
  let p : Icc (0 : ℝ) ℓ := ⟨s, hs.1.le, hs.2.le.trans r.property.2⟩
  change g (a + s) = flatHeatOperator ((r : ℝ) - s) (IccExtend hℓ f s)
  rw [IccExtend_of_mem hℓ f (show s ∈ Icc (0 : ℝ) ℓ from p.property), hf]
  have he : a + (r : ℝ) - (a + s) = (r : ℝ) - s := by ring
  simp only [g, he]

/-- The constructed rough background perturbation has three spatial
derivatives at every positive time, through the original terminal time.
The first and second input jets are the graph paths of the same mild
solution. -/
theorem contDiff_three_backgroundRoughMild_positive (S : YMHSetting n 𝔤 V)
    {κ β T T₀ : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hβ : β < 1)
    (hT₀ : 0 < T₀) (hTT : T ≤ T₀)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (f : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)))
    (J : Icc (0 : ℝ) T → torusC1Submodule (OneFormVal 𝔤))
    (hJc : Continuous (fun t : Ioc (0 : ℝ) T => J ⟨t, t.property.1.le, t.property.2⟩))
    (hJ : ∀ t : Ioc (0 : ℝ) T, ∀ x : Torus2,
      (J ⟨t, t.property.1.le, t.property.2⟩).1.1 x =
        heatFlow t u₀ x + (roughFlatJetDuhamel hT β f t).1.1 x)
    (hF : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x,
      roughHeatUnweight hT β f t x = backgroundFlatForcing S (B t) (J (projIcc 0 T hT t)).1.1 x)
    (W : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)))
    (hW : ∀ i (t : Ioc (0 : ℝ) T), (W i t).1.1 =
      torusFirstJetPartialCLM i (J (projIcc 0 T hT t)))
    (t : Ioc (0 : ℝ) T) :
    ContDiff ℝ 3 ((J (projIcc 0 T hT t)).1.1 ∘ torusProj) := by
  let E := OneFormVal 𝔤
  let u (s : ℝ) : C(Torus2, E) := (J (projIcc 0 T hT s)).1.1
  let F := roughHeatUnweight hT β f
  obtain ⟨Δ, _, hU₂, hLap, hD⟩ := exists_roughMildFirstJet_classical hκ hT hT₁ hβ hu₀ f J
    hJ W hW
  obtain ⟨A, _, hA, _, hAeq⟩ :=
    exists_backgroundDriftPotentialFirstJets S hT hT₀ hTT hB J hJc
  obtain ⟨M, hM, hBound⟩ := exists_positive_driftBound (half_pos t.property.1) A hA
  obtain ⟨δ, hδ, hGain⟩ := exists_backgroundMildSecondJetPartials_short S M hM
  let ℓ := min ((t : ℝ) / 2) δ
  have hℓ : 0 < ℓ := lt_min (half_pos t.property.1) hδ.1
  have hℓδ : ℓ ≤ δ := min_le_right _ _
  let a := (t : ℝ) - ℓ
  have ha₀ : (t : ℝ) / 2 ≤ a := by
    have hh : ℓ ≤ (t : ℝ) / 2 := min_le_left _ _
    dsimp only [a]
    linarith only [hh]
  have ha : 0 < a := (half_pos t.property.1).trans_le ha₀
  let I := Icc (0 : ℝ) ℓ
  let τ (s : I) : Ioc (0 : ℝ) T := ⟨a + s, by
    refine ⟨ha.trans_le (le_add_of_nonneg_right s.property.1), ?_⟩
    calc
      a + (s : ℝ) ≤ a + ℓ := add_le_add le_rfl s.property.2
      _ = t := sub_add_cancel _ _
      _ ≤ T := t.property.2⟩
  have hτ : Continuous τ := (continuous_const.add continuous_subtype_val).subtype_mk _
  let sI (s : I) : Icc (0 : ℝ) T :=
    ⟨τ s, (τ s).property.1.le, (τ s).property.2⟩
  let J' : C(I, torusC1Submodule E) := ⟨fun s => J (sI s), hJc.comp hτ⟩
  let W' (i : Fin 2) : C(I, torusC1Submodule E) := ⟨fun s => W i (τ s), (W i).continuous.comp hτ⟩
  have hFc : ContinuousOn F (Ioc 0 T) :=
    (continuousOn_id.rpow_const (fun _ (ht : _ ∈ Ioc 0 T) => Or.inl ht.1.ne')).smul
      (f.continuous.Icc_extend' (h := hT)).continuousOn
  let F' : C(I, C(Torus2, E)) := ⟨fun s => F (a + s),
    hFc.comp_continuous (continuous_const.add continuous_subtype_val) fun s => (τ s).property⟩
  have hJ' (s : I) : (J' s).1.1 = u (a + s) := by
    change (J (sI s)).1.1 = (J (projIcc 0 T hT (a + (s : ℝ)))).1.1
    rw [show projIcc 0 T hT (a + (s : ℝ)) = sI s from projIcc_of_mem hT
      (Ioc_subset_Icc_self (τ s).property)]
  have hW' (i : Fin 2) (s : I) : (W' i s).1.1 = torusFirstJetPartialCLM i (J' s) := by
    change (W i (τ s)).1.1 = torusFirstJetPartialCLM i (J (sI s))
    rw [hW i, show projIcc 0 T hT (τ s) = sI s from projIcc_of_mem hT
      (Ioc_subset_Icc_self (τ s).property)]
  let B' (s : ℝ) := B (a + s)
  have hB' : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B' p.1 (torusProj p.2))
      (Icc 0 ℓ ×ˢ univ) := by
    apply (hB.1.of_le (by simp)).comp
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
    intro p hp
    exact ⟨⟨(τ ⟨p.1, hp.1⟩).property.1.le, (τ ⟨p.1, hp.1⟩).property.2.trans hTT⟩, hp.2⟩
  have hForce (s : I) (x : Torus2) :
      F' s x = backgroundFlatForcing S (B' s) (J' s).1.1 x := by
    rw [hJ']
    exact hF (a + s) (τ s).property x
  have hBound' (j : Fin 2) (s : I) (x : Torus2) :
      ‖backgroundDriftField S (B' s) (J' s).1.1 j x‖ ≤ M ∧
        ‖torusPartial j (backgroundDriftField S (B' s) (J' s).1.1 j) x‖ ≤ M := by
    rw [hJ']
    have he : ((A j (a + s)).1.1 : Torus2 → E →L[ℝ] E) =
        backgroundDriftField S (B' s) (u (a + s)) j :=
      funext fun y => (hAeq (a + s) (τ s).property y).1 j
    rw [← he, ← torusFirstJetPartialCLM_apply]
    exact hBound j (a + s)
      ⟨ha₀.trans (le_add_of_nonneg_right s.property.1), (τ s).property.2⟩ x
  have hu : ContinuousOn u (Ioc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h := (torusC1ValueCLM (E := E)).continuous.comp hJc
    apply h.congr
    intro s
    change torusC1ValueCLM (J ⟨s, s.property.1.le, s.property.2⟩) = u s
    rw [torusC1ValueCLM_apply]
    change (J ⟨s, s.property.1.le, s.property.2⟩).1.1 = (J (projIcc 0 T hT s)).1.1
    rw [show projIcc 0 T hT s =
      ⟨(s : ℝ), s.property.1.le, s.property.2⟩ from projIcc_of_mem hT
        (Ioc_subset_Icc_self s.property)]
  have hMild (r : I) : (J' r).1.1 =
      flatHeatOperator r (J' ⟨0, le_rfl, hℓ.le⟩).1.1 + ∫ s in (0 : ℝ)..(r : ℝ),
        flatHeatOperator ((r : ℝ) - s) (IccExtend hℓ.le F' s) := by
    have hEnd : a + ℓ ≤ T := (sub_add_cancel (t : ℝ) ℓ).le.trans t.property.2
    have hSub : Icc a (a + ℓ) ⊆ Ioc 0 T := fun _ hs =>
      ⟨ha.trans_le hs.1, hs.2.trans hEnd⟩
    simp only [hJ', add_zero]
    refine flatHeatValueMild_shift_of_classical hℓ.le (hu.mono hSub) (hFc.mono hSub)
      (fun s hs => (hD s (hSub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Ioc_mem_nhds (ha.trans hs.1) (hs.2.trans_le hEnd)))
      (fun s hs => hU₂ s (hSub (Ioo_subset_Icc_self hs))) ?_ F' (fun _ => rfl) r
    intro s hs y
    rw [hLap s (hSub (Ioo_subset_Icc_self hs))]
    rfl
  obtain ⟨Z, hZ⟩ := hGain hℓ hℓδ hB' J' W' F' hBound' hW' hForce hMild
  let r : Ioc (0 : ℝ) ℓ := ⟨ℓ, hℓ, le_rfl⟩
  let r' : I := ⟨ℓ, hℓ.le, le_rfl⟩
  have hThird := contDiff_three_of_torusFirstJet_partials (J' r') (fun i => W' i r')
    (fun i j => Z i j r) (fun i => hW' i r') (fun i j => hZ i j r)
  rw [hJ', show a + (r' : ℝ) = t from sub_add_cancel _ _] at hThird
  exact hThird

/-- The constructed rough perturbation retains the negative Hölder trace
and solves the actual background DeTurck equation. It has three spatial
derivatives at every positive time and is jointly C¹ on closed positive slabs. -/
theorem exists_backgroundDeturck_roughClassical_spatialThree (S : YMHSetting n 𝔤 V)
    {κ T₀ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2)
    (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ 1) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T₀) B) {u₀ : TestDual (OneFormVal 𝔤)}
    (hu₀ : u₀ ∈ negHolderSpace (-κ)) :
    ∃ T ∈ Ioo (0 : ℝ) T₀, ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤), ∃ Δ : ℝ → C(Torus2, OneFormVal 𝔤),
        IsContNegHolderOn (-κ) (Icc 0 T) W ∧ W 0 = u₀ ∧ ContinuousOn Δ (Ioc 0 T) ∧
        (∀ t ∈ Ioc 0 T,
          IsRepresentedBy (W t) (u t) ∧ ContDiff ℝ 3 (u t ∘ torusProj) ∧
          (∀ x, Δ t x = flatLap (u t) x) ∧
          ∀ x, HasDerivWithinAt (fun s => B s x + u s x)
            (backgroundDeturckRhs S (B t) (u t) x) (Ioc 0 T) t) ∧
        ∀ a b : ℝ, 0 < a → a < b → b ≤ T →
          ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
            (Icc a b ×ˢ univ) := by
  let E := OneFormVal 𝔤
  have hHalf : 0 < T₀ / 2 := half_pos hT₀
  have hhalfT : T₀ / 2 < T₀ := half_lt_self hT₀
  have hsub : Icc 0 (T₀ / 2) ⊆ Icc 0 T₀ := Icc_subset_Icc le_rfl hhalfT.le
  have hBHalf : IsYMFlowOn S (Icc 0 (T₀ / 2)) B :=
    ⟨hB.1.mono (Set.prod_mono hsub Subset.rfl), fun t ht => hB.2 t (interior_mono hsub ht)⟩
  obtain ⟨T, U, f, J, W, _, hU, hMild, hTrace, hTrace₀, hRep⟩ :=
    exists_backgroundDeturck_roughMild S hκ hκ₁ hHalf (hhalfT.le.trans hT₁) hBHalf hu₀
  have hT : 0 ≤ (T : ℝ) := T.property.1.le
  have hTT : (T : ℝ) < T₀ := T.property.2.trans_lt hhalfT
  have hT' : (T : ℝ) ≤ 1 := hTT.le.trans hT₁
  let β := κ + 1 / 2
  have hβ : β < 1 := by dsimp only [β]; linarith only [hκ₁]
  let j (s : ℝ) := J (projIcc 0 (T : ℝ) hT s)
  let u (s : ℝ) : C(Torus2, E) := (j s).1.1
  have hJc := continuous_roughMildFirstJet U J hU
  have hJ (s : Ioc (0 : ℝ) (T : ℝ)) (x : Torus2) :
      (J ⟨s, s.property.1.le, s.property.2⟩).1.1 x =
        heatFlow s u₀ x + (roughFlatJetDuhamel hT β f s).1.1 x := (hMild s x).2
  have hF (s : ℝ) (hs : s ∈ Ioc 0 (T : ℝ)) (x : Torus2) :
      roughHeatUnweight hT β f s x = backgroundFlatForcing S (B s) (u s) x := by
    have hs' := Ioc_subset_Icc_self hs
    change (s ^ (-β) • IccExtend hT f s) x = backgroundFlatForcing S (B s) (j s).1.1 x
    rw [IccExtend_of_mem hT f hs']
    dsimp only [j]
    rw [projIcc_of_mem hT hs']
    exact (hMild ⟨s, hs⟩ x).1
  obtain ⟨A, Q, hA, hQ, hAQ⟩ :=
    exists_backgroundDriftPotentialFirstJets S hT hT₀ hTT.le hB J hJc
  have hDrift (s : ℝ) (hs : s ∈ Ioc 0 (T : ℝ)) :
      roughHeatUnweight hT β f s = (∑ k, torusFieldApply (A k s).1.1
        (torusFirstJetPartialCLM k (j s))) + (Q s).1.1 := by
    apply ContinuousMap.ext
    intro x
    rw [hF s hs x, backgroundFlatForcing_eq_drift_add_potential, ContinuousMap.add_apply,
      ContinuousMap.sum_apply, (hAQ s hs x).2]
    apply congrArg (fun y : E => y + backgroundPotentialField S (B s) (u s) x)
    apply Finset.sum_congr rfl
    intro k _
    change backgroundDriftField S (B s) (u s) k x (torusPartial k (u s) x) =
      (A k s).1.1 x (torusFirstJetPartialCLM k (j s) x)
    rw [(hAQ s hs x).1 k, torusFirstJetPartialCLM_apply]
  obtain ⟨P, hP⟩ := exists_roughMildFirstJetPartials_positive hκ hT hT' hβ hu₀ f J
    hJc hJ A Q hA hQ hDrift
  obtain ⟨Δ, hΔ, hU₂, hLap, hDeriv⟩ :=
    exists_roughMildFirstJet_classical hκ hT hT' hβ hu₀ f J hJ P hP
  refine ⟨T, ⟨T.property.1, hTT⟩, u, W, Δ, hTrace, hTrace₀, hΔ, ?_, ?_⟩
  · intro t ht
    have hB₂ : ContDiff ℝ 2 (B t ∘ torusProj) :=
      (contDiff_torusLift_slice hB.1 ⟨ht.1.le, ht.2.trans hTT.le⟩).of_le (by simp)
    have hΔx (x : Torus2) : Δ t x = flatLap (u t) x := by
      rw [hLap t ht]
      rfl
    refine ⟨?_, ?_, hΔx, ?_⟩
    · dsimp only [u, j]
      rw [projIcc_of_mem hT (Ioc_subset_Icc_self ht)]
      exact hRep ⟨t, ht⟩
    · exact contDiff_three_backgroundRoughMild_positive S hκ hT hT' hβ hT₀ hTT.le
        hB hu₀ f J hJc hJ hF P hP ⟨t, ht⟩
    · intro x
      have ht₀ : t ∈ interior (Icc 0 T₀) := by
        rw [interior_Icc]
        exact ⟨ht.1, ht.2.trans_lt hTT⟩
      have hPoint := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt t (hDeriv t ht)
      have hSum := (hB.2 t ht₀ x).hasDerivWithinAt.add hPoint
      change HasDerivWithinAt (fun s => B s x + u s x)
        (-covDivCurvature S (B t) x + (Δ t x + roughHeatUnweight hT β f t x))
        (Ioc 0 (T : ℝ)) t at hSum
      rw [hΔx x, hF t ht x, flatLap_add_backgroundFlatForcing_eq S
        (hB₂.of_le (by simp)) (hU₂ t ht), ← add_assoc,
        ← backgroundDeturckRhs_eq S hB₂ (hU₂ t ht)] at hSum
      exact hSum
  · intro a b ha hab hb
    exact contDiffOn_roughMildFirstJet_positive_slab hκ hT hT' hβ hu₀ f J hJc hJ P hP
      ha hab hb

end ActualRoughThird

end YangMillsGlobal

end
