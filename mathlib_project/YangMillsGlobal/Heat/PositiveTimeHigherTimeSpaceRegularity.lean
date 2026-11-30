/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeHigherSpatialRegularity
import YangMillsGlobal.Heat.PositiveTimeClassical
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Higher joint regularity of the mild heat evolution -/

public section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal

private abbrev Direction := Fin 2 → ℝ

private abbrev TimeSpace := ℝ × Direction

private noncomputable abbrev slabLift {E : Type*} [TopologicalSpace E] {a b : ℝ}
    (hab : a ≤ b) (u : C(Icc a b, C(Torus2, E))) (p : TimeSpace) : E :=
  IccExtend hab u p.1 (torusProj p.2)

private theorem continuous_slabLift {E : Type*} [TopologicalSpace E] {a b : ℝ}
    (hab : a ≤ b) (u : C(Icc a b, C(Torus2, E))) :
    Continuous (slabLift hab u) :=
  (u.continuous.Icc_extend' (h := hab) |>.comp continuous_fst).eval
    (torusProj_isOpenQuotientMap.continuous.comp continuous_snd)

section SmoothJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem contDiff_infty_torusC1JetCLM (f : torusC1Submodule E)
    (hf : ContDiff ℝ ∞ (f.1.1 ∘ torusProj)) :
    ContDiff ℝ ∞ (torusC1JetCLM f ∘ torusProj) := by
  have heq : torusC1JetCLM f ∘ torusProj = torusSpatialFirstJet f.1.1 ∘ torusProj :=
    funext fun y => torusC1JetCLM_eq_torusSpatialFirstJet f (torusProj y)
  rw [heq, contDiff_infty]
  intro k
  apply contDiff_torusSpatialFirstJet
  simpa only [Nat.cast_succ] using (contDiff_infty.mp hf) k.succ

/-- For a smooth datum and smooth lifted coefficients, the spatial graph of
the solution is continuous on the original slab. Its first jet solves the
exact mild equation with smooth lifted first-jet coefficients and datum. -/
theorem exists_smooth_liftedDivergenceHeatSlabMild_firstJet {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : IsLiftedDivergenceHeatSlabMild hab B c
      (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) f u)
    (hf : ContDiff ℝ ∞ (f ∘ torusProj)) :
    ∃ F : torusC1Submodule E, F.1.1 = f ∧
      ContDiff ℝ ∞ (torusC1JetCLM F ∘ torusProj) ∧
      ∃ v : C(Icc a b, torusC1Submodule E), torusC1SlabValue v = u ∧
        IsLiftedDivergenceHeatSlabMild hab (fun j => torusSpatialJetCoefficient (B j))
          (torusSpatialJetCoefficient c)
          (fun j => (contDiffOn_torusSpatialJetCoefficient_infty hab (hB j)).of_le (by simp))
          ((contDiffOn_torusSpatialJetCoefficient_infty hab hc).of_le (by simp))
          (torusC1JetCLM F) (torusC1JetSlab v) := by
  have hB₂ (j : Fin 2) := (hB j).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hc₂ := hc.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  obtain ⟨F, hF, v, hv, hMild⟩ := exists_torusC1_liftedDivergenceHeatSlabMild hab B c
    (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) f u hu (hf.of_le (by simp))
  exact ⟨F, hF, contDiff_infty_torusC1JetCLM F (hF ▸ hf), v, hv,
    IsLiftedDivergenceHeatSlabMild.firstJet hab B c hB₂ hc₂ F v hMild⟩

/-- The two spatial jets obtained by applying the actual differentiated
evolution twice are continuous through both slab faces. They solve the mild
equation with twice-differentiated coefficients and a smooth datum. -/
theorem exists_smooth_liftedDivergenceHeatSlabMild_secondJet
    {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : IsLiftedDivergenceHeatSlabMild hab B c
      (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) f u)
    (hf : ContDiff ℝ ∞ (f ∘ torusProj)) :
    ∃ G : C(Torus2, TorusFirstJet (TorusFirstJet E)),
      ContDiff ℝ ∞ (G ∘ torusProj) ∧
      ∃ J : C(Icc a b, C(Torus2, TorusFirstJet (TorusFirstJet E))),
        IsLiftedDivergenceHeatSlabMild hab
          (fun j => torusSpatialJetCoefficient (torusSpatialJetCoefficient (B j)))
          (torusSpatialJetCoefficient (torusSpatialJetCoefficient c))
          (fun j => (contDiffOn_torusSpatialJetCoefficient_infty hab
            (contDiffOn_torusSpatialJetCoefficient_infty hab (hB j))).of_le (by simp))
          ((contDiffOn_torusSpatialJetCoefficient_infty hab
            (contDiffOn_torusSpatialJetCoefficient_infty hab hc)).of_le (by simp)) G J ∧
        ∀ (t : Icc a b) (x : Torus2),
          J t x = torusSpatialFirstJet (torusSpatialFirstJet (u t)) x := by
  obtain ⟨F, _, hF, v, hv, hMild₁⟩ :=
    exists_smooth_liftedDivergenceHeatSlabMild_firstJet hab B c hB hc f u hu hf
  obtain ⟨G, _, hG, w, hw, hMild₂⟩ := exists_smooth_liftedDivergenceHeatSlabMild_firstJet hab
    (fun j => torusSpatialJetCoefficient (B j)) (torusSpatialJetCoefficient c)
    (fun j => contDiffOn_torusSpatialJetCoefficient_infty hab (hB j))
    (contDiffOn_torusSpatialJetCoefficient_infty hab hc)
    (torusC1JetCLM F) (torusC1JetSlab v) hMild₁ hF
  have hValue (t : Icc a b) : (v t).1.1 = u t := by
    rw [← torusC1SlabValue_apply, hv]
  have hJet (t : Icc a b) : ((w t).1.1 : Torus2 → TorusFirstJet E) =
      torusSpatialFirstJet (u t) := by
    funext x
    rw [← torusC1SlabValue_apply, hw, torusC1JetSlab_apply,
      torusC1JetCLM_eq_torusSpatialFirstJet, hValue]
  refine ⟨torusC1JetCLM G, hG, torusC1JetSlab w, hMild₂, fun t x => ?_⟩
  rw [torusC1JetSlab_apply, torusC1JetCLM_eq_torusSpatialFirstJet, hJet]

end SmoothJets

section JointDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The classical operator for drift in divergence form and the corrected
zeroth-order coefficient. -/
@[expose] noncomputable def torusDivergenceHeatOperator
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (t : ℝ) (f : Torus2 → E) (x : Torus2) : E :=
  (∑ j, torusPartial j (torusPartial j f) x) +
    ((∑ j, B j t x (torusPartial j f x)) + (c t x + ∑ j, torusPartial j (B j t) x) (f x))

private abbrev SecondJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  TorusFirstJet (TorusFirstJet E)

private noncomputable def jetPartial (j : Fin 2) : TorusFirstJet E →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem jetPartial_spatialFirstJet (j : Fin 2) {f : Torus2 → E}
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) (y : Direction) :
    jetPartial j (torusSpatialFirstJet f (torusProj y)) = torusPartial j f (torusProj y) := by
  have h := hf.differentiable (by simp) y
  change torusSpatialDerivative f (torusProj y) (Pi.single j 1) = _
  rw [torusSpatialDerivative_torusProj h, torusPartial_torusProj h]

private noncomputable def secondJetPartial (j : Fin 2) : SecondJet E →L[ℝ] E :=
  (jetPartial j).comp ((ContinuousLinearMap.apply ℝ (TorusFirstJet E) (Pi.single j 1)).comp
    (ContinuousLinearMap.snd ℝ _ _))

private theorem secondJetPartial_spatialFirstJet (j : Fin 2) {f : Torus2 → E}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (y : Direction) :
    secondJetPartial j (torusSpatialFirstJet (torusSpatialFirstJet f) (torusProj y)) =
      torusPartial j (torusPartial j f) (torusProj y) := by
  have h₁ := hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hJet := contDiff_torusSpatialFirstJet (k := 1)
    (by simpa only [one_add_one_eq_two] using hf)
  have hD := (hJet.differentiable (by simp) y).hasFDerivAt
  have hPart : HasFDerivAt (torusPartial j f ∘ torusProj)
      ((jetPartial j).comp (fderiv ℝ (torusSpatialFirstJet f ∘ torusProj) y)) y :=
    ((jetPartial j).hasFDerivAt.comp y hD).congr_of_eventuallyEq
      (.of_forall fun z => (jetPartial_spatialFirstJet j h₁ z).symm)
  change jetPartial j (torusSpatialDerivative (torusSpatialFirstJet f) (torusProj y)
    (Pi.single j 1)) = _
  rw [torusSpatialDerivative_torusProj hD.differentiableAt,
    torusPartial_torusProj hPart.differentiableAt, hPart.fderiv, ContinuousLinearMap.comp_apply]

private theorem contDiffOn_torusDivergenceHeatOperator {a b : ℝ} (hab : a < b) (k : ℕ)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ((k : ℕ∞ω) + 1) (fun p : TimeSpace => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ (k : ℕ∞ω) (fun p : TimeSpace => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (U : ℝ → Torus2 → E) (hU : ∀ t ∈ Icc a b, ContDiff ℝ 2 (U t ∘ torusProj))
    (hJet : ContDiffOn ℝ (k : ℕ∞ω) (fun p : TimeSpace =>
        torusSpatialFirstJet (torusSpatialFirstJet (U p.1)) (torusProj p.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (k : ℕ∞ω)
      (fun p : TimeSpace => torusDivergenceHeatOperator B c p.1 (U p.1) (torusProj p.2))
      (Icc a b ×ˢ univ) := by
  let P : SecondJet E →L[ℝ] TorusFirstJet E :=
    ContinuousLinearMap.fst ℝ (TorusFirstJet E) (Direction →L[ℝ] TorusFirstJet E)
  have hJ : ContDiffOn ℝ (k : ℕ∞ω) (fun p : TimeSpace =>
      torusSpatialFirstJet (U p.1) (torusProj p.2)) (Icc a b ×ˢ univ) :=
    P.contDiff.comp_contDiffOn hJet
  have hValue : ContDiffOn ℝ (k : ℕ∞ω) (fun p : TimeSpace => U p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    (ContinuousLinearMap.fst ℝ E (Direction →L[ℝ] E)).contDiff.comp_contDiffOn hJ
  have hPartial (j : Fin 2) : ContDiffOn ℝ (k : ℕ∞ω)
      (fun p : TimeSpace => torusPartial j (U p.1) (torusProj p.2)) (Icc a b ×ˢ univ) := by
    have h := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (k : ℕ∞ω))
      (E := TorusFirstJet E) (F := E) (jetPartial j)
    exact (h.comp_contDiffOn hJ).congr fun p hp =>
      (jetPartial_spatialFirstJet j ((hU p.1 hp.1).of_le (by norm_num)) p.2).symm
  have hLapTerm (j : Fin 2) : ContDiffOn ℝ (k : ℕ∞ω)
      (fun p : TimeSpace => torusPartial j (torusPartial j (U p.1)) (torusProj p.2))
      (Icc a b ×ˢ univ) := by
    have h := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (k : ℕ∞ω))
      (E := SecondJet E) (F := E) (secondJetPartial j)
    exact (h.comp_contDiffOn hJet).congr fun p hp =>
      (secondJetPartial_spatialFirstJet j (hU p.1 hp.1) p.2).symm
  have hDrift (j : Fin 2) := ((hB j).of_le le_self_add).clm_apply (hPartial j)
  have hDiv (j : Fin 2) := contDiffOn_torusPartial_lift hab (hB j) j
  have hPotential := (hc.add ((hDiv 0).add (hDiv 1))).clm_apply hValue
  simpa only [torusDivergenceHeatOperator, Fin.sum_univ_two] using
    ((hLapTerm 0).add (hLapTerm 1)).add (((hDrift 0).add (hDrift 1)).add hPotential)

private theorem contDiffOn_spatialDerivative_of_secondJet {a b : ℝ} (k : ℕ)
    (U : ℝ → Torus2 → E)
    (hJet : ContDiffOn ℝ (k : ℕ∞ω) (fun p : TimeSpace =>
        torusSpatialFirstJet (torusSpatialFirstJet (U p.1)) (torusProj p.2)) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (k : ℕ∞ω)
      (fun p : TimeSpace => torusSpatialDerivative (U p.1) (torusProj p.2))
      (Icc a b ×ˢ univ) := by
  let P : SecondJet E →L[ℝ] Direction →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ E (Direction →L[ℝ] E)).comp (ContinuousLinearMap.fst ℝ _ _)
  exact P.contDiff.comp_contDiffOn hJet

private noncomputable def combineTimeSpace (dt : E) (dx : Direction →L[ℝ] E) :
    TimeSpace →L[ℝ] E :=
  (ContinuousLinearMap.toSpanSingleton ℝ dt).coprod dx

private theorem contDiffOn_combineTimeSpace {s : Set TimeSpace} {k : ℕ∞ω}
    {dt : TimeSpace → E} {dx : TimeSpace → Direction →L[ℝ] E}
    (hdt : ContDiffOn ℝ k dt s) (hdx : ContDiffOn ℝ k dx s) :
    ContDiffOn ℝ k (fun p => combineTimeSpace (dt p) (dx p)) s := by
  let L : E →L[ℝ] ℝ →L[ℝ] E :=
    ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)
  have hTime : ContDiffOn ℝ k (fun p => L (dt p)) s := L.contDiff.comp_contDiffOn hdt
  have h₁ := hTime.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ Direction))
  have h₂ := hdx.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ Direction))
  refine (h₁.add h₂).congr fun p _ => ?_
  apply ContinuousLinearMap.ext
  intro q
  rfl

private theorem hasFDerivWithinAt_slabClosure {a b : ℝ} (hab : a < b)
    {F : TimeSpace → E} {D : TimeSpace → TimeSpace →L[ℝ] E}
    (hF : ContinuousOn F (Icc a b ×ˢ univ)) (hD : ContinuousOn D (Icc a b ×ˢ univ))
    (hInterior : ∀ p ∈ Ioo a b ×ˢ univ, HasFDerivAt F (D p) p)
    {p : TimeSpace} (hp : p ∈ Icc a b ×ˢ univ) :
    HasFDerivWithinAt F (D p) (Icc a b ×ˢ univ) p := by
  let W : Set TimeSpace := Ioo a b ×ˢ univ
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_univ
  have hConv : Convex ℝ W := (convex_Ioo a b).prod convex_univ
  have hClosure : closure W = Icc a b ×ˢ univ := by
    change closure (Ioo a b ×ˢ (univ : Set Direction)) = Icc a b ×ˢ univ
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_univ]
  have hSub : W ⊆ Icc a b ×ˢ univ := hClosure ▸ subset_closure
  have hDiff : DifferentiableOn ℝ F W :=
    fun q hq => (hInterior q hq).differentiableAt.differentiableWithinAt
  rw [← hClosure]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv hDiff hConv hW
    (fun q hq => (hF q (hClosure ▸ hq)).mono hSub)
  have hlim : Tendsto D (𝓝[W] p) (𝓝 (D p)) := (hD p hp).mono hSub
  apply hlim.congr'
  filter_upwards [eventually_mem_nhdsWithin (s := W) (a := p)] with q hq
  exact (hInterior q hq).fderiv.symm

variable [CompleteSpace E]

private theorem hasFDerivWithinAt_slabLift_of_spatialSecondJet {a b : ℝ}
    (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 2 (fun p : TimeSpace => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : TimeSpace => c p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : IsLiftedDivergenceHeatSlabMild hab B c
      (fun j => (hB j).of_le (by norm_num)) (hc.of_le (by norm_num)) f u)
    (hU : ∀ t : Icc a b, ContDiff ℝ 2 (u t ∘ torusProj))
    (hJet : ContinuousOn (fun p : TimeSpace => torusSpatialFirstJet
      (torusSpatialFirstJet (IccExtend hab.le u p.1 : C(Torus2, E))) (torusProj p.2))
      (Icc a b ×ˢ univ))
    {p : TimeSpace} (hp : p ∈ Icc a b ×ˢ univ) :
    HasFDerivWithinAt (slabLift hab.le u)
      (combineTimeSpace
        (torusDivergenceHeatOperator B c p.1 (IccExtend hab.le u p.1 : C(Torus2, E))
          (torusProj p.2))
        (torusSpatialDerivative (IccExtend hab.le u p.1 : C(Torus2, E)) (torusProj p.2)))
      (Icc a b ×ˢ univ) p := by
  let U (t : ℝ) : Torus2 → E := (IccExtend hab.le u t : C(Torus2, E))
  let dt (q : TimeSpace) := torusDivergenceHeatOperator B c q.1 (U q.1) (torusProj q.2)
  let dx (q : TimeSpace) := torusSpatialDerivative (U q.1) (torusProj q.2)
  let W : Set TimeSpace := Ioo a b ×ˢ univ
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_univ
  have hSub : W ⊆ Icc a b ×ˢ univ := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hU₂ (t : ℝ) (ht : t ∈ Icc a b) : ContDiff ℝ 2 (U t ∘ torusProj) := by
    dsimp only [U]
    rw [IccExtend_of_mem hab.le u ht]
    exact hU ⟨t, ht⟩
  have hJ : ContDiffOn ℝ (0 : ℕ) (fun q : TimeSpace =>
      torusSpatialFirstJet (torusSpatialFirstJet (U q.1)) (torusProj q.2)) (Icc a b ×ˢ univ) :=
    contDiffOn_zero.mpr hJet
  have hdt : ContDiffOn ℝ (0 : ℕ) dt (Icc a b ×ˢ univ) :=
    contDiffOn_torusDivergenceHeatOperator hab 0 B c (fun j => (hB j).of_le (by norm_num))
      (hc.of_le (by simp)) U hU₂ hJ
  have hdx : ContDiffOn ℝ (0 : ℕ) dx (Icc a b ×ˢ univ) :=
    contDiffOn_spatialDerivative_of_secondJet 0 U hJ
  have hPartTime (q : TimeSpace) (hq : q ∈ W) :
      HasFDerivAt (fun t => U t (torusProj q.2))
        (ContinuousLinearMap.toSpanSingleton ℝ (dt q)) q.1 := by
    obtain ⟨P, hP, hEq⟩ := exists_hasDerivAt_heatSlabMild hab B c hB hc f u hu hq.1
    let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ (torusProj q.2)
    have hTime := ev.hasFDerivAt.comp_hasDerivAt q.1 hP
    have hValue : ev P = dt q := by
      change P (torusProj q.2) = torusDivergenceHeatOperator B c q.1 (U q.1) (torusProj q.2)
      dsimp only [U]
      rw [IccExtend_of_mem hab.le u (hSub hq).1]
      exact hEq (torusProj q.2)
    rw [hValue] at hTime
    exact hTime.hasFDerivAt
  have hPartSpace (q : TimeSpace) (hq : q ∈ W) :
      HasFDerivAt (fun y => U q.1 (torusProj y)) (dx q) q.2 := by
    have hs := (hU₂ q.1 (hSub hq).1).differentiable (by norm_num) q.2
    dsimp only [dx]
    rw [torusSpatialDerivative_torusProj hs]
    exact hs.hasFDerivAt
  apply hasFDerivWithinAt_slabClosure hab (continuous_slabLift hab.le u).continuousOn
    (contDiffOn_combineTimeSpace hdt hdx).continuousOn _ hp
  intro q hq
  have htCLM : ContinuousOn (fun r : TimeSpace => ContinuousLinearMap.toSpanSingleton ℝ (dt r))
      W := by
    let L : E →L[ℝ] ℝ →L[ℝ] E :=
      ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)
    exact (L.continuous.comp_continuousOn hdt.continuousOn).mono hSub
  have hNear : ∀ᶠ r in 𝓝 q, r ∈ W := hW.mem_nhds hq
  exact (hasStrictFDerivAt_uncurry_coprod (u := q) (f := fun t y => U t (torusProj y))
    (f₁ := fun t y => ContinuousLinearMap.toSpanSingleton ℝ (dt (t, y)))
    (f₂ := fun t y => dx (t, y)) (hNear.mono hPartTime) (hNear.mono hPartSpace)
    ((htCLM q hq).continuousAt hNear)
    (((hdx.continuousOn.mono hSub) q hq).continuousAt hNear)).hasFDerivAt

omit [CompleteSpace E] in
private theorem contDiffOn_secondJet_of_slabLift {a b : ℝ} (hab : a ≤ b) {k : ℕ∞ω}
    {u : C(Icc a b, C(Torus2, E))} {J : C(Icc a b, C(Torus2, SecondJet E))}
    (hEq : ∀ (t : Icc a b) (x : Torus2),
      J t x = torusSpatialFirstJet (torusSpatialFirstJet (u t)) x)
    (hJ : ContDiffOn ℝ k (slabLift hab J) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ k (fun p : TimeSpace => torusSpatialFirstJet
      (torusSpatialFirstJet (IccExtend hab u p.1 : C(Torus2, E))) (torusProj p.2))
      (Icc a b ×ˢ univ) := by
  apply hJ.congr
  intro p hp
  have ht : p.1 ∈ Icc a b := hp.1
  change _ = IccExtend hab J p.1 (torusProj p.2)
  rw [IccExtend_of_mem hab u ht, IccExtend_of_mem hab J ht, hEq]

/-- The actual joint derivative of the mild path on a closed slab with smooth
data. Its time component is the classical equation and its space component
is the periodic spatial derivative. At either time face this is a derivative
within the slab. -/
theorem hasFDerivWithinAt_liftedDivergenceHeatSlabMild {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : IsLiftedDivergenceHeatSlabMild hab B c
      (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) f u)
    (hf : ContDiff ℝ ∞ (f ∘ torusProj))
    {p : ℝ × (Fin 2 → ℝ)} (hp : p ∈ Icc a b ×ˢ univ) :
    HasFDerivWithinAt (fun q : ℝ × (Fin 2 → ℝ) => IccExtend hab.le u q.1 (torusProj q.2))
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (torusDivergenceHeatOperator B c p.1 (u ⟨p.1, hp.1⟩) (torusProj p.2))).coprod
          (torusSpatialDerivative (u ⟨p.1, hp.1⟩) (torusProj p.2))) (Icc a b ×ˢ univ) p := by
  obtain ⟨_, _, J, _, hJ⟩ :=
    exists_smooth_liftedDivergenceHeatSlabMild_secondJet hab B c hB hc f u hu hf
  have hJet := contDiffOn_secondJet_of_slabLift hab.le hJ
    (contDiffOn_zero.mpr (continuous_slabLift hab.le J).continuousOn)
  have hU (t : Icc a b) : ContDiff ℝ 2 (u t ∘ torusProj) :=
    (((contDiff_infty_of_liftedDivergenceHeatSlabMild hab B c hB hc f u hu).2 hf) t).of_le
      (by simp)
  have hB₂ (j : Fin 2) := (hB j).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hc₂ := hc.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have h := hasFDerivWithinAt_slabLift_of_spatialSecondJet hab B c hB₂ hc₂
    f u hu hU hJet.continuousOn hp
  simpa only [slabLift, combineTimeSpace, IccExtend_of_mem hab.le u hp.1] using h

/-- The classical time equation in the supremum norm on the whole closed slab.
Smooth data give the actual one-sided derivatives at the two time faces. The
result applies to the differentiated mild systems as well as the original
one. -/
theorem exists_hasDerivWithinAt_liftedDivergenceHeatSlabMild
    {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : IsLiftedDivergenceHeatSlabMild hab B c
      (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) f u)
    (hf : ContDiff ℝ ∞ (f ∘ torusProj)) :
    ∃ P : C(Icc a b, C(Torus2, E)),
      (∀ (t : Icc a b) (x : Torus2), P t x = torusDivergenceHeatOperator B c t (u t) x) ∧
      ∀ t : Icc a b, HasDerivWithinAt (IccExtend hab.le u) (P t) (Icc a b) t := by
  obtain ⟨_, _, v, hv, _⟩ := exists_torusC1_liftedDivergenceHeatSlabMild hab B c
    (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) f u hu (hf.of_le (by simp))
  obtain ⟨_, _, J, _, hJ⟩ :=
    exists_smooth_liftedDivergenceHeatSlabMild_secondJet hab B c hB hc f u hu hf
  let trace : SecondJet E →L[ℝ] E := ∑ j : Fin 2, secondJetPartial j
  let Δ : C(Icc a b, C(Torus2, E)) :=
    ContinuousMap.curry (⟨fun p : Icc a b × Torus2 => trace (J p.1 p.2),
      trace.continuous.comp ((J.continuous.comp continuous_fst).eval continuous_snd)⟩ :
      C(Icc a b × Torus2, E))
  let B₁ (j : Fin 2) := torusC1SlabOfContDiffOn hab ((hB j).of_le (by simp))
  let c₁ := torusC1SlabOfContDiffOn hab (hc.of_le (by simp))
  let F := heatSlabForcing B₁ c₁ v
  have hValue (t : Icc a b) : (v t).1.1 = u t := by rw [← torusC1SlabValue_apply, hv]
  have hB₁ (j : Fin 2) (t : Icc a b) : ((B₁ j t).1.1 : Torus2 → E →L[ℝ] E) = B j t :=
    funext fun x => torusC1SlabOfContDiffOn_apply hab _ t x
  have hc₁ (t : Icc a b) : ((c₁ t).1.1 : Torus2 → E →L[ℝ] E) = c t :=
    funext fun x => torusC1SlabOfContDiffOn_apply hab _ t x
  have hLap (t : Icc a b) (x : Torus2) :
      Δ t x = ∑ j, torusPartial j (torusPartial j (u t)) x := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    have hSlice := ((contDiff_infty_of_liftedDivergenceHeatSlabMild hab B c hB hc f u hu).2 hf) t
    change (∑ j : Fin 2, secondJetPartial j) (J t (torusProj y)) = _
    simp only [hJ, sum_apply, secondJetPartial_spatialFirstJet _ (hSlice.of_le (by simp))]
  let P := Δ + F
  have hP (t : Icc a b) (x : Torus2) : P t x = torusDivergenceHeatOperator B c t (u t) x := by
    change Δ t x + F t x = _
    dsimp only [F, torusDivergenceHeatOperator]
    rw [hLap, heatSlabForcing_apply, hValue, hc₁]
    simp only [hB₁]
  let U := IccExtend hab.le u
  let D := IccExtend hab.le P
  have hInterior (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt U (D r) r := by
    obtain ⟨Q, hQ, hEq⟩ := exists_hasDerivAt_heatSlabMild hab B c
      (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) f u hu hr
    have hD : D r = Q := by
      dsimp only [D]
      rw [IccExtend_of_mem hab.le P (Ioo_subset_Icc_self hr)]
      exact ContinuousMap.ext fun x => (hP _ x).trans (hEq x).symm
    rwa [hD]
  have hContU : Continuous U := u.continuous.Icc_extend' (h := hab.le)
  have hContD : Continuous D := P.continuous.Icc_extend' (h := hab.le)
  let L : C(Torus2, E) →L[ℝ] ℝ →L[ℝ] C(Torus2, E) :=
    ContinuousLinearMap.smulRightL ℝ ℝ _ (ContinuousLinearMap.id ℝ ℝ)
  refine ⟨P, hP, fun t => ?_⟩
  have hL : Tendsto (fun r => L (D r)) (𝓝[Ioo a b] (t : ℝ)) (𝓝 (L (D t))) :=
    (L.continuous.comp hContD).continuousWithinAt
  have hlim : Tendsto (fderiv ℝ U) (𝓝[Ioo a b] (t : ℝ)) (𝓝 (L (D t))) := by
    apply hL.congr'
    filter_upwards [eventually_mem_nhdsWithin (s := Ioo a b) (a := (t : ℝ))] with r hr
    exact (hInterior r hr).hasFDerivAt.fderiv.symm
  have h := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun r hr => (hInterior r hr).differentiableAt.differentiableWithinAt)
    (convex_Ioo a b) isOpen_Ioo (fun _ _ => hContU.continuousWithinAt) hlim
  rw [closure_Ioo hab.ne] at h
  have hEq : D t = P t := IccExtend_of_mem hab.le P t.property
  change HasFDerivWithinAt U (ContinuousLinearMap.toSpanSingleton ℝ (D t))
    (Icc a b) (t : ℝ) at h
  rw [hEq] at h
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using h.hasDerivWithinAt

end JointDerivative

universe vSpace

private theorem contDiffOn_nat_of_liftedDivergenceHeatSlabMild (k : ℕ) :
    ∀ (E : Type vSpace) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {a b : ℝ} (hab : a < b)
      (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
      (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : TimeSpace => B j p.1 (torusProj p.2))
        (Icc a b ×ˢ univ))
      (hc : ContDiffOn ℝ ∞ (fun p : TimeSpace => c p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
      (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))),
      IsLiftedDivergenceHeatSlabMild hab B c
        (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) f u →
      ContDiff ℝ ∞ (f ∘ torusProj) →
      ContDiffOn ℝ (k : ℕ∞ω) (slabLift hab.le u) (Icc a b ×ˢ univ) := by
  induction k with
  | zero =>
    intro E _ _ _ a b hab B c hB hc f u hu hf
    exact contDiffOn_zero.mpr (continuous_slabLift hab.le u).continuousOn
  | succ k ih =>
    intro E _ _ _ a b hab B c hB hc f u hu hf
    let U (t : ℝ) : Torus2 → E := (IccExtend hab.le u t : C(Torus2, E))
    let B₂ (j : Fin 2) := torusSpatialJetCoefficient (torusSpatialJetCoefficient (B j))
    let c₂ := torusSpatialJetCoefficient (torusSpatialJetCoefficient c)
    have hB₂ (j : Fin 2) := contDiffOn_torusSpatialJetCoefficient_infty hab
      (contDiffOn_torusSpatialJetCoefficient_infty hab (hB j))
    have hc₂ := contDiffOn_torusSpatialJetCoefficient_infty hab
      (contDiffOn_torusSpatialJetCoefficient_infty hab hc)
    obtain ⟨G, hG, J, hJ, hEq⟩ :=
      exists_smooth_liftedDivergenceHeatSlabMild_secondJet hab B c hB hc f u hu hf
    have hJet := contDiffOn_secondJet_of_slabLift hab.le hEq
      (ih (SecondJet E) hab B₂ c₂ hB₂ hc₂ G J hJ hG)
    have hSlice := (contDiff_infty_of_liftedDivergenceHeatSlabMild hab B c hB hc f u hu).2 hf
    have hU (t : ℝ) (ht : t ∈ Icc a b) : ContDiff ℝ 2 (U t ∘ torusProj) := by
      dsimp only [U]
      rw [IccExtend_of_mem hab.le u ht]
      exact (hSlice ⟨t, ht⟩).of_le (by simp)
    have hTime := contDiffOn_torusDivergenceHeatOperator hab k B c
      (fun j => by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp (hB j)) k.succ)
      ((contDiffOn_infty.mp hc) k) U hU hJet
    have hSpace := contDiffOn_spatialDerivative_of_secondJet k U hJet
    have hD := contDiffOn_combineTimeSpace hTime hSpace
    have hWithin (p : TimeSpace) (hp : p ∈ Icc a b ×ˢ univ) :=
      hasFDerivWithinAt_slabLift_of_spatialSecondJet hab B c
      (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) f u hu
      (fun t => (hSlice t).of_le (by simp)) hJet.continuousOn hp
    have hUnique : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set Direction)) :=
      (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hUnique]
    exact ⟨fun p hp => (hWithin p hp).differentiableWithinAt, by simp,
      hD.congr (fun p hp => (hWithin p hp).fderivWithin (hUnique p hp))⟩

section JointRegularity

variable {E : Type vSpace} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Smooth initial data and smooth lifted coefficients give jointly smooth
mild evolution on the original closed slab, including both time faces. -/
theorem contDiffOn_infty_liftedDivergenceHeatSlabMild {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : IsLiftedDivergenceHeatSlabMild hab B c
      (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) f u)
    (hf : ContDiff ℝ ∞ (f ∘ torusProj)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => IccExtend hab.le u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
  contDiffOn_infty.mpr (fun k => contDiffOn_nat_of_liftedDivergenceHeatSlabMild
    k E hab B c hB hc f u hu hf)

/-- Continuous initial data instantaneously acquire joint smoothness in
time and space. The positive-time domain includes the terminal time. -/
theorem contDiffOn_infty_liftedDivergenceHeatSlabMild_positive {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : IsLiftedDivergenceHeatSlabMild hab B c
      (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) f u) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => IccExtend hab.le u p.1 (torusProj p.2))
      (Ioc a b ×ˢ univ) := by
  intro p hp
  have ht : p.1 ∈ Ioc a b := hp.1
  obtain ⟨m, ham, hmt⟩ := exists_between ht.1
  have hmb : m < b := hmt.trans_le ht.2
  have hSub : Icc m b ×ˢ (univ : Set Direction) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc ham.le le_rfl) Subset.rfl
  have hf := (contDiff_infty_of_liftedDivergenceHeatSlabMild hab B c hB hc f u hu).1
    ⟨m, ham, hmb.le⟩
  let v := restrictHeatSlabTail ham.le u
  have hTail := contDiffOn_infty_liftedDivergenceHeatSlabMild hmb B c
    (fun j => (hB j).mono hSub) (hc.mono hSub) (u ⟨m, ham.le, hmb.le⟩) v
    (hu.restrict_tail ham.le hmb) hf
  let W : Set TimeSpace := {q | m < q.1}
  have hW : W ∈ 𝓝 p := (isOpen_lt continuous_const continuous_fst).mem_nhds hmt
  have hpTail : p ∈ Icc m b ×ˢ (univ : Set Direction) := ⟨⟨hmt.le, ht.2⟩, mem_univ _⟩
  have hTailSub : (Ioc a b ×ˢ (univ : Set Direction)) ∩ W ⊆ Icc m b ×ˢ univ :=
    fun _ hq => ⟨⟨hq.2.le, hq.1.1.2⟩, mem_univ _⟩
  apply (contDiffWithinAt_inter hW).mp
  apply ((hTail p hpTail).mono hTailSub).congr_of_mem _ ⟨hp, hmt⟩
  intro q hq
  have hq₀ : q.1 ∈ Icc a b := Ioc_subset_Icc_self hq.1.1
  have hq₁ : q.1 ∈ Icc m b := (hTailSub hq).1
  rw [IccExtend_of_mem hab.le u hq₀, IccExtend_of_mem hmb.le v hq₁]
  exact congrFun (congrArg DFunLike.coe (restrictHeatSlabTail_apply ham.le u ⟨q.1, hq₁⟩).symm)
    (torusProj q.2)

end JointRegularity

end YangMillsGlobal

end
