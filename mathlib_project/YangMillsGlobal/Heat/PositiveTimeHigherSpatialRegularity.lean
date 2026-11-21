module

public import YangMillsGlobal.Heat.PositiveTimeDifferentiated
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Higher spatial regularity of the lifted mild heat equation -/

public section

open Set
open scoped ContDiff

namespace YangMillsGlobal

private abbrev Direction := Fin 2 → ℝ

section SpatialJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spatial derivative assembled from the two periodic coordinate derivatives. -/
@[expose] noncomputable def torusSpatialDerivative (f : Torus2 → E) (x : Torus2) :
    (Fin 2 → ℝ) →L[ℝ] E :=
  ∑ j : Fin 2, (ContinuousLinearMap.proj j).smulRight (torusPartial j f x)

/-- The value and spatial derivative of a torus field. -/
@[expose] noncomputable def torusSpatialFirstJet (f : Torus2 → E) (x : Torus2) :
    TorusFirstJet E :=
  (f x, torusSpatialDerivative f x)

theorem torusSpatialDerivative_torusProj {f : Torus2 → E} {y : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ (f ∘ torusProj) y) :
    torusSpatialDerivative f (torusProj y) = fderiv ℝ (f ∘ torusProj) y := by
  apply ContinuousLinearMap.ext
  intro z
  have hz : (∑ j : Fin 2, z j • Pi.single j (1 : ℝ)) = z := by
    ext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  calc
    _ = ∑ j : Fin 2, z j • fderiv ℝ (f ∘ torusProj) y (Pi.single j 1) := by
      simp only [torusSpatialDerivative, sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, torusPartial_torusProj hf]
    _ = fderiv ℝ (f ∘ torusProj) y (∑ j : Fin 2, z j • Pi.single j (1 : ℝ)) := by
      rw [map_sum]
      simp only [map_smul]
    _ = _ := by rw [hz]

/-- A spatially differentiable datum loses one order on passing to its first
jet. The function is considered on the periodic lift. -/
theorem contDiff_torusSpatialFirstJet {f : Torus2 → E} {k : ℕ∞ω}
    (hf : ContDiff ℝ (k + 1) (f ∘ torusProj)) :
    ContDiff ℝ k (torusSpatialFirstJet f ∘ torusProj) := by
  have hValue : ContDiff ℝ k (f ∘ torusProj) :=
    hf.of_le le_self_add
  have hDeriv := hf.fderiv_right (m := k) le_rfl
  have hEq : torusSpatialFirstJet f ∘ torusProj =
      fun y => (f (torusProj y), fderiv ℝ (f ∘ torusProj) y) := by
    funext y
    rw [Function.comp_apply, torusSpatialFirstJet,
      torusSpatialDerivative_torusProj (hf.differentiable (by simp) y)]
  rw [hEq]
  exact hValue.prodMk hDeriv

/-- A spatial graph realizes the same first jet as the ordinary coordinate
derivatives of its value. -/
theorem torusC1JetCLM_eq_torusSpatialFirstJet (v : torusC1Submodule E) (x : Torus2) :
    torusC1JetCLM v x = torusSpatialFirstJet v.1.1 x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  rw [torusC1JetCLM_apply, torusSpatialFirstJet,
    torusSpatialDerivative_torusProj (v.2 y).differentiableAt, (v.2 y).fderiv]

/-- Regularity of the first jet of a spatial graph gives one more derivative
of the original value. -/
theorem contDiff_succ_of_torusC1JetCLM {v : torusC1Submodule E} {k : ℕ}
    (h : ContDiff ℝ (k : ℕ∞ω) (torusC1JetCLM v ∘ torusProj)) :
    ContDiff ℝ ((k : ℕ∞ω) + 1) (v.1.1 ∘ torusProj) := by
  have hD : fderiv ℝ (v.1.1 ∘ torusProj) = v.1.2 ∘ torusProj :=
    funext fun y => (v.2 y).fderiv
  have h₁ := (ContinuousLinearMap.snd ℝ E (Direction →L[ℝ] E)).contDiff.comp h
  rw [contDiff_succ_iff_fderiv, hD]
  refine ⟨fun y => (v.2 y).differentiableAt, by simp, ?_⟩
  simpa only [Function.comp_def, torusC1JetCLM_apply, ContinuousLinearMap.coe_snd'] using h₁

/-- The divergence-form coefficient acting on the first spatial jet. -/
@[expose] noncomputable def torusSpatialJetCoefficient
    (F : ℝ → Torus2 → E →L[ℝ] E) (t : ℝ) (x : Torus2) :
    TorusFirstJet E →L[ℝ] TorusFirstJet E :=
  torusFirstJetCoefficientCLM (torusSpatialFirstJet (F t) x)

/-- Taking the spatial first jet of a coefficient costs one order of lifted
regularity on a closed slab. -/
theorem contDiffOn_torusSpatialJetCoefficient {a b : ℝ} (hab : a < b)
    {F : ℝ → Torus2 → E →L[ℝ] E} {k : ℕ∞ω}
    (hF : ContDiffOn ℝ (k + 1) (fun p : ℝ × (Fin 2 → ℝ) => F p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ k (fun p : ℝ × (Fin 2 → ℝ) =>
      torusSpatialJetCoefficient F p.1 (torusProj p.2)) (Icc a b ×ˢ univ) := by
  have hTerm (j : Fin 2) : ContDiffOn ℝ k
      (fun p : ℝ × Direction =>
        (ContinuousLinearMap.proj j : Direction →L[ℝ] ℝ).smulRight
          (torusPartial j (F p.1) (torusProj p.2))) (Icc a b ×ˢ univ) := by
    let L : (E →L[ℝ] E) →L[ℝ] Direction →L[ℝ] E →L[ℝ] E :=
      ContinuousLinearMap.smulRightL ℝ Direction (E →L[ℝ] E) (ContinuousLinearMap.proj j)
    have hL := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := k)
      (E := E →L[ℝ] E) (F := Direction →L[ℝ] E →L[ℝ] E) L
    exact hL.comp_contDiffOn (contDiffOn_torusPartial_lift hab hF j)
  have hD : ContDiffOn ℝ k (fun p : ℝ × Direction =>
      torusSpatialDerivative (F p.1) (torusProj p.2)) (Icc a b ×ˢ univ) := by
    simpa only [torusSpatialDerivative, Fin.sum_univ_two] using (hTerm 0).add (hTerm 1)
  have hL := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := k)
    (E := TorusFirstJet (E →L[ℝ] E)) (F := TorusFirstJet E →L[ℝ] TorusFirstJet E)
    (torusFirstJetCoefficientCLM (E := E))
  exact hL.comp_contDiffOn ((hF.of_le le_self_add).prodMk hD)

/-- Smooth lifted coefficients remain smooth in their first-jet system. -/
theorem contDiffOn_torusSpatialJetCoefficient_infty {a b : ℝ} (hab : a < b)
    {F : ℝ → Torus2 → E →L[ℝ] E}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => F p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) =>
      torusSpatialJetCoefficient F p.1 (torusProj p.2)) (Icc a b ×ˢ univ) := by
  rw [contDiffOn_infty]
  intro k
  apply contDiffOn_torusSpatialJetCoefficient hab
  simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hF) k.succ

end SpatialJet

section LiftedMild

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The unweighted divergence-form mild equation for lifted coefficients and
a complete real normed value space. -/
@[expose] def IsLiftedDivergenceHeatSlabMild {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))) : Prop :=
  ∀ t, u t = weightedHeatSlabRhs hab.le
    (fun j => torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab (hB j)))
    (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab hc)) 0 f u t

omit [CompleteSpace E] in
private theorem exists_spatialGraph_of_contDiff {f : C(Torus2, E)}
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) :
    ∃ F : torusC1Submodule E, torusC1ValueCLM F = f := by
  let F (_ : ℝ) (x : Torus2) := f x
  have h : ContDiffOn ℝ 1 (fun p : ℝ × Direction => F p.1 (torusProj p.2))
      (Icc (0 : ℝ) 1 ×ˢ univ) := (hf.comp contDiff_snd).contDiffOn
  refine ⟨torusC1SlabOfContDiffOn zero_lt_one h ⟨0, le_rfl, zero_le_one⟩, ?_⟩
  apply ContinuousMap.ext
  intro x
  rw [torusC1ValueCLM_apply, torusC1SlabOfContDiffOn_apply]

/-- A spatially (C^1) datum yields the actual graph-valued mild path through
both faces of the original slab. -/
theorem exists_torusC1_liftedDivergenceHeatSlabMild {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : IsLiftedDivergenceHeatSlabMild hab B c hB hc f u)
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) :
    ∃ F : torusC1Submodule E, F.1.1 = f ∧
      ∃ v : C(Icc a b, torusC1Submodule E),
        torusC1SlabValue v = u ∧
        IsLiftedDivergenceHeatSlabMild hab B c hB hc F.1.1 (torusC1SlabValue v) := by
  obtain ⟨F, hF⟩ := exists_spatialGraph_of_contDiff hf
  rw [torusC1ValueCLM_apply] at hF
  let B₀ (j : Fin 2) := torusC1SlabOfContDiffOn hab (hB j)
  let c₀ := torusC1SlabOfContDiffOn hab hc
  obtain ⟨_, _, v, _, hv⟩ := exists_torusC1_heatSlabMild hab.le B₀ c₀ F
  have hv₀ : IsLiftedDivergenceHeatSlabMild hab B c hB hc F.1.1 (torusC1SlabValue v) :=
    fun t => (hv t).2
  have heq : torusC1SlabValue v = u := heatSlabMild_unique hab.le
    (fun j => torusC1SlabCoefficientValue (B₀ j)) (torusC1SlabCoefficientValue c₀) f
    (hF ▸ hv₀) hu
  exact ⟨F, hF, v, heq, hv₀⟩

omit [CompleteSpace E] in
private theorem liftedJetCoefficient_eq {a b : ℝ} (hab : a < b)
    {F : ℝ → Torus2 → E →L[ℝ] E}
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × Direction => torusSpatialJetCoefficient F p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (G : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (hG : ∀ (t : Icc a b) (x : Torus2), (G t).1.1 x = F t x) :
    torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab hF) = torusC1JetSlabCoefficient G := by
  apply ContinuousMap.ext
  rintro ⟨t, x⟩
  rw [torusC1SlabCoefficientValue_apply, torusC1SlabOfContDiffOn_apply,
    torusC1JetSlabCoefficient_apply, torusC1JetCLM_eq_torusSpatialFirstJet]
  have heq : ((G t).1.1 : Torus2 → E →L[ℝ] E) = F t := funext (hG t)
  simp only [heq, torusSpatialJetCoefficient]

/-- The first jet of a graph-valued mild path satisfies the same mild equation
with first-jet coefficients on the original closed slab. -/
theorem IsLiftedDivergenceHeatSlabMild.firstJet {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : torusC1Submodule E) (v : C(Icc a b, torusC1Submodule E))
    (hv : IsLiftedDivergenceHeatSlabMild hab B c (fun j => (hB j).of_le (by norm_num))
      (hc.of_le (by norm_num)) f.1.1 (torusC1SlabValue v)) :
    IsLiftedDivergenceHeatSlabMild hab (fun j => torusSpatialJetCoefficient (B j))
      (torusSpatialJetCoefficient c)
      (fun j => contDiffOn_torusSpatialJetCoefficient (k := 1) hab
        (by simpa only [one_add_one_eq_two] using hB j))
      (contDiffOn_torusSpatialJetCoefficient (k := 1) hab
        (by simpa only [one_add_one_eq_two] using hc))
      (torusC1JetCLM f) (torusC1JetSlab v) := by
  let B₀ (j : Fin 2) := torusC1SlabOfContDiffOn hab ((hB j).of_le (by norm_num))
  let c₀ := torusC1SlabOfContDiffOn hab (hc.of_le (by norm_num))
  intro t
  have hBJet (j : Fin 2) := liftedJetCoefficient_eq hab
    (contDiffOn_torusSpatialJetCoefficient (k := 1) hab
      (by simpa only [one_add_one_eq_two] using hB j)) (B₀ j)
    (fun s x => torusC1SlabOfContDiffOn_apply hab _ s x)
  have hcJet := liftedJetCoefficient_eq hab
    (contDiffOn_torusSpatialJetCoefficient (k := 1) hab
      (by simpa only [one_add_one_eq_two] using hc)) c₀
    (fun s x => torusC1SlabOfContDiffOn_apply hab _ s x)
  simpa only [hBJet, hcJet] using torusC1JetSlab_mild hab.le B₀ c₀ f v hv t

/-- Starting with continuous data, the first jet solves the exact lifted mild
equation on each closed tail with positive left endpoint. -/
theorem exists_liftedDivergenceHeatSlabMild_firstJet_on_tail {a m b : ℝ}
    (ham : a < m) (hmb : m < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : IsLiftedDivergenceHeatSlabMild (ham.trans hmb) B c
      (fun j => (hB j).of_le (by norm_num)) (hc.of_le (by norm_num)) f u) :
    let hSub : Icc m b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
      Set.prod_mono (Icc_subset_Icc ham.le le_rfl) Subset.rfl
    ∃ v : C(Icc m b, torusC1Submodule E),
      (∀ t, torusC1SlabValue v t = restrictHeatSlabTail ham.le u t) ∧
      IsLiftedDivergenceHeatSlabMild hmb (fun j => torusSpatialJetCoefficient (B j))
        (torusSpatialJetCoefficient c)
        (fun j => contDiffOn_torusSpatialJetCoefficient (k := 1) hmb
          (by simpa only [one_add_one_eq_two] using (hB j).mono hSub))
        (contDiffOn_torusSpatialJetCoefficient (k := 1) hmb
          (by simpa only [one_add_one_eq_two] using hc.mono hSub))
        (torusC1JetCLM (v ⟨m, le_rfl, hmb.le⟩)) (torusC1JetSlab v) := by
  let hab := ham.trans hmb
  let hSub : Icc m b ×ˢ (univ : Set Direction) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc ham.le le_rfl) Subset.rfl
  let B₀ (j : Fin 2) := torusC1SlabOfContDiffOn hab ((hB j).of_le (by norm_num))
  let c₀ := torusC1SlabOfContDiffOn hab (hc.of_le (by norm_num))
  obtain ⟨v, hv, hMild⟩ :=
    exists_torusC1Jet_mild_on_tail hab.le ham hmb.le B₀ c₀ f u hu
  refine ⟨v, hv, fun t => ?_⟩
  have hBJet (j : Fin 2) := liftedJetCoefficient_eq hmb
    (contDiffOn_torusSpatialJetCoefficient (k := 1) hmb
      (by simpa only [one_add_one_eq_two] using (hB j).mono hSub))
    (restrictHeatSlabTail ham.le (B₀ j)) (fun s x => by
      simp only [restrictHeatSlabTail_apply, B₀, torusC1SlabOfContDiffOn_apply])
  have hcJet := liftedJetCoefficient_eq hmb
    (contDiffOn_torusSpatialJetCoefficient (k := 1) hmb
      (by simpa only [one_add_one_eq_two] using hc.mono hSub))
    (restrictHeatSlabTail ham.le c₀) (fun s x => by
      simp only [restrictHeatSlabTail_apply, c₀, torusC1SlabOfContDiffOn_apply])
  simpa only [hBJet, hcJet] using hMild t

omit [CompleteSpace E] in
private theorem liftedTailVolterra_eq {a m b : ℝ} (hab : a < b) (ham : a ≤ m) (hmb : m < b)
    {P : ℝ → Torus2 → E →L[ℝ] E}
    (hP : ContDiffOn ℝ 1 (fun p : ℝ × Direction => P p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (u : C(Icc a b, C(Torus2, E))) (K : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E))
    (t : Icc m b) :
    weightedHeatVolterraIntegral K 0 m
      (IccExtend hmb.le (heatSlabCoefficientCLM
        (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hmb (hP.mono
          (Set.prod_mono (Icc_subset_Icc ham le_rfl) Subset.rfl))))
        (restrictHeatSlabTail ham u))) t =
    weightedHeatVolterraIntegral K 0 m
      (IccExtend hab.le (heatSlabCoefficientCLM
        (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab hP)) u)) t := by
  simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le t.property.1] at hr
  have hr₁ : r ∈ Icc m b := ⟨hr.1, hr.2.trans t.property.2⟩
  have hr₂ : r ∈ Icc a b := ⟨ham.trans hr₁.1, hr₁.2⟩
  dsimp only
  rw [IccExtend_of_mem hmb.le _ hr₁, IccExtend_of_mem hab.le _ hr₂]
  apply congrArg (K ((t : ℝ) - r))
  apply ContinuousMap.ext
  intro x
  simp only [heatSlabCoefficientCLM_apply, torusC1SlabCoefficientValue_apply,
    torusC1SlabOfContDiffOn_apply, restrictHeatSlabTail_apply]

/-- The lifted divergence-form evolution restarts on a closed tail with
its actual value at the new initial time. -/
theorem IsLiftedDivergenceHeatSlabMild.restrict_tail {a m b : ℝ}
    {hab : a < b} (ham : a ≤ m) (hmb : m < b)
    {B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E} {c : ℝ → Torus2 → E →L[ℝ] E}
    {hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)}
    {hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)}
    {f : C(Torus2, E)} {u : C(Icc a b, C(Torus2, E))}
    (hu : IsLiftedDivergenceHeatSlabMild hab B c hB hc f u) :
    IsLiftedDivergenceHeatSlabMild hmb B c
      (fun j => (hB j).mono (Set.prod_mono (Icc_subset_Icc ham le_rfl) Subset.rfl))
      (hc.mono (Set.prod_mono (Icc_subset_Icc ham le_rfl) Subset.rfl))
      (u ⟨m, ham, hmb.le⟩) (restrictHeatSlabTail ham u) := by
  intro t
  have h₁ := liftedTailVolterra_eq hab ham hmb hc u
    (fun r => flatHeatEvolution (Real.toNNReal r)) t
  have h₂ (j : Fin 2) := liftedTailVolterra_eq hab ham hmb (hB j) u
    (flatHeatEvolutionPartial j) t
  rw [restrictHeatSlabTail_apply]
  simp only [weightedHeatSlabRhs, zero_mul, neg_zero, Real.exp_zero, one_smul, h₁, h₂]
  exact heatSlabMild_restart hab.le
    (fun j => torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab (hB j)))
    (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab hc))
    f u hu ⟨m, ham, hmb.le⟩ ⟨t, ham.trans t.property.1, t.property.2⟩ t.property.1

end LiftedMild

universe vSpace

/-- Arbitrary finite spatial regularity of the actual mild equation.
For jointly lifted coefficients of order (k+1), continuous data gain spatial
order (k+1) at every positive time. Data of that same spatial order propagate
it to the initial face as well. The induction is uniform in the value space,
so each step can apply to the first-jet mild system. -/
theorem contDiff_succ_of_liftedDivergenceHeatSlabMild (k : ℕ) :
    ∀ (E : Type vSpace) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {a b : ℝ} (hab : a < b)
      (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
      (hB : ∀ j, ContDiffOn ℝ ((k : ℕ∞ω) + 1)
        (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
      (hc : ContDiffOn ℝ ((k : ℕ∞ω) + 1)
        (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
      (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))),
      IsLiftedDivergenceHeatSlabMild hab B c
        (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) f u →
        (∀ t : Ioc a b, ContDiff ℝ ((k : ℕ∞ω) + 1)
          (u ⟨t, t.property.1.le, t.property.2⟩ ∘ torusProj)) ∧
        (ContDiff ℝ ((k : ℕ∞ω) + 1) (f ∘ torusProj) →
          ∀ t : Icc a b, ContDiff ℝ ((k : ℕ∞ω) + 1) (u t ∘ torusProj)) := by
  induction k with
  | zero =>
    intro E _ _ _ a b hab B c hB hc f u hu
    have hB₁ (j : Fin 2) : ContDiffOn ℝ 1 (fun p : ℝ × Direction => B j p.1 (torusProj p.2))
        (Icc a b ×ˢ univ) := by simpa only [Nat.cast_zero, zero_add] using hB j
    have hc₁ : ContDiffOn ℝ 1 (fun p : ℝ × Direction => c p.1 (torusProj p.2))
        (Icc a b ×ˢ univ) := by simpa only [Nat.cast_zero, zero_add] using hc
    constructor
    · intro t
      obtain ⟨v, hv⟩ := exists_torusC1_positive_heatSlabMild hab.le
        (fun j => torusC1SlabOfContDiffOn hab (hB₁ j))
        (torusC1SlabOfContDiffOn hab hc₁) f u hu
      have h : (v t).1.1 = u ⟨t, t.property.1.le, t.property.2⟩ := by
        simpa only [torusC1ValueCLM_apply] using hv t
      rw [← h]
      simpa only [Nat.cast_zero, zero_add] using contDiff_torusC1Value (v t)
    · intro hf t
      have hf₁ : ContDiff ℝ 1 (f ∘ torusProj) := by
        simpa only [Nat.cast_zero, zero_add] using hf
      obtain ⟨_, _, v, hv, _⟩ := exists_torusC1_liftedDivergenceHeatSlabMild
        hab B c hB₁ hc₁ f u hu hf₁
      have h := congrArg (fun v : C(Icc a b, C(Torus2, E)) => v t) hv
      change torusC1SlabValue v t = u t at h
      rw [torusC1SlabValue_apply] at h
      rw [← h]
      simpa only [Nat.cast_zero, zero_add] using contDiff_torusC1Value (v t)
  | succ k ih =>
    intro E _ _ _ a b hab B c hB hc f u hu
    have hTwo : (2 : ℕ∞ω) ≤ (k.succ : ℕ∞ω) + 1 := by
      rw [Nat.cast_succ, add_assoc, one_add_one_eq_two, add_comm (k : ℕ∞ω) 2]
      exact le_self_add
    let hB₂ (j : Fin 2) := (hB j).of_le hTwo
    let hc₂ := hc.of_le hTwo
    let J (j : Fin 2) := torusSpatialJetCoefficient (B j)
    let d := torusSpatialJetCoefficient c
    have hJ (j : Fin 2) : ContDiffOn ℝ ((k : ℕ∞ω) + 1)
        (fun p : ℝ × Direction => J j p.1 (torusProj p.2)) (Icc a b ×ˢ univ) :=
      contDiffOn_torusSpatialJetCoefficient hab (by simpa only [Nat.cast_succ] using hB j)
    have hd : ContDiffOn ℝ ((k : ℕ∞ω) + 1)
        (fun p : ℝ × Direction => d p.1 (torusProj p.2)) (Icc a b ×ˢ univ) :=
      contDiffOn_torusSpatialJetCoefficient hab (by simpa only [Nat.cast_succ] using hc)
    constructor
    · intro t
      obtain ⟨m, ham, hmt⟩ := exists_between t.property.1
      have hmb : m < b := hmt.trans_le t.property.2
      have hSub : Icc m b ×ˢ (univ : Set Direction) ⊆ Icc a b ×ˢ univ :=
        Set.prod_mono (Icc_subset_Icc ham.le le_rfl) Subset.rfl
      obtain ⟨v, hv, hJet⟩ := exists_liftedDivergenceHeatSlabMild_firstJet_on_tail
        ham hmb B c hB₂ hc₂ f u hu
      let t₀ : Icc m b := ⟨t, hmt.le, t.property.2⟩
      have hRegular := (ih (TorusFirstJet E) hmb J d (fun j => (hJ j).mono hSub)
        (hd.mono hSub) (torusC1JetCLM (v ⟨m, le_rfl, hmb.le⟩)) (torusC1JetSlab v) hJet).1
        ⟨t, hmt, t.property.2⟩
      have hV : (v t₀).1.1 = u ⟨t, t.property.1.le, t.property.2⟩ := by
        simpa only [torusC1SlabValue_apply, restrictHeatSlabTail_apply, t₀] using hv t₀
      rw [← hV]
      apply contDiff_succ_of_torusC1JetCLM (k := k.succ)
      simpa only [Nat.cast_succ, torusC1JetSlab_apply, t₀] using hRegular
    · intro hf t
      let hB₁ (j : Fin 2) := (hB₂ j).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
      let hc₁ := hc₂.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
      have hf₁ : ContDiff ℝ 1 (f ∘ torusProj) := hf.of_le (by simp [add_comm])
      obtain ⟨F, hF, v, hv, hu₀⟩ :=
        exists_torusC1_liftedDivergenceHeatSlabMild hab B c hB₁ hc₁ f u hu hf₁
      have hJet := IsLiftedDivergenceHeatSlabMild.firstJet hab B c hB₂ hc₂ F v hu₀
      have hInitJet : ContDiff ℝ ((k : ℕ∞ω) + 1) (torusC1JetCLM F ∘ torusProj) := by
        have he : (torusC1JetCLM F : Torus2 → TorusFirstJet E) = torusSpatialFirstJet f := by
          funext x
          rw [torusC1JetCLM_eq_torusSpatialFirstJet, hF]
        rw [he]
        exact contDiff_torusSpatialFirstJet (by simpa only [Nat.cast_succ] using hf)
      have hRegular := (ih (TorusFirstJet E) hab J d hJ hd
        (torusC1JetCLM F) (torusC1JetSlab v) hJet).2 hInitJet t
      have hV := congrArg (fun v : C(Icc a b, C(Torus2, E)) => v t) hv
      change torusC1SlabValue v t = u t at hV
      rw [torusC1SlabValue_apply] at hV
      rw [← hV]
      apply contDiff_succ_of_torusC1JetCLM (k := k.succ)
      simpa only [Nat.cast_succ, torusC1JetSlab_apply] using hRegular

/-- Smooth coefficients smooth continuous data in space at all positive
times, and spatially smooth data propagate through the initial face. -/
theorem contDiff_infty_of_liftedDivergenceHeatSlabMild
    {E : Type vSpace} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : IsLiftedDivergenceHeatSlabMild hab B c
      (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) f u) :
    (∀ t : Ioc a b, ContDiff ℝ ∞ (u ⟨t, t.property.1.le, t.property.2⟩ ∘ torusProj)) ∧
    (ContDiff ℝ ∞ (f ∘ torusProj) → ∀ t : Icc a b, ContDiff ℝ ∞ (u t ∘ torusProj)) := by
  have hRegular (k : ℕ) :=
    contDiff_succ_of_liftedDivergenceHeatSlabMild k E hab B c
      (fun j => by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp (hB j)) k.succ)
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hc) k.succ) f u hu
  have hContinuous (t : Icc a b) : ContDiff ℝ 0 (u t ∘ torusProj) :=
    contDiff_zero.mpr ((u t).continuous.comp torusProj_isOpenQuotientMap.continuous)
  constructor
  · intro t
    rw [contDiff_infty]
    intro k
    cases k with
    | zero => simpa only [Nat.cast_zero] using hContinuous ⟨t, t.property.1.le, t.property.2⟩
    | succ k => simpa only [Nat.cast_succ] using (hRegular k).1 t
  · intro hf t
    rw [contDiff_infty]
    intro k
    cases k with
    | zero => simpa only [Nat.cast_zero] using hContinuous t
    | succ k =>
      simpa only [Nat.cast_succ] using
        (hRegular k).2 (by simpa only [Nat.cast_succ] using (contDiff_infty.mp hf) k.succ) t

end YangMillsGlobal

end
