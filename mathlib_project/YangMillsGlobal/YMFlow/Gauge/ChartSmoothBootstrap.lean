module

public import YangMillsGlobal.YMFlow.Gauge.ChartPointwiseForcing
public import YangMillsGlobal.YMFlow.Gauge.ChartCovariance
public import YangMillsGlobal.YMFlow.RoughBackgroundRegularity
public import YangMillsGlobal.YMFlow.FlatHeat.FirstJet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import YangMillsGlobal.YMFlow.FlatHeat.NonlinearJetGain
import YangMillsGlobal.YMFlow.Gauge.ChartRestart
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.TorusCalculus
import YangMillsGlobal.Heat.PositiveTimeKernel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Spatial smoothing bootstrap for positive-slab semilinear jet heat paths -/

public section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal

/-! ## Towers of continuous spatial first-jet paths -/

section JetTower

variable {I : Type*} [TopologicalSpace I]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable local instance jetTowerDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance jetTowerDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- A time-indexed torus field and all of its coordinate derivatives of order at most `k`
have continuous paths in the spatial first-jet graph. -/
@[expose] def HasTorusJetPaths : ℕ → (I → Torus2 → E) → Prop
  | 0, u => ∃ J : C(I, torusC1Submodule E), ∀ t x, (J t).1.1 x = u t x
  | k + 1, u => HasTorusJetPaths 0 u ∧
      ∀ i : Fin 2, HasTorusJetPaths k (fun t => torusPartial i (u t))

theorem hasTorusJetPaths_zero_iff {u : I → Torus2 → E} :
    HasTorusJetPaths 0 u ↔ ∃ J : C(I, torusC1Submodule E), ∀ t x, (J t).1.1 x = u t x := by
  simp only [HasTorusJetPaths]

theorem hasTorusJetPaths_succ_iff {k : ℕ} {u : I → Torus2 → E} :
    HasTorusJetPaths (k + 1) u ↔
      HasTorusJetPaths 0 u ∧ ∀ i : Fin 2, HasTorusJetPaths k (fun t => torusPartial i (u t)) :=
  by simp only [HasTorusJetPaths]

theorem HasTorusJetPaths.base {k : ℕ} {u : I → Torus2 → E} (h : HasTorusJetPaths k u) :
    HasTorusJetPaths 0 u := by
  cases k with
  | zero => exact h
  | succ k => exact (hasTorusJetPaths_succ_iff.mp h).1

theorem HasTorusJetPaths.pred {k : ℕ} :
    ∀ {u : I → Torus2 → E}, HasTorusJetPaths (k + 1) u → HasTorusJetPaths k u := by
  induction k with
  | zero => exact fun h => (hasTorusJetPaths_succ_iff.mp h).1
  | succ k ih =>
    intro u h
    obtain ⟨h₀, hp⟩ := hasTorusJetPaths_succ_iff.mp h
    exact hasTorusJetPaths_succ_iff.mpr ⟨h₀, fun i => ih (hp i)⟩

theorem HasTorusJetPaths.congr {k : ℕ} :
    ∀ {u v : I → Torus2 → E}, (∀ t x, u t x = v t x) →
      HasTorusJetPaths k u → HasTorusJetPaths k v := by
  induction k with
  | zero =>
    intro u v huv h
    obtain ⟨J, hJ⟩ := hasTorusJetPaths_zero_iff.mp h
    exact hasTorusJetPaths_zero_iff.mpr ⟨J, fun t x => (hJ t x).trans (huv t x)⟩
  | succ k ih =>
    intro u v huv h
    obtain ⟨h₀, hp⟩ := hasTorusJetPaths_succ_iff.mp h
    obtain ⟨J, hJ⟩ := hasTorusJetPaths_zero_iff.mp h₀
    have hfun (t : I) : u t = v t := funext (huv t)
    exact hasTorusJetPaths_succ_iff.mpr
      ⟨hasTorusJetPaths_zero_iff.mpr ⟨J, fun t x => (hJ t x).trans (huv t x)⟩,
        fun i => ih (fun t x => by rw [hfun t]) (hp i)⟩

theorem HasTorusJetPaths.contDiff_one {k : ℕ} {u : I → Torus2 → E}
    (h : HasTorusJetPaths k u) (t : I) : ContDiff ℝ 1 (u t ∘ torusProj) := by
  obtain ⟨J, hJ⟩ := hasTorusJetPaths_zero_iff.mp h.base
  have hu : u t = ⇑(J t).1.1 := funext fun x => (hJ t x).symm
  rw [hu]
  exact contDiff_torusC1Value (J t)

/-- A tower of order `k` gives `k + 1` continuous derivatives of every periodic slice. -/
theorem HasTorusJetPaths.contDiff {k : ℕ} :
    ∀ {u : I → Torus2 → E}, HasTorusJetPaths k u →
      ∀ t, ContDiff ℝ ((k : ℕ∞ω) + 1) (u t ∘ torusProj) := by
  induction k with
  | zero =>
    intro u h t
    simpa only [Nat.cast_zero, zero_add] using h.contDiff_one t
  | succ k ih =>
    intro u h t
    have hV (j : Fin 2) :
        ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) (torusPartial j (u t) ∘ torusProj) := by
      simpa only [Nat.cast_succ] using ih ((hasTorusJetPaths_succ_iff.mp h).2 j) t
    have h₀ : Differentiable ℝ (u t ∘ torusProj) :=
      (h.contDiff_one t).differentiable (by simp)
    have hForm : fderiv ℝ (u t ∘ torusProj) = torusSpatialDerivative (u t) ∘ torusProj :=
      funext fun y => (torusSpatialDerivative_torusProj (h₀ y)).symm
    have hD : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) (fderiv ℝ (u t ∘ torusProj)) := by
      rw [hForm]
      change ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) (fun y : Fin 2 → ℝ => ∑ j : Fin 2,
        (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight
          (torusPartial j (u t) (torusProj y)))
      exact ContDiff.sum fun j _ =>
        ((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E) _).contDiff.comp (hV j)
    exact contDiff_succ_iff_fderiv.mpr ⟨h₀, by simp, hD⟩

theorem contDiff_infty_of_forall_hasTorusJetPaths {u : I → Torus2 → E}
    (h : ∀ k, HasTorusJetPaths k u) (t : I) : ContDiff ℝ ∞ (u t ∘ torusProj) :=
  contDiff_infty.mpr fun k => ((h k).contDiff t).of_le le_self_add

theorem torusPartial_clm_comp (L : E →L[ℝ] F) {f : Torus2 → E}
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => L (f y)) x = L (torusPartial j f x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hD := hf.differentiable (by simp) y
  have h := L.hasFDerivAt.comp y hD.hasFDerivAt
  change HasFDerivAt ((fun y => L (f y)) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hD, h.fderiv]
  rfl

theorem torusPartial_prodMk {f : Torus2 → E} {g : Torus2 → F}
    (hf : ContDiff ℝ 1 (f ∘ torusProj)) (hg : ContDiff ℝ 1 (g ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => (f y, g y)) x = (torusPartial j f x, torusPartial j g x) := by
  have hfg : ContDiff ℝ 1 ((fun y => (f y, g y)) ∘ torusProj) := hf.prodMk hg
  apply Prod.ext
  · simpa only [ContinuousLinearMap.coe_fst'] using
      (torusPartial_clm_comp (ContinuousLinearMap.fst ℝ E F) hfg j x).symm
  · simpa only [ContinuousLinearMap.coe_snd'] using
      (torusPartial_clm_comp (ContinuousLinearMap.snd ℝ E F) hfg j x).symm

private theorem hasTorusJetPaths_zero_map_clm (L : E →L[ℝ] F) {u : I → Torus2 → E}
    (h : HasTorusJetPaths 0 u) : HasTorusJetPaths 0 (fun t x => L (u t x)) := by
  obtain ⟨J, hJ⟩ := hasTorusJetPaths_zero_iff.mp h
  obtain ⟨G, hG, -⟩ := exists_composedTorusJet_of_contDiffOn_open isOpen_univ
    (L.contDiff.contDiffOn : ContDiffOn ℝ 1 L univ) J (fun _ _ => mem_univ _)
  exact hasTorusJetPaths_zero_iff.mpr ⟨G, fun t x => by rw [hG, hJ]⟩

theorem HasTorusJetPaths.map_clm (L : E →L[ℝ] F) {k : ℕ} :
    ∀ {u : I → Torus2 → E}, HasTorusJetPaths k u →
      HasTorusJetPaths k (fun t x => L (u t x)) := by
  induction k with
  | zero => exact fun h => hasTorusJetPaths_zero_map_clm L h
  | succ k ih =>
    intro u h
    obtain ⟨h₀, hp⟩ := hasTorusJetPaths_succ_iff.mp h
    exact hasTorusJetPaths_succ_iff.mpr ⟨hasTorusJetPaths_zero_map_clm L h₀, fun i =>
      (ih (hp i)).congr fun t x => (torusPartial_clm_comp L (h₀.contDiff_one t) i x).symm⟩

private theorem hasTorusJetPaths_zero_pair {u : I → Torus2 → E} {v : I → Torus2 → F}
    (hu : HasTorusJetPaths 0 u) (hv : HasTorusJetPaths 0 v) :
    HasTorusJetPaths 0 (fun t x => (u t x, v t x)) := by
  obtain ⟨A, hA⟩ := hasTorusJetPaths_zero_iff.mp hu
  obtain ⟨B, hB⟩ := hasTorusJetPaths_zero_iff.mp hv
  obtain ⟨Z, hZ, -⟩ := exists_torusPairJetPath A B
  exact hasTorusJetPaths_zero_iff.mpr ⟨Z, fun t x => by rw [hZ, hA, hB]⟩

theorem HasTorusJetPaths.pair {k : ℕ} :
    ∀ {u : I → Torus2 → E} {v : I → Torus2 → F},
      HasTorusJetPaths k u → HasTorusJetPaths k v →
        HasTorusJetPaths k (fun t x => (u t x, v t x)) := by
  induction k with
  | zero => exact fun hu hv => hasTorusJetPaths_zero_pair hu hv
  | succ k ih =>
    intro u v hu hv
    obtain ⟨hu₀, hup⟩ := hasTorusJetPaths_succ_iff.mp hu
    obtain ⟨hv₀, hvp⟩ := hasTorusJetPaths_succ_iff.mp hv
    exact hasTorusJetPaths_succ_iff.mpr ⟨hasTorusJetPaths_zero_pair hu₀ hv₀, fun i =>
      (ih (hup i) (hvp i)).congr fun t x =>
        (torusPartial_prodMk (hu₀.contDiff_one t) (hv₀.contDiff_one t) i x).symm⟩

theorem torusC1Submodule_snd_eq_torusSpatialDerivative (f : torusC1Submodule E) (x : Torus2) :
    f.1.2 x = torusSpatialDerivative f.1.1 x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  exact (f.2 y).fderiv.symm.trans
    (torusSpatialDerivative_torusProj (f.2 y).differentiableAt).symm

private noncomputable def torusGradientAssemble : E × E →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] E) :=
  ((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E) (ContinuousLinearMap.proj 0)).coprod
    ((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E) (ContinuousLinearMap.proj 1))

private theorem torusSpatialDerivative_eq_assemble (f : Torus2 → E) (x : Torus2) :
    torusSpatialDerivative f x =
      torusGradientAssemble (torusPartial 0 f x, torusPartial 1 f x) := by
  rw [torusSpatialDerivative, Fin.sum_univ_two]
  rfl

/-- One more order of the field gives the same order of its spatial derivative. -/
theorem HasTorusJetPaths.spatialDerivative {k : ℕ} {u : I → Torus2 → E}
    (h : HasTorusJetPaths (k + 1) u) :
    HasTorusJetPaths k (fun t x => torusSpatialDerivative (u t) x) := by
  obtain ⟨-, hp⟩ := hasTorusJetPaths_succ_iff.mp h
  exact (((hp 0).pair (hp 1)).map_clm torusGradientAssemble).congr fun t x =>
    (torusSpatialDerivative_eq_assemble (u t) x).symm

end JetTower

/-! ## Smooth backgrounds on the positive slab -/

section PositiveBackground

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem continuous_positiveLift {X : Type*} [TopologicalSpace X] {S : Set ℝ}
    {f : ℝ → Torus2 → X}
    (hf : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2)) (S ×ˢ univ)) :
    Continuous (fun p : S × Torus2 => f p.1 p.2) := by
  apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact hf.comp_continuous (continuous_subtype_val.prodMap continuous_id)
    (fun p => ⟨p.1.property, mem_univ _⟩)

/-- Spatial differentiation costs one lifted order on the half-open positive slab. -/
theorem contDiffOn_torusPartial_Ioc {f : ℝ → Torus2 → E} {T : ℝ} {m : ℕ∞ω}
    (hf : ContDiffOn ℝ (m + 1) (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (fun z : ℝ × (Fin 2 → ℝ) => torusPartial j (f z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨t, y⟩ ⟨ht, -⟩
  have ht₀ : 0 < t / 2 := half_pos ht.1
  have htT : t / 2 < T := (half_lt_self ht.1).trans_le ht.2
  have hSub : Icc (t / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    fun p hp => ⟨⟨ht₀.trans_le hp.1.1, hp.1.2⟩, hp.2⟩
  refine ⟨Ioi (t / 2) ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨half_lt_self ht.1, mem_univ _⟩, ?_⟩
  exact (contDiffOn_torusPartial htT (hf.mono hSub) j).mono
    fun p hp => ⟨⟨hp.2.1.le, hp.1.1.2⟩, mem_univ _⟩

theorem exists_torusFirstJetPath_of_contDiffOn_Ioc {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ)) :
    ∃ J : C(Ioc (0 : ℝ) T, torusC1Submodule E), ∀ (t : Ioc (0 : ℝ) T) x, (J t).1.1 x = f t x := by
  let I := Ioc (0 : ℝ) T
  have hSlice (t : I) : ContDiff ℝ 1 (f t ∘ torusProj) := contDiff_torus_slice hf t.2
  let J (t : I) := torusFirstJet (f t) (hSlice t)
  have hF : Continuous (fun p : I × Torus2 => f p.1 p.2) := continuous_positiveLift hf.continuousOn
  have hPart (j : Fin 2) : Continuous (fun p : I × Torus2 => torusPartial j (f p.1) p.2) :=
    continuous_positiveLift (f := fun t => torusPartial j (f t))
      ((contDiffOn_torusPartial_Ioc (f := f) (m := 0)
        (by simpa only [zero_add] using hf) j).continuousOn)
  have hComm (j : Fin 2) : Continuous (fun p : I × Torus2 =>
      ((ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight
        (torusPartial j (f p.1) p.2))) :=
    (((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E)
      (ContinuousLinearMap.proj j)).continuous).comp (hPart j)
  have hD : Continuous (fun p : I × Torus2 => torusSpatialDerivative (f p.1) p.2) := by
    simpa only [torusSpatialDerivative, Fin.sum_univ_two, Pi.add_def] using
      (hComm 0).add (hComm 1)
  have hJ : Continuous J := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    exact (ContinuousMap.continuous_of_continuous_uncurry (fun t => (J t).1.1) hF).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry (fun t => (J t).1.2) hD)
  exact ⟨⟨J, hJ⟩, fun _ _ => rfl⟩

/-- A jointly smooth lift on the positive slab has jet towers of every order. -/
theorem hasTorusJetPaths_of_contDiffOn_Ioc {T : ℝ} (k : ℕ) :
    ∀ {f : ℝ → Torus2 → E},
      ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ) →
        HasTorusJetPaths k (fun t : Ioc (0 : ℝ) T => f t) := by
  induction k with
  | zero =>
    intro f hf
    exact hasTorusJetPaths_zero_iff.mpr
      (exists_torusFirstJetPath_of_contDiffOn_Ioc (hf.of_le (by simp)))
  | succ k ih =>
    intro f hf
    refine hasTorusJetPaths_succ_iff.mpr ⟨hasTorusJetPaths_zero_iff.mpr
      (exists_torusFirstJetPath_of_contDiffOn_Ioc (hf.of_le (by simp))), fun i => ?_⟩
    exact ih (f := fun t => torusPartial i (f t)) (contDiffOn_infty.mpr fun m =>
      contDiffOn_torusPartial_Ioc
        (by simpa only [Nat.cast_succ] using contDiffOn_infty.mp hf (m + 1)) i)

end PositiveBackground

/-! ## Restarted semilinear jet paths on the positive slab -/

/-- The time shift `s ↦ a + s` from a closed restart window into the positive slab. -/
@[expose] def positiveSlabShift {T a ℓ : ℝ} (ha : 0 < a) (haℓ : a + ℓ ≤ T)
    (s : Icc (0 : ℝ) ℓ) : Ioc (0 : ℝ) T :=
  ⟨a + s, add_pos_of_pos_of_nonneg ha s.2.1, (add_le_add le_rfl s.2.2).trans haℓ⟩

theorem continuous_positiveSlabShift {T a ℓ : ℝ} (ha : 0 < a) (haℓ : a + ℓ ≤ T) :
    Continuous (positiveSlabShift ha haℓ) :=
  (continuous_const.add continuous_subtype_val).subtype_mk _

/-- Restriction of a closed-slab path to the positive slab. -/
@[expose] def positiveSlabRestrict {T : ℝ} {X : Type*} [TopologicalSpace X]
    (J : C(Icc (0 : ℝ) T, X)) : C(Ioc (0 : ℝ) T, X) :=
  J.comp ⟨fun t => ⟨t, t.2.1.le, t.2.2⟩, continuous_subtype_val.subtype_mk _⟩

section PositiveJetMild

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable local instance positiveJetDirectionGroup :
    NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance positiveJetDirectionSpace :
    NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance positiveJetGraphSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

local notation "JetPoint" => (E × ((Fin 2 → ℝ) →L[ℝ] E))

/-- A positive-slab first-jet path stays in the forcing domain `U` and, on every closed
window of length at most one with positive left end, restarts as the free graph heat flow
plus the unweighted Duhamel jet of `Ψ (background, value, spatial derivative)`. -/
@[expose] def IsPositiveJetMild {T : ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Ψ : P × JetPoint → E) (U : Set (P × JetPoint)) (bg : Ioc (0 : ℝ) T → Torus2 → P)
    (J : C(Ioc (0 : ℝ) T, torusC1Submodule E)) : Prop :=
  (∀ t x, (bg t x, (J t).1.1 x, (J t).1.2 x) ∈ U) ∧
    ∀ (a ℓ : ℝ) (ha : 0 < a) (hℓ : 0 ≤ ℓ), ℓ ≤ 1 → ∀ haℓ : a + ℓ ≤ T,
      ∃ g : C(Icc (0 : ℝ) ℓ, C(Torus2, E)),
        (∀ s x, g s x = Ψ (bg (positiveSlabShift ha haℓ s) x,
          (J (positiveSlabShift ha haℓ s)).1.1 x, (J (positiveSlabShift ha haℓ s)).1.2 x)) ∧
        ∀ s : Icc (0 : ℝ) ℓ, J (positiveSlabShift ha haℓ s) =
          flatHeatC1 s (J (positiveSlabShift ha haℓ ⟨0, le_rfl, hℓ⟩)) +
            roughFlatJetDuhamel hℓ 0 g s

/-- First positive-slab gain: continuous coordinate-derivative paths on all of `Ioc 0 T`. -/
theorem IsPositiveJetMild.exists_firstJetPartials {T : ℝ}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set (P × JetPoint)} (hU : IsOpen U) {Ψ : P × JetPoint → E} (hΨ : ContDiffOn ℝ 1 Ψ U)
    (Bg : C(Ioc (0 : ℝ) T, torusC1Submodule P)) (J : C(Ioc (0 : ℝ) T, torusC1Submodule E))
    (hJ : IsPositiveJetMild Ψ U (fun t x => (Bg t).1.1 x) J) :
    ∃ W : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule E),
      ∀ i t, (W i t).1.1 = torusFirstJetPartialCLM i (J t) := by
  let I := Ioc (0 : ℝ) T
  have hLocal (t : I) : ∃ a c : ℝ, ∃ W : Fin 2 → C(Ioc a c, torusC1Submodule E),
      ∃ (ha : 0 < a) (hcT : c ≤ T),
        (t : ℝ) ∈ Ioc a c ∧ (fun p : I => (p : ℝ)) ⁻¹' Ioc a c ∈ 𝓝 t ∧
        ∀ i (s : Ioc a c),
          (W i s).1.1 = torusFirstJetPartialCLM i (J ⟨s, ha.trans s.2.1, s.2.2.trans hcT⟩) := by
    let p₀ := (t : ℝ) / 2
    have hp₀ : 0 < p₀ := half_pos t.2.1
    let R := Icc p₀ T
    let : CompactSpace R := compactSpace_Icc p₀ T
    let toPos (r : R) : I := ⟨r, hp₀.trans_le r.2.1, r.2.2⟩
    have hToPos : Continuous toPos := continuous_subtype_val.subtype_mk _
    let Jt := J.comp ⟨toPos, hToPos⟩
    let Bt := Bg.comp ⟨toPos, hToPos⟩
    let z (p : R × Torus2) : P × JetPoint :=
      ((Bt p.1).1.1 p.2, (Jt p.1).1.1 p.2, (Jt p.1).1.2 p.2)
    have hz : Continuous z := by
      have h₁ := continuous_eval.comp
        (((continuous_fst.comp continuous_subtype_val).comp
          (Bt.continuous.comp continuous_fst)).prodMk continuous_snd)
      have h₂ := continuous_eval.comp
        (((continuous_fst.comp continuous_subtype_val).comp
          (Jt.continuous.comp continuous_fst)).prodMk continuous_snd)
      have h₃ := continuous_eval.comp
        (((continuous_snd.comp continuous_subtype_val).comp
          (Jt.continuous.comp continuous_fst)).prodMk continuous_snd)
      exact h₁.prodMk (h₂.prodMk h₃)
    have hzU (p : R × Torus2) : z p ∈ U := hJ.1 (toPos p.1) p.2
    have hDc : Continuous (fun p : R × Torus2 => fderiv ℝ Ψ (z p)) := by
      apply continuousOn_univ.mp
      exact (hΨ.continuousOn_fderiv_of_isOpen hU le_rfl).comp hz.continuousOn
        (fun p _ => hzU p)
    let Dc : C(R × Torus2, P × JetPoint →L[ℝ] E) := ⟨_, hDc⟩
    obtain ⟨δ, hδ, hGain⟩ := exists_short_firstJetPartials_of_smoothJetForcing ‖Dc‖
      (norm_nonneg Dc) hU hΨ
    let ε := min ((t : ℝ) / 4) (δ / 4)
    have hε : 0 < ε := lt_min (div_pos t.2.1 (by norm_num)) (div_pos hδ.1 (by norm_num))
    have hε₀ : ε ≤ (t : ℝ) / 4 := min_le_left _ _
    have hεδ : ε ≤ δ / 4 := min_le_right _ _
    let a := (t : ℝ) - ε
    let c := min T ((t : ℝ) + ε)
    have ha : 0 < a := by dsimp only [a]; linarith only [t.2.1, hε₀]
    have ha₀ : p₀ ≤ a := by dsimp only [a, p₀]; linarith only [t.2.1, hε₀]
    have hat : a < (t : ℝ) := sub_lt_self _ hε
    have htc : (t : ℝ) ≤ c := le_min t.2.2 (le_add_of_nonneg_right hε.le)
    have hcT : c ≤ T := min_le_left _ _
    let ℓ := c - a
    have hℓ : 0 ≤ ℓ := sub_nonneg.mpr (hat.le.trans htc)
    have haℓ : a + ℓ = c := by dsimp only [ℓ]; ring
    have hlen : ℓ ≤ δ := by
      have hc : c ≤ (t : ℝ) + ε := min_le_right _ _
      dsimp only [ℓ, a]
      linarith only [hc, hεδ, hδ.1]
    obtain ⟨g, hg, hRestart⟩ := hJ.2 a ℓ ha hℓ (hlen.trans hδ.2) (haℓ.trans_le hcT)
    let ir (s : Icc (0 : ℝ) ℓ) : R :=
      ⟨a + (s : ℝ), ha₀.trans (le_add_of_nonneg_right s.2.1),
        (add_le_add le_rfl s.2.2).trans (haℓ.trans_le hcT)⟩
    have hir : Continuous ir := (continuous_subtype_val.const_add a).subtype_mk _
    let J' := Jt.comp ⟨ir, hir⟩
    let Bg' := Bt.comp ⟨ir, hir⟩
    obtain ⟨W, hW⟩ := hGain hℓ hlen J' Bg' g (fun s => hRestart s)
      (fun s x => hzU (ir s, x)) (fun s x => hg s x)
      (fun s x => Dc.norm_coe_le_norm (ir s, x))
    let shift (s : Ioc a c) : Ioc (0 : ℝ) ℓ :=
      ⟨(s : ℝ) - a, sub_pos.mpr s.2.1, sub_le_sub_right s.2.2 _⟩
    have hShift : Continuous shift :=
      (continuous_subtype_val.sub (continuous_const :
        Continuous (fun _ : Ioc a c => a))).subtype_mk _
    have hL : (fun p : I => (p : ℝ)) ⁻¹' Ioi a ∈ 𝓝 t :=
      (isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hat
    have hR : (fun p : I => (p : ℝ)) ⁻¹' Iio ((t : ℝ) + ε) ∈ 𝓝 t :=
      (isOpen_Iio.preimage continuous_subtype_val).mem_nhds (lt_add_of_pos_right _ hε)
    have hN : (fun p : I => (p : ℝ)) ⁻¹' Ioc a c ∈ 𝓝 t := by
      filter_upwards [hL, hR] with p hp₁ hp₂
      exact ⟨hp₁, le_min p.2.2 (le_of_lt hp₂)⟩
    refine ⟨a, c, fun j => (W j).comp ⟨shift, hShift⟩, ha, hcT, ⟨hat, htc⟩, hN, ?_⟩
    intro i s
    rw [ContinuousMap.comp_apply, hW]
    apply congrArg (fun v : I => torusFirstJetPartialCLM i (J v))
    apply Subtype.ext
    change a + ((s : ℝ) - a) = s
    ring
  choose a c W ha hc ht hN hEq using hLocal
  let V (i : Fin 2) (t : I) := W t i ⟨t, ht t⟩
  have hV (i : Fin 2) : Continuous (V i) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let N := (fun p : I => (p : ℝ)) ⁻¹' Ioc (a t) (c t)
    apply ContinuousOn.continuousAt (s := N) _ (hN t)
    rw [continuousOn_iff_continuous_domRestrict]
    let e (p : N) : Ioc (a t) (c t) := ⟨(p.1 : ℝ), p.2⟩
    have he : Continuous e := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    apply ((W t i).continuous.comp he).congr
    intro p
    apply torusC1_ext_value
    intro x
    exact congrArg (fun f : C(Torus2, E) => f x)
      ((hEq t i (e p)).trans (hEq p.1 i ⟨p.1, ht p.1⟩).symm)
  exact ⟨fun i => ⟨V i, hV i⟩, fun i t => hEq t i ⟨t, ht t⟩⟩

/-- Each coordinate derivative of a restarted jet path is again a restarted jet path, for the
differentiated forcing and the background `((Bg, J, ∇J), ∂ᵢ Bg)`. -/
theorem IsPositiveJetMild.coordDeriv {T : ℝ}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set (P × JetPoint)} (hU : IsOpen U) {Ψ : P × JetPoint → E} (hΨ : ContDiffOn ℝ 2 Ψ U)
    (Bg : C(Ioc (0 : ℝ) T, torusC1Submodule P))
    (BgPart : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule P))
    (hBgPart : ∀ i t, (BgPart i t).1.1 = torusFirstJetPartialCLM i (Bg t))
    (J : C(Ioc (0 : ℝ) T, torusC1Submodule E))
    (W : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule E))
    (hW : ∀ i t, (W i t).1.1 = torusFirstJetPartialCLM i (J t))
    (hJ : IsPositiveJetMild Ψ U (fun t x => (Bg t).1.1 x) J) (i : Fin 2) :
    IsPositiveJetMild
      (fun q : ((P × JetPoint) × P) × JetPoint => fderiv ℝ Ψ q.1.1 (q.1.2, q.2))
      {q | q.1.1 ∈ U}
      (fun t x => (((Bg t).1.1 x, (J t).1.1 x, (J t).1.2 x), (BgPart i t).1.1 x)) (W i) := by
  obtain ⟨F, Dbg, -, -, hF, -, hDF, hDbg⟩ :=
    exists_differentiatedTorusJetForcing_withBackground hU hΨ Bg BgPart hBgPart J W hW hJ.1
  refine ⟨fun t x => hJ.1 t x, ?_⟩
  intro a ℓ ha hℓ hℓ₁ haℓ
  obtain ⟨g, hg, hR⟩ := hJ.2 a ℓ ha hℓ hℓ₁ haℓ
  let e : C(Icc (0 : ℝ) ℓ, Ioc (0 : ℝ) T) :=
    ⟨positiveSlabShift ha haℓ, continuous_positiveSlabShift ha haℓ⟩
  obtain ⟨G, hG, hWD⟩ := exists_roughFlatJetMild_differentiated_restart hℓ hℓ₁ (J.comp e)
    (F.comp e) g (fun s => ContinuousMap.ext fun x => (hg s x).trans (hF (e s) x).symm)
    (fun s => hR s) (fun j => (W j).comp e) (fun j s => hW j (e s))
  refine ⟨G i, fun s x => ?_, fun s => hWD i s⟩
  have h := hDF i (e s) x
  rw [hDbg i (e s) x] at h
  rw [hG]
  exact h

theorem contDiffOn_differentiatedJetForce
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set (P × JetPoint)} (hU : IsOpen U) {Ψ : P × JetPoint → E} {n : ℕ∞ω}
    (hΨ : ContDiffOn ℝ (n + 1) Ψ U) :
    ContDiffOn ℝ n (fun q : ((P × JetPoint) × P) × JetPoint => fderiv ℝ Ψ q.1.1 (q.1.2, q.2))
      {q | q.1.1 ∈ U} := by
  have hProj : ContDiff ℝ n (fun q : ((P × JetPoint) × P) × JetPoint => q.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hArg : ContDiff ℝ n (fun q : ((P × JetPoint) × P) × JetPoint => (q.1.2, q.2)) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  exact ((hΨ.fderiv_of_isOpen hU le_rfl).comp hProj.contDiffOn (fun _ h => h)).clm_apply
    hArg.contDiffOn

theorem contDiffOn_infty_differentiatedJetForce
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set (P × JetPoint)} (hU : IsOpen U) {Ψ : P × JetPoint → E}
    (hΨ : ContDiffOn ℝ ∞ Ψ U) :
    ContDiffOn ℝ ∞ (fun q : ((P × JetPoint) × P) × JetPoint => fderiv ℝ Ψ q.1.1 (q.1.2, q.2))
      {q | q.1.1 ∈ U} :=
  contDiffOn_infty.mpr fun k => contDiffOn_differentiatedJetForce hU
    (by simpa only [Nat.cast_succ] using contDiffOn_infty.mp hΨ (k + 1))

/-- Arbitrary finite spatial order on the positive slab, including the terminal slice:
a background tower of order `k` gives a solution tower of order `k + 1`. The induction is
uniform in the background type, so each step applies to the differentiated system. -/
theorem IsPositiveJetMild.hasTorusJetPaths (k : ℕ) :
    ∀ {T : ℝ} {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      {U : Set (P × JetPoint)}, IsOpen U → ∀ {Ψ : P × JetPoint → E}, ContDiffOn ℝ ∞ Ψ U →
      ∀ (bg : Ioc (0 : ℝ) T → Torus2 → P) (J : C(Ioc (0 : ℝ) T, torusC1Submodule E)),
        HasTorusJetPaths k bg → IsPositiveJetMild Ψ U bg J →
          HasTorusJetPaths (k + 1) (fun t x => (J t).1.1 x) := by
  induction k with
  | zero =>
    intro T P _ _ _ U hU Ψ hΨ bg J hbg hJ
    obtain ⟨Bg, hBg⟩ := hasTorusJetPaths_zero_iff.mp hbg
    obtain rfl : (fun t x => (Bg t).1.1 x) = bg := funext fun t => funext fun x => hBg t x
    obtain ⟨W, hW⟩ := hJ.exists_firstJetPartials hU (hΨ.of_le (by simp)) Bg J
    exact hasTorusJetPaths_succ_iff.mpr ⟨hasTorusJetPaths_zero_iff.mpr ⟨J, fun _ _ => rfl⟩,
      fun i => hasTorusJetPaths_zero_iff.mpr ⟨W i, fun t x =>
        (congrArg (fun f : C(Torus2, E) => f x) (hW i t)).trans
          (torusFirstJetPartialCLM_apply (J t) i x)⟩⟩
  | succ k ih =>
    intro T P _ _ _ U hU Ψ hΨ bg J hbg hJ
    have hJk : HasTorusJetPaths (k + 1) (fun t x => (J t).1.1 x) :=
      ih hU hΨ bg J hbg.pred hJ
    obtain ⟨hbg₀, hbgPart⟩ := hasTorusJetPaths_succ_iff.mp hbg
    obtain ⟨Bg, hBg⟩ := hasTorusJetPaths_zero_iff.mp hbg₀
    obtain rfl : (fun t x => (Bg t).1.1 x) = bg := funext fun t => funext fun x => hBg t x
    have hPart (i : Fin 2) := hasTorusJetPaths_zero_iff.mp (hbgPart i).base
    choose BgPart hBgPartVal using hPart
    have hBgPart (i : Fin 2) (t : Ioc (0 : ℝ) T) :
        (BgPart i t).1.1 = torusFirstJetPartialCLM i (Bg t) := by
      ext x
      rw [torusFirstJetPartialCLM_apply]
      exact hBgPartVal i t x
    obtain ⟨-, hJPart⟩ := hasTorusJetPaths_succ_iff.mp hJk
    have hWex (i : Fin 2) := hasTorusJetPaths_zero_iff.mp (hJPart i).base
    choose W hWVal using hWex
    have hW (i : Fin 2) (t : Ioc (0 : ℝ) T) :
        (W i t).1.1 = torusFirstJetPartialCLM i (J t) := by
      ext x
      rw [torusFirstJetPartialCLM_apply]
      exact hWVal i t x
    refine hasTorusJetPaths_succ_iff.mpr
      ⟨hasTorusJetPaths_zero_iff.mpr ⟨J, fun _ _ => rfl⟩, fun i => ?_⟩
    have hSys := hJ.coordDeriv hU (hΨ.of_le (by simp)) Bg BgPart hBgPart J W hW i
    have hΦ := contDiffOn_infty_differentiatedJetForce hU hΨ
    have hΩ : IsOpen {q : ((P × JetPoint) × P) × JetPoint | q.1.1 ∈ U} :=
      hU.preimage (continuous_fst.comp continuous_fst)
    have hGrad : HasTorusJetPaths k (fun t x => (J t).1.2 x) :=
      hJk.spatialDerivative.congr fun t x =>
        (torusC1Submodule_snd_eq_torusSpatialDerivative (J t) x).symm
    have hBP : HasTorusJetPaths k (fun t x => (BgPart i t).1.1 x) :=
      (hbgPart i).congr fun t x => (hBgPartVal i t x).symm
    have hbg' : HasTorusJetPaths k (fun t x =>
        (((Bg t).1.1 x, (J t).1.1 x, (J t).1.2 x), (BgPart i t).1.1 x)) :=
      (hbg.pred.pair (hJk.pred.pair hGrad)).pair hBP
    exact (ih hΩ hΦ _ (W i) hbg' hSys).congr fun t x => hWVal i t x

end PositiveJetMild

end YangMillsGlobal

/-! ## The exponential-chart instance -/

namespace YangMillsGlobal.YMHSetting

open Set
open scoped ContDiff

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

theorem contDiffOn_gaugeChartBackground_Ioc {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) =>
      (B p.1 (torusProj p.2), divFlat (B p.1) (torusProj p.2))) (Ioc 0 T ×ˢ univ) := by
  have hOne (j : Fin 2) : ContDiffOn ℝ ∞
      (fun p : ℝ × (Fin 2 → ℝ) => torusPartial j (fun y => B p.1 y j) (torusProj p.2))
      (Ioc 0 T ×ˢ univ) := by
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
    have hBj : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2) j)
        (Ioc 0 T ×ˢ univ) := P.contDiff.comp_contDiffOn hB
    exact contDiffOn_infty.mpr fun m => contDiffOn_torusPartial_Ioc (f := fun t x => B t x j)
      (by simpa only [Nat.cast_succ] using contDiffOn_infty.mp hBj (m + 1)) j
  have hDiv : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => divFlat (B p.1) (torusProj p.2))
      (Ioc 0 T ×ˢ univ) := by
    simpa only [divFlat, Fin.sum_univ_two] using (hOne 0).add (hOne 1)
  exact hB.prodMk hDiv

/-- The actual exponential-chart mild path is a restarted jet path on the positive slab. -/
theorem isPositiveJetMild_gaugeExpChartMild {T b : ℝ}
    (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (J : C(Icc (0 : ℝ) T, torusC1Submodule 𝔤)) (f : C(Icc (0 : ℝ) T, C(Torus2, 𝔤)))
    (hJ : ∀ t : Icc (0 : ℝ) T, J t = roughFlatJetDuhamel hT b f t)
    (hForce : ∀ (t : Ioc (0 : ℝ) T) x,
      let q : Icc (0 : ℝ) T := ⟨t, t.2.1.le, t.2.2⟩
      (S.gaugeExpRightLogDifferential ((J q).1.1 x)).IsInvertible ∧
        roughHeatUnweight hT b f t x = S.gaugeExpChartForcing (J q).1.1 (B t) x) :
    IsPositiveJetMild S.gaugeExpChartPointwiseForce
      {z : ChartJetPoint 𝔤 | (S.gaugeExpRightLogDifferential z.2.1).IsInvertible}
      (fun t x => (B t x, divFlat (B t) x)) (positiveSlabRestrict J) := by
  refine ⟨fun t x => (hForce t x).1, ?_⟩
  intro a ℓ ha hℓ _ haℓ
  obtain ⟨g, hg, hR⟩ := exists_roughFlatJet_path_restart_shift hT hT₁ hb f J hJ ha hℓ haℓ
  refine ⟨g, fun s x => ?_, fun s => ?_⟩
  · rw [hg]
    refine (hForce (positiveSlabShift ha haℓ s) x).2.trans ?_
    exact (S.gaugeExpChartPointwiseForce_eq (positiveSlabRestrict J (positiveSlabShift ha haℓ s))
      (B (positiveSlabShift ha haℓ s : ℝ)) x).symm
  · have h0 : positiveSlabRestrict J (positiveSlabShift ha haℓ ⟨0, le_rfl, hℓ⟩) =
        J ⟨a, ha.le, (le_add_of_nonneg_right hℓ).trans haℓ⟩ :=
      congrArg J (Subtype.ext (add_zero a))
    rw [h0]
    exact hR s

/-- The exponential-chart mild path is spatially smooth at every positive time,
including the terminal slice. -/
theorem contDiff_infty_gaugeExpChartMild_positive {T b : ℝ}
    (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hb : b < 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (J : C(Icc (0 : ℝ) T, torusC1Submodule 𝔤))
    (f : C(Icc (0 : ℝ) T, C(Torus2, 𝔤)))
    (hJ : ∀ t : Icc (0 : ℝ) T, J t = roughFlatJetDuhamel hT b f t)
    (hForce : ∀ (t : Ioc (0 : ℝ) T) x,
      let q : Icc (0 : ℝ) T := ⟨t, t.2.1.le, t.2.2⟩
      (S.gaugeExpRightLogDifferential ((J q).1.1 x)).IsInvertible ∧
        roughHeatUnweight hT b f t x = S.gaugeExpChartForcing (J q).1.1 (B t) x)
    (t : Ioc (0 : ℝ) T) :
    ContDiff ℝ ∞ ((J ⟨t, t.2.1.le, t.2.2⟩).1.1 ∘ torusProj) := by
  have hSys := S.isPositiveJetMild_gaugeExpChartMild hT hT₁ hb J f hJ hForce
  have hbg (k : ℕ) :
      HasTorusJetPaths k (fun (t : Ioc (0 : ℝ) T) x => (B t x, divFlat (B t) x)) :=
    hasTorusJetPaths_of_contDiffOn_Ioc (f := fun t x => (B t x, divFlat (B t) x)) k
      (contDiffOn_gaugeChartBackground_Ioc hB.1)
  have hAll (k : ℕ) :
      HasTorusJetPaths k (fun t x => (positiveSlabRestrict J t).1.1 x) :=
    (IsPositiveJetMild.hasTorusJetPaths k S.isOpen_gaugeExpChartPointwiseForce_domain
      S.contDiffOn_gaugeExpChartPointwiseForce _ _ (hbg k) hSys).pred
  exact contDiff_infty_of_forall_hasTorusJetPaths hAll t

end YangMillsGlobal.YMHSetting

end
