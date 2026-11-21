module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution

/-! # Source-time equations of the positive-time covariant heat kernels -/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {𝔨 E : Type*}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem integral_fundamentalSol_apply_classical_eq
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T r t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsFundamentalSolOn L T p) (hr : 0 < r) (hrt : r < t) (ht : t ≤ T)
    (hUnique : ∀ u v, IsClassicalSolOn L (Icc r T) u → IsClassicalSolOn L (Icc r T) v →
      u r = v r → EqOn u v (Icc r T))
    {u : ℝ → Torus2 → E} (hu : IsClassicalSolOn L (Icc r T) u) (x : Torus2) :
    (∫ y, p r y t x (u r y)) = u t x := by
  have hphi := contDiff_torusLift_slice hu.1 (show r ∈ Icc r T from ⟨le_rfl, hrt.le.trans ht⟩)
  obtain ⟨v, hv, hv₀, hvInt⟩ := hp.2 r ⟨hr, hrt.trans_le ht⟩ (u r) hphi
  rw [← hvInt t ⟨hrt, ht⟩ x, hUnique v u hv hu hv₀ ⟨hrt.le, ht⟩]

omit [FiniteDimensional ℝ E] in
private theorem classicalSol_restrict_left {L : ℝ → (Torus2 → E) → Torus2 → E}
    {a r T : ℝ} {u : ℝ → Torus2 → E} (har : a ≤ r)
    (hu : IsClassicalSolOn L (Icc a T) u) : IsClassicalSolOn L (Icc r T) u :=
  ⟨hu.1.mono (fun _ h => ⟨Icc_subset_Icc_left har h.1, h.2⟩),
    fun b hb => hu.2 b (interior_mono (Icc_subset_Icc_left har) hb)⟩

/-- A smooth covariant heat solution is propagated by the actual kernel from
each positive intermediate time. -/
theorem integral_covHeatKernel_apply_classical_eq
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T a r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (har : a ≤ r) (hr : 0 < r) (hrt : r < t) (ht : t ≤ T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc r T ×ˢ univ))
    {u : ℝ → Torus2 → E} (hu : IsClassicalSolOn (fun b => covLap act (B b)) (Icc a T) u)
    (x : Torus2) :
    (∫ y, p r y t x (u r y)) = u t x :=
  integral_fundamentalSol_apply_classical_eq hp hr hrt ht
    (fun _ _ => eqOn_isClassicalSolOn_covLap act hskew (hrt.trans_le ht) hB)
    (classicalSol_restrict_left har hu) x

variable {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The curvature-coupled one-form heat kernel propagates the classical solution
from each positive intermediate time. -/
theorem integral_covHeatKernelCurv_apply_classical_eq
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T a r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (har : a ≤ r) (hr : 0 < r) (hrt : r < t) (ht : t ≤ T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc r T ×ˢ univ))
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun b => covLapCurv S act (B b)) (Icc a T) u) (x : Torus2) :
    (∫ y, q r y t x (u r y)) = u t x :=
  integral_fundamentalSol_apply_classical_eq hq hr hrt ht
    (fun _ _ => eqOn_isClassicalSolOn_covLapCurv S act hskew (hrt.trans_le ht) hB)
    (classicalSol_restrict_left har hu) x

section TimeDerivatives

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem hasDerivWithinAt_torusLift_slice {f : ℝ → Torus2 → W} {a b : ℝ}
    (hf : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) {r : ℝ} (hr : r ∈ Icc a b) (x : Torus2) :
    HasDerivWithinAt (fun t => f t x) (derivWithin (fun t => f t x) (Icc a b) r)
      (Icc a b) r := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hw : ContDiffOn ℝ 1 (fun t => f t (torusProj y)) (Icc a b) :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ ht => ⟨ht, mem_univ y⟩)
  exact (hw.differentiableOn (by simp) r hr).hasDerivWithinAt

private theorem contDiffOn_torusLift_timeDerivWithin {f : ℝ → Torus2 → W} {a b : ℝ}
    {m : ℕ∞ω} (hab : a < b)
    (hf : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      derivWithin (fun t => f t (torusProj q.2)) (Icc a b) q.1) (Icc a b ×ˢ univ) := by
  let lift (q : ℝ × (Fin 2 → ℝ)) := f q.1 (torusProj q.2)
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let w : ℝ × (Fin 2 → ℝ) := (1, 0)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hdf : ContDiffOn ℝ m (fderivWithin ℝ lift D) D :=
    hf.fderivWithin hD le_rfl
  refine ((ContinuousLinearMap.apply ℝ W w).contDiff.comp_contDiffOn hdf).congr ?_
  rintro ⟨r, y⟩ hry
  have hr : r ∈ Icc a b := hry.1
  have hl : HasDerivAt (fun t : ℝ => (t, y)) w r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r y)
  have hmap : MapsTo (fun t : ℝ => (t, y)) (Icc a b) D :=
    fun _ ht => ⟨ht, mem_univ y⟩
  have hf₁ : ContDiffOn ℝ 1 lift D := hf.of_le (by simp)
  have hcomp := (hf₁.differentiableOn (by simp) (r, y) hry).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt r hl.hasDerivWithinAt hmap
  exact hcomp.derivWithin (uniqueDiffOn_Icc hab r hr)

private noncomputable def integralTorusCLM : C(Torus2, ℝ) →L[ℝ] ℝ := by
  let L : C(Torus2, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ y, f y
      map_add' := by
        intro f g
        exact integral_add
          (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := by
        intro c f
        exact integral_const_mul c f }
  exact L.mkContinuous (volume.real (univ : Set Torus2)) (fun f => by
    change ‖∫ y, f y‖ ≤ _
    exact (norm_integral_le_of_norm_le_const
      (Eventually.of_forall (f.norm_coe_le_norm))).trans_eq (mul_comm _ _))

private theorem hasDerivWithinAt_integral_of_torusLift {f : ℝ → Torus2 → ℝ} {a b : ℝ}
    (hab : a < b)
    (hf : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) {r : ℝ} (hr : r ∈ Icc a b) :
    HasDerivWithinAt (fun t => ∫ y, f t y)
      (∫ y, derivWithin (fun t => f t y) (Icc a b) r) (Icc a b) r := by
  let F (q : Icc a b × Torus2) := f q.1 q.2
  let D (q : Icc a b × Torus2) := derivWithin (fun t => f t q.2) (Icc a b) q.1
  let U := (⟨F, continuous_torusLift_slab hf.continuousOn⟩ : C(Icc a b × Torus2, ℝ)).curry
  have hD : Continuous D := continuous_torusLift_slab (f := fun t y =>
    derivWithin (fun q => f q y) (Icc a b) t)
      (contDiffOn_torusLift_timeDerivWithin (m := 0) hab (by simpa using hf)).continuousOn
  let V := (⟨D, hD⟩ : C(Icc a b × Torus2, ℝ)).curry
  let V' := IccExtend hab.le V
  have hV : Continuous V' := V.continuous.Icc_extend'
  have hV' (t : ℝ) (ht : t ∈ Icc a b) (y : Torus2) :
      V' t y = derivWithin (fun q => f q y) (Icc a b) t := by
    rw [show V' = IccExtend hab.le V from rfl, IccExtend_of_mem _ _ ht]
    rfl
  let ξ : Icc a b := ⟨a, le_rfl, hab.le⟩
  have hFTC (t : ℝ) (ht : t ∈ Icc a b) :
      U ⟨t, ht⟩ = U ξ + ∫ s in a..t, V' s := by
    apply ContinuousMap.ext
    intro y
    let ev : C(Torus2, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ y
    have hcont' : ContinuousOn (fun r => f r y) (Icc a b) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ev.continuous.comp U.continuous
    have hcont := hcont'.mono (Icc_subset_Icc_right ht.2)
    have hder (s : ℝ) (hs : s ∈ Ioo a t) : HasDerivAt (fun r => f r y) (ev (V' s)) s := by
      have hsb : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
      change HasDerivAt (fun r => f r y) (V' s y) s
      rw [hV' s (Ioo_subset_Icc_self hsb) y]
      exact (hasDerivWithinAt_torusLift_slice hf (Ioo_subset_Icc_self hsb) y).hasDerivAt
        (mem_of_superset (Ioo_mem_nhds hsb.1 hsb.2) Ioo_subset_Icc_self)
    have hA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hder
      ((ev.continuous.comp hV).intervalIntegrable a t)
    rw [ev.intervalIntegral_comp_comm (hV.intervalIntegrable a t)] at hA
    change f t y = f a y + ev (∫ s in a..t, V' s)
    rw [hA]
    ring
  have hd := intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable a r)
    hV.aestronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt
  have hn := integralTorusCLM.hasFDerivAt.comp_hasDerivAt r (hd.const_add (U ξ))
  have hval : integralTorusCLM (V' r) = ∫ y, derivWithin (fun t => f t y) (Icc a b) r := by
    change (∫ y, V' r y) = _
    simp_rw [hV' r hr]
  rw [hval] at hn
  apply hn.hasDerivWithinAt.congr_of_mem ?_ hr
  intro t ht
  change (∫ y, f t y) = integralTorusCLM (U ξ + ∫ s in a..t, V' s)
  rw [← hFTC t ht]
  rfl

private theorem derivWithin_eq_of_continuous_torusSlab_rhs
    {f g : ℝ → Torus2 → W} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hg : Continuous (fun q : Icc a b × Torus2 => g q.1 q.2))
    (hd : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun t => f t x) (g r x) r)
    {r : ℝ} (hr : r ∈ Icc a b) (x : Torus2) :
    derivWithin (fun t => f t x) (Icc a b) r = g r x := by
  have hclose : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  have hcont (H : ℝ → Torus2 → W)
      (hH : Continuous (fun p : Icc a b × Torus2 => H p.1 p.2)) :
      ContinuousOn (fun t => H t x) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun t : Icc a b => H t x)
    exact hH.comp (continuous_id.prodMk continuous_const)
  have hSmooth := contDiffOn_torusLift_timeDerivWithin (m := 0) hab (by simpa using hf)
  have hD : Continuous (fun p : Icc a b × Torus2 =>
      derivWithin (fun r => f r p.2) (Icc a b) p.1) :=
    continuous_torusLift_slab (f := fun r y => derivWithin (fun t => f t y) (Icc a b) r)
      hSmooth.continuousOn
  have hEq : EqOn (fun r => derivWithin (fun t => f t x) (Icc a b) r)
      (fun r => g r x) (Ioo a b) := by
    intro r hr
    exact (hd r hr x).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab r (Ioo_subset_Icc_self hr))
  exact hEq.of_subset_closure
    (hcont (fun r y => derivWithin (fun t => f t y) (Icc a b) r) hD)
    (hcont g hg) Ioo_subset_Icc_self (by rw [hclose]) hr

end TimeDerivatives

private theorem integral_inner_covLap_comm (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {A : Torus2 → OneFormVal 𝔨} {u v : Torus2 → E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (hv : ContDiff ℝ 2 (v ∘ torusProj)) :
    (∫ x, inner ℝ (covLap act A u x) (v x)) =
      ∫ x, inner ℝ (u x) (covLap act A v x) := by
  have hD {w : Torus2 → E} (hw : ContDiff ℝ 2 (w ∘ torusProj)) (j : Fin 2) :
      ContDiff ℝ 1 (covD act A j w ∘ torusProj) :=
    contDiff_covD_comp_torusProj act hA (by simpa only [one_add_one_eq_two] using hw) j
  have hDD {w : Torus2 → E} (hw : ContDiff ℝ 2 (w ∘ torusProj)) (j : Fin 2) :
      Continuous (covD act A j (covD act A j w)) := by
    apply continuous_of_continuous_comp_torusProj
    exact (contDiff_covD_comp_torusProj act (m := 0) (hA.of_le (by simp))
      (by simpa only [zero_add] using hD hw j) j).continuous
  have hcU := continuous_of_continuous_comp_torusProj hu.continuous
  have hcV := continuous_of_continuous_comp_torusProj hv.continuous
  have hPart (j : Fin 2) :
      (∫ x, inner ℝ (covD act A j (covD act A j u) x) (v x)) =
        ∫ x, inner ℝ (u x) (covD act A j (covD act A j v) x) := by
    rw [integral_inner_covD_eq_neg_of_skew act hskew hA (hD hu j) (hv.of_le (by simp)) j,
      integral_inner_covD_eq_neg_of_skew act hskew hA (hu.of_le (by simp)) (hD hv j) j, neg_neg]
  simp only [covLap, sum_inner, inner_sum]
  rw [integral_finsetSum _ (fun j _ =>
    ((hDD hu j).inner hcV).integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_finsetSum _ (fun j _ =>
      (hcU.inner (hDD hv j)).integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact Finset.sum_congr rfl (fun j _ => hPart j)

private theorem contDiffOn_covD_torusLift (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → E}
    {m : ℕ∞ω}
    (hB : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => covD act (B q.1) j (u q.1) (torusProj q.2))
      (Icc a b ×ˢ univ) := by
  have hBj : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2) j)
      (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) j).contDiff.comp_contDiffOn hB
  have hAct := act.toContinuousBilinearMap.contDiff.comp_contDiffOn hBj
  exact (contDiffOn_torusPartial_lift (f := u) hab hu j).add
    (hAct.clm_apply (hu.of_le (by simp : m ≤ m + 1)))

private theorem continuous_covLap_torusSlab (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 => covLap act (B q.1) (u q.1) q.2) := by
  have hD (j : Fin 2) :=
    contDiffOn_covD_torusLift act hab hB (u := u) (by simpa only [one_add_one_eq_two] using hu) j
  have hTerm (j : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      covD act (B q.1) j (covD act (B q.1) j (u q.1)) q.2) := by
    apply continuous_torusLift_slab (f := fun r => covD act (B r) j (covD act (B r) j (u r)))
    exact (contDiffOn_covD_torusLift act hab (m := 0)
      (u := fun r => covD act (B r) j (u r)) (hB.of_le (by simp))
      (by simpa only [zero_add] using hD j) j).continuousOn
  exact continuous_finsetSum _ (fun j _ => hTerm j)

private theorem contDiffOn_fundamentalSol_source {L : ℝ → (Torus2 → E) → Torus2 → E}
    {T a b t : ℝ} {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsFundamentalSolOn L T p) (ha : 0 < a) (hbt : b < t) (ht : t ≤ T)
    (x : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => p q.1 (torusProj q.2) t x)
      (Icc a b ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let Q (q : ℝ × (Fin 2 → ℝ)) := (q.1, q.2, t, ξ)
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q :=
    contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_const))
  exact hp.1.comp hQ.contDiffOn (fun _ hq => ⟨ha.trans_le hq.1.1, hq.1.2.trans_lt hbt, ht⟩)

/-- At strictly positive source time the adjoint of the actual covariant heat
kernel solves the backward covariant heat equation in the source variables. -/
theorem hasDerivAt_isCovHeatKernel_adjoint_source
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (y x : Torus2) (w : E) :
    HasDerivAt (fun r => (p r y t x).adjoint w)
      (-covLap act (B s) (fun z => (p s z t x).adjoint w) y) s := by
  let a := s / 2
  let b := (s + t) / 2
  have ha : 0 < a := half_pos hs
  have has : a < s := by dsimp [a]; linarith
  have hsb : s < b := by dsimp [b]; linarith
  have hbt : b < t := by dsimp [b]; linarith
  have hab := has.trans hsb
  have hsab : s ∈ Icc a b := ⟨has.le, hsb.le⟩
  have hssb : s ∈ Icc s b := ⟨le_rfl, hsb.le⟩
  let V (r : ℝ) (z : Torus2) := (p r z t x).adjoint w
  let dV (z : Torus2) := derivWithin (fun r => V r z) (Icc a b) s
  let L (r : ℝ) := covLap act (B r)
  have hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => p q.1 (torusProj q.2) t x) (Icc a b ×ˢ univ) :=
    contDiffOn_fundamentalSol_source (show IsFundamentalSolOn L T p from hp) ha hbt ht x
  have hadj : ContDiff ℝ (⊤ : ℕ∞) (fun A : E →L[ℝ] E => A.adjoint w) := by
    let Adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
      ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
    change ContDiff ℝ (⊤ : ℕ∞) ((ContinuousLinearMap.apply ℝ E w) ∘ Adj)
    exact (ContinuousLinearMap.apply ℝ E w).contDiff.comp Adj.contDiff
  have hV : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => V q.1 (torusProj q.2)) (Icc a b ×ˢ univ) :=
    hadj.comp_contDiffOn hK
  have hVder (z : Torus2) : HasDerivAt (fun r => V r z) (dV z) s :=
    (hasDerivWithinAt_torusLift_slice (hV.of_le (by simp)) hsab z).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds has hsb) Ioo_subset_Icc_self)
  have hdV : ContDiff ℝ (⊤ : ℕ∞) (dV ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun r z => derivWithin (fun q => V q z) (Icc a b) r)
      (contDiffOn_torusLift_timeDerivWithin (f := V) (m := (⊤ : ℕ∞)) hab
        (by simpa using hV)) hsab
  have hVs := contDiff_torusLift_slice hV hsab
  have hBs := contDiff_torusLift_slice hB (show s ∈ Icc s T from ⟨le_rfl, hst.le.trans ht⟩)
  have hLs {f : Torus2 → E} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
      ContDiff ℝ (⊤ : ℕ∞) (L s f ∘ torusProj) :=
    contDiff_covLap_comp_torusProj act (m := (⊤ : ℕ∞))
      (by simpa using hBs) (by simpa using hf)
  have hVsub : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => V q.1 (torusProj q.2)) (Icc s b ×ˢ univ) :=
    hV.mono (fun _ hq => ⟨Icc_subset_Icc_left has.le hq.1, hq.2⟩)
  have hBsub {c d : ℝ} (hsc : s ≤ c) (hdT : d ≤ T) :
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc c d ×ˢ univ) :=
    hB.mono (fun _ hq => ⟨Icc_subset_Icc hsc hdT hq.1, hq.2⟩)
  let R (z : Torus2) := dV z + L s (V s) z
  have hTest (φ : Torus2 → E) (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj)) :
      (∫ z, inner ℝ (R z) (φ z)) = 0 := by
    obtain ⟨u, hu, hinit, _⟩ := hp.2 s ⟨hs, hst.trans_le ht⟩ φ hφ
    have hU : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2)) (Icc s b ×ˢ univ) :=
      hu.1.mono (fun _ hq => ⟨Icc_subset_Icc_right (hbt.le.trans ht) hq.1, hq.2⟩)
    have hdu (z : Torus2) : HasDerivWithinAt (fun r => u r z) (L s φ z) (Icc s b) s := by
      have hU₁ := hU.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
      have hLc : Continuous (fun q : Icc s b × Torus2 => L q.1 (u q.1) q.2) :=
        continuous_covLap_torusSlab act hsb
          ((hBsub le_rfl (hbt.le.trans ht)).of_le (by simp)) (hU.of_le (by simp))
      have hEq := derivWithin_eq_of_continuous_torusSlab_rhs hsb hU₁ hLc
        (fun r hr => hu.2 r (by rw [interior_Icc]; exact ⟨hr.1, hr.2.trans (hbt.trans_le ht)⟩))
        hssb z
      rw [hinit] at hEq
      exact (hasDerivWithinAt_torusLift_slice hU₁ hssb z).congr_deriv hEq
    let P (r : ℝ) (z : Torus2) := inner ℝ (V r z) (u r z)
    have hP : ContDiffOn ℝ 1
        (fun q : ℝ × (Fin 2 → ℝ) => P q.1 (torusProj q.2)) (Icc s b ×ˢ univ) :=
      (hVsub.of_le (by simp)).inner ℝ (hU.of_le (by simp))
    have hConst (r : ℝ) (hr : r ∈ Icc s b) : (∫ z, P r z) = inner ℝ w (u t x) := by
      have hKr : ContDiff ℝ (⊤ : ℕ∞) ((fun z => p r z t x) ∘ torusProj) :=
        contDiff_torusLift_slice (f := fun r z => p r z t x) hK
          (Icc_subset_Icc_left has.le hr)
      have hUr := contDiff_torusLift_slice hu.1 (Icc_subset_Icc_right (hbt.le.trans ht) hr)
      have hc : Continuous (fun z => p r z t x (u r z)) :=
        (continuous_of_continuous_comp_torusProj hKr.continuous).clm_apply
          (continuous_of_continuous_comp_torusProj hUr.continuous)
      have hI : Integrable (fun z => p r z t x (u r z)) volume :=
        hc.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hprop := integral_covHeatKernel_apply_classical_eq act hskew hp hr.1
        (hs.trans_le hr.1) (hr.2.trans_lt hbt) ht (hBsub hr.1 le_rfl) hu x
      simp only [P, V, ContinuousLinearMap.adjoint_inner_left]
      change (∫ z, innerSL ℝ w (p r z t x (u r z))) = innerSL ℝ w (u t x)
      rw [(innerSL ℝ w).integral_comp_comm hI, hprop]
    have hDer := hasDerivWithinAt_integral_of_torusLift hsb hP hssb
    have hZero : HasDerivWithinAt (fun r => ∫ z, P r z) 0 (Icc s b) s :=
      (hasDerivWithinAt_const s (Icc s b) (inner ℝ w (u t x))).congr_of_mem hConst hssb
    have hsDiff := uniqueDiffOn_Icc hsb s hssb
    have hZ := (hDer.derivWithin hsDiff).symm.trans (hZero.derivWithin hsDiff)
    have hDerP (z : Torus2) :
        derivWithin (fun r => P r z) (Icc s b) s =
          inner ℝ (dV z) (φ z) + inner ℝ (V s z) (L s φ z) := by
      have h := ((hVder z).hasDerivWithinAt.inner ℝ (hdu z)).derivWithin hsDiff
      simpa only [P, hinit, add_comm] using h
    simp_rw [hDerP] at hZ
    have hcφ := continuous_of_continuous_comp_torusProj hφ.continuous
    have hcV := continuous_of_continuous_comp_torusProj hVs.continuous
    have hcD := continuous_of_continuous_comp_torusProj hdV.continuous
    have hcLφ := continuous_of_continuous_comp_torusProj (hLs hφ).continuous
    have hcLV := continuous_of_continuous_comp_torusProj (hLs hVs).continuous
    have hI₁ : Integrable (fun z => inner ℝ (dV z) (φ z)) volume :=
      (hcD.inner hcφ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hI₂ : Integrable (fun z => inner ℝ (V s z) (L s φ z)) volume :=
      (hcV.inner hcLφ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hI₃ : Integrable (fun z => inner ℝ (L s (V s) z) (φ z)) volume :=
      (hcLV.inner hcφ).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_add hI₁ hI₂,
      ← integral_inner_covLap_comm act hskew (hBs.of_le (by simp))
        (hVs.of_le (by simp)) (hφ.of_le (by simp))] at hZ
    simpa only [R, inner_add_left, integral_add hI₁ hI₃] using hZ
  have hR : ContDiff ℝ (⊤ : ℕ∞) (R ∘ torusProj) := hdV.add (hLs hVs)
  have hcR := continuous_of_continuous_comp_torusProj hR.continuous
  have hcSelf : Continuous (fun z => inner ℝ (R z) (R z)) := hcR.inner hcR
  have hae := (integral_eq_zero_iff_of_nonneg (fun z => real_inner_self_nonneg)
    (hcSelf.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _))).mp
      (hTest R hR)
  have hy := congrFun ((hcSelf.ae_eq_iff_eq (volume : Measure Torus2) continuous_zero).mp hae) y
  exact (hVder y).congr_deriv (eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp hy))

end YangMillsGlobal.Proofs
