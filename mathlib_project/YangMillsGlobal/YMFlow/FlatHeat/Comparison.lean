module

public import YangMillsGlobal.YMFlow.TorusCalculus

import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Scalar parabolic comparison on the two-torus
-/

public section

open Set Filter
open scoped Topology

namespace YangMillsGlobal

/-- The second derivative at a local maximum is nonpositive.  The total
derivative convention makes the statement valid without a differentiability
hypothesis. -/
theorem second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hmax : IsLocalMax f a) :
    deriv (deriv f) a ≤ 0 := by
  by_contra hn
  have hp : 0 < deriv (deriv f) a := lt_of_not_ge hn
  have hmin := isLocalMin_of_deriv_deriv_pos hp hmax.deriv_eq_zero hf
  have heq : f =ᶠ[𝓝 a] fun _ => f a := by
    filter_upwards [hmax, hmin] with x hx hy
    exact le_antisymm hx hy
  have hz : deriv (deriv f) a = 0 := by
    simpa using heq.deriv.deriv_eq
  linarith

/-- Restricting a torus function to a coordinate line intertwines its partial
derivative with ordinary differentiation, at every point of the line. -/
theorem torusPartial_on_coordinate_line {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Torus2 → E) (x : Torus2) (j : Fin 2) (t : ℝ) :
    torusPartial j f (x + Pi.single j (t : AddCircle (2 * Real.pi))) =
      deriv (fun s : ℝ => f (x + Pi.single j (s : AddCircle (2 * Real.pi)))) t := by
  unfold torusPartial
  have heq : (fun s : ℝ => f (x + Pi.single j (t : AddCircle (2 * Real.pi)) +
      Pi.single j (s : AddCircle (2 * Real.pi)))) =
      fun s : ℝ => f (x + Pi.single j ((t + s : ℝ) : AddCircle (2 * Real.pi))) := by
    funext s
    congr 1
    rw [add_assoc, ← Pi.single_add]
    simp
  rw [heq]
  simpa only [add_zero] using deriv_comp_const_add
    (fun s : ℝ => f (x + Pi.single j (s : AddCircle (2 * Real.pi)))) t 0

/-- Each diagonal second partial is nonpositive at a global spatial maximum. -/
theorem torusPartial_twice_nonpos_at_max {f : Torus2 → ℝ} {x : Torus2}
    (hf : Continuous f) (hmax : ∀ y, f y ≤ f x) (j : Fin 2) :
    torusPartial j (torusPartial j f) x ≤ 0 := by
  have hline : Continuous (fun s : ℝ =>
      x + Pi.single j (s : AddCircle (2 * Real.pi))) := by
    apply continuous_const.add
    apply continuous_pi
    intro i
    by_cases hij : i = j
    · subst i
      simpa using AddCircle.continuous_mk' (2 * Real.pi)
    · simpa [hij] using
        (continuous_const (X := ℝ) (y := (0 : AddCircle (2 * Real.pi))))
  have hm : IsLocalMax (fun s : ℝ =>
      f (x + Pi.single j (s : AddCircle (2 * Real.pi)))) 0 := by
    apply Filter.Eventually.of_forall
    intro s
    simpa using hmax (x + Pi.single j (s : AddCircle (2 * Real.pi)))
  change deriv (fun s : ℝ => torusPartial j f
    (x + Pi.single j (s : AddCircle (2 * Real.pi)))) 0 ≤ 0
  simp_rw [torusPartial_on_coordinate_line]
  exact second_deriv_nonpos_of_isLocalMax (hf.comp hline).continuousAt hm

/-- Consequently the sum of the diagonal second partials is nonpositive. -/
theorem torusLaplacian_nonpos_at_max {f : Torus2 → ℝ} {x : Torus2}
    (hf : Continuous f) (hmax : ∀ y, f y ≤ f x) :
    (∑ j : Fin 2, torusPartial j (torusPartial j f) x) ≤ 0 :=
  Finset.sum_nonpos fun j _ => torusPartial_twice_nonpos_at_max hf hmax j

/-- At a maximum on a closed time interval, away from its left endpoint, the
ambient time derivative is nonnegative.  This includes its right endpoint. -/
theorem time_deriv_nonneg_at_max {f : ℝ → ℝ} {a t s : ℝ}
    (hs : s ∈ Icc a t) (has : a < s) (hf : DifferentiableAt ℝ f s)
    (hmax : ∀ r ∈ Icc a t, f r ≤ f s) : 0 ≤ deriv f s := by
  have hm : IsLocalMaxOn f (Icc a t) s := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hmax r hr
  have hdir : a - s ∈ posTangentConeAt (Icc a t) s :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a t).segment_subset hs ⟨le_rfl, hs.1.trans hs.2⟩)
  have hn := hm.hasFDerivWithinAt_nonpos hf.hasFDerivAt.hasFDerivWithinAt hdir
  have hn' : (a - s) * deriv f s ≤ 0 := by
    simpa only [fderiv_eq_smul_deriv, smul_eq_mul] using hn
  nlinarith

/-- The strict scalar heat maximum principle on every compact subinterval of
the open final time face. -/
theorem scalarHeat_strict_maximum_interior {b : ℝ} {q : ℝ → Torus2 → ℝ}
    (hq : ContinuousOn (fun z : ℝ × Torus2 => q z.1 z.2) (Icc 0 b ×ˢ univ))
    (hzero : ∀ x, q 0 x ≤ 0)
    (hderiv : ∀ s ∈ Ioo 0 b, ∀ x, DifferentiableAt ℝ (fun r => q r x) s)
    (hstrict : ∀ s ∈ Ioo 0 b, ∀ x,
      deriv (fun r => q r x) s -
        (∑ j : Fin 2, torusPartial j (torusPartial j (q s)) x) < 0)
    {t : ℝ} (ht : t ∈ Ico 0 b) (x : Torus2) : q t x ≤ 0 := by
  by_contra hn
  have hp : 0 < q t x := lt_of_not_ge hn
  have hsub : Icc (0 : ℝ) t ×ˢ (univ : Set Torus2) ⊆ Icc 0 b ×ˢ univ := by
    rintro ⟨r, y⟩ ⟨hr, hy⟩
    exact ⟨⟨hr.1, hr.2.trans ht.2.le⟩, hy⟩
  obtain ⟨⟨s, y⟩, ⟨hs, _⟩, hm⟩ :=
    (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set Torus2))).exists_isMaxOn
      ⟨(t, x), ⟨⟨ht.1, le_rfl⟩, mem_univ _⟩⟩ (hq.mono hsub)
  have hsp : 0 < q s y := hp.trans_le (hm ⟨⟨ht.1, le_rfl⟩, mem_univ _⟩)
  have hs0 : 0 < s := by
    by_contra hn
    have heq : s = 0 := le_antisymm (le_of_not_gt hn) hs.1
    subst s
    exact (not_lt_of_ge (hzero y)) hsp
  have hsi : s ∈ Ioo 0 b := ⟨hs0, hs.2.trans_lt ht.2⟩
  have hcont : Continuous (q s) := by
    apply continuousOn_univ.mp
    exact hq.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z _ => ⟨⟨hs.1, hs.2.trans ht.2.le⟩, mem_univ z⟩)
  have hlap : (∑ j : Fin 2, torusPartial j (torusPartial j (q s)) y) ≤ 0 :=
    torusLaplacian_nonpos_at_max hcont (fun z => hm (a := (s, z)) ⟨hs, mem_univ z⟩)
  have hdt : 0 ≤ deriv (fun r => q r y) s :=
    time_deriv_nonneg_at_max hs hs0 (hderiv s hsi y)
      (fun r hr => hm (a := (r, y)) ⟨hr, mem_univ y⟩)
  linarith [hstrict s hsi y]

/-- Continuity supplies the final time face of the strict maximum principle. -/
theorem scalarHeat_strict_maximum {b : ℝ} {q : ℝ → Torus2 → ℝ} (hb : 0 < b)
    (hq : ContinuousOn (fun z : ℝ × Torus2 => q z.1 z.2) (Icc 0 b ×ˢ univ))
    (hzero : ∀ x, q 0 x ≤ 0)
    (hderiv : ∀ s ∈ Ioo 0 b, ∀ x, DifferentiableAt ℝ (fun r => q r x) s)
    (hstrict : ∀ s ∈ Ioo 0 b, ∀ x,
      deriv (fun r => q r x) s -
        (∑ j : Fin 2, torusPartial j (torusPartial j (q s)) x) < 0)
    {t : ℝ} (ht : t ∈ Icc 0 b) (x : Torus2) : q t x ≤ 0 := by
  have hc : ContinuousOn (fun r => q r x) (Icc 0 b) :=
    hq.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨hr, mem_univ x⟩)
  have hcl : closure (Ico (0 : ℝ) b) = Icc 0 b := closure_Ico hb.ne
  apply le_on_closure
    (fun r hr => scalarHeat_strict_maximum_interior hq hzero hderiv hstrict hr x)
    (by simpa only [hcl] using hc) continuousOn_const
  rwa [hcl]

theorem torusPartial_const_mul_add (f : Torus2 → ℝ) (a k : ℝ) (j : Fin 2)
    (x : Torus2) :
    torusPartial j (fun y => a * f y + k) x = a * torusPartial j f x := by
  unfold torusPartial
  rw [deriv_add_const, deriv_const_mul_field]

theorem torusPartial_twice_const_mul_add (f : Torus2 → ℝ) (a k : ℝ) (j : Fin 2)
    (x : Torus2) :
    torusPartial j (torusPartial j (fun y => a * f y + k)) x =
      a * torusPartial j (torusPartial j f) x := by
  have heq : torusPartial j (fun y => a * f y + k) =
      fun y => a * torusPartial j f y :=
    funext fun y => torusPartial_const_mul_add f a k j y
  rw [heq]
  simpa only [add_zero] using torusPartial_const_mul_add (torusPartial j f) a 0 j x

/-- Scalar reaction/forcing comparison under the minimal classical regularity
used by the maximum principle. -/
theorem scalarHeatComparison_of_continuous {b c d M : ℝ} {q : ℝ → Torus2 → ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hq : ContinuousOn (fun z : ℝ × Torus2 => q z.1 z.2) (Icc 0 b ×ˢ univ))
    (hzero : ∀ x, q 0 x ≤ M)
    (hderiv : ∀ s ∈ Ioo 0 b, ∀ x, DifferentiableAt ℝ (fun r => q r x) s)
    (hineq : ∀ s ∈ Ioo 0 b, ∀ x,
      deriv (fun r => q r x) s -
        (∑ j : Fin 2, torusPartial j (torusPartial j (q s)) x) ≤ c * q s x + d)
    {t : ℝ} (ht : t ∈ Icc 0 b) (x : Torus2) :
    q t x ≤ Real.exp (c * t) * (M + d * t) := by
  have hbarrier (ε : ℝ) (hε : 0 < ε) :
      Real.exp (-c * t) * q t x - d * t - M - ε * t ≤ 0 := by
    let w : ℝ → Torus2 → ℝ := fun s y =>
      Real.exp (-c * s) * q s y - d * s - M - ε * s
    have hw : ContinuousOn (fun z : ℝ × Torus2 => w z.1 z.2) (Icc 0 b ×ˢ univ) :=
      (((((Real.continuous_exp.comp (continuous_fst.const_mul (-c))).continuousOn.mul hq).sub
        (continuous_fst.const_mul d).continuousOn).sub continuousOn_const).sub
        (continuous_fst.const_mul ε).continuousOn)
    have hwzero (y : Torus2) : w 0 y ≤ 0 := by
      dsimp [w]
      simpa using sub_nonpos.mpr (hzero y)
    have hwd (s : ℝ) (hs : s ∈ Ioo 0 b) (y : Torus2) :
        HasDerivAt (fun r => w r y)
          ((-c * Real.exp (-c * s)) * q s y +
            Real.exp (-c * s) * deriv (fun r => q r y) s - d - ε) s := by
      convert (((((Real.hasDerivAt_exp (-c * s)).comp s
        ((hasDerivAt_id s).const_mul (-c))).mul (hderiv s hs y).hasDerivAt).sub
        ((hasDerivAt_id s).const_mul d)).sub_const M).sub
        ((hasDerivAt_id s).const_mul ε) using 1 <;>
        simp [w, mul_comm, Pi.sub_apply]
      rfl
    have hwstrict (s : ℝ) (hs : s ∈ Ioo 0 b) (y : Torus2) :
        deriv (fun r => w r y) s -
          (∑ j : Fin 2, torusPartial j (torusPartial j (w s)) y) < 0 := by
      have hshape : w s = fun z => Real.exp (-c * s) * q s z +
          (-d * s - M - ε * s) := by
        funext z
        dsimp [w]
        ring
      have hlap : (∑ j : Fin 2, torusPartial j (torusPartial j (w s)) y) =
          Real.exp (-c * s) *
            (∑ j : Fin 2, torusPartial j (torusPartial j (q s)) y) := by
        rw [hshape]
        simp_rw [torusPartial_twice_const_mul_add]
        rw [Finset.mul_sum]
      rw [(hwd s hs y).deriv, hlap]
      have hmul := mul_le_mul_of_nonneg_left (hineq s hs y)
        (Real.exp_pos (-c * s)).le
      have hexp : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      have hforcing : Real.exp (-c * s) * d ≤ d := by nlinarith
      nlinarith
    exact scalarHeat_strict_maximum hb hw hwzero
      (fun s hs y => (hwd s hs y).differentiableAt) hwstrict ht x
  have hweighted : Real.exp (-c * t) * q t x ≤ M + d * t := by
    by_contra hn
    have hp : 0 < Real.exp (-c * t) * q t x - d * t - M := by linarith
    let ε := (Real.exp (-c * t) * q t x - d * t - M) / (t + 1)
    have ht1 : 0 < t + 1 := by linarith [ht.1]
    have hε : 0 < ε := div_pos hp ht1
    have hh := hbarrier ε hε
    have heq : ε * (t + 1) = Real.exp (-c * t) * q t x - d * t - M :=
      div_mul_cancel₀ _ ht1.ne'
    nlinarith
  have heq : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hh := mul_le_mul_of_nonneg_left hweighted (Real.exp_pos (c * t)).le
  rwa [← mul_assoc, heq, one_mul] at hh

/-- Joint continuity of a periodic lift descends also at both time faces. -/
theorem continuousOn_spacetime_of_lift {b : ℝ} {q : ℝ → Torus2 → ℝ}
    (hq : ContinuousOn
      (fun z : ℝ × (Fin 2 → ℝ) => q z.1 (torusProj z.2)) (Icc 0 b ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × Torus2 => q z.1 z.2) (Icc 0 b ×ˢ univ) := by
  have hcomp : Continuous
      (fun z : Icc (0 : ℝ) b × (Fin 2 → ℝ) => q z.1 (torusProj z.2)) := by
    apply continuousOn_univ.mp
    exact hq.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun z _ => ⟨z.1.property, mem_univ z.2⟩)
  have hquot := (IsOpenQuotientMap.id (X := Icc (0 : ℝ) b)).prodMap
    torusProj_isOpenQuotientMap
  have hdesc : Continuous (fun z : Icc (0 : ℝ) b × Torus2 => q z.1 z.2) :=
    hquot.continuous_comp_iff.mp hcomp
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact hdesc.comp
    (((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun z : Icc (0 : ℝ) b ×ˢ (univ : Set Torus2) => z.property.1)).prodMk
      (continuous_snd.comp continuous_subtype_val))

/-- Scalar heat comparison in the smooth periodic-lift convention used by the
Yang--Mills flow.  The Laplacian is spelled out as the sum of the two diagonal
second partials. -/
theorem scalarHeatComparison (b c d M : ℝ) (q : ℝ → Torus2 → ℝ)
    (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hq : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => q z.1 (torusProj z.2)) (Icc 0 b ×ˢ univ))
    (hzero : ∀ x, q 0 x ≤ M)
    (hineq : ∀ t ∈ Ioo 0 b, ∀ x,
      deriv (fun s => q s x) t -
        (∑ j : Fin 2, torusPartial j (torusPartial j (q t)) x) ≤ c * q t x + d) :
    ∀ t ∈ Icc 0 b, ∀ x, q t x ≤ Real.exp (c * t) * (M + d * t) := by
  have htime (t : ℝ) (ht : t ∈ Ioo 0 b) (x : Torus2) :
      DifferentiableAt ℝ (fun s => q s x) t := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    have hslice : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun s => q s (torusProj y)) (Icc 0 b) :=
      hq.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun s hs => ⟨hs, mem_univ y⟩)
    exact (hslice.differentiableOn (by simp) t ⟨ht.1.le, ht.2.le⟩).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  intro t ht x
  exact scalarHeatComparison_of_continuous hb hc hd
    (continuousOn_spacetime_of_lift hq.continuousOn) hzero htime hineq ht x

end YangMillsGlobal

end
