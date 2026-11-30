/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackground
public import YangMillsGlobal.Frozen.Initial.CovDOneForm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import YangMillsGlobal.YMFlow.AdmissibleTimeScale
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Weighted time integrals of the background DeTurck force -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace YangMillsGlobal

private theorem exists_integral_le_twoVolterraPowers {a b c : ℝ}
    (ha : a < 1) (hb : b < 1) (hc : c < 1) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ {A B t : ℝ}, 0 < t → ∀ {f : ℝ → ℝ},
      ContinuousOn f (Ioo 0 t) → (∀ s ∈ Ioo 0 t, 0 ≤ f s) →
      (∀ s ∈ Ioo 0 t, f s ≤ A * (s ^ (-b) * (t - s) ^ (-a)) +
        B * (s ^ (-c) * (t - s) ^ (-a))) →
      IntervalIntegrable f volume 0 t ∧ (∫ s in 0..t, f s) ≤
        A * K * t ^ (1 - a - b) + B * L * t ^ (1 - a - c) := by
  obtain ⟨K, hK, hKb⟩ := exists_volterraPower_integral ha hb
  obtain ⟨L, hL, hLc⟩ := exists_volterraPower_integral ha hc
  refine ⟨K, L, hK, hL, ?_⟩
  intro A B t ht f hf hNonneg hBound
  obtain ⟨hIb, hEqb⟩ := hKb t ht
  obtain ⟨hIc, hEqc⟩ := hLc t ht
  let d (s : ℝ) := A * (s ^ (-b) * (t - s) ^ (-a)) +
    B * (s ^ (-c) * (t - s) ^ (-a))
  have hD : IntervalIntegrable d volume 0 t := (hIb.const_mul A).add (hIc.const_mul B)
  have hI : IntervalIntegrable f volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at hD ⊢
    apply hD.mono' (hf.aestronglyMeasurable measurableSet_Ioo)
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact Eventually.of_forall fun s hs => by
      rw [Real.norm_of_nonneg (hNonneg s hs)]
      exact hBound s hs
  refine ⟨hI, (intervalIntegral.integral_mono_on_of_le_Ioo ht.le hI hD hBound).trans_eq ?_⟩
  change (∫ s in 0..t, d s) = _
  dsimp only [d]
  rw [intervalIntegral.integral_add (hIb.const_mul A) (hIc.const_mul B),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hEqb, hEqc,
    mul_assoc A, mul_assoc B]

private theorem rpow_sub_double {t : ℝ} (ht : 0 < t) (b : ℝ) :
    t ^ (1 - 2 * b) = (t ^ (1 / 2 - b)) ^ 2 := by
  rw [← Real.rpow_two, ← Real.rpow_mul ht.le]
  congr 1
  ring

private theorem exists_sqrt_integral_sq_le_twoPowers {b c : ℝ}
    (hb : b < 1 / 2) (hc : c < 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {A B t : ℝ}, 0 ≤ A → 0 ≤ B → 0 < t → ∀ {f : ℝ → ℝ},
      ContinuousOn f (Ioo 0 t) → (∀ s ∈ Ioo 0 t, 0 ≤ f s) →
      (∀ s ∈ Ioo 0 t, f s ≤ A * s ^ (-b) + B * s ^ (-c)) →
      IntervalIntegrable (fun s => f s ^ 2) volume 0 t ∧
      Real.sqrt (∫ s in 0..t, f s ^ 2) ≤
        K * (A * t ^ (1 / 2 - b) + B * t ^ (1 / 2 - c)) := by
  obtain ⟨K, L, hK, hL, hInt⟩ := exists_integral_le_twoVolterraPowers
    (a := 0) (b := 2 * b) (c := 2 * c) (by norm_num) (by linarith) (by linarith)
  let k := Real.sqrt (2 * K)
  let l := Real.sqrt (2 * L)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hl : 0 ≤ l := Real.sqrt_nonneg _
  refine ⟨k + l, add_nonneg hk hl, ?_⟩
  intro A B t hA hB ht f hf hNonneg hBound
  have hP (s : ℝ) (hs : s ∈ Ioo 0 t) :
      f s ^ 2 ≤ (2 * A ^ 2) * (s ^ (-(2 * b)) * (t - s) ^ (-(0 : ℝ))) +
        (2 * B ^ 2) * (s ^ (-(2 * c)) * (t - s) ^ (-(0 : ℝ))) := by
    rw [neg_zero, Real.rpow_zero, mul_one, mul_one,
      show -(2 * b) = (-b) * 2 by ring, show -(2 * c) = (-c) * 2 by ring,
      Real.rpow_mul hs.1.le, Real.rpow_two, Real.rpow_mul hs.1.le, Real.rpow_two]
    have h := pow_le_pow_left₀ (hNonneg s hs) (hBound s hs) 2
    nlinarith only [h, sq_nonneg (A * s ^ (-b) - B * s ^ (-c))]
  obtain ⟨hI, h⟩ := hInt ht (hf.pow 2) (fun s _ => sq_nonneg (f s)) hP
  refine ⟨hI, ?_⟩
  let X := A * t ^ (1 / 2 - b)
  let Y := B * t ^ (1 / 2 - c)
  have hX : 0 ≤ X := mul_nonneg hA (Real.rpow_nonneg ht.le _)
  have hY : 0 ≤ Y := mul_nonneg hB (Real.rpow_nonneg ht.le _)
  have hEq :
      2 * A ^ 2 * K * t ^ (1 - 0 - 2 * b) + 2 * B ^ 2 * L * t ^ (1 - 0 - 2 * c) =
        (k * X) ^ 2 + (l * Y) ^ 2 := by
    rw [sub_zero, rpow_sub_double ht b, rpow_sub_double ht c]
    dsimp only [k, l, X, Y]
    simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * K),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * L)]
    ring
  rw [hEq] at h
  calc
    _ ≤ k * X + l * Y := (Real.sqrt_le_iff.mpr
      ⟨add_nonneg (mul_nonneg hk hX) (mul_nonneg hl hY),
        h.trans (by nlinarith only [mul_nonneg (mul_nonneg hk hX) (mul_nonneg hl hY)])⟩)
    _ ≤ (k + l) * (X + Y) := by nlinarith only [mul_nonneg hk hY, mul_nonneg hl hX]

private theorem exists_integral_le_twoPowers {b c : ℝ} (hb : b < 1) (hc : c < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {A B t : ℝ}, 0 ≤ A → 0 ≤ B → 0 < t → ∀ {f : ℝ → ℝ},
      ContinuousOn f (Ioo 0 t) → (∀ s ∈ Ioo 0 t, 0 ≤ f s) →
      (∀ s ∈ Ioo 0 t, f s ≤ A * s ^ (-b) + B * s ^ (-c)) →
      IntervalIntegrable f volume 0 t ∧
      (∫ s in 0..t, f s) ≤ K * (A * t ^ (1 - b) + B * t ^ (1 - c)) := by
  obtain ⟨K, L, hK, hL, h⟩ := exists_integral_le_twoVolterraPowers
    (a := 0) (b := b) (c := c) (by norm_num) hb hc
  refine ⟨K + L, add_nonneg hK hL, ?_⟩
  intro A B t hA hB ht f hf hNonneg hBound
  obtain ⟨hI, hLe⟩ := h ht hf hNonneg
    (by simpa only [neg_zero, Real.rpow_zero, mul_one] using hBound)
  refine ⟨hI, hLe.trans ?_⟩
  simp only [sub_zero]
  nlinarith only [mul_nonneg hK (mul_nonneg hB (Real.rpow_nonneg ht.le (1 - c))),
    mul_nonneg hL (mul_nonneg hA (Real.rpow_nonneg ht.le (1 - b)))]

private theorem exists_integral_invSqrt_le_twoPowers {b c : ℝ} (hb : b < 1) (hc : c < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {A B t : ℝ}, 0 ≤ A → 0 ≤ B → 0 < t → ∀ {f : ℝ → ℝ},
      ContinuousOn f (Ioo 0 t) → (∀ s ∈ Ioo 0 t, 0 ≤ f s) →
      (∀ s ∈ Ioo 0 t, f s ≤ A * s ^ (-b) + B * s ^ (-c)) →
      IntervalIntegrable (fun s => (t - s) ^ (-(1 / 2 : ℝ)) * f s) volume 0 t ∧
      (∫ s in 0..t, (t - s) ^ (-(1 / 2 : ℝ)) * f s) ≤
        K * (A * t ^ (1 / 2 - b) + B * t ^ (1 / 2 - c)) := by
  obtain ⟨K, L, hK, hL, h⟩ := exists_integral_le_twoVolterraPowers
    (a := 1 / 2) (b := b) (c := c) (by norm_num) hb hc
  refine ⟨K + L, add_nonneg hK hL, ?_⟩
  intro A B t hA hB ht f hf hNonneg hBound
  let G (s : ℝ) := (t - s) ^ (-(1 / 2 : ℝ))
  have hGc : ContinuousOn G (Ioo 0 t) := (continuousOn_const.sub continuousOn_id).rpow_const
    fun s hs => Or.inl (sub_ne_zero.mpr hs.2.ne')
  have hG (s : ℝ) (hs : s ∈ Ioo 0 t) : 0 ≤ G s := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
  have hDom (s : ℝ) (hs : s ∈ Ioo 0 t) :
      G s * f s ≤ A * (s ^ (-b) * G s) + B * (s ^ (-c) * G s) := by
    calc
      _ ≤ G s * (A * s ^ (-b) + B * s ^ (-c)) := mul_le_mul_of_nonneg_left (hBound s hs) (hG s hs)
      _ = _ := by ring
  obtain ⟨hI, hLe⟩ := h ht (hGc.mul hf) (fun s hs => mul_nonneg (hG s hs) (hNonneg s hs)) hDom
  refine ⟨hI, hLe.trans ?_⟩
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  nlinarith only [mul_nonneg hK (mul_nonneg hB (Real.rpow_nonneg ht.le (1 / 2 - c))),
    mul_nonneg hL (mul_nonneg hA (Real.rpow_nonneg ht.le (1 / 2 - b)))]

section ForceFields

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ 𝔤] in
private theorem oneForm_norm_le_two_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : OneFormVal E) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i, ‖v i‖ ≤ M) : ‖v‖ ≤ 2 * M := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (mul_nonneg (by norm_num) hM), Fin.sum_univ_two]
  have h0 := pow_le_pow_left₀ (norm_nonneg (v 0)) (h 0) 2
  have h1 := pow_le_pow_left₀ (norm_nonneg (v 1)) (h 1) 2
  nlinarith only [h0, h1, sq_nonneg M]

/-- The spatial covariant gradient of the background force with its two
indices in Euclidean norms. -/
@[expose] noncomputable def backgroundDeturckForceGradient (S : YMHSetting n 𝔤 V)
    (B u : Torus2 → OneFormVal 𝔤) (x : Torus2) : OneFormVal (OneFormVal 𝔤) :=
  WithLp.toLp 2 fun i => covDOneForm S.bracket B i (backgroundDeturckForce S B u) x

private theorem contDiffOn_bracket_lift (S : YMHSetting n 𝔤 V)
    {D : Set (ℝ × (Fin 2 → ℝ))} {m : ℕ∞ω}
    {f g : ℝ × (Fin 2 → ℝ) → 𝔤} (hf : ContDiffOn ℝ m f D) (hg : ContDiffOn ℝ m g D) :
    ContDiffOn ℝ m (fun p => S.bracket (f p) (g p)) D := by
  have h := (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn hf).clm_apply hg
  simpa only [Function.comp_apply, S.bracket.toContinuousBilinearMap_apply] using h

private theorem contDiffOn_covD_lift' (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {m : ℕ∞ω} {B : ℝ → Torus2 → OneFormVal 𝔤} {f : ℝ → Torus2 → 𝔤}
    (hB : ContDiffOn ℝ m (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hf : ContDiffOn ℝ (m + 1) (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (i : Fin 2) :
    ContDiffOn ℝ m (fun p : ℝ × (Fin 2 → ℝ) => covD S.bracket (B p.1) i (f p.1) (torusProj p.2))
      (Icc a b ×ˢ univ) := by
  have hBi : ContDiffOn ℝ m (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2) i)
      (Icc a b ×ˢ univ) := (contDiffOn_piLp 2).1 hB i
  exact (contDiffOn_torusPartial_lift hab hf i).add
    (contDiffOn_bracket_lift S hBi (hf.of_le (by simp)))

private theorem contDiffOn_backgroundDeturckForce_lift (S : YMHSetting n 𝔤 V)
    {a b : ℝ} (hab : a < b) {B u : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) =>
      backgroundDeturckForce S (B p.1) (u p.1) (torusProj p.2)) (Icc a b ×ˢ univ) := by
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let U (i : Fin 2) (p : ℝ × (Fin 2 → ℝ)) := u p.1 (torusProj p.2) i
  let P (j i : Fin 2) (p : ℝ × (Fin 2 → ℝ)) :=
    covD S.bracket (B p.1) j (fun x => u p.1 x i) (torusProj p.2)
  have hU (i : Fin 2) : ContDiffOn ℝ 1 (U i) D :=
    ((contDiffOn_piLp 2).1 hu i).of_le (by norm_num)
  have hP (j i : Fin 2) : ContDiffOn ℝ 1 (P j i) D :=
    contDiffOn_covD_lift' S hab hB (f := fun t x => u t x i)
      (by simpa only [one_add_one_eq_two] using (contDiffOn_piLp 2).1 hu i) j
  apply (contDiffOn_piLp 2).2
  intro i
  change ContDiffOn ℝ 1 (fun p => ∑ j : Fin 2,
    ((2 : ℝ) • S.bracket (U j p) (P j i p) - S.bracket (U j p) (P i j p) +
      S.bracket (U j p) (S.bracket (U j p) (U i p)))) D
  apply ContDiffOn.sum (s := Finset.univ)
  intro j _
  exact (((contDiffOn_bracket_lift S (hU j) (hP j i)).const_smul (2 : ℝ)).sub
    (contDiffOn_bracket_lift S (hU j) (hP i j))).add
      (contDiffOn_bracket_lift S (hU j) (contDiffOn_bracket_lift S (hU j) (hU i)))

private theorem continuousOn_backgroundDeturckForceGradient_lift (S : YMHSetting n 𝔤 V)
    {a b : ℝ} (hab : a < b) {B u : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      backgroundDeturckForceGradient S (B p.1) (u p.1) (torusProj p.2)) (Icc a b ×ˢ univ) := by
  have hG := contDiffOn_backgroundDeturckForce_lift S hab hB hu
  have hD : ContDiffOn ℝ 0 (fun p : ℝ × (Fin 2 → ℝ) =>
      backgroundDeturckForceGradient S (B p.1) (u p.1) (torusProj p.2)) (Icc a b ×ˢ univ) := by
    apply (contDiffOn_piLp 2).2
    intro l
    apply (contDiffOn_piLp 2).2
    intro i
    exact contDiffOn_covD_lift' S hab (hB.of_le (by simp))
      (f := fun t x => backgroundDeturckForce S (B t) (u t) x i)
      (by simpa only [zero_add] using (contDiffOn_piLp 2).1 hG i) l
  exact hD.continuousOn

end ForceFields

private theorem continuousOn_iSup_torusNorm_of_continuousOn_tail {E : Type*}
    [NormedAddCommGroup E] {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : ∀ a ∈ Ioo 0 T, ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (Icc a T ×ˢ univ)) :
    ContinuousOn (fun t => ⨆ x : Torus2, ‖f t x‖) (Ioc 0 T) := by
  intro t ht
  have hHalf : t / 2 ∈ Ioo 0 T := ⟨half_pos ht.1, (half_lt_self ht.1).trans_le ht.2⟩
  let I := Icc (t / 2) T
  have h := continuous_torusLift_slab (hf _ hHalf)
  let F (s : I) : C(Torus2, E) := ⟨f s, h.comp (continuous_const.prodMk continuous_id)⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F h
  have hNorm : ContinuousOn (fun s => ⨆ x : Torus2, ‖f s x‖) I := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hF.norm.congr fun s => (F s).norm_eq_iSup_norm
  apply (hNorm t ⟨(half_lt_self ht.1).le, ht.2⟩).mono_of_mem_nhdsWithin
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self ht.1)),
    self_mem_nhdsWithin] with s hs hs'
  exact ⟨le_of_lt hs, hs'.2⟩

section ForceNorms

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Spatial sup norms of the force and its first covariant gradient. Both
carriers have their Euclidean norm. -/
@[expose] noncomputable def backgroundDeturckForceSpatialNorm (S : YMHSetting n 𝔤 V)
    (B u : ℝ → Torus2 → OneFormVal 𝔤) (j : Fin 2) (t : ℝ) : ℝ :=
  if j = 0 then ⨆ x : Torus2, ‖backgroundDeturckForce S (B t) (u t) x‖
  else ⨆ x : Torus2, ‖backgroundDeturckForceGradient S (B t) (u t) x‖

private theorem backgroundDeturckForceSpatialNorm_nonneg (S : YMHSetting n 𝔤 V)
    (B u : ℝ → Torus2 → OneFormVal 𝔤) (j : Fin 2) (t : ℝ) :
    0 ≤ backgroundDeturckForceSpatialNorm S B u j t := by
  unfold backgroundDeturckForceSpatialNorm
  split <;> exact Real.iSup_nonneg fun _ => norm_nonneg _

private theorem continuousOn_backgroundDeturckForceSpatialNorm (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B u : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ∀ a ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) =>
      B p.1 (torusProj p.2)) (Icc a T ×ˢ univ))
    (hu : ∀ a ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) =>
      u p.1 (torusProj p.2)) (Icc a T ×ˢ univ)) (j : Fin 2) :
    ContinuousOn (backgroundDeturckForceSpatialNorm S B u j) (Ioc 0 T) := by
  by_cases hj : j = 0
  · have h := continuousOn_iSup_torusNorm_of_continuousOn_tail
      (T := T) (f := fun s => backgroundDeturckForce S (B s) (u s)) fun a ha =>
        (contDiffOn_backgroundDeturckForce_lift S ha.2
          ((hB a ha).of_le (by norm_num)) (hu a ha)).continuousOn
    apply h.congr
    intro s _
    exact ite_eq_left hj
  · have h := continuousOn_iSup_torusNorm_of_continuousOn_tail
      (T := T) (f := fun s => backgroundDeturckForceGradient S (B s) (u s)) fun a ha =>
        continuousOn_backgroundDeturckForceGradient_lift S ha.2
          ((hB a ha).of_le (by norm_num)) (hu a ha)
    apply h.congr
    intro s _
    exact ite_eq_right hj

private theorem mul_rpow_decay {M s : ℝ} (hs : 0 < s) (a b : ℝ) :
    (M * s ^ (-a)) * (M * s ^ (-b)) = M ^ 2 * s ^ (-(a + b)) := by
  rw [neg_add, Real.rpow_add hs]
  ring

private theorem pow_mul_rpow_decay {M s : ℝ} (hs : 0 < s) (a : ℝ) (k : ℕ) :
    (M * s ^ (-a)) ^ k = M ^ k * s ^ (-(a * k)) := by
  rw [mul_pow, ← Real.rpow_natCast (s ^ (-a)) k, ← Real.rpow_mul hs.le, neg_mul]

/-- For the actual force, the spatial sup norm has the quadratic and
cubic time powers at each of the two derivative orders. -/
theorem exists_backgroundDeturckForceSpatialNorm_le (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ M t : ℝ}, 0 ≤ M → 0 < t →
      ∀ {B u : ℝ → Torus2 → OneFormVal 𝔤},
      ContDiff ℝ 2 (B t ∘ torusProj) → ContDiff ℝ 2 (u t ∘ torusProj) →
      (∀ x, ‖u t x‖ ≤ M * t ^ (-(κ / 2))) →
      (∀ i j x, ‖covD S.bracket (B t) i (fun y => u t y j) x‖ ≤ M * t ^ (-((1 + κ) / 2))) →
      (∀ l i j x, ‖covD S.bracket (B t) l (covD S.bracket (B t) i (fun y => u t y j)) x‖ ≤
        M * t ^ (-((2 + κ) / 2))) →
      ∀ j : Fin 2, backgroundDeturckForceSpatialNorm S B u j t ≤ C *
        (M ^ 2 * t ^ (-(κ + (((j : ℕ) : ℝ) + 1) / 2)) +
          M ^ 3 * t ^ (-(3 * κ + ((j : ℕ) : ℝ)) / 2)) := by
  obtain ⟨C₀, hC₀, hG₀⟩ := exists_norm_backgroundDeturckForce_le S
  obtain ⟨C₁, hC₁, hG₁⟩ := exists_norm_covD_backgroundDeturckForce_le S
  refine ⟨C₀ + 8 * C₁, by positivity, ?_⟩
  intro κ M t hM ht B u hB hu hu₀ hu₁ hu₂ j
  let P (k : ℝ) := M * t ^ (-((k + κ) / 2))
  have hP (k : ℝ) : 0 ≤ P k := mul_nonneg hM (Real.rpow_nonneg ht.le _)
  have hQ (k : ℝ) : 0 ≤ M ^ 2 * t ^ (-(κ + (k + 1) / 2)) := by
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.le _)
  have hR (k : ℝ) : 0 ≤ M ^ 3 * t ^ (-(3 * κ + k) / 2) := by
    exact mul_nonneg (pow_nonneg hM _) (Real.rpow_nonneg ht.le _)
  have hProd₀ : P 0 * P 1 = M ^ 2 * t ^ (-(κ + 1 / 2)) := by
    dsimp only [P]
    rw [mul_rpow_decay ht]
    exact congrArg (fun z : ℝ => M ^ 2 * t ^ z) (by ring)
  have hCube₀ : P 0 ^ 3 = M ^ 3 * t ^ (-(3 * κ + 0) / 2) := by
    dsimp only [P]
    rw [pow_mul_rpow_decay ht]
    exact congrArg (fun z : ℝ => M ^ 3 * t ^ z) (by push_cast; ring)
  have hSq₁ : P 1 ^ 2 = M ^ 2 * t ^ (-(κ + (1 + 1) / 2)) := by
    dsimp only [P]
    rw [pow_mul_rpow_decay ht]
    exact congrArg (fun z : ℝ => M ^ 2 * t ^ z) (by push_cast; ring)
  have hProd₂ : P 0 * P 2 = M ^ 2 * t ^ (-(κ + (1 + 1) / 2)) := by
    dsimp only [P]
    rw [mul_rpow_decay ht]
    exact congrArg (fun z : ℝ => M ^ 2 * t ^ z) (by ring)
  have hCube₁ : P 0 ^ 2 * P 1 = M ^ 3 * t ^ (-(3 * κ + 1) / 2) := by
    dsimp only [P]
    rw [pow_mul_rpow_decay ht]
    push_cast
    calc
      _ = M ^ 3 * (t ^ (-((0 + κ) / 2 * 2)) * t ^ (-((1 + κ) / 2))) := by ring
      _ = _ := by
        rw [← Real.rpow_add ht]
        exact congrArg (fun z : ℝ => M ^ 3 * t ^ z) (by ring)
  have hu₀' (x : Torus2) : ‖u t x‖ ≤ P 0 := by simpa only [P, zero_add] using hu₀ x
  fin_cases j
  · simp only [backgroundDeturckForceSpatialNorm]
    apply ciSup_le
    intro x
    have h : ‖backgroundDeturckForce S (B t) (u t) x‖ ≤
        C₀ * (P 0 * P 1 + P 0 ^ 3) := hG₀ _ _ x (hu₀' x) (fun i j => hu₁ i j x)
    rw [hProd₀, hCube₀] at h
    simp only [Nat.cast_zero, zero_add]
    apply h.trans
    exact mul_le_mul_of_nonneg_right (by linarith only [hC₁])
      (by simpa only [zero_add] using add_nonneg (hQ 0) (hR 0))
  · simp only [backgroundDeturckForceSpatialNorm]
    apply ciSup_le
    intro x
    simp only [Nat.cast_one]
    let D := C₁ * (P 1 ^ 2 + P 0 * P 2 + P 0 ^ 2 * P 1)
    have hD : 0 ≤ D := by
      exact mul_nonneg hC₁ (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (hP _) (hP _)))
        (mul_nonneg (sq_nonneg _) (hP _)))
    have hGrad : ‖backgroundDeturckForceGradient S (B t) (u t) x‖ ≤ 2 * (2 * D) := by
      apply oneForm_norm_le_two_mul _ (by positivity)
      intro l
      apply oneForm_norm_le_two_mul _ hD
      intro i
      exact hG₁ hB hu x (hu₀' x) (fun k j => hu₁ k j x) (fun l k j => hu₂ l k j x) l i
    apply hGrad.trans
    dsimp only [D]
    rw [hSq₁, hProd₂, hCube₁]
    have hA := mul_nonneg hC₀ (hQ 1)
    have hB' := mul_nonneg hC₀ (hR 1)
    have hC' := mul_nonneg hC₁ (hR 1)
    nlinarith only [hA, hB', hC']

/-- The two time-weighted spatial norms in the (L^2) and Volterra
contributions to the order-two forcing norm. -/
@[expose] noncomputable def backgroundDeturckForceTimeWeight (S : YMHSetting n 𝔤 V)
    (B u : ℝ → Torus2 → OneFormVal 𝔤) (j : Fin 2) (s : ℝ) : ℝ :=
  s ^ ((((j : ℕ) : ℝ) + 1) / 2) * backgroundDeturckForceSpatialNorm S B u j s

/-- The source's order-two forcing norm on an initial slab, evaluated on
the actual covariant background DeTurck force. -/
@[expose] noncomputable def backgroundDeturckForceN2 (S : YMHSetting n 𝔤 V)
    (B u : ℝ → Torus2 → OneFormVal 𝔤) (t : ℝ) : ℝ :=
  let F := backgroundDeturckForceSpatialNorm S B u 0
  let W := backgroundDeturckForceTimeWeight S B u
  (∫ s in 0..t, F s) + ∑ j : Fin 2,
    (Real.sqrt (∫ s in 0..t, W j s ^ 2) +
      ⨆ v : Icc (0 : ℝ) t, ∫ s in 0..(v : ℝ), ((v : ℝ) - s) ^ (-(1 / 2 : ℝ)) * W j s)

/-- All five time-integral contributions to the actual order-two DeTurck force norm.
Spatially C² slices and continuity of the two force sup norms suffice. -/
theorem exists_backgroundDeturckForceTimeBounds_of_spatialRegularity (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T M : ℝ}, 0 ≤ M → ∀ {B u : ℝ → Torus2 → OneFormVal 𝔤},
      (∀ s ∈ Ioc 0 T, ContDiff ℝ 2 (B s ∘ torusProj)) →
      (∀ s ∈ Ioc 0 T, ContDiff ℝ 2 (u s ∘ torusProj)) →
      (∀ j : Fin 2, ContinuousOn (backgroundDeturckForceSpatialNorm S B u j) (Ioc 0 T)) →
      (∀ s ∈ Ioc 0 T, ∀ x, ‖u s x‖ ≤ M * s ^ (-(κ / 2))) →
      (∀ s ∈ Ioc 0 T, ∀ i j x,
        ‖covD S.bracket (B s) i (fun y => u s y j) x‖ ≤ M * s ^ (-((1 + κ) / 2))) →
      (∀ s ∈ Ioc 0 T, ∀ l i j x,
        ‖covD S.bracket (B s) l (covD S.bracket (B s) i (fun y => u s y j)) x‖ ≤
          M * s ^ (-((2 + κ) / 2))) →
      ∀ t ∈ Ioc 0 T,
        let R := C * (M ^ 2 * t ^ (1 / 2 - κ) + M ^ 3 * t ^ (1 - 3 * κ / 2))
        let F := backgroundDeturckForceSpatialNorm S B u 0
        let W := backgroundDeturckForceTimeWeight S B u
        (IntervalIntegrable F volume 0 t ∧ (∫ s in 0..t, F s) ≤ R) ∧
        (∀ j, IntervalIntegrable (fun s => W j s ^ 2) volume 0 t ∧
          Real.sqrt (∫ s in 0..t, W j s ^ 2) ≤ R ∧
          ∀ v ∈ Icc 0 t,
            IntervalIntegrable (fun s => (v - s) ^ (-(1 / 2 : ℝ)) * W j s) volume 0 v ∧
            (∫ s in 0..v, (v - s) ^ (-(1 / 2 : ℝ)) * W j s) ≤ R) ∧
        backgroundDeturckForceN2 S B u t ≤ 5 * R ∧
        t ^ (κ / 2) * backgroundDeturckForceN2 S B u t ≤
          5 * C * (M ^ 2 * t ^ ((1 - κ) / 2) + M ^ 3 * t ^ (1 - κ)) := by
  obtain ⟨D, hD, hSpatial⟩ := exists_backgroundDeturckForceSpatialNorm_le S
  obtain ⟨K₀, hK₀, hL1⟩ := exists_integral_le_twoPowers
    (b := κ + 1 / 2) (c := 3 * κ / 2) (by linarith) (by linarith)
  obtain ⟨K₂, hK₂, hL2⟩ := exists_sqrt_integral_sq_le_twoPowers
    (b := κ) (c := 3 * κ / 2 - 1 / 2) hκ' (by linarith)
  obtain ⟨Kβ, hKβ, hBeta⟩ := exists_integral_invSqrt_le_twoPowers
    (b := κ) (c := 3 * κ / 2 - 1 / 2) (by linarith) (by linarith)
  let K := K₀ + K₂ + Kβ
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨D * K, mul_nonneg hD hK, ?_⟩
  intro T M hM B u hB hu hFc hu₀ hu₁ hu₂ t ht
  let R (s : ℝ) := M ^ 2 * s ^ (1 / 2 - κ) + M ^ 3 * s ^ (1 - 3 * κ / 2)
  let A := D * M ^ 2
  let C := D * M ^ 3
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hR (s : ℝ) (hs : 0 ≤ s) : 0 ≤ R s :=
    add_nonneg (mul_nonneg (pow_nonneg hM _) (Real.rpow_nonneg hs _))
      (mul_nonneg (pow_nonneg hM _) (Real.rpow_nonneg hs _))
  have hScale (L : ℝ) (hL : L ≤ K) :
      L * (A * t ^ (1 / 2 - κ) + C * t ^ (1 - 3 * κ / 2)) ≤ D * K * R t := by
    calc
      _ = L * (D * R t) := by dsimp only [A, C, R]; ring
      _ ≤ K * (D * R t) := mul_le_mul_of_nonneg_right hL (mul_nonneg hD (hR t ht.1.le))
      _ = _ := by ring
  let F := backgroundDeturckForceSpatialNorm S B u
  let W := backgroundDeturckForceTimeWeight S B u
  have hF₀ (j : Fin 2) (s : ℝ) : 0 ≤ F j s :=
    backgroundDeturckForceSpatialNorm_nonneg S B u j s
  have hWc (j : Fin 2) : ContinuousOn (W j) (Ioc 0 T) :=
    (continuousOn_id.rpow_const (fun _ (hs : _ ∈ Ioc 0 T) => Or.inl hs.1.ne')).mul (hFc j)
  have hW₀ (j : Fin 2) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ W j s :=
    mul_nonneg (Real.rpow_nonneg hs _) (hF₀ j s)
  have hFs (j : Fin 2) (s : ℝ) (hs : s ∈ Ioc 0 T) :
      F j s ≤ D * (M ^ 2 * s ^ (-(κ + (((j : ℕ) : ℝ) + 1) / 2)) +
          M ^ 3 * s ^ (-(3 * κ + ((j : ℕ) : ℝ)) / 2)) := by
    exact hSpatial hM hs.1 (hB s hs) (hu s hs) (hu₀ s hs) (hu₁ s hs) (hu₂ s hs) j
  have hRaw (s : ℝ) (hs : s ∈ Ioc 0 T) :
      F 0 s ≤ A * s ^ (-(κ + 1 / 2)) + C * s ^ (-(3 * κ / 2)) := by
    apply (hFs 0 s hs).trans_eq
    dsimp only [A, C]
    norm_num
    rw [show -(3 * κ) / 2 = -(3 * κ / 2) by ring]
    ring
  have hWeighted (j : Fin 2) (s : ℝ) (hs : s ∈ Ioc 0 T) :
      W j s ≤ A * s ^ (-κ) + C * s ^ (-(3 * κ / 2 - 1 / 2)) := by
    let w : ℝ := (((j : ℕ) : ℝ) + 1) / 2
    let z : ℝ := -(3 * κ + ((j : ℕ) : ℝ)) / 2
    change s ^ w * F j s ≤ _
    have hP : s ^ w * s ^ (-(κ + w)) = s ^ (-κ) := by
      rw [← Real.rpow_add hs.1, show w + -(κ + w) = -κ by ring]
    have hQ : s ^ w * s ^ z = s ^ (-(3 * κ / 2 - 1 / 2)) := by
      rw [← Real.rpow_add hs.1, show w + z = -(3 * κ / 2 - 1 / 2) by dsimp only [w, z]; ring]
    calc
      _ ≤ s ^ w * (D * (M ^ 2 * s ^ (-(κ + w)) + M ^ 3 * s ^ z)) :=
        mul_le_mul_of_nonneg_left (hFs j s hs) (Real.rpow_nonneg hs.1.le _)
      _ = A * (s ^ w * s ^ (-(κ + w))) + C * (s ^ w * s ^ z) := by
        dsimp only [A, C]
        ring
      _ = _ := by rw [hP, hQ]
  have hSub (v : ℝ) (hv : v ≤ T) : Ioo 0 v ⊆ Ioc 0 T :=
    fun _ hs => ⟨hs.1, hs.2.le.trans hv⟩
  have hL1Result : IntervalIntegrable (F 0) volume 0 t ∧
      (∫ s in 0..t, F 0 s) ≤ D * K * R t := by
    have hSubt := hSub t ht.2
    obtain ⟨hI, h⟩ := hL1 hA hC ht.1 ((hFc 0).mono hSubt)
      (fun s _ => hF₀ 0 s) (fun s hs => hRaw s (hSubt hs))
    rw [show 1 - (κ + 1 / 2) = 1 / 2 - κ by ring] at h
    exact ⟨hI, h.trans (hScale K₀ (by dsimp only [K]; linarith only [hK₂, hKβ]))⟩
  have hWeightedResult (j : Fin 2) : IntervalIntegrable (fun s => W j s ^ 2) volume 0 t ∧
      Real.sqrt (∫ s in 0..t, W j s ^ 2) ≤ D * K * R t ∧
      ∀ v ∈ Icc 0 t,
        IntervalIntegrable (fun s => (v - s) ^ (-(1 / 2 : ℝ)) * W j s) volume 0 v ∧
        (∫ s in 0..v, (v - s) ^ (-(1 / 2 : ℝ)) * W j s) ≤ D * K * R t := by
    have hSubt := hSub t ht.2
    obtain ⟨hI, h⟩ := hL2 hA hC ht.1 ((hWc j).mono hSubt)
      (fun s hs => hW₀ j s hs.1.le) (fun s hs => hWeighted j s (hSubt hs))
    rw [show 1 / 2 - (3 * κ / 2 - 1 / 2) = 1 - 3 * κ / 2 by ring] at h
    refine ⟨hI, h.trans (hScale K₂ (by dsimp only [K]; linarith only [hK₀, hKβ])), ?_⟩
    intro v hv
    rcases hv.1.eq_or_lt with hv₀ | hvPos
    · subst v
      simp only [IntervalIntegrable.refl, intervalIntegral.integral_same, true_and]
      exact mul_nonneg (mul_nonneg hD hK) (hR t ht.1.le)
    have hSubv := hSub v (hv.2.trans ht.2)
    obtain ⟨hIv, hV⟩ := hBeta hA hC hvPos ((hWc j).mono hSubv)
      (fun s hs => hW₀ j s hs.1.le) (fun s hs => hWeighted j s (hSubv hs))
    rw [show 1 / 2 - (3 * κ / 2 - 1 / 2) = 1 - 3 * κ / 2 by ring] at hV
    have htP : v ^ (1 / 2 - κ) ≤ t ^ (1 / 2 - κ) :=
      Real.rpow_le_rpow hv.1 hv.2 (by linarith)
    have htQ : v ^ (1 - 3 * κ / 2) ≤ t ^ (1 - 3 * κ / 2) :=
      Real.rpow_le_rpow hv.1 hv.2 (by linarith)
    have hMon := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left htP hA) (mul_le_mul_of_nonneg_left htQ hC)) hKβ
    exact ⟨hIv, hV.trans (hMon.trans (hScale Kβ (by dsimp only [K]; linarith only [hK₀, hK₂])))⟩
  have hN : backgroundDeturckForceN2 S B u t ≤ 5 * (D * K * R t) := by
    let : Nonempty (Icc (0 : ℝ) t) := ⟨⟨0, le_rfl, ht.1.le⟩⟩
    have hSup (j : Fin 2) :
        (⨆ v : Icc (0 : ℝ) t, ∫ s in 0..(v : ℝ),
          ((v : ℝ) - s) ^ (-(1 / 2 : ℝ)) * W j s) ≤ D * K * R t :=
      ciSup_le fun v => ((hWeightedResult j).2.2 v v.property).2
    unfold backgroundDeturckForceN2
    dsimp only
    rw [Fin.sum_univ_two]
    linarith only [hL1Result.2, (hWeightedResult 0).2.1, (hWeightedResult 1).2.1, hSup 0, hSup 1]
  refine ⟨hL1Result, hWeightedResult, hN, ?_⟩
  have hP : t ^ (κ / 2) * t ^ (1 / 2 - κ) = t ^ ((1 - κ) / 2) := by
    rw [← Real.rpow_add ht.1, show κ / 2 + (1 / 2 - κ) = (1 - κ) / 2 by ring]
  have hQ : t ^ (κ / 2) * t ^ (1 - 3 * κ / 2) = t ^ (1 - κ) := by
    rw [← Real.rpow_add ht.1, show κ / 2 + (1 - 3 * κ / 2) = 1 - κ by ring]
  calc
    _ ≤ t ^ (κ / 2) * (5 * (D * K * R t)) :=
      mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg ht.1.le _)
    _ = 5 * (D * K) *
        (M ^ 2 * (t ^ (κ / 2) * t ^ (1 / 2 - κ)) +
          M ^ 3 * (t ^ (κ / 2) * t ^ (1 - 3 * κ / 2))) := by
      dsimp only [R]
      ring
    _ = _ := by rw [hP, hQ]

/-- The five force time integrals when the background and perturbation are jointly C²
on the positive slabs. -/
theorem exists_backgroundDeturckForceTimeBounds (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T M : ℝ}, 0 ≤ M → ∀ {B u : ℝ → Torus2 → OneFormVal 𝔤},
      (∀ a ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) =>
        B p.1 (torusProj p.2)) (Icc a T ×ˢ univ)) →
      (∀ a ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) =>
        u p.1 (torusProj p.2)) (Icc a T ×ˢ univ)) →
      (∀ s ∈ Ioc 0 T, ∀ x, ‖u s x‖ ≤ M * s ^ (-(κ / 2))) →
      (∀ s ∈ Ioc 0 T, ∀ i j x,
        ‖covD S.bracket (B s) i (fun y => u s y j) x‖ ≤ M * s ^ (-((1 + κ) / 2))) →
      (∀ s ∈ Ioc 0 T, ∀ l i j x,
        ‖covD S.bracket (B s) l (covD S.bracket (B s) i (fun y => u s y j)) x‖ ≤
          M * s ^ (-((2 + κ) / 2))) →
      ∀ t ∈ Ioc 0 T,
        let R := C * (M ^ 2 * t ^ (1 / 2 - κ) + M ^ 3 * t ^ (1 - 3 * κ / 2))
        let F := backgroundDeturckForceSpatialNorm S B u 0
        let W := backgroundDeturckForceTimeWeight S B u
        (IntervalIntegrable F volume 0 t ∧ (∫ s in 0..t, F s) ≤ R) ∧
        (∀ j, IntervalIntegrable (fun s => W j s ^ 2) volume 0 t ∧
          Real.sqrt (∫ s in 0..t, W j s ^ 2) ≤ R ∧
          ∀ v ∈ Icc 0 t,
            IntervalIntegrable (fun s => (v - s) ^ (-(1 / 2 : ℝ)) * W j s) volume 0 v ∧
            (∫ s in 0..v, (v - s) ^ (-(1 / 2 : ℝ)) * W j s) ≤ R) ∧
        backgroundDeturckForceN2 S B u t ≤ 5 * R ∧
        t ^ (κ / 2) * backgroundDeturckForceN2 S B u t ≤
          5 * C * (M ^ 2 * t ^ ((1 - κ) / 2) + M ^ 3 * t ^ (1 - κ)) := by
  obtain ⟨C, hC, hTime⟩ := exists_backgroundDeturckForceTimeBounds_of_spatialRegularity S hκ hκ'
  refine ⟨C, hC, fun {T M} hM {B u} hB hu => ?_⟩
  have hSlice {v : ℝ → Torus2 → OneFormVal 𝔤}
      (hv : ∀ a ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) =>
        v p.1 (torusProj p.2)) (Icc a T ×ˢ univ)) (s : ℝ) (hs : s ∈ Ioc 0 T) :
      ContDiff ℝ 2 (v s ∘ torusProj) := by
    have ha : s / 2 ∈ Ioo 0 T := ⟨half_pos hs.1, (half_lt_self hs.1).trans_le hs.2⟩
    exact contDiff_torusLift_slice (hv _ ha) ⟨(half_lt_self hs.1).le, hs.2⟩
  exact hTime hM (hSlice hB) (hSlice hu) (continuousOn_backgroundDeturckForceSpatialNorm S hB hu)

end ForceNorms

end YangMillsGlobal

end
