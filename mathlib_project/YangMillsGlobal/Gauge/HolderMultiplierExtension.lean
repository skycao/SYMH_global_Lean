/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Gauge.HolderMultiplier
public import YangMillsGlobal.Gauge.NegHolderCompleteness

/-! # Extension of bounded Hölder multipliers to the little negative space -/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The distribution of a continuous field on the torus. -/
@[expose] noncomputable def continuousFieldDual (f : C(Torus2, E)) : TestDual E :=
  integralTestDual f (integrable_of_continuous_torus f.continuous)

omit [CompleteSpace E] in
theorem isRepresentedBy_continuousFieldDual (f : C(Torus2, E)) :
    IsRepresentedBy (continuousFieldDual f) f :=
  isRepresentedBy_integralTestDual _ _

omit [CompleteSpace E] in
theorem isDistribution_continuousFieldDual (f : C(Torus2, E)) :
    IsDistribution (continuousFieldDual f) :=
  (isRepresentedBy_continuousFieldDual f).isDistribution
    (integrable_of_continuous_torus f.continuous)

/-- Operator multiplication of continuous torus fields. -/
@[expose] def mulContinuousField (M : Torus2 → E →L[ℝ] F) (hM : Continuous M)
    (f : C(Torus2, E)) : C(Torus2, F) :=
  ⟨fun x => M x (f x), hM.clm_apply f.continuous⟩

theorem negHolderNorm_sub_triangle {α : ℝ} (hα : α < 0) {u v w : TestDual E}
    (hu : IsDistribution u) (hv : IsDistribution v) (hw : IsDistribution w) :
    negHolderNorm α (u - v) ≤ negHolderNorm α (u - w) + negHolderNorm α (w - v) := by
  simpa only [sub_add_sub_cancel] using
    negHolderNorm_add_le_of_isDistribution hα (hu.sub hw) (hw.sub hv)

omit [CompleteSpace E] in
private theorem negHolderNorm_sub_comm {α : ℝ}
    (u v : TestDual E) : negHolderNorm α (u - v) = negHolderNorm α (v - u) := by
  rw [← negHolderNorm_neg α (v - u), neg_sub]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem negHolderNorm_sub_mulContinuousField_le {κ : ℝ} {β : ℝ≥0} {C B : ℝ}
    (hEstimate : ∀ (M : Torus2 → E →L[ℝ] F) (B : ℝ) (L : ℝ≥0),
      (∀ x, ‖M x‖ ≤ B) → HolderWith L β M →
      ∀ (f : C(Torus2, E)) (u : TestDual E) (v : TestDual F),
        IsRepresentedBy u f → IsRepresentedBy v (fun x => M x (f x)) →
        negHolderNorm (-κ) v ≤ ENNReal.ofReal (C * (B + L)) * negHolderNorm (-κ) u)
    {M : Torus2 → E →L[ℝ] F} {L : ℝ≥0} (hM : Continuous M)
    (hB : ∀ x, ‖M x‖ ≤ B) (hHolder : HolderWith L β M)
    {f g : C(Torus2, E)} {u v : TestDual E} (hu : IsRepresentedBy u f)
    (hv : IsRepresentedBy v g) :
    negHolderNorm (-κ) (continuousFieldDual (mulContinuousField M hM f) -
        continuousFieldDual (mulContinuousField M hM g)) ≤
      ENNReal.ofReal (C * (B + L)) * negHolderNorm (-κ) (u - v) := by
  have hin := hu.sub hv (integrable_of_continuous_torus f.continuous)
    (integrable_of_continuous_torus g.continuous)
  let Mf := mulContinuousField M hM f
  let Mg := mulContinuousField M hM g
  have hout := (isRepresentedBy_continuousFieldDual Mf).sub (isRepresentedBy_continuousFieldDual Mg)
    (integrable_of_continuous_torus Mf.continuous) (integrable_of_continuous_torus Mg.continuous)
  have heq : (⇑Mf - ⇑Mg) = fun x => M x ((f - g) x) := by
    funext x
    exact (map_sub (M x) (f x) (g x)).symm
  rw [heq] at hout
  exact hEstimate M B L hB hHolder (f - g) (u - v) _ hin hout

/-- Multiplying smooth approximations by a fixed bounded Hölder operator field
gives a convergent sequence in the little negative Hölder space. -/
theorem exists_negHolderSpace_mulContinuousField_limit {κ : ℝ} {β : ℝ≥0}
    (hκ : 0 < κ) (hκβ : κ < β) (hβ : (β : ℝ) < 1)
    {M : Torus2 → E →L[ℝ] F} {B : ℝ} {L : ℝ≥0} (hM : Continuous M)
    (hB : ∀ x, ‖M x‖ ≤ B) (hHolder : HolderWith L β M)
    {u : TestDual E} (hu : IsDistribution u)
    (f : ℕ → C(Torus2, E)) (uSeq : ℕ → TestDual E)
    (hRep : ∀ n, IsRepresentedBy (uSeq n) (f n))
    (hlim : Tendsto (fun n => negHolderNorm (-κ) (uSeq n - u)) atTop (𝓝 0)) :
    ∃ v ∈ negHolderSpace (-κ),
      Tendsto (fun n => negHolderNorm (-κ)
        (continuousFieldDual (mulContinuousField M hM (f n)) - v)) atTop (𝓝 0) := by
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  have hd (n : ℕ) : IsDistribution (uSeq n) :=
    (hRep n).isDistribution (integrable_of_continuous_torus (f n).continuous)
  let vSeq (n : ℕ) := continuousFieldDual (mulContinuousField M hM (f n))
  have hLittle (n : ℕ) : vSeq n ∈ negHolderSpace (-κ) :=
    (isRepresentedBy_continuousFieldDual _).mem_negHolderSpace hα _
  obtain ⟨C, _, hEstimate⟩ := exists_negHolderNorm_holderMultiplier_le
    (E := E) (F := F) hκ hκβ hβ
  let K := ENNReal.ofReal (C * (B + L))
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hvK : Tendsto (fun n => K * negHolderNorm (-κ) (uSeq n - u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr hK)
  refine exists_mem_negHolderSpace_limit_of_cauchy hκ (by linarith) vSeq hLittle ?_
  intro ε hε
  have hHalf : 0 < ε / 2 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ENNReal.tendsto_nhds_zero.mp hvK _ (ENNReal.ofReal_pos.mpr hHalf))
  refine ⟨N, fun n hn m hm => ?_⟩
  have hbound := negHolderNorm_sub_mulContinuousField_le hEstimate hM hB hHolder
    (hRep n) (hRep m)
  calc
    _ ≤ K * negHolderNorm (-κ) (uSeq n - uSeq m) := hbound
    _ ≤ K * (negHolderNorm (-κ) (uSeq n - u) + negHolderNorm (-κ) (uSeq m - u)) := by
      apply mul_le_mul' le_rfl
      rw [negHolderNorm_sub_comm (uSeq m) u]
      exact negHolderNorm_sub_triangle hα (hd n) (hd m) hu
    _ = K * negHolderNorm (-κ) (uSeq n - u) + K * negHolderNorm (-κ) (uSeq m - u) :=
      mul_add _ _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add (hN n hn) (hN m hm)
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hHalf.le hHalf.le, add_halves]

/-- Joint convergence follows from uniform Hölder multiplier bounds and
uniform convergence of the operator fields. The fixed multiplier limit may
be computed using any continuous approximation of the same input. -/
theorem tendsto_negHolderNorm_mulContinuousField_of_approximation_filter
    {κ : ℝ} {β : ℝ≥0} (hκ : 0 < κ) (hκβ : κ < β) (hβ : (β : ℝ) < 1)
    {ι : Type*} {l : Filter ι}
    (M₀ : C(Torus2, E →L[ℝ] F)) (M : ι → C(Torus2, E →L[ℝ] F))
    (hM : Tendsto M l (𝓝 M₀)) {B : ℝ} {L : ℝ≥0}
    (hMBound : ∀ᶠ n in l, (∀ x, ‖M n x‖ ≤ B) ∧ HolderWith L β (M n))
    (f : ℕ → C(Torus2, E)) (g : ι → C(Torus2, E))
    (uSeq : ℕ → TestDual E) (wSeq : ι → TestDual E)
    {u : TestDual E} {v : TestDual F} (hu : IsDistribution u) (hv : IsDistribution v)
    (hRepF : ∀ n, IsRepresentedBy (uSeq n) (f n))
    (hRepG : ∀ n, IsRepresentedBy (wSeq n) (g n))
    (hF : Tendsto (fun n => negHolderNorm (-κ) (uSeq n - u)) atTop (𝓝 0))
    (hG : Tendsto (fun n => negHolderNorm (-κ) (wSeq n - u)) l (𝓝 0))
    (hV : Tendsto (fun n => negHolderNorm (-κ)
      (continuousFieldDual (mulContinuousField M₀ M₀.continuous (f n)) - v)) atTop (𝓝 0)) :
    Tendsto (fun n => negHolderNorm (-κ)
      (continuousFieldDual (mulContinuousField (M n) (M n).continuous (g n)) - v))
      l (𝓝 0) := by
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  have hdF (n : ℕ) : IsDistribution (uSeq n) :=
    (hRepF n).isDistribution (integrable_of_continuous_torus (f n).continuous)
  have hdG (n : ι) : IsDistribution (wSeq n) :=
    (hRepG n).isDistribution (integrable_of_continuous_torus (g n).continuous)
  obtain ⟨C, _, hEstimate⟩ := exists_negHolderNorm_holderMultiplier_le
    (E := E) (F := F) hκ hκβ hβ
  let K := ENNReal.ofReal (C * (B + L))
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hF' : Tendsto (fun n => K * negHolderNorm (-κ) (uSeq n - u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hF (Or.inr hK)
  have hG' : Tendsto (fun n => K * negHolderNorm (-κ) (wSeq n - u)) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hG (Or.inr hK)
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ, _, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hδpos : 0 < δ := ENNReal.ofReal_pos.mp hδ
  have hQuarter : 0 < ENNReal.ofReal (δ / 4) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨j, hjF, hjV⟩ := ((ENNReal.tendsto_nhds_zero.mp hF' _ hQuarter).and
    (ENNReal.tendsto_nhds_zero.mp hV _ hQuarter)).exists
  let A₀ := mulContinuousField M₀ M₀.continuous (f j)
  let A (n : ι) := mulContinuousField (M n) (M n).continuous (f j)
  have hA : Tendsto A l (𝓝 A₀) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hNorm (n : ι) : ‖A n - A₀‖ ≤ ‖M n - M₀‖ * ‖f j‖ := by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
      change ‖(M n x - M₀ x) (f j x)‖ ≤ ‖M n - M₀‖ * ‖f j‖
      exact ((M n x - M₀ x).le_opNorm _).trans
        (mul_le_mul ((M n - M₀).norm_coe_le_norm x) ((f j).norm_coe_le_norm x)
          (norm_nonneg _) (norm_nonneg _))
    have hNormM := (tendsto_iff_norm_sub_tendsto_zero.mp hM).mul_const ‖f j‖
    rw [zero_mul] at hNormM
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hNormM
      (fun _ => norm_nonneg _) hNorm
  have hA' := tendsto_negHolderNorm_sub_of_isRepresentedBy hα hA
    (fun n => isRepresentedBy_continuousFieldDual (A n)) (isRepresentedBy_continuousFieldDual A₀)
  filter_upwards [hMBound, ENNReal.tendsto_nhds_zero.mp hG' _ hQuarter,
    ENNReal.tendsto_nhds_zero.mp hA' _ hQuarter] with n hn hGn hAn
  let Vn := continuousFieldDual (mulContinuousField (M n) (M n).continuous (g n))
  let Wn := continuousFieldDual (A n)
  let W₀ := continuousFieldDual A₀
  have hProduct := negHolderNorm_sub_mulContinuousField_le hEstimate (M n).continuous
    hn.1 hn.2 (hRepG n) (hRepF j)
  have hInput : negHolderNorm (-κ) (wSeq n - uSeq j) ≤
      negHolderNorm (-κ) (wSeq n - u) + negHolderNorm (-κ) (uSeq j - u) := by
    rw [negHolderNorm_sub_comm (uSeq j) u]
    exact negHolderNorm_sub_triangle hα (hdG n) (hdF j) hu
  have hdVn : IsDistribution Vn := isDistribution_continuousFieldDual _
  have hdWn : IsDistribution Wn := isDistribution_continuousFieldDual _
  have hdW₀ : IsDistribution W₀ := isDistribution_continuousFieldDual _
  have hStep : negHolderNorm (-κ) (Vn - Wn) ≤
      ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) :=
    hProduct.trans <| (mul_le_mul' le_rfl hInput).trans <| by
      rw [mul_add]
      exact add_le_add hGn hjF
  calc
    negHolderNorm (-κ) (Vn - v)
      ≤ negHolderNorm (-κ) (Vn - Wn) + negHolderNorm (-κ) (Wn - v) :=
        negHolderNorm_sub_triangle hα hdVn hv hdWn
    _ ≤ negHolderNorm (-κ) (Vn - Wn) +
        (negHolderNorm (-κ) (Wn - W₀) + negHolderNorm (-κ) (W₀ - v)) :=
        add_le_add le_rfl (negHolderNorm_sub_triangle hα hdWn hv hdW₀)
    _ ≤ (ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4)) +
        (ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4)) :=
        add_le_add hStep (add_le_add hAn hjV)
    _ = ENNReal.ofReal δ := by
      have hnonneg : 0 ≤ δ / 4 := by positivity
      rw [← ENNReal.ofReal_add hnonneg hnonneg,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ ε := hδε.le

/-- Sequential form of continuity of bounded, converging Hölder multipliers
on continuous approximations to a little negative Hölder datum. -/
theorem tendsto_negHolderNorm_mulContinuousField_of_approximation
    {κ : ℝ} {β : ℝ≥0} (hκ : 0 < κ) (hκβ : κ < β) (hβ : (β : ℝ) < 1)
    (M₀ : C(Torus2, E →L[ℝ] F)) (M : ℕ → C(Torus2, E →L[ℝ] F))
    (hM : Tendsto M atTop (𝓝 M₀)) {B : ℝ} {L : ℝ≥0}
    (hMBound : ∀ᶠ n in atTop, (∀ x, ‖M n x‖ ≤ B) ∧ HolderWith L β (M n))
    (f g : ℕ → C(Torus2, E)) (uSeq wSeq : ℕ → TestDual E)
    {u : TestDual E} {v : TestDual F} (hu : IsDistribution u) (hv : IsDistribution v)
    (hRepF : ∀ n, IsRepresentedBy (uSeq n) (f n))
    (hRepG : ∀ n, IsRepresentedBy (wSeq n) (g n))
    (hF : Tendsto (fun n => negHolderNorm (-κ) (uSeq n - u)) atTop (𝓝 0))
    (hG : Tendsto (fun n => negHolderNorm (-κ) (wSeq n - u)) atTop (𝓝 0))
    (hV : Tendsto (fun n => negHolderNorm (-κ)
      (continuousFieldDual (mulContinuousField M₀ M₀.continuous (f n)) - v)) atTop (𝓝 0)) :
    Tendsto (fun n => negHolderNorm (-κ)
      (continuousFieldDual (mulContinuousField (M n) (M n).continuous (g n)) - v))
      atTop (𝓝 0) :=
  tendsto_negHolderNorm_mulContinuousField_of_approximation_filter hκ hκβ hβ M₀ M hM hMBound
    f g uSeq wSeq hu hv hRepF hRepG hF hG hV

end YangMillsGlobal

end
