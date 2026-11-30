/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.AdmissibleTimeScale
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit
import YangMillsGlobal.YMFlow.RoughBackgroundNormalizedForce
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothMild
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar recurrence for the weighted rough-background jet maximum

Internal estimate for `eq:YMHFrough-continuity-estimate` in `Yang-Mills_Global.tex`,
L6430–6433. The linear term uses the three weighted bounds on the actual propagation.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem runningMax_recursion {T K L p : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hp : 0 ≤ p) (N : Icc (0 : ℝ) T → ℝ) (X : C(Icc (0 : ℝ) T, ℝ))
    (hX₀ : X ⟨0, le_rfl, hT⟩ = 0) (hXpos : ∀ t, 0 ≤ X t)
    (hXle : ∀ (t : Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
      N ⟨s, hs.1, hs.2.trans t.2.2⟩ ≤ X t)
    (hXmin : ∀ (t : Icc (0 : ℝ) T) {M : ℝ}, 0 ≤ M →
      (∀ (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)), N ⟨s, hs.1, hs.2.trans t.2.2⟩ ≤ M) → X t ≤ M)
    (hN : ∀ s : Icc (0 : ℝ) T, 0 < (s : ℝ) →
      N s ≤ K + L * (X s ^ 2 * (s : ℝ) ^ p + X s ^ 3 * ((s : ℝ) ^ p) ^ 2)) :
    ∀ t : Icc (0 : ℝ) T,
      X t ≤ K + L * (X t ^ 2 * (t : ℝ) ^ p + X t ^ 3 * ((t : ℝ) ^ p) ^ 2) := by
  intro t
  have hR : 0 ≤ K + L * (X t ^ 2 * (t : ℝ) ^ p + X t ^ 3 * ((t : ℝ) ^ p) ^ 2) :=
    add_nonneg hK (mul_nonneg hL (add_nonneg
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg t.2.1 p))
      (mul_nonneg (pow_nonneg (hXpos t) 3) (sq_nonneg _))))
  refine hXmin t hR fun s hs => ?_
  rcases hs.1.eq_or_lt with h0 | hpos
  · have hz : (⟨s, hs.1, hs.2.trans t.2.2⟩ : Icc (0 : ℝ) T) = ⟨0, le_rfl, hT⟩ :=
      Subtype.ext h0.symm
    have h := hXle ⟨0, le_rfl, hT⟩ 0 ⟨le_rfl, le_rfl⟩
    rw [hX₀] at h
    rw [hz]
    exact h.trans hR
  · set z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩ with hzdef
    have hXz : X z ≤ X t := hXmin z (hXpos t) fun u hu => hXle t u ⟨hu.1, hu.2.trans hs.2⟩
    have hsp : s ^ p ≤ (t : ℝ) ^ p := Real.rpow_le_rpow hs.1 hs.2 hp
    have hs0 : 0 ≤ s ^ p := Real.rpow_nonneg hs.1 p
    have e1 : X z ^ 2 * s ^ p ≤ X t ^ 2 * (t : ℝ) ^ p :=
      mul_le_mul (pow_le_pow_left₀ (hXpos z) hXz 2) hsp hs0 (sq_nonneg _)
    have e2 : X z ^ 3 * (s ^ p) ^ 2 ≤ X t ^ 3 * ((t : ℝ) ^ p) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (hXpos z) hXz 3) (pow_le_pow_left₀ hs0 hsp 2)
        (sq_nonneg _) (pow_nonneg (hXpos t) 3)
    exact (hN z hpos).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add e1 e2) hL))

private theorem norm_triple_le {α β γ : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ] {a : α} {b : β} {c : γ} {R : ℝ}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hc : ‖c‖ ≤ R) : ‖(a, b, c)‖ ≤ R := by
  simp only [Prod.norm_def, max_le_iff]
  exact ⟨ha, hb, hc⟩

private theorem rpow_half_sq {t : ℝ} (ht : 0 ≤ t) (κ : ℝ) :
    (t ^ ((1 - κ) / 2)) ^ 2 = t ^ (1 - κ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1
  push_cast
  ring

private theorem jet_norm_triple_le (S : YMHSetting n 𝔤 V) {κ s K R : ℝ} (hs : 0 < s)
    (hK : 0 ≤ K) (hR : 0 ≤ R) {Bs : Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ 1 (Bs ∘ torusProj)) {u v : Torus2 → OneFormVal 𝔤}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (hv : ContDiff ℝ 2 (v ∘ torusProj))
    (A : C(Torus2, OneFormVal 𝔤)) (D : C(Torus2, OneFormVal (OneFormVal 𝔤)))
    (H : C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤))))
    (hA : ∀ x, A x = s ^ (κ / 2) • u x)
    (hD : ∀ x i j, D x i j = s ^ ((1 + κ) / 2) • covD S.bracket Bs j (fun y => u y i) x)
    (hH : ∀ x i j k, H x i j k =
      s ^ (1 + κ / 2) • covariantHessianOneForm S.bracket Bs u x i j k)
    (hvA : ∀ x, s ^ (κ / 2) * ‖v x‖ ≤ K)
    (hvD : ∀ x, s ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket Bs v x‖ ≤ K)
    (hvH : ∀ x, s ^ (1 + κ / 2) * ‖covariantHessianOneForm S.bracket Bs v x‖ ≤ K)
    (hrA : ∀ x, s ^ (κ / 2) * ‖u x - v x‖ ≤ R)
    (hrD : ∀ x, s ^ ((1 + κ) / 2) *
      ‖covariantGradientOneForm S.bracket Bs (fun y => u y - v y) x‖ ≤ R)
    (hrH : ∀ x, s ^ (κ / 2) * (s *
      ‖covariantHessianOneForm S.bracket Bs (fun y => u y - v y) x‖) ≤ R) :
    ‖(A, D, H)‖ ≤ K + R := by
  have hKR : 0 ≤ K + R := add_nonneg hK hR
  have hw0 : 0 ≤ s ^ (κ / 2) := Real.rpow_nonneg hs.le _
  have hw1 : 0 ≤ s ^ ((1 + κ) / 2) := Real.rpow_nonneg hs.le _
  have hw2 : 0 ≤ s ^ (1 + κ / 2) := Real.rpow_nonneg hs.le _
  have hu1 : ContDiff ℝ 1 (u ∘ torusProj) := hu.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 (v ∘ torusProj) := hv.of_le (by norm_num)
  refine norm_triple_le ?_ ?_ ?_
  · refine (ContinuousMap.norm_le A hKR).2 fun x => ?_
    rw [hA x, norm_smul, Real.norm_of_nonneg hw0]
    calc s ^ (κ / 2) * ‖u x‖ ≤ s ^ (κ / 2) * (‖v x‖ + ‖u x - v x‖) :=
          mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' _ _) hw0
      _ = s ^ (κ / 2) * ‖v x‖ + s ^ (κ / 2) * ‖u x - v x‖ := mul_add _ _ _
      _ ≤ K + R := add_le_add (hvA x) (hrA x)
  · refine (ContinuousMap.norm_le D hKR).2 fun x => ?_
    have hDx : D x = s ^ ((1 + κ) / 2) • covariantGradientOneForm S.bracket Bs u x := by
      apply PiLp.ext
      intro i
      apply PiLp.ext
      intro j
      rw [hD x i j]
      rfl
    have hsub := covariantGradientOneForm_sub_of_contDiff S.bracket Bs hu1 hv1 x
    have hsplit : covariantGradientOneForm S.bracket Bs u x =
        covariantGradientOneForm S.bracket Bs v x +
          covariantGradientOneForm S.bracket Bs (fun y => u y - v y) x := by
      rw [hsub]
      abel
    rw [hDx, norm_smul, Real.norm_of_nonneg hw1, hsplit]
    calc s ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket Bs v x +
          covariantGradientOneForm S.bracket Bs (fun y => u y - v y) x‖
        ≤ s ^ ((1 + κ) / 2) * (‖covariantGradientOneForm S.bracket Bs v x‖ +
          ‖covariantGradientOneForm S.bracket Bs (fun y => u y - v y) x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hw1
      _ = s ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket Bs v x‖ +
          s ^ ((1 + κ) / 2) *
            ‖covariantGradientOneForm S.bracket Bs (fun y => u y - v y) x‖ := mul_add _ _ _
      _ ≤ K + R := add_le_add (hvD x) (hrD x)
  · refine (ContinuousMap.norm_le H hKR).2 fun x => ?_
    have hHx : H x = s ^ (1 + κ / 2) • covariantHessianOneForm S.bracket Bs u x := by
      apply PiLp.ext
      intro i
      apply PiLp.ext
      intro j
      apply PiLp.ext
      intro k
      rw [hH x i j k]
      rfl
    have hsub := covariantHessianOneForm_sub_of_contDiff S.bracket hB hu hv x
    have hsplit : covariantHessianOneForm S.bracket Bs u x =
        covariantHessianOneForm S.bracket Bs v x +
          covariantHessianOneForm S.bracket Bs (fun y => u y - v y) x := by
      rw [hsub]
      abel
    rw [hHx, norm_smul, Real.norm_of_nonneg hw2, hsplit]
    calc s ^ (1 + κ / 2) * ‖covariantHessianOneForm S.bracket Bs v x +
          covariantHessianOneForm S.bracket Bs (fun y => u y - v y) x‖
        ≤ s ^ (1 + κ / 2) * (‖covariantHessianOneForm S.bracket Bs v x‖ +
          ‖covariantHessianOneForm S.bracket Bs (fun y => u y - v y) x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hw2
      _ = s ^ (1 + κ / 2) * ‖covariantHessianOneForm S.bracket Bs v x‖ +
          s ^ (κ / 2) * (s *
            ‖covariantHessianOneForm S.bracket Bs (fun y => u y - v y) x‖) := by
          rw [mul_add, Real.rpow_add hs, Real.rpow_one]
          ring
      _ ≤ K + R := add_le_add (hvH x) (hrH x)

/-- The weighted jet maximum and all three pointwise remainder bounds use the same
quadratic-cubic expression on the constructed slab. -/
theorem runningJet_recurrence_and_remainder (S : YMHSetting n 𝔤 V)
    {κ C K Kv C₁ C₂ C₀ T₀ : ℝ} {u₀ : TestDual (OneFormVal 𝔤)}
    (hκ' : κ < 1 / 2) (hC : 0 ≤ C) (hK : 0 ≤ K) (hKv : 0 ≤ Kv) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    {v : ℝ → Torus2 → OneFormVal 𝔤} (hv : IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v)
    (T : Ioc (0 : ℝ) T₀) (u : ℝ → C(Torus2, OneFormVal 𝔤))
    (A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)))
    (D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤))))
    (H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))))
    (X : C(Icc (0 : ℝ) T, ℝ))
    (hX₀ : X ⟨0, le_rfl, T.2.1.le⟩ = 0) (hXpos : ∀ t, 0 ≤ X t)
    (hXle : ∀ (t : Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
      let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
      ‖(A z, D z, H z)‖ ≤ X t)
    (hXmin : ∀ (t : Icc (0 : ℝ) T) {M : ℝ}, 0 ≤ M →
      (∀ (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
        let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
        ‖(A z, D z, H z)‖ ≤ M) → X t ≤ M)
    (hJets : ∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
      A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
      (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
        covD S.bracket (B s) j (fun y => u s y i) x) ∧
      ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
        covariantHessianOneForm S.bracket (B s) (u s) x i j k)
    (hReg : ∀ t ∈ Ioc 0 (T : ℝ), ContDiff ℝ 2 (u t ∘ torusProj))
    (hvA : ∀ t ∈ Ioc 0 (T : ℝ), ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ Kv)
    (hvD : ∀ t ∈ Ioc 0 (T : ℝ), ∀ x, t ^ ((1 + κ) / 2) *
      ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤ Kv)
    (hvH : ∀ t ∈ Ioc 0 (T : ℝ), ∀ x, t ^ (1 + κ / 2) *
      ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤ Kv)
    (hFin : ∀ (t : ℝ) (ht : t ∈ Ioc 0 (T : ℝ)) (x : Torus2),
      t ^ (κ / 2) * ‖u t x - v t x‖ ≤
        K * curvatureHeatGradientFactor S S.bracket B 0 t *
          (X ⟨t, ht.1.le, ht.2⟩ ^ 2 * t ^ ((1 - κ) / 2) +
            X ⟨t, ht.1.le, ht.2⟩ ^ 3 * t ^ (1 - κ)) ∧
      t ^ ((1 + κ) / 2) *
          ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤
        K * curvatureHeatGradientFactor S S.bracket B 0 t *
          (X ⟨t, ht.1.le, ht.2⟩ ^ 2 * t ^ ((1 - κ) / 2) +
            X ⟨t, ht.1.le, ht.2⟩ ^ 3 * t ^ (1 - κ)) ∧
      t ^ (κ / 2) * (t * ‖covariantHessianOneForm S.bracket (B t)
          (fun y => u t y - v t y) x‖) ≤
        roughRemainderHessianFactor S B C₁ C₂ t *
          (C * (X ⟨t, ht.1.le, ht.2⟩ ^ 2 * t ^ ((1 - κ) / 2) +
            X ⟨t, ht.1.le, ht.2⟩ ^ 3 * t ^ (1 - κ)))) :
    let loss := (K * max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖) +
      C * (C₁ + 768 * C₂ + 792) * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2) *
        (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal
    (∀ t : Icc (0 : ℝ) T,
      X t ≤ Kv + loss * (X t ^ 2 * (t : ℝ) ^ ((1 - κ) / 2) +
        X t ^ 3 * ((t : ℝ) ^ ((1 - κ) / 2)) ^ 2)) ∧
    ∀ t : Icc (0 : ℝ) T, 0 < (t : ℝ) → ∀ x : Torus2,
      let R := loss * (X t ^ 2 * (t : ℝ) ^ ((1 - κ) / 2) +
        X t ^ 3 * ((t : ℝ) ^ ((1 - κ) / 2)) ^ 2)
      (t : ℝ) ^ (κ / 2) * ‖u t x - v t x‖ ≤ R ∧
      (t : ℝ) ^ ((1 + κ) / 2) *
        ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤ R ∧
      (t : ℝ) ^ (κ / 2) * ((t : ℝ) *
        ‖covariantHessianOneForm S.bracket (B t) (fun y => u t y - v t y) x‖) ≤ R := by
  have hBT : IsYMFlowOn S (Icc 0 (T : ℝ)) B :=
    ⟨hB.1.mono (Set.prod_mono (Icc_subset_Icc_right T.2.2) Subset.rfl),
      fun s hs => hB.2 s (interior_mono (Icc_subset_Icc_right T.2.2) hs)⟩
  set M := max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖) with hMdef
  set Mt := (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal with hMt
  set K₀ := C₁ + 768 * C₂ + 792 with hK₀def
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hMt0 : 0 ≤ Mt := ENNReal.toReal_nonneg
  have hK₀ : 0 ≤ K₀ := by positivity
  have hLA : K * (M * Mt) ≤ (K * M + C * K₀ * M ^ 2) * Mt := by
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC hK₀) (sq_nonneg M)) hMt0]
  have hLH : K₀ * M ^ 2 * Mt * C ≤ (K * M + C * K₀ * M ^ 2) * Mt := by
    nlinarith [mul_nonneg (mul_nonneg hK hM0) hMt0]
  have hL : 0 ≤ (K * M + C * K₀ * M ^ 2) * Mt := by positivity
  have hPnn (z : Icc (0 : ℝ) T) :
      0 ≤ X z ^ 2 * (z : ℝ) ^ ((1 - κ) / 2) + X z ^ 3 * ((z : ℝ) ^ ((1 - κ) / 2)) ^ 2 :=
    add_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg z.2.1 _))
      (mul_nonneg (pow_nonneg (hXpos z) 3) (sq_nonneg _))
  have hpt : ∀ z : Icc (0 : ℝ) T, 0 < (z : ℝ) → ∀ x : Torus2,
      let R := (K * M + C * K₀ * M ^ 2) * Mt *
        (X z ^ 2 * (z : ℝ) ^ ((1 - κ) / 2) + X z ^ 3 * ((z : ℝ) ^ ((1 - κ) / 2)) ^ 2)
      (z : ℝ) ^ (κ / 2) * ‖u z x - v z x‖ ≤ R ∧
      (z : ℝ) ^ ((1 + κ) / 2) *
        ‖covariantGradientOneForm S.bracket (B z) (fun y => u z y - v z y) x‖ ≤ R ∧
      (z : ℝ) ^ (κ / 2) * ((z : ℝ) *
        ‖covariantHessianOneForm S.bracket (B z) (fun y => u z y - v z y) x‖) ≤ R := by
    intro z hz x
    have ht : (z : ℝ) ∈ Ioc 0 (T : ℝ) := ⟨hz, z.2.2⟩
    have hq : ((z : ℝ) ^ ((1 - κ) / 2)) ^ 2 = (z : ℝ) ^ (1 - κ) := rpow_half_sq z.2.1 κ
    have hP := hPnn z
    have hHf : curvatureHeatGradientFactor S S.bracket B 0 (z : ℝ) ≤ M * Mt :=
      curvatureHeatGradientFactor_le_gronwallPertLoss_toReal S T.2.1 hBT hz z.2.2 hC₀
    have hRf : roughRemainderHessianFactor S B C₁ C₂ (z : ℝ) ≤ K₀ * M ^ 2 * Mt :=
      roughRemainderHessianFactor_le_gronwallPertLoss_toReal S T.2.1 hBT hC₁ hC₂ hz z.2.2 hC₀
    have hrem := hFin (z : ℝ) ht x
    rw [← hq] at hrem
    refine ⟨?_, ?_, ?_⟩
    · exact (hrem.1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hHf hK) hP)).trans (mul_le_mul_of_nonneg_right hLA hP)
    · exact (hrem.2.1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hHf hK) hP)).trans (mul_le_mul_of_nonneg_right hLA hP)
    · exact (hrem.2.2.trans (by
        calc _ ≤ (K₀ * M ^ 2 * Mt) * (C * _) :=
              mul_le_mul_of_nonneg_right hRf (mul_nonneg hC hP)
          _ = (K₀ * M ^ 2 * Mt * C) * _ := by ring)).trans (mul_le_mul_of_nonneg_right hLH hP)
  refine ⟨runningMax_recursion (T := (T : ℝ)) (p := (1 - κ) / 2) T.2.1.le hKv hL
    (by linarith) (fun z => ‖(A z, D z, H z)‖) X hX₀ hXpos hXle hXmin ?_, hpt⟩
  intro z hz
  have ht : (z : ℝ) ∈ Ioc 0 (T : ℝ) := ⟨hz, z.2.2⟩
  have htT₀ : (z : ℝ) ∈ Ioc 0 T₀ := ⟨hz, z.2.2.trans T.2.2⟩
  have hvm : ContDiff ℝ 2 (v z ∘ torusProj) :=
    (contDiff_torusLift_slice hv.1.1 htT₀).of_le (by norm_num)
  have hB1 : ContDiff ℝ 1 (B z ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 (⟨hz.le, z.2.2.trans T.2.2⟩ : (z : ℝ) ∈ Icc 0 T₀)).of_le
      (by simp)
  exact jet_norm_triple_le S hz hKv (mul_nonneg hL (hPnn z)) hB1 (hReg z ht) hvm (A z) (D z)
    (H z) (fun x => (hJets z hz x).1) (fun x i j => (hJets z hz x).2.1 i j)
    (fun x i j k => (hJets z hz x).2.2 i j k) (hvA z ht) (hvD z ht) (hvH z ht)
    (fun x => (hpt z hz x).1) (fun x => (hpt z hz x).2.1) (fun x => (hpt z hz x).2.2)

private theorem running_first_exit {T K C M p : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hM : 1 ≤ M)
    (hK : 0 < K) (hp : 0 ≤ p) (hsmall : (C + 1) * M * T ^ p * K ≤ 1 / 10000)
    (X : C(Icc (0 : ℝ) T, ℝ)) (hX₀ : X ⟨0, le_rfl, hT.le⟩ = 0) (hXpos : ∀ t, 0 ≤ X t)
    (hrec : ∀ t : Icc (0 : ℝ) T,
      X t ≤ K + C * M * (X t ^ 2 * (t : ℝ) ^ p + X t ^ 3 * ((t : ℝ) ^ p) ^ 2)) :
    ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T), X ⟨t, ht⟩ < 2 * K ∧
      C * M * (t ^ p * X ⟨t, ht⟩ ^ 2 + (t ^ p) ^ 2 * X ⟨t, ht⟩ ^ 3) ≤
        12 * (C * M) * t ^ p * K ^ 2 := by
  set z : ℝ → ℝ := Set.IccExtend hT.le X with hzdef
  have hzX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : z t = X ⟨t, ht⟩ :=
    Set.IccExtend_of_mem hT.le X ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have key := quadratic_cubic_bootstrap_on_Icc (C := C) (M := M) (K := K) (α := p) (T := T)
    hC hM hK hp hsmall (z := z) (X.continuous.Icc_extend' (h := hT.le)).continuousOn
    (by rw [hzX 0 h0, hX₀]; exact hK.le)
    (fun t ht => by rw [hzX t ht]; exact hXpos _)
    (fun t ht => by
      rw [hzX t ht]
      calc _ ≤ _ := hrec ⟨t, ht⟩
        _ = _ := by ring)
  intro t ht
  have := key t ht
  rw [hzX t ht] at this
  exact this

/-- Bootstrap the weighted covariant jets and remainder on a supplied flat mild trajectory. -/
theorem runningJet_firstExit_of_mild (S : YMHSetting n 𝔤 V) {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
    ∀ {T₀ : ℝ}, 0 < T₀ → T₀ ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
    ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T₀ B q →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {v : ℝ → Torus2 → OneFormVal 𝔤}, IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
    ∀ {C₀ Kv : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 0 < Kv →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ ((1 + κ) / 2) *
      ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (1 + κ / 2) *
      ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (Cstar + 1) * (gronwallPertLoss S C₀ T₀ B 2).toReal * T₀ ^ ((1 - κ) / 2) * Kv ≤ 1 / 10000 →
      ∀ (T : Ioc (0 : ℝ) T₀)
        (U : C(Icc (0 : ℝ) (T : ℝ), TorusJetFields (OneFormVal 𝔤)))
        (f : C(Icc (0 : ℝ) (T : ℝ), C(Torus2, OneFormVal 𝔤)))
        (J : Icc (0 : ℝ) (T : ℝ) → torusC1Submodule (OneFormVal 𝔤))
        (_hU₀ : U ⟨0, le_rfl, T.property.1.le⟩ = 0)
        (_hU : ∀ t : Icc (0 : ℝ) (T : ℝ), U t = roughJetWeight (κ / 2) t (J t))
        (_hMild : ∀ s : Ioc (0 : ℝ) (T : ℝ), ∀ x : Torus2,
          let z : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.property.1.le, s.property.2⟩
          ((s : ℝ) ^ (-(κ + 1 / 2)) • f z) x = backgroundFlatForcing S (B s) (J z).1.1 x ∧
          (J z).1.1 x = heatFlow s u₀ x +
            (roughFlatJetDuhamel T.property.1.le (κ + 1 / 2) f s).1.1 x),
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤), ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)),
      ∃ D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤))),
      ∃ H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))),
      ∃ X : C(Icc (0 : ℝ) T, ℝ),
        (∀ s : ℝ, u s = (J (projIcc 0 (T : ℝ) T.2.1.le s)).1.1) ∧
        X ⟨0, le_rfl, T.2.1.le⟩ = 0 ∧ (∀ t, 0 ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
          let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
          ‖(A z, D z, H z)‖ ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) {M : ℝ}, 0 ≤ M →
          (∀ (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
            let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
            ‖(A z, D z, H z)‖ ≤ M) → X t ≤ M) ∧
        (∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
          A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
          (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
            covD S.bracket (B s) j (fun y => u s y i) x) ∧
          ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
            covariantHessianOneForm S.bracket (B s) (u s) x i j k) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 (T : ℝ)) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), ∀ x : Torus2,
          let R := 12 * (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
            t ^ ((1 - κ) / 2) * Kv ^ 2
          t ^ (κ / 2) * ‖u t x - v t x‖ ≤ R ∧
          t ^ ((1 + κ) / 2) *
            ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤ R ∧
          t ^ (κ / 2) * (t *
            ‖covariantHessianOneForm S.bracket (B t) (fun y => u t y - v t y) x‖) ≤ R) ∧
        ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (T : ℝ)), X ⟨t, ht⟩ < 2 * Kv ∧
          (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
            (t ^ ((1 - κ) / 2) * X ⟨t, ht⟩ ^ 2 + (t ^ ((1 - κ) / 2)) ^ 2 * X ⟨t, ht⟩ ^ 3) ≤
              12 * (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
                t ^ ((1 - κ) / 2) * Kv ^ 2 := by
  obtain ⟨C, K, C₁, C₂, hC, hK, hC₁, hC₂, hJet⟩ :=
    exists_backgroundDeturck_roughRemainder_runningJetBounds_of_mild_uniform S hκ hκ'
  let Cstar := K * max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖) +
    C * (C₁ + 768 * C₂ + 792) * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2
  have hCs : 0 ≤ Cstar := by dsimp [Cstar]; positivity
  refine ⟨Cstar, hCs, ?_⟩
  intro T₀ hT₀ hT₁ B hB q hq u₀ hu₀ v hv C₀ Kv hC₀ hKv hvA hvD hvH hsmall T U f J hU₀ hU hMild
  obtain ⟨u, W, G, JG, A, D, H, X, hu, hX₀, hXpos, hXle, hXmin, hJets, hW, hW₀, hGc, hGi, hJG,
    hG, hMc, hReg, hFin⟩ := hJet hT₀ hT₁ hB hq hu₀ hv T U f J hU₀ hU hMild
  have hBT : IsYMFlowOn S (Icc 0 (T : ℝ)) B :=
    ⟨hB.1.mono (Set.prod_mono (Icc_subset_Icc_right T.2.2) Subset.rfl),
      fun s hs => hB.2 s (interior_mono (Icc_subset_Icc_right T.2.2) hs)⟩
  have hC₀nn : 0 ≤ C₀ := le_trans (by positivity) hC₀
  have hOne : 1 ≤ gronwallPertLoss S C₀ (T : ℝ) B 2 :=
    (one_le_gronwallFactor hC₀nn (fun t => curvature S (B t)) 0 (T : ℝ)).trans
      (gronwallFactor_le_gronwallPertLoss S C₀ (T : ℝ) B 2)
  have hMono : gronwallPertLoss S C₀ (T : ℝ) B 2 ≤ gronwallPertLoss S C₀ T₀ B 2 := by
    unfold gronwallPertLoss
    exact mul_le_mul'
      (gronwallFactor_mono_interval hC₀nn (fun t => curvature S (B t)) le_rfl T.2.2)
      (pow_le_pow_left' (add_le_add le_rfl
        (curvNorm_mono_interval S B (fun t => curvature S (B t)) le_rfl T.2.2 2)) 2)
  have hsubT : ∀ t ∈ Ioc 0 (T : ℝ), t ∈ Ioc 0 T₀ := fun t ht => ⟨ht.1, ht.2.trans T.2.2⟩
  have hrr := runningJet_recurrence_and_remainder S (u₀ := u₀) (C₀ := C₀) hκ' hC hK hKv.le
    hC₁.le hC₂.le hC₀ hB hv T u A D H X hX₀ hXpos hXle hXmin hJets
    (fun t ht => (hReg t ht).2.1) (fun t ht => hvA t (hsubT t ht))
    (fun t ht => hvD t (hsubT t ht)) (fun t ht => hvH t (hsubT t ht)) hFin
  have hrec := hrr.1
  have hfinT := gronwallPertLoss_ne_top_of_isYMFlowOn (C₀ := C₀) S T.2.1 hBT
  have hfin₀ := gronwallPertLoss_ne_top_of_isYMFlowOn (C₀ := C₀) S hT₀ hB
  let Mt := (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal
  have hMt1 : 1 ≤ Mt := by
    simpa [Mt] using ENNReal.toReal_mono hfinT hOne
  have hMtle : Mt ≤ (gronwallPertLoss S C₀ T₀ B 2).toReal :=
    ENNReal.toReal_mono hfin₀ hMono
  have hp : 0 ≤ (1 - κ) / 2 := by linarith
  have hMt0 : 0 ≤ (gronwallPertLoss S C₀ T₀ B 2).toReal := ENNReal.toReal_nonneg
  have hsmallT : (Cstar + 1) * Mt * (T : ℝ) ^ ((1 - κ) / 2) * Kv ≤ 1 / 10000 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left hMtle (by linarith)) (Real.rpow_le_rpow T.2.1.le T.2.2 hp)
      (Real.rpow_nonneg T.2.1.le _) (mul_nonneg (by linarith) hMt0)) hKv.le) hsmall
  have hexit := running_first_exit T.2.1 hCs hMt1 hKv hp hsmallT X hX₀ hXpos hrec
  refine ⟨u, W, G, A, D, H, X, hu, hX₀, hXpos, hXle, hXmin, hJets, hW, hW₀, hGc, hGi, hG,
    fun t ht => hReg t ht, fun t ht x => ?_, hexit⟩
  have h1 := (hexit t ⟨ht.1.le, ht.2⟩).2
  have h2 := hrr.2 ⟨t, ht.1.le, ht.2⟩ ht.1 x
  have h1' : Cstar * Mt *
      (X ⟨t, ht.1.le, ht.2⟩ ^ 2 * t ^ ((1 - κ) / 2) +
        X ⟨t, ht.1.le, ht.2⟩ ^ 3 * (t ^ ((1 - κ) / 2)) ^ 2) ≤
      12 * (Cstar * Mt) * t ^ ((1 - κ) / 2) * Kv ^ 2 :=
    (le_of_eq (by ring)).trans h1
  exact ⟨h2.1.trans h1', h2.2.1.trans h1', h2.2.2.trans h1'⟩

/-- Under the order-two linear bound and the frozen short-time smallness condition,
the actual rough trajectory has a controlled running jet maximum on its constructed slab.
The threshold is normalized by the constant in the quadratic-cubic estimate. -/
theorem runningJet_firstExit_on_constructed_horizon (S : YMHSetting n 𝔤 V) {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
    ∀ {T₀ : ℝ}, 0 < T₀ → T₀ ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
    ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T₀ B q →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {v : ℝ → Torus2 → OneFormVal 𝔤}, IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
    ∀ {C₀ Kv : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 0 < Kv →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ ((1 + κ) / 2) *
      ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (1 + κ / 2) *
      ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (Cstar + 1) * (gronwallPertLoss S C₀ T₀ B 2).toReal * T₀ ^ ((1 - κ) / 2) * Kv ≤ 1 / 10000 →
      ∃ T : Ioc (0 : ℝ) T₀, ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤), ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)),
      ∃ D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤))),
      ∃ H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))),
      ∃ X : C(Icc (0 : ℝ) T, ℝ),
        X ⟨0, le_rfl, T.2.1.le⟩ = 0 ∧ (∀ t, 0 ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
          let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
          ‖(A z, D z, H z)‖ ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) {M : ℝ}, 0 ≤ M →
          (∀ (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
            let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
            ‖(A z, D z, H z)‖ ≤ M) → X t ≤ M) ∧
        (∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
          A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
          (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
            covD S.bracket (B s) j (fun y => u s y i) x) ∧
          ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
            covariantHessianOneForm S.bracket (B s) (u s) x i j k) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 (T : ℝ)) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), ∀ x : Torus2,
          let R := 12 * (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
            t ^ ((1 - κ) / 2) * Kv ^ 2
          t ^ (κ / 2) * ‖u t x - v t x‖ ≤ R ∧
          t ^ ((1 + κ) / 2) *
            ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤ R ∧
          t ^ (κ / 2) * (t *
            ‖covariantHessianOneForm S.bracket (B t) (fun y => u t y - v t y) x‖) ≤ R) ∧
        ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (T : ℝ)), X ⟨t, ht⟩ < 2 * Kv ∧
          (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
            (t ^ ((1 - κ) / 2) * X ⟨t, ht⟩ ^ 2 + (t ^ ((1 - κ) / 2)) ^ 2 * X ⟨t, ht⟩ ^ 3) ≤
              12 * (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
                t ^ ((1 - κ) / 2) * Kv ^ 2 := by
  obtain ⟨Cstar, hCs, hExit⟩ := runningJet_firstExit_of_mild S hκ hκ'
  refine ⟨Cstar, hCs, ?_⟩
  intro T₀ hT₀ hT₁ B hB q hq u₀ hu₀ v hv C₀ Kv hC₀ hKv hvA hvD hvH hsmall
  obtain ⟨T, U, f, J, _W, hU₀, hU, hMild, _⟩ :=
    exists_backgroundDeturck_roughMild S hκ hκ' hT₀ hT₁ hB hu₀
  obtain ⟨u, W, G, A, D, H, X, _, h⟩ :=
    hExit hT₀ hT₁ hB hq hu₀ hv hC₀ hKv hvA hvD hvH hsmall T U f J hU₀ hU hMild
  exact ⟨T, u, W, G, A, D, H, X, h⟩

/-- Tail bound for the flat first jet of an actual running-jet history: on `[a, T]` the
weighted covariant jets (`A`, `D`) controlled by `X < 2 * Kv` bound `‖J t‖` uniformly. -/
private theorem runningJet_tailJetNorm_le (S : YMHSetting n 𝔤 V) {κ Kv a T A₀ : ℝ}
    (hκ : 0 ≤ κ) (hKv : 0 < Kv) (ha : 0 < a) (hT : 0 < T) (hA₀ : 0 ≤ A₀)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x i, ‖B t x i‖ ≤ A₀)
    (J : Icc (0 : ℝ) T → torusC1Submodule (OneFormVal 𝔤))
    {u : ℝ → C(Torus2, OneFormVal 𝔤)}
    {A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤))}
    {D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤)))}
    {H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤))))}
    {X : C(Icc (0 : ℝ) T, ℝ)}
    (hu : ∀ s : ℝ, u s = (J (projIcc 0 T hT.le s)).1.1)
    (hXle : ∀ (t : Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
      let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
      ‖(A z, D z, H z)‖ ≤ X t)
    (hJets : ∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
      A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
      (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
        covD S.bracket (B s) j (fun y => u s y i) x) ∧
      ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
        covariantHessianOneForm S.bracket (B s) (u s) x i j k)
    (hReg : ∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 2 (u t ∘ torusProj))
    (hXlt : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T), X ⟨t, ht⟩ < 2 * Kv) :
    ∀ (t : ℝ) (hat : a ≤ t) (htT : t ≤ T),
      ‖J ⟨t, (ha.trans_le hat).le, htT⟩‖ ≤
        2 * (2 * Kv / a ^ (κ / 2) + 2 * (2 * Kv / a ^ ((1 + κ) / 2) +
          ‖S.bracket.toContinuousBilinearMap‖ * A₀ * (2 * Kv / a ^ (κ / 2)))) := by
  intro t hat htT
  have ht0 : 0 < t := ha.trans_le hat
  have htI : t ∈ Icc (0 : ℝ) T := ⟨ht0.le, htT⟩
  have htO : t ∈ Ioc (0 : ℝ) T := ⟨ht0, htT⟩
  let z : Icc (0 : ℝ) T := ⟨t, ht0.le, htT⟩
  -- sup-norm of the triple
  have hX : ‖(A z, D z, H z)‖ ≤ 2 * Kv :=
    (hXle z t ⟨ht0.le, le_rfl⟩).trans (hXlt t htI).le
  have hAz : ‖A z‖ ≤ 2 * Kv := (norm_fst_le _).trans hX
  have hDz : ‖D z‖ ≤ 2 * Kv :=
    ((norm_fst_le (D z, H z)).trans (norm_snd_le (A z, D z, H z))).trans hX
  have hJz := hJets z ht0
  have hpow : 0 ≤ t ^ (κ / 2) := Real.rpow_nonneg ht0.le _
  have hpow' : 0 ≤ t ^ ((1 + κ) / 2) := Real.rpow_nonneg ht0.le _
  have hv : ∀ x, t ^ (κ / 2) * ‖u t x‖ ≤ 2 * Kv := fun x => by
    have h1 : ‖A z x‖ ≤ 2 * Kv := ((A z).norm_coe_le_norm x).trans hAz
    rw [(hJz x).1, norm_smul, Real.norm_of_nonneg hpow] at h1
    exact h1
  have hg : ∀ x i j, t ^ ((1 + κ) / 2) *
      ‖covD S.bracket (B t) j (fun y => u t y i) x‖ ≤ 2 * Kv := fun x i j => by
    have h1 : ‖D z x i j‖ ≤ 2 * Kv :=
      ((PiLp.norm_apply_le (D z x i) j).trans ((PiLp.norm_apply_le (D z x) i).trans
        (((D z).norm_coe_le_norm x).trans hDz)))
    rw [(hJz x).2.1 i j, norm_smul, Real.norm_of_nonneg hpow'] at h1
    exact h1
  have hC1 : ContDiff ℝ 1 (u t ∘ torusProj) := (hReg t htO).of_le (by norm_num)
  have hJeq : J z = torusFirstJet (u t) hC1 := by
    apply torusC1_ext_value
    intro x
    change (J z).1.1 x = u t x
    rw [hu t, projIcc_of_mem hT.le htI]
  rw [hJeq]
  exact norm_torusFirstJet_le_of_weighted_covD S ha hat hκ (by positivity) hA₀ hC1
    (hB t htI) hv hg

private theorem reach_horizon_of_uniform_extension {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    {P : ℝ → Prop} (hStart : P a)
    (hStep : ∀ t ∈ Icc a b, P t → ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → t + ε ≤ b → P (t + ε)) :
    P b := by
  let r (k : ℕ) := min b (a + (k : ℝ) * δ)
  have hr (k : ℕ) : r k ∈ Icc a b :=
    ⟨le_min hab (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hδ.le)),
      min_le_left _ _⟩
  have hgrow (k : ℕ) : r k ≤ r (k + 1) := by
    apply min_le_min_left
    rw [Nat.cast_succ]
    linarith [mul_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hδ.le, add_mul (k : ℝ) 1 δ]
  have hbound (k : ℕ) : r (k + 1) ≤ r k + δ := by
    change min b (a + (↑(k + 1) : ℝ) * δ) ≤ min b (a + (k : ℝ) * δ) + δ
    rw [Nat.cast_succ]
    by_cases h : a + (k : ℝ) * δ ≤ b
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by linarith [add_mul (k : ℝ) 1 δ])
    · rw [min_eq_left (le_of_not_ge h)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right hδ.le)
  have hIter (k : ℕ) : P (r k) := by
    induction k with
    | zero => simpa [r, min_eq_right hab] using hStart
    | succ k hk =>
      have heq : r k + (r (k + 1) - r k) = r (k + 1) := by ring
      rw [← heq]
      exact hStep (r k) (hr k) hk _ (sub_nonneg.mpr (hgrow k))
        (by linarith [hbound k]) (by rw [heq]; exact (hr (k + 1)).2)
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / δ)
  have hrk : b ≤ a + (k : ℝ) * δ := by linarith [(div_lt_iff₀ hδ).1 hk]
  simpa [r, min_eq_left hrk] using hIter k

section

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; H7 measurable preparation). Flat mild certificate for a specified path,
with the same history used by first exit. -/
@[expose] def HasBackgroundRoughFlatMildJet_internal (S : YMHSetting n 𝔤 V) (κ T : ℝ) (hT : 0 < T)
    (B : ℝ → Torus2 → Conn) (u₀ : TestDual Conn) (u : ℝ → Torus2 → Conn) : Prop :=
  ∃ (U : C(Icc (0 : ℝ) T, TorusJetFields Conn)) (f : C(Icc (0 : ℝ) T, C(Torus2, Conn)))
    (J : Icc (0 : ℝ) T → torusC1Submodule Conn),
    U ⟨0, le_rfl, hT.le⟩ = 0 ∧
    (∀ t : Icc (0 : ℝ) T, U t = roughJetWeight (κ / 2) t (J t)) ∧
    ∀ t : Ioc (0 : ℝ) T, ∀ x,
      let qt : Icc (0 : ℝ) T := ⟨t, t.2.1.le, t.2.2⟩
      u t x = (J qt).1.1 x ∧
      ((t : ℝ) ^ (-(κ + 1 / 2)) • f qt) x = backgroundFlatForcing S (B t) (J qt).1.1 x ∧
      (J qt).1.1 x = heatFlow t u₀ x + (roughFlatJetDuhamel hT.le (κ + 1 / 2) f t).1.1 x

end

/-- Internal (#100; H7 measurable preparation). Expose the flat mild history of the classical
first-exit trajectory on the prescribed horizon. -/
theorem runningJet_classical_firstExit_on_prescribed_horizon_with_flatMildJet_internal
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
    ∀ {T₀ : ℝ} (hT₀ : 0 < T₀), T₀ ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
    ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T₀ B q →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {v : ℝ → Torus2 → OneFormVal 𝔤}, IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
    ∀ {C₀ Kv : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 0 < Kv →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ ((1 + κ) / 2) *
      ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (1 + κ / 2) *
      ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (Cstar + 1) * (gronwallPertLoss S C₀ T₀ B 2).toReal * T₀ ^ ((1 - κ) / 2) * Kv ≤ 1 / 10000 →
      let T : Ioc (0 : ℝ) T₀ := ⟨T₀, hT₀, le_rfl⟩
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤), ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)),
      ∃ D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤))),
      ∃ H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))),
      ∃ X : C(Icc (0 : ℝ) T, ℝ),
        HasBackgroundRoughFlatMildJet_internal S κ T₀ hT₀ B u₀ (fun t => u t) ∧
        ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
          (Ioc 0 T₀ ×ˢ univ) ∧
        (∀ t ∈ Ioc 0 T₀, ∀ x, HasDerivWithinAt (fun s => B s x + u s x)
          (backgroundDeturckRhs S (B t) (u t) x) (Ioc 0 T₀) t) ∧
        X ⟨0, le_rfl, T.2.1.le⟩ = 0 ∧ (∀ t, 0 ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
          let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
          ‖(A z, D z, H z)‖ ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) {M : ℝ}, 0 ≤ M →
          (∀ (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
            let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
            ‖(A z, D z, H z)‖ ≤ M) → X t ≤ M) ∧
        (∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
          A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
          (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
            covD S.bracket (B s) j (fun y => u s y i) x) ∧
          ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
            covariantHessianOneForm S.bracket (B s) (u s) x i j k) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 (T : ℝ)) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), ∀ x : Torus2,
          let R := 12 * (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
            t ^ ((1 - κ) / 2) * Kv ^ 2
          t ^ (κ / 2) * ‖u t x - v t x‖ ≤ R ∧
          t ^ ((1 + κ) / 2) *
            ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤ R ∧
          t ^ (κ / 2) * (t *
            ‖covariantHessianOneForm S.bracket (B t) (fun y => u t y - v t y) x‖) ≤ R) ∧
        ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (T : ℝ)), X ⟨t, ht⟩ < 2 * Kv ∧
          (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
            (t ^ ((1 - κ) / 2) * X ⟨t, ht⟩ ^ 2 + (t ^ ((1 - κ) / 2)) ^ 2 * X ⟨t, ht⟩ ^ 3) ≤
              12 * (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
                t ^ ((1 - κ) / 2) * Kv ^ 2 := by
  obtain ⟨Cstar, hCs, hExit⟩ := runningJet_firstExit_of_mild S hκ hκ'
  refine ⟨Cstar, hCs, ?_⟩
  intro T₀ hT₀ hT₁ B hB q hq u₀ hu₀ v hv C₀ Kv hC₀ hKv hvA hvD hvH hsmall
  obtain ⟨Tinit, Uinit, finit, Jinit, _W, hUinit₀, hUinit, hMildInit, _⟩ :=
    exists_backgroundDeturck_roughMild S hκ hκ' hT₀ hT₁ hB hu₀
  let a : ℝ := Tinit
  have ha : 0 < a := Tinit.2.1
  have hb : κ + 1 / 2 < 1 := by linarith
  obtain ⟨A₀, hA₀, hA₀bound⟩ := exists_bound_torusLift_slab (f := B) hB.1.continuousOn
  let M := 2 * (2 * Kv / a ^ (κ / 2) + 2 * (2 * Kv / a ^ ((1 + κ) / 2) +
    ‖S.bracket.toContinuousBilinearMap‖ * A₀ * (2 * Kv / a ^ (κ / 2))))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨δ, hδ, _, hExtend⟩ :=
    exists_backgroundFlatMild_uniform_extend S hT₀ (hB.1.of_le (by simp)) hM
  let P (t : ℝ) : Prop :=
    ∃ ht : t ∈ Ioc (0 : ℝ) T₀,
      ∃ U : C(Icc (0 : ℝ) t, TorusJetFields (OneFormVal 𝔤)),
      ∃ f : C(Icc (0 : ℝ) t, C(Torus2, OneFormVal 𝔤)),
      ∃ J : Icc (0 : ℝ) t → torusC1Submodule (OneFormVal 𝔤),
        U ⟨0, le_rfl, ht.1.le⟩ = 0 ∧
        (∀ s : Icc (0 : ℝ) t, U s = roughJetWeight (κ / 2) s (J s)) ∧
        ∀ s : Ioc (0 : ℝ) t, ∀ x : Torus2,
          let z : Icc (0 : ℝ) t := ⟨s, s.2.1.le, s.2.2⟩
          ((s : ℝ) ^ (-(κ + 1 / 2)) • f z) x =
            backgroundFlatForcing S (B s) (J z).1.1 x ∧
          (J z).1.1 x = heatFlow s u₀ x +
            (roughFlatJetDuhamel ht.1.le (κ + 1 / 2) f s).1.1 x
  have hStart : P a := ⟨Tinit.2, Uinit, finit, Jinit, hUinit₀, hUinit, hMildInit⟩
  have hStep (t : ℝ) (ht : t ∈ Icc a T₀) (hPt : P t) (ε : ℝ) (hε : 0 ≤ ε)
      (hεδ : ε ≤ δ) (hEnd : t + ε ≤ T₀) : P (t + ε) := by
    obtain ⟨ht', U, f, J, hU₀, hU, hMild⟩ := hPt
    let T : Ioc (0 : ℝ) T₀ := ⟨t, ht'⟩
    obtain ⟨u, _W, _G, A, D, H, X, hu, _, _, hXle, _, hJets, _, _, _, _, _, hReg,
      _, hRunning⟩ :=
      hExit hT₀ hT₁ hB hq hu₀ hv hC₀ hKv hvA hvD hvH hsmall T U f J hU₀ hU hMild
    have hBbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) (x : Torus2) (i : Fin 2) :
        ‖B s x i‖ ≤ A₀ :=
      (PiLp.norm_apply_le _ i).trans (hA₀bound s ⟨hs.1, hs.2.trans ht'.2⟩ x)
    have hJM := runningJet_tailJetNorm_le S hκ.le hKv ha ht'.1 hA₀ hBbound J
      hu hXle hJets (fun s hs => (hReg s hs).2.1) (fun s hs => (hRunning s hs).1)
    have hJflat (s : Ioc (0 : ℝ) t) (x : Torus2) :
        (J ⟨s, s.2.1.le, s.2.2⟩).1.1 x =
          heatFlow s u₀ x + (roughFlatJetDuhamel ht'.1.le (κ + 1 / 2) f s).1.1 x :=
      (hMild s x).2
    have hFflat (s : Ioc (0 : ℝ) t) (x : Torus2) :
        roughHeatUnweight ht'.1.le (κ + 1 / 2) f s x =
          backgroundFlatForcing S (B s) (J ⟨s, s.2.1.le, s.2.2⟩).1.1 x := by
      rw [roughHeatUnweight, IccExtend_of_mem ht'.1.le f ⟨s.2.1.le, s.2.2⟩]
      exact (hMild s x).1
    obtain ⟨F, U', J', hU', hAgree, hJ', hF'⟩ :=
      hExtend hκ ht'.1.le (ht'.2.trans hT₁) hb ht'.2 ha ht.1 hu₀ f U J hU hJflat hFflat hJM
        ε hε hεδ hEnd (hEnd.trans hT₁)
    have hPos : 0 < t + ε := add_pos_of_pos_of_nonneg ht'.1 hε
    refine ⟨⟨hPos, hEnd⟩, U', F, J', ?_, hU', ?_⟩
    · rw [hU', hAgree _ ht'.1.le]
      exact (hU ⟨0, le_rfl, ht'.1.le⟩).symm.trans hU₀
    · intro s x
      refine ⟨?_, hJ' s x⟩
      have hF := hF' s x
      rw [roughHeatUnweight,
        IccExtend_of_mem hPos.le F ⟨s.2.1.le, s.2.2⟩] at hF
      exact hF
  obtain ⟨hEnd, U, f, J, hU₀, hU, hMild⟩ :=
    reach_horizon_of_uniform_extension Tinit.2.2 hδ hStart hStep
  obtain ⟨u, W, G, A, D, H, X, hu, h⟩ :=
    hExit hT₀ hT₁ hB hq hu₀ hv hC₀ hKv hvA hvD hvH hsmall ⟨T₀, hEnd⟩ U f J hU₀ hU hMild
  obtain ⟨hSmooth, hTime⟩ := smooth_and_hasDerivWithinAt_backgroundRoughMild_positiveSlab S
    hκ hT₀ hT₁ hb hB.1 hu₀ f U J hU (fun s x => (hMild s x).2) (fun s x => by
      rw [roughHeatUnweight, IccExtend_of_mem hT₀.le f ⟨s.2.1.le, s.2.2⟩]
      exact (hMild s x).1)
  have huPath : u = (fun s => (J (projIcc 0 T₀ hT₀.le s)).1.1) := funext hu
  have hFlat : HasBackgroundRoughFlatMildJet_internal S κ T₀ hT₀ B u₀ (fun t => u t) := by
    refine ⟨U, f, J, hU₀, hU, fun t x => ⟨?_, hMild t x⟩⟩
    calc
      u t x = (J (projIcc 0 T₀ hT₀.le t)).1.1 x :=
        congrArg (fun w : C(Torus2, OneFormVal 𝔤) => w x) (hu t)
      _ = _ := congrArg (fun s => (J s).1.1 x)
        (projIcc_of_mem hT₀.le (Ioc_subset_Icc_self t.2))
  rw [← huPath] at hSmooth hTime
  refine ⟨u, W, G, A, D, H, X, hFlat, hSmooth, ?_, h⟩
  intro t ht x
  have hB₂ : ContDiff ℝ 2 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 ⟨ht.1.le, ht.2⟩).of_le (by simp)
  have hU₂ : ContDiff ℝ 2 (u t ∘ torusProj) :=
    (contDiff_torusLift_slice (f := fun s => u s) (m := (⊤ : ℕ∞)) hSmooth ht).of_le (by simp)
  have hSum := ((hasDerivWithinAt_backgroundYM S hT₀ hB ⟨ht.1.le, ht.2⟩ x).mono
    Ioc_subset_Icc_self).add (hTime t ht x)
  rw [flatLap_add_backgroundFlatForcing_eq S (hB₂.of_le (by simp)) hU₂,
    ← add_assoc, ← backgroundDeturckRhs_eq S hB₂ hU₂] at hSum
  exact hSum

/-- On the prescribed horizon the same weighted rough trajectory is smooth
and satisfies the classical background DeTurck equation. -/
theorem runningJet_classical_firstExit_on_prescribed_horizon (S : YMHSetting n 𝔤 V) {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
    ∀ {T₀ : ℝ} (hT₀ : 0 < T₀), T₀ ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
    ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T₀ B q →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {v : ℝ → Torus2 → OneFormVal 𝔤}, IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
    ∀ {C₀ Kv : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 0 < Kv →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ ((1 + κ) / 2) *
      ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (1 + κ / 2) *
      ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (Cstar + 1) * (gronwallPertLoss S C₀ T₀ B 2).toReal * T₀ ^ ((1 - κ) / 2) * Kv ≤ 1 / 10000 →
      let T : Ioc (0 : ℝ) T₀ := ⟨T₀, hT₀, le_rfl⟩
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤), ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)),
      ∃ D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤))),
      ∃ H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))),
      ∃ X : C(Icc (0 : ℝ) T, ℝ),
        ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
          (Ioc 0 T₀ ×ˢ univ) ∧
        (∀ t ∈ Ioc 0 T₀, ∀ x, HasDerivWithinAt (fun s => B s x + u s x)
          (backgroundDeturckRhs S (B t) (u t) x) (Ioc 0 T₀) t) ∧
        X ⟨0, le_rfl, T.2.1.le⟩ = 0 ∧ (∀ t, 0 ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
          let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
          ‖(A z, D z, H z)‖ ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) {M : ℝ}, 0 ≤ M →
          (∀ (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
            let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
            ‖(A z, D z, H z)‖ ≤ M) → X t ≤ M) ∧
        (∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
          A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
          (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
            covD S.bracket (B s) j (fun y => u s y i) x) ∧
          ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
            covariantHessianOneForm S.bracket (B s) (u s) x i j k) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 (T : ℝ)) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), ∀ x : Torus2,
          let R := 12 * (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
            t ^ ((1 - κ) / 2) * Kv ^ 2
          t ^ (κ / 2) * ‖u t x - v t x‖ ≤ R ∧
          t ^ ((1 + κ) / 2) *
            ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤ R ∧
          t ^ (κ / 2) * (t *
            ‖covariantHessianOneForm S.bracket (B t) (fun y => u t y - v t y) x‖) ≤ R) ∧
        ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (T : ℝ)), X ⟨t, ht⟩ < 2 * Kv ∧
          (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
            (t ^ ((1 - κ) / 2) * X ⟨t, ht⟩ ^ 2 + (t ^ ((1 - κ) / 2)) ^ 2 * X ⟨t, ht⟩ ^ 3) ≤
              12 * (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
                t ^ ((1 - κ) / 2) * Kv ^ 2 := by
  obtain ⟨Cstar, hCs, hClassical⟩ :=
    runningJet_classical_firstExit_on_prescribed_horizon_with_flatMildJet_internal S hκ hκ'
  refine ⟨Cstar, hCs, ?_⟩
  intro T₀ hT₀ hT₁ B hB q hq u₀ hu₀ v hv C₀ Kv hC₀ hKv hvA hvD hvH hsmall
  obtain ⟨u, W, G, A, D, H, X, _, h⟩ :=
    hClassical hT₀ hT₁ hB hq hu₀ hv hC₀ hKv hvA hvD hvH hsmall
  exact ⟨u, W, G, A, D, H, X, h⟩

/-- Reach the prescribed slab with a jointly smooth positive-time trajectory
and the weighted rough DeTurck remainder estimates. -/
theorem runningJet_smooth_firstExit_on_prescribed_horizon (S : YMHSetting n 𝔤 V) {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
    ∀ {T₀ : ℝ} (hT₀ : 0 < T₀), T₀ ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
    ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T₀ B q →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {v : ℝ → Torus2 → OneFormVal 𝔤}, IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
    ∀ {C₀ Kv : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 0 < Kv →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ ((1 + κ) / 2) *
      ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (1 + κ / 2) *
      ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (Cstar + 1) * (gronwallPertLoss S C₀ T₀ B 2).toReal * T₀ ^ ((1 - κ) / 2) * Kv ≤ 1 / 10000 →
      let T : Ioc (0 : ℝ) T₀ := ⟨T₀, hT₀, le_rfl⟩
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤), ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)),
      ∃ D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤))),
      ∃ H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))),
      ∃ X : C(Icc (0 : ℝ) T, ℝ),
        ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
          (Ioc 0 T₀ ×ˢ univ) ∧
        X ⟨0, le_rfl, T.2.1.le⟩ = 0 ∧ (∀ t, 0 ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
          let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
          ‖(A z, D z, H z)‖ ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) {M : ℝ}, 0 ≤ M →
          (∀ (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
            let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
            ‖(A z, D z, H z)‖ ≤ M) → X t ≤ M) ∧
        (∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
          A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
          (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
            covD S.bracket (B s) j (fun y => u s y i) x) ∧
          ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
            covariantHessianOneForm S.bracket (B s) (u s) x i j k) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 (T : ℝ)) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), ∀ x : Torus2,
          let R := 12 * (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
            t ^ ((1 - κ) / 2) * Kv ^ 2
          t ^ (κ / 2) * ‖u t x - v t x‖ ≤ R ∧
          t ^ ((1 + κ) / 2) *
            ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤ R ∧
          t ^ (κ / 2) * (t *
            ‖covariantHessianOneForm S.bracket (B t) (fun y => u t y - v t y) x‖) ≤ R) ∧
        ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (T : ℝ)), X ⟨t, ht⟩ < 2 * Kv ∧
          (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
            (t ^ ((1 - κ) / 2) * X ⟨t, ht⟩ ^ 2 + (t ^ ((1 - κ) / 2)) ^ 2 * X ⟨t, ht⟩ ^ 3) ≤
              12 * (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
                t ^ ((1 - κ) / 2) * Kv ^ 2 := by
  obtain ⟨Cstar, hCs, hClassical⟩ := runningJet_classical_firstExit_on_prescribed_horizon S hκ hκ'
  refine ⟨Cstar, hCs, ?_⟩
  intro T₀ hT₀ hT₁ B hB q hq u₀ hu₀ v hv C₀ Kv hC₀ hKv hvA hvD hvH hsmall
  obtain ⟨u, W, G, A, D, H, X, hSmooth, _, h⟩ :=
    hClassical hT₀ hT₁ hB hq hu₀ hv hC₀ hKv hvA hvD hvH hsmall
  exact ⟨u, W, G, A, D, H, X, hSmooth, h⟩

/-- Reach the prescribed slab by uniform restarts of the rough DeTurck trajectory
and apply the weighted remainder estimate on that slab. -/
theorem runningJet_firstExit_on_prescribed_horizon (S : YMHSetting n 𝔤 V) {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
    ∀ {T₀ : ℝ} (hT₀ : 0 < T₀), T₀ ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
    ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T₀ B q →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {v : ℝ → Torus2 → OneFormVal 𝔤}, IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
    ∀ {C₀ Kv : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 0 < Kv →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ ((1 + κ) / 2) *
      ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (1 + κ / 2) *
      ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (Cstar + 1) * (gronwallPertLoss S C₀ T₀ B 2).toReal * T₀ ^ ((1 - κ) / 2) * Kv ≤ 1 / 10000 →
      let T : Ioc (0 : ℝ) T₀ := ⟨T₀, hT₀, le_rfl⟩
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤), ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)),
      ∃ D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤))),
      ∃ H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))),
      ∃ X : C(Icc (0 : ℝ) T, ℝ),
        X ⟨0, le_rfl, T.2.1.le⟩ = 0 ∧ (∀ t, 0 ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
          let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
          ‖(A z, D z, H z)‖ ≤ X t) ∧
        (∀ (t : Icc (0 : ℝ) T) {M : ℝ}, 0 ≤ M →
          (∀ (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)),
            let z : Icc (0 : ℝ) T := ⟨s, hs.1, hs.2.trans t.2.2⟩
            ‖(A z, D z, H z)‖ ≤ M) → X t ≤ M) ∧
        (∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
          A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
          (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
            covD S.bracket (B s) j (fun y => u s y i) x) ∧
          ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
            covariantHessianOneForm S.bracket (B s) (u s) x i j k) ∧
        IsContNegHolderOn (-κ) (Icc 0 (T : ℝ)) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 (T : ℝ)) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T ∧
        (∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        (∀ t ∈ Ioc 0 (T : ℝ), ∀ x : Torus2,
          let R := 12 * (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
            t ^ ((1 - κ) / 2) * Kv ^ 2
          t ^ (κ / 2) * ‖u t x - v t x‖ ≤ R ∧
          t ^ ((1 + κ) / 2) *
            ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤ R ∧
          t ^ (κ / 2) * (t *
            ‖covariantHessianOneForm S.bracket (B t) (fun y => u t y - v t y) x‖) ≤ R) ∧
        ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (T : ℝ)), X ⟨t, ht⟩ < 2 * Kv ∧
          (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
            (t ^ ((1 - κ) / 2) * X ⟨t, ht⟩ ^ 2 + (t ^ ((1 - κ) / 2)) ^ 2 * X ⟨t, ht⟩ ^ 3) ≤
              12 * (Cstar * (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
                t ^ ((1 - κ) / 2) * Kv ^ 2 := by
  obtain ⟨Cstar, hCs, hSmooth⟩ := runningJet_smooth_firstExit_on_prescribed_horizon S hκ hκ'
  refine ⟨Cstar, hCs, ?_⟩
  intro T₀ hT₀ hT₁ B hB q hq u₀ hu₀ v hv C₀ Kv hC₀ hKv hvA hvD hvH hsmall
  obtain ⟨u, W, G, A, D, H, X, _, h⟩ :=
    hSmooth hT₀ hT₁ hB hq hu₀ hv hC₀ hKv hvA hvD hvH hsmall
  exact ⟨u, W, G, A, D, H, X, h⟩

end YangMillsGlobal

end
