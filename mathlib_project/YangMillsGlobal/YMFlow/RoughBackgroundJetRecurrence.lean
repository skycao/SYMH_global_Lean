module

public import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit

import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar recurrence for the weighted rough-background jet maximum

Internal estimate for `eq:YMHFrough-continuity-estimate` in `Yang-Mills_Global.tex`,
L6430–6433. The linear term uses the three weighted bounds on the actual propagation.
-/

public section

open Set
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

/-- The actual running weighted jet maximum satisfies the quadratic-cubic inequality
on the constructed slab under the order-two bound on its linear propagation. -/
theorem runningJet_scalar_recurrence (S : YMHSetting n 𝔤 V)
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
    ∀ t : Icc (0 : ℝ) T,
      X t ≤ Kv + (((K * max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖) +
          C * (C₁ + 768 * C₂ + 792) *
            (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2) *
          (gronwallPertLoss S C₀ (T : ℝ) B 2).toReal) *
        (X t ^ 2 * (t : ℝ) ^ ((1 - κ) / 2) + X t ^ 3 * ((t : ℝ) ^ ((1 - κ) / 2)) ^ 2)) := by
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
  refine runningMax_recursion (T := (T : ℝ)) (p := (1 - κ) / 2) T.2.1.le hKv hL
    (by linarith) (fun z => ‖(A z, D z, H z)‖) X hX₀ hXpos hXle hXmin ?_
  intro z hz
  have ht : (z : ℝ) ∈ Ioc 0 (T : ℝ) := ⟨hz, z.2.2⟩
  have htT₀ : (z : ℝ) ∈ Ioc 0 T₀ := ⟨hz, z.2.2.trans T.2.2⟩
  have hq : ((z : ℝ) ^ ((1 - κ) / 2)) ^ 2 = (z : ℝ) ^ (1 - κ) := rpow_half_sq z.2.1 κ
  have hP : 0 ≤ X z ^ 2 * (z : ℝ) ^ ((1 - κ) / 2) + X z ^ 3 * ((z : ℝ) ^ ((1 - κ) / 2)) ^ 2 :=
    add_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg z.2.1 _))
      (mul_nonneg (pow_nonneg (hXpos z) 3) (sq_nonneg _))
  have hHf : curvatureHeatGradientFactor S S.bracket B 0 (z : ℝ) ≤ M * Mt :=
    curvatureHeatGradientFactor_le_gronwallPertLoss_toReal S T.2.1 hBT hz z.2.2 hC₀
  have hRf : roughRemainderHessianFactor S B C₁ C₂ (z : ℝ) ≤ K₀ * M ^ 2 * Mt :=
    roughRemainderHessianFactor_le_gronwallPertLoss_toReal S T.2.1 hBT hC₁ hC₂ hz z.2.2 hC₀
  have hrem := hFin (z : ℝ) ht
  have hvm : ContDiff ℝ 2 (v z ∘ torusProj) :=
    (contDiff_torusLift_slice hv.1.1 htT₀).of_le (by norm_num)
  have hB1 : ContDiff ℝ 1 (B z ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 (⟨hz.le, z.2.2.trans T.2.2⟩ : (z : ℝ) ∈ Icc 0 T₀)).of_le
      (by simp)
  rw [← hq] at hrem
  refine jet_norm_triple_le S hz hKv (mul_nonneg hL hP) hB1 (hReg z ht) hvm (A z) (D z) (H z)
    (fun x => (hJets z hz x).1) (fun x i j => (hJets z hz x).2.1 i j)
    (fun x i j k => (hJets z hz x).2.2 i j k)
    (hvA z ht) (hvD z ht) (hvH z ht) (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · exact ((hrem x).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hHf hK) hP)).trans (mul_le_mul_of_nonneg_right hLA hP)
  · exact ((hrem x).2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hHf hK) hP)).trans (mul_le_mul_of_nonneg_right hLA hP)
  · exact ((hrem x).2.2.trans (by
      calc _ ≤ (K₀ * M ^ 2 * Mt) * (C * _) :=
            mul_le_mul_of_nonneg_right hRf (mul_nonneg hC hP)
        _ = (K₀ * M ^ 2 * Mt * C) * _ := by ring)).trans (mul_le_mul_of_nonneg_right hLH hP)

end YangMillsGlobal

end
