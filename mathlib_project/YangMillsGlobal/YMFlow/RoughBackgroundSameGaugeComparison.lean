module

public import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleGeneral
public import YangMillsGlobal.YMFlow.RoughBackgroundAdjointCovariance
public import YangMillsGlobal.Frozen.Section5.WeightedDerivativeMixedNorm

import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatKernelCurv
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.StationaryComparison
import YangMillsGlobal.YMFlow.Gauge.ChartUniqueness
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundCurvedDifference
import YangMillsGlobal.YMFlow.RoughBackgroundCurvedHeatLpBounds
import YangMillsGlobal.YMFlow.RoughBackgroundHeatLpBounds
import YangMillsGlobal.YMFlow.RoughComparison

/-!
# Heat comparison in the gauge of the rough background construction

The difference of two heat propagations with matching initial data in the
witness gauge is controlled on each positive prefix (TeX L6343–6365,
with the Duhamel argument at L6642–6711).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem sameGauge_one_le_loss (S : YMHSetting n 𝔤 V) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (T : ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤) (k : ℕ) :
    1 ≤ gronwallPertLoss S C₀ T B k :=
  (one_le_gronwallFactor hC₀ _ _ _).trans (gronwallFactor_le_gronwallPertLoss S C₀ T B k)

private theorem sameGauge_loss_finite (S : YMHSetting n 𝔤 V) {C₀ T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) (k : ℕ) :
    gronwallPertLoss S C₀ T B k ≠ ⊤ := by
  have hL := twoFormL1LinfNorm_curvature_ne_top S hT hB
  unfold gronwallPertLoss gronwallFactor ennrealExpMul
  rw [ite_eq_right hL]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, curvNorm_ne_top_of_isYMFlowOn S hT hB⟩))

omit [FiniteDimensional ℝ E] in
private theorem sameGauge_propagation_prefix {κ T b : ℝ} (hbT : b ≤ T)
    {op : ℝ → (Torus2 → E) → Torus2 → E} {f₀ : TestDual E} {f : ℝ → Torus2 → E}
    (hf : IsPropagationFrom op κ T f₀ f) : IsPropagationFrom op κ b f₀ f := by
  have hI : Ioc (0 : ℝ) b ⊆ Ioc 0 T := Ioc_subset_Ioc_right hbT
  obtain ⟨hClass, ⟨W, hW, hW₀, hRep⟩, A, hA⟩ := hf
  exact ⟨⟨hClass.1.mono (prod_mono_left hI), fun s hs => hClass.2 s (interior_mono hI hs)⟩,
    ⟨W, isContNegHolderOn_mono_chart hW (Icc_subset_Icc_right hbT), hW₀,
      fun s hs => hRep s (hI hs)⟩, A, fun s hs => hA s (hI hs)⟩

open scoped Matrix.Norms.Operator in
private theorem sameGauge_gaugeDeriv_mono {f : ℝ → GaugeMatrixSpace n}
    {v : GaugeMatrixSpace n} {I J : Set ℝ} {t : ℝ} (h : HasDerivWithinAt f v J t)
    (hIJ : I ⊆ J) : HasDerivWithinAt f v I t := h.mono hIJ

open scoped Matrix.Norms.Elementwise in
private theorem sameGauge_witness_prefix (S : YMHSetting n 𝔤 V) {κ C₀ T K C b : ℝ}
    (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K) (hC : 0 ≤ C) (hb : b ∈ Ioc 0 T)
    {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
    {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (h : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀) :
    ∃ D : ℝ, 0 ≤ D ∧ RoughAdmissibleWitness S κ C₀ b K D Bs u₀ B U L g g₀ := by
  let m := (gronwallPertLoss S C₀ T Bs 3).toReal
  have hm : ENNReal.ofReal m = gronwallPertLoss S C₀ T Bs 3 :=
    ENNReal.ofReal_toReal (sameGauge_loss_finite S (hb.1.trans_le hb.2) hBs 3)
  have hm₀ : 0 ≤ m := ENNReal.toReal_nonneg
  have hm₁ : 1 ≤ m := by
    apply (ENNReal.ofReal_le_ofReal_iff hm₀).mp
    simpa only [hm, ENNReal.ofReal_one] using sameGauge_one_le_loss S hC₀ T Bs 3
  let D := C * m
  have hD : 0 ≤ D := mul_nonneg hC hm₀
  have hCD : C ≤ D := le_mul_of_one_le_right hC hm₁
  have hI : Ioc (0 : ℝ) b ⊆ Ioc 0 T := Ioc_subset_Ioc_right hb.2
  have hIc : Icc (0 : ℝ) b ⊆ Icc 0 T := Icc_subset_Icc_right hb.2
  obtain ⟨hg₀, hg, hcont, hsmooth, hODE, ⟨f, A₀, hf, hact₀, hflow⟩, hU, hact, hL,
    hrem, hcurv, henergy⟩ := h
  refine ⟨D, hD, hg₀, fun t ht => hg t (hIc ht),
    fun t ht => (hcont t (hIc ht)).mono_left (nhdsWithin_mono _ hIc),
    hsmooth.mono (prod_mono_left hI), fun t ht x => sameGauge_gaugeDeriv_mono (hODE t (hI ht) x) hI,
    ⟨f, A₀, hf, hact₀, hb.1, S.isYMFlowOn_mono_chart hflow.2.1 hI, ?_⟩,
    hU.mono (prod_mono_left hI), fun t ht => hact t (hI ht),
    sameGauge_propagation_prefix hb.2 hL, ?_, ?_, ?_⟩
  · obtain ⟨Z, hZ, hZ₀, hRep⟩ := hflow.2.2
    exact ⟨Z, isContNegHolderOn_mono_chart hZ hIc, hZ₀, fun t ht => hRep t (hI ht)⟩
  · intro t ht
    refine (hrem t (hI ht)).trans ?_
    have ha : 0 ≤ C * K ^ 2 * t ^ ((1 - κ) / 2) :=
      mul_nonneg (mul_nonneg hC (sq_nonneg K)) (Real.rpow_nonneg ht.1.le _)
    calc
      _ ≤ ENNReal.ofReal (C * K ^ 2 * t ^ ((1 - κ) / 2)) * ENNReal.ofReal m := by
        rw [hm]
        exact mul_le_mul' le_rfl (gronwallPertLoss_mono_k S C₀ T Bs (by decide))
      _ = ENNReal.ofReal (D * K ^ 2 * t ^ ((1 - κ) / 2)) := by
        rw [← ENNReal.ofReal_mul ha]
        congr 1
        dsimp only [D]
        ring
      _ ≤ _ := le_mul_of_one_le_right' (sameGauge_one_le_loss S hC₀ b Bs 2)
  · intro t ht p hp
    obtain ⟨hF, hDF⟩ := hcurv t (hI ht) p hp
    have ht₀ : 0 ≤ t := ht.1.le
    exact ⟨hF.trans (by gcongr), hDF.trans (by gcongr)⟩
  · intro t ht
    refine (henergy t (hI ht)).trans ?_
    refine mul_le_mul' ?_ le_rfl
    rw [← hm, ← ENNReal.ofReal_mul hC]
    exact le_mul_of_one_le_right' (sameGauge_one_le_loss S hC₀ b Bs 3)

private theorem sameGauge_unweight {t e A M : ℝ} (ht : 0 < t) (h : t ^ e * M ≤ A) :
    M ≤ A * t ^ (-e) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht e)).2 (by simpa only [mul_comm] using h)

private theorem sameGauge_perturbation_le (S : YMHSetting n 𝔤 V)
    {κ C₀ T K C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : T ∈ Ioc 0 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
    {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hBs : IsYMFlowOn S (Icc 0 T) Bs)
    (hA : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀)
    (hDatum : covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K)
    (hSmall : gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤ 1) :
    ∀ t ∈ Ioc 0 T, ∀ x,
      ‖U t x‖ ≤ ((1 + C) * K) * t ^ (-(κ / 2)) ∧
      ∀ i j : Fin 2,
        ‖covD S.bracket (Bs t) i (fun y => U t y j) x‖ ≤
          ((1 + C) * K) * t ^ (-((1 + κ) / 2)) := by
  obtain ⟨_, _, _, _, _, _, hU, _, hL, hR, _⟩ := hA
  obtain ⟨W, hW, rfl, _⟩ := hL.2.1
  have hW₀ := hW.1 0 ⟨le_rfl, hT.1.le⟩
  rw [covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv
    S hκ hκ' hT.1 hT.2 hBs hW₀ hL] at hDatum
  have hLjets := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le
    S hκ.le hT.2 hK hDatum
  have hRjets := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S hκ.le hT.2
    (mul_nonneg hC hK) ((hR T ⟨hT.1, le_rfl⟩).trans ?_)
  · intro t ht x
    have hcombine {a : ℝ} {r l u : ℝ} (hu : u ≤ r + l)
        (hr : t ^ a * r ≤ C * K) (hl : t ^ a * l ≤ K) :
        u ≤ ((1 + C) * K) * t ^ (-a) := by
      apply sameGauge_unweight ht.1
      calc
        _ ≤ t ^ a * (r + l) := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg ht.1.le _)
        _ ≤ (1 + C) * K := by rw [mul_add, add_mul, one_mul]; linarith only [hr, hl]
    have hEntry (f : Torus2 → OneFormVal 𝔤) (i j : Fin 2) :
        ‖covD S.bracket (Bs t) i (fun y => f y j) x‖ ≤
          ‖covariantGradientOneForm S.bracket (Bs t) f x‖ :=
      (PiLp.norm_apply_le (covariantGradientOneForm S.bracket (Bs t) f x j) i).trans
        (PiLp.norm_apply_le (covariantGradientOneForm S.bracket (Bs t) f x) j)
    refine ⟨hcombine ?_ (hRjets t ht x).1 (hLjets t ht x).1, fun i j => ?_⟩
    · simpa only [Pi.sub_apply, sub_add_cancel] using norm_add_le (U t x - L t x) (L t x)
    · let Q := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
      have hu : ContDiff ℝ 1 ((fun y => U t y j) ∘ torusProj) :=
        Q.contDiff.comp ((contDiff_torusLift_slice hU ht).of_le (by simp))
      have hl : ContDiff ℝ 1 ((fun y => L t y j) ∘ torusProj) :=
        Q.contDiff.comp ((contDiff_torusLift_slice hL.1.1 ht).of_le (by simp))
      have hsub := congrFun (covD_sub_of_contDiff S.bracket (Bs t) hu hl i) x
      have hsum : ‖covD S.bracket (Bs t) i (fun y => U t y j) x‖ ≤
          ‖covD S.bracket (Bs t) i (fun y => (U - L) t y j) x‖ +
            ‖covD S.bracket (Bs t) i (fun y => L t y j) x‖ := by
        change covD S.bracket (Bs t) i (fun y => (U - L) t y j) x = _ at hsub
        rw [hsub]
        exact le_trans (le_of_eq (congrArg norm (sub_add_cancel _ _).symm)) (norm_add_le _ _)
      apply hcombine (hsum.trans (add_le_add (hEntry ((U - L) t) i j) (hEntry (L t) i j)))
        (hRjets t ht x).2.1 (hLjets t ht x).2.1
  · calc
      _ = ENNReal.ofReal (C * K) *
          (gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K)) := by
        rw [show C * K ^ 2 * T ^ ((1 - κ) / 2) = (C * K) * (T ^ ((1 - κ) / 2) * K) by ring,
          ENNReal.ofReal_mul (mul_nonneg hC hK)]
        rw [← mul_assoc]
        exact mul_right_comm _ _ _
      _ ≤ _ := mul_le_of_le_one_right' hSmall

private theorem sameGauge_norm_rot_le (S : YMHSetting n 𝔤 V) (X : 𝔤) (u : OneFormVal 𝔤) :
    ‖rotBlock (S.bracket X) u‖ ≤ ‖S.bracket.toContinuousBilinearMap‖ * ‖X‖ * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact norm_sq_rotBlock_le (fun y => S.bracket.toContinuousBilinearMap.le_opNorm₂ X y) u

private theorem sameGauge_curved_forcing_le (S : YMHSetting n 𝔤 V)
    {κ t K A : ℝ} (ht : 0 < t) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hSmall : K * t ^ ((1 - κ) / 2) ≤ 1) (Bs U u : Torus2 → OneFormVal 𝔤) (x : Torus2)
    (hU : ‖U x‖ ≤ A * K * t ^ (-(κ / 2)))
    (hD : ∀ i j : Fin 2, ‖covD S.bracket Bs i (fun y => U y j) x‖ ≤
      A * K * t ^ (-((1 + κ) / 2))) :
    let b := ‖S.bracket.toContinuousBilinearMap‖
    (∀ j, ‖roughCurvedDifferenceFlux S U u j x‖ ≤
      (2 * b * A * K * t ^ (-(κ / 2))) * ‖u x‖) ∧
    ‖roughCurvedDifferenceLowerOrder S Bs U u x‖ ≤
      ((8 * b * A + 4 * b ^ 2 * A ^ 2) * K * t ^ (-((1 + κ) / 2))) * ‖u x‖ := by
  intro b
  let c := A * K * t ^ (-(κ / 2))
  let d := A * K * t ^ (-((1 + κ) / 2))
  have hb : 0 ≤ b := norm_nonneg S.bracket.toContinuousBilinearMap
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hA hK) (Real.rpow_nonneg ht.le _)
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg hA hK) (Real.rpow_nonneg ht.le _)
  have hu j : ‖U x j‖ ≤ c := (PiLp.norm_apply_le (U x) j).trans hU
  have hquad : c ^ 2 ≤ A ^ 2 * K * t ^ (-((1 + κ) / 2)) := by
    have hPow : t ^ (-((1 + κ) / 2)) * t ^ ((1 - κ) / 2) = (t ^ (-(κ / 2))) ^ 2 := by
      rw [← Real.rpow_add ht, ← Real.rpow_mul_natCast ht.le]
      congr 1
      push_cast
      ring
    calc
      c ^ 2 = (A ^ 2 * K * t ^ (-((1 + κ) / 2))) * (K * t ^ ((1 - κ) / 2)) := by
        dsimp only [c]
        rw [show (A ^ 2 * K * t ^ (-((1 + κ) / 2))) * (K * t ^ ((1 - κ) / 2)) =
          A ^ 2 * K ^ 2 * (t ^ (-((1 + κ) / 2)) * t ^ ((1 - κ) / 2)) by ring, hPow]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hSmall
  have hAct (X : 𝔤) (v : OneFormVal 𝔤) : ‖oneFormAct S.bracket X v‖ ≤ b * ‖X‖ * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow, oneFormAct_apply_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (S.bracket.toContinuousBilinearMap.le_opNorm₂ X (v i)) 2
  have hDivergence : ‖backgroundCovDivergence S Bs U x‖ ≤ 2 * d := by
    rw [backgroundCovDivergence, Fin.sum_univ_two, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hD 0 0) (hD 1 1))
  have hCurl : ‖covariantCurl S Bs U x + S.bracket (U x 0) (U x 1)‖ ≤ 2 * d + b * c ^ 2 := by
    have hCurl' : ‖covariantCurl S Bs U x‖ ≤ 2 * d := by
      rw [covariantCurl, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hD 0 1) (hD 1 0))
    refine (norm_add_le _ _).trans (add_le_add hCurl' ?_)
    calc
      _ ≤ b * ‖U x 0‖ * ‖U x 1‖ := S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _
      _ ≤ b * c ^ 2 := by rw [pow_two, ← mul_assoc]; gcongr <;> apply hu
  constructor
  · intro j
    rw [roughCurvedDifferenceFlux, norm_smul, Real.norm_ofNat]
    calc
      _ ≤ 2 * (b * c * ‖u x‖) := by gcongr; exact (hAct _ _).trans (by gcongr; apply hu)
      _ = _ := by dsimp only [c]; ring
  · have h₁ : ‖-((2 : ℝ) • oneFormAct S.bracket (backgroundCovDivergence S Bs U x) (u x))‖ ≤
        2 * (b * (2 * d) * ‖u x‖) := by
      rw [norm_neg, norm_smul, Real.norm_ofNat]
      gcongr
      exact (hAct _ _).trans (by gcongr)
    have h₂ (j : Fin 2) : ‖oneFormAct S.bracket (U x j)
        (oneFormAct S.bracket (U x j) (u x))‖ ≤ b ^ 2 * c ^ 2 * ‖u x‖ := by
      refine (hAct _ _).trans ?_
      calc
        _ ≤ (b * c) * (b * c * ‖u x‖) := by
          have hInner : ‖oneFormAct S.bracket (U x j) (u x)‖ ≤ b * c * ‖u x‖ :=
            (hAct _ _).trans (by gcongr; exact hu j)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hu j) hb) hInner (norm_nonneg _)
            (mul_nonneg hb hc)
        _ = _ := by ring
    have h₃ : ‖(2 : ℝ) • rotBlock (S.bracket
        (covariantCurl S Bs U x + S.bracket (U x 0) (U x 1))) (u x)‖ ≤
          2 * (b * (2 * d + b * c ^ 2) * ‖u x‖) := by
      rw [norm_smul, Real.norm_ofNat]
      gcongr
      exact (sameGauge_norm_rot_le S _ _).trans (by gcongr)
    rw [roughCurvedDifferenceLowerOrder, Fin.sum_univ_two]
    calc
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add h₁ ((norm_add_le _ _).trans (add_le_add (h₂ 0) (h₂ 1))))) h₃)
      _ = (8 * b * d + 4 * b ^ 2 * c ^ 2) * ‖u x‖ := by ring
      _ ≤ (8 * b * d + 4 * b ^ 2 * (A ^ 2 * K * t ^ (-((1 + κ) / 2)))) * ‖u x‖ := by gcongr
      _ = _ := by dsimp only [d]; ring

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem sameGauge_mixed_le_iff (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {b e : ℝ} (hb : 0 < b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : ℝ → Torus2 → E) (hf : Continuous (fun z : Ioc (0 : ℝ) b × Torus2 => f z.1 z.2))
    {M : ℝ≥0∞} :
    weightedDerivativeMixedNorm act B b ⊤ p (fun t => t ^ e) f 0 ≤ M ↔
      ∀ t ∈ Ioc 0 b, ENNReal.ofReal (t ^ e) * eLpNorm (f t) p volume ≤ M := by
  have hw : Continuous (fun z : Ioc (0 : ℝ) b × Torus2 => (z.1 : ℝ) ^ e) := by
    apply (continuous_subtype_val.comp continuous_fst).rpow_const
    exact fun z => Or.inl z.1.property.1.ne'
  simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  refine (roughHeatLp_weightedWordMixedNorm_le_iff act B hb hp []
    (fun t => t ^ e) f (hw.smul hf)).trans ?_
  apply forall_congr' fun t => forall_congr' fun ht => ?_
  change eLpNorm (t ^ e • f t) p volume ≤ M ↔ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (Real.rpow_nonneg ht.1.le _)]

omit [FiniteDimensional ℝ E] in
private theorem sameGauge_eLpNorm_le_of_scaled {f u : Torus2 → E} {p : ℝ≥0∞}
    (hf : Continuous f) {a : ℝ} (ha : 0 ≤ a) (h : ∀ x, ‖f x‖ ≤ a * ‖u x‖) :
    eLpNorm f p volume ≤ ENNReal.ofReal a * eLpNorm u p volume := by
  calc
    _ ≤ eLpNorm (a • u) p volume := eLpNorm_mono hf.aestronglyMeasurable fun x => by
      simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha] using h x
    _ = _ := by rw [eLpNorm_const_smul, Real.enorm_of_nonneg ha]

private theorem sameGauge_eLpNorm_unweight {t e M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    {X : ℝ≥0∞} (h : ENNReal.ofReal (t ^ e) * X ≤ ENNReal.ofReal M) :
    X ≤ ENNReal.ofReal (M * t ^ (-e)) := by
  have he : 0 < t ^ e := Real.rpow_pos_of_pos ht _
  have hinv : ENNReal.ofReal (t ^ (-e)) * ENNReal.ofReal (t ^ e) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  calc
    X = ENNReal.ofReal (t ^ (-e)) * (ENNReal.ofReal (t ^ e) * X) := by
      rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (t ^ (-e)) * ENNReal.ofReal M := mul_le_mul' le_rfl h
    _ = _ := by rw [mul_comm, ← ENNReal.ofReal_mul hM]

private theorem sameGauge_continuous_covD (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : Torus2 → OneFormVal 𝔤} (hB : Continuous B)
    {f : Torus2 → E} (hf : ContDiff ℝ 1 (f ∘ torusProj)) (i : Fin 2) :
    Continuous (covD act B i f) := by
  have hBi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp hB
  exact (continuous_torusPartial hf i).add ((act.toContinuousBilinearMap.continuous.comp hBi)
    |>.clm_apply (continuous_of_continuous_comp_torusProj hf.continuous))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem sameGauge_continuous_slice {I : Set ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (Function.uncurry f) (I ×ˢ univ)) {s : ℝ} (hs : s ∈ I) :
    Continuous (f s) :=
  hf.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hs, mem_univ y⟩

private theorem sameGauge_curved_split (S : YMHSetting n 𝔤 V) {t T : ℝ}
    (ht : 0 < t) (htT : t ≤ T) {Bs U u : ℝ → Torus2 → OneFormVal 𝔤}
    (hBs : IsYMFlowOn S (Icc 0 T) Bs) {q : OperatorKernel (OneFormVal 𝔤)}
    (hq : IsCovHeatKernelCurv S S.bracket T Bs q)
    (hFlux : ∀ j, ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) =>
      roughCurvedDifferenceFlux S (U z.1) (u z.1) j (torusProj z.2)) (Ioo 0 t ×ˢ univ))
    (hLower : ContinuousOn (Function.uncurry (fun s => roughCurvedDifferenceLowerOrder S
      (Bs s) (U s) (u s))) (Ioo 0 t ×ˢ univ)) :
    let divRow (s : ℝ) (x : Torus2) := ∫ y, q s y t x
      (∑ j : Fin 2, covD (oneFormAct S.bracket) (Bs s) j
        (roughCurvedDifferenceFlux S (U s) (u s) j) y)
    let lowerRow (s : ℝ) (x : Torus2) := ∫ y, q s y t x
      (roughCurvedDifferenceLowerOrder S (Bs s) (U s) (u s) y)
    ∀ x : Torus2, IntervalIntegrable (fun s => divRow s x) volume 0 t →
      IntervalIntegrable (fun s => lowerRow s x) volume 0 t →
      (∫ s in 0..t, ∫ y, q s y t x (roughCurvedDifferenceForcing S (Bs s) (U s) (u s) y)) =
        (∫ s in 0..t, divRow s x) + (∫ s in 0..t, lowerRow s x) := by
  intro divRow lowerRow x hDiv hLow
  rw [← intervalIntegral.integral_add hDiv hLow]
  refine intervalIntegral.integral_congr_Ioo_of_le ht.le fun s hs => ?_
  have hA : Continuous (Bs s) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hBs.1 ⟨hs.1.le, hs.2.le.trans htT⟩).continuous
  have hD (i : Fin 2) : Continuous (covD (oneFormAct S.bracket) (Bs s) i
      (roughCurvedDifferenceFlux S (U s) (u s) i)) := by
    exact sameGauge_continuous_covD (oneFormAct S.bracket) hA (contDiff_torusLift_slice
      (f := fun r => roughCurvedDifferenceFlux S (U r) (u r) i) (hFlux i) hs) i
  have hL : Continuous (roughCurvedDifferenceLowerOrder S (Bs s) (U s) (u s)) :=
    sameGauge_continuous_slice (f := fun r => roughCurvedDifferenceLowerOrder S (Bs r) (U r) (u r))
      hLower hs
  have hqC : Continuous (fun y => q s y t x) :=
    (continuous_fundamentalSol_spatial_pair_lp (show IsFundamentalSolOn _ _ _ from hq)
      hs.1 hs.2 htT).comp (continuous_id.prodMk continuous_const)
  have hDivInt : Integrable (fun y => q s y t x
      (covD (oneFormAct S.bracket) (Bs s) 0 (roughCurvedDifferenceFlux S (U s) (u s) 0) y +
        covD (oneFormAct S.bracket) (Bs s) 1 (roughCurvedDifferenceFlux S (U s) (u s) 1) y))
      volume := (hqC.clm_apply ((hD 0).add (hD 1))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hLowInt : Integrable (fun y => q s y t x
      (roughCurvedDifferenceLowerOrder S (Bs s) (U s) (u s) y)) volume :=
    (hqC.clm_apply hL).integrable_of_hasCompactSupport (.of_compactSpace _)
  simpa only [roughCurvedDifferenceForcing, divRow, lowerRow, map_add, Fin.sum_univ_two] using
    integral_add hDivInt hLowInt

private theorem sameGauge_absorb {X Y A : ℝ≥0∞} (hX : X ≠ ⊤) (hY : Y ≠ ⊤)
    (hA : A ≤ ENNReal.ofReal (1 / 2)) (h : X ≤ A * (X + Y)) : X ≤ 2 * A * Y := by
  have hAfin : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA
  have hprod := ENNReal.mul_ne_top hAfin (ENNReal.add_ne_top.2 ⟨hX, hY⟩)
  have hx := ENNReal.toReal_mono hprod h
  have ha := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hX hY] at hx
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ha
  apply (ENNReal.toReal_le_toReal hX (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by simp) hAfin) hY)).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using
    (show X.toReal ≤ 2 * A.toReal * Y.toReal by
      have hs := mul_le_mul_of_nonneg_right ha (ENNReal.toReal_nonneg (a := X))
      nlinarith only [hx, hs])

omit [FiniteDimensional ℝ E] in
private theorem sameGauge_scaled_source {f u : Torus2 → E} {p : ℝ≥0∞} {s a b c M : ℝ}
    (hs : 0 < s) (hc : 0 ≤ c) (hM : 0 ≤ M) (hf : Continuous f)
    (h : ∀ x, ‖f x‖ ≤ (c * s ^ (-b)) * ‖u x‖)
    (hu : ENNReal.ofReal (s ^ a) * eLpNorm u p volume ≤ ENNReal.ofReal M) :
    eLpNorm f p volume ≤ ENNReal.ofReal ((c * M) * s ^ (-(a + b))) := by
  have hp := mul_nonneg hc (Real.rpow_nonneg hs.le (-b))
  refine (sameGauge_eLpNorm_le_of_scaled hf hp h).trans
    ((mul_le_mul' le_rfl (sameGauge_eLpNorm_unweight hs hM hu)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hp]
  congr 1
  rw [show c * s ^ (-b) * (M * s ^ (-a)) = c * M * (s ^ (-b) * s ^ (-a)) by ring,
    ← Real.rpow_add hs, show -b + -a = -(a + b) by ring]

private theorem sameGauge_loss_mono (S : YMHSetting n 𝔤 V) {C₀ b T : ℝ}
    (hC₀ : 0 ≤ C₀) (hbT : b ≤ T) (Bs : ℝ → Torus2 → OneFormVal 𝔤) :
    gronwallPertLoss S C₀ b Bs 1 ≤ gronwallPertLoss S C₀ T Bs 1 := by
  simp only [gronwallPertLoss, pow_one]
  exact mul_le_mul' (gronwallFactor_mono_interval hC₀ _ le_rfl hbT)
    (add_le_add_right (curvNorm_mono_interval S Bs _ le_rfl hbT 2) 1)


private theorem sameGauge_curvedDuhamelLp (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, κ < 1 / 2 → ∀ {C : ℝ}, 0 ≤ C →
    ∃ D : ℝ, 0 < D ∧
      ∀ {t₀ K : ℝ}, 0 ≤ K → t₀ ≤ 1 →
      ∀ {Bs U u ψ : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 t₀) Bs →
      ∀ {q : OperatorKernel (OneFormVal 𝔤)}, IsCovHeatKernelCurv S S.bracket t₀ Bs q →
      (∀ s ∈ Ioc 0 t₀, K * s ^ ((1 - κ) / 2) ≤ 1) →
      (∀ s ∈ Ioc 0 t₀, ∀ x,
        ‖U s x‖ ≤ (1 + C) * K * s ^ (-(κ / 2)) ∧
        ∀ i j : Fin 2, ‖covD S.bracket (Bs s) i (fun y => U s y j) x‖ ≤
          (1 + C) * K * s ^ (-((1 + κ) / 2))) →
      (∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) =>
        roughCurvedDifferenceFlux S (U z.1) (u z.1) i (torusProj z.2)) (Ioc 0 t₀ ×ˢ univ)) →
      ContinuousOn (Function.uncurry (fun s => roughCurvedDifferenceLowerOrder S
        (Bs s) (U s) (u s))) (Ioc 0 t₀ ×ˢ univ) →
      (∀ t ∈ Ioc 0 t₀, ∀ x, ψ t x =
        ∫ s in 0..t, ∫ y, q s y t x (roughCurvedDifferenceForcing S (Bs s) (U s) (u s) y)) →
      ∀ t ∈ Ioc 0 t₀, ∀ γ ∈ Icc (0 : ℝ) (1 / 2), ∀ {p : ℝ≥0∞}, 1 ≤ p →
      ∀ {M : ℝ}, 0 ≤ M →
      (∀ s ∈ Ioo 0 t, ENNReal.ofReal (s ^ (γ / 2)) * eLpNorm (u s) p volume ≤
        ENNReal.ofReal M) →
      ENNReal.ofReal (t ^ (γ / 2)) * eLpNorm (ψ t) p volume ≤
        ENNReal.ofReal D * gronwallPertLoss S C₀ t₀ Bs 1 *
          ENNReal.ofReal (t ^ ((1 - κ) / 2) * K) * ENNReal.ofReal M := by
  filter_upwards [eventually_exists_curvedHeat_divergenceDuhamelLp_le S,
    eventually_exists_curvedHeat_terminalDuhamelLp_le S] with C₀ hDiv hLow
  intro κ hκ' C hC
  obtain ⟨D₁, hD₁, hDiv⟩ := hDiv hκ'
  obtain ⟨D₂, hD₂, hLow⟩ := hLow (β := (1 + κ) / 2) (by linarith) 0 (by omega)
  let a := (1 - κ) / 2
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let A := 1 + C
  let F := 2 * b * A
  let G := 8 * b * A + 4 * b ^ 2 * A ^ 2
  let D := D₁ * (F + F) + D₂ * G + 1
  have hb : 0 ≤ b := norm_nonneg S.bracket.toContinuousBilinearMap
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hD : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  have hDp : 0 < D := zero_lt_one.trans_le hD
  refine ⟨D, hDp, ?_⟩
  intro t₀ K hK hT Bs U pull ψ hBprefix q hq hZ₁ hU hFlux hLower hDuhamel t ht γ hγ p hp M hM hBound
  let Z (s : ℝ) := ENNReal.ofReal (s ^ a * K)
  have hsub : Ioo (0 : ℝ) t ⊆ Ioc 0 t₀ := Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)
  let f (i : Fin 2) (s : ℝ) := roughCurvedDifferenceFlux S (U s) (pull s) i
  let l (s : ℝ) := roughCurvedDifferenceLowerOrder S (Bs s) (U s) (pull s)
  have hf'' (i : Fin 2) : ContDiffOn ℝ 1
      (fun z : ℝ × (Fin 2 → ℝ) => f i z.1 (torusProj z.2)) (Ioo 0 t ×ˢ univ) :=
    ((hFlux i).of_le (by simp)).mono (prod_mono_left hsub)
  have hl'' : ContinuousOn (Function.uncurry l) (Ioo 0 t ×ˢ univ) :=
    hLower.mono (prod_mono_left hsub)
  have hcoef (s : ℝ) (hs : s ∈ Ioo 0 t) (x : Torus2) := by
    exact sameGauge_curved_forcing_le S hs.1 hK hA (hZ₁ s (hsub hs))
      (Bs s) (U s) (pull s) x (hU s (hsub hs) x).1 (hU s (hsub hs) x).2
  have hfLp (i : Fin 2) (s : ℝ) (hs : s ∈ Ioo 0 t) : eLpNorm (f i s) p volume ≤
      ENNReal.ofReal ((F * K * M) * s ^ (-(γ / 2 + κ / 2))) := by
    have hc : Continuous (f i s) := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := f i) (hf'' i) hs).continuous
    exact sameGauge_scaled_source hs.1 (mul_nonneg hF hK) hM hc
      (fun x => (hcoef s hs x).1 i) (hBound s hs)
  have hlLp (s : ℝ) (hs : s ∈ Ioo 0 t) : eLpNorm (l s) p volume ≤
      ENNReal.ofReal ((G * K * M) * s ^ (-(γ / 2 + (1 + κ) / 2))) := by
    have hc := sameGauge_continuous_slice (f := l) hl'' hs
    exact sameGauge_scaled_source hs.1 (mul_nonneg hG hK) hM hc
      (fun x => (hcoef s hs x).2) (hBound s hs)
  let J (s : ℝ) (x : Torus2) := ∫ y, q s y t x
    (∑ i : Fin 2, covD (oneFormAct S.bracket) (Bs s) i (f i s) y)
  let R (s : ℝ) (x : Torus2) := ∫ y, q s y t x (l s y)
  let Jt (x : Torus2) := ∫ s in 0..t, J s x
  let Rt (x : Torus2) := ∫ s in 0..t, R s x
  let m := gronwallPertLoss S C₀ t₀ Bs 1
  have hJ : (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => J s x) volume 0 t) ∧
      ENNReal.ofReal (t ^ (γ / 2)) * eLpNorm Jt p volume ≤
        ENNReal.ofReal (D₁ * t ^ a) * m * ENNReal.ofReal (F * K * M + F * K * M) :=
    hDiv ht.1 ht.2 le_rfl (ht.2.trans hT) hBprefix hq hγ hp
      (fun _ => by positivity) hf'' hfLp
  have hR : (∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (fun s => R s x) volume 0 t) ∧
      ENNReal.ofReal (t ^ (γ / 2)) * eLpNorm Rt p volume ≤
        ENNReal.ofReal (D₂ * t ^ a) * m * ENNReal.ofReal (G * K * M) := by
    simpa only [Nat.cast_zero, zero_div, add_zero, covariantDerivativeKernelWord,
      show 1 - (1 + κ) / 2 = a by dsimp [a]; ring] using
      hLow ht.1 ht.2 le_rfl (ht.2.trans hT) hBprefix hq [] rfl hγ hp
        (show 0 ≤ G * K * M by positivity) hl'' hlLp
  have hEq : ψ t =ᵐ[(volume : Measure Torus2)] Jt + Rt := by
    filter_upwards [hJ.1, hR.1] with x hji hri
    exact (hDuhamel t ht x).trans
      (sameGauge_curved_split S ht.1 ht.2 hBprefix hq hf'' hl'' x hji hri)
  rw [eLpNorm_congr_ae hEq]
  refine (mul_le_mul' le_rfl (eLpNorm_add_le hp)).trans ?_
  rw [mul_add]
  refine (add_le_add hJ.2 hR.2).trans ?_
  have ha₀ : 0 ≤ t ^ a := Real.rpow_nonneg ht.1.le _
  have hCollect (d c : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c) :
      ENNReal.ofReal (d * t ^ a) * m * ENNReal.ofReal (c * K * M) =
        ENNReal.ofReal (d * c) * m * Z t * ENNReal.ofReal M := by
    calc
      _ = m * ENNReal.ofReal ((d * t ^ a) * (c * K * M)) := by
        rw [mul_comm (ENNReal.ofReal (d * t ^ a)), mul_assoc,
          ← ENNReal.ofReal_mul (mul_nonneg hd ha₀)]
      _ = m * ENNReal.ofReal ((d * c) * (t ^ a * K) * M) := by ring_nf
      _ = _ := by
        dsimp only [Z]
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ d * c * (t ^ a * K)),
          ENNReal.ofReal_mul (mul_nonneg hd hc)]
        ac_rfl
  calc
    _ = ENNReal.ofReal (D₁ * (F + F) + D₂ * G) * m * Z t * ENNReal.ofReal M := by
      rw [show F * K * M + F * K * M = (F + F) * K * M by ring,
        hCollect D₁ (F + F) hD₁.le (add_nonneg hF hF), hCollect D₂ G hD₂.le hG,
        ENNReal.ofReal_add (by positivity : 0 ≤ D₁ * (F + F))
          (by positivity : 0 ≤ D₂ * G)]
      simp only [add_mul]
    _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)) le_rfl) le_rfl) le_rfl

omit [FiniteDimensional ℝ E] in
private theorem sameGauge_exists_weighted_slice_bound {T e : ℝ} {p : ℝ≥0∞}
    {u : ℝ → Torus2 → E} (hu : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => u z.1 z.2))
    {W : ℝ} (hW : ∀ t ∈ Ioc 0 T, ∀ x, t ^ e * ‖u t x‖ ≤ W) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 T,
      ENNReal.ofReal (t ^ e) * eLpNorm (u t) p volume ≤ ENNReal.ofReal M := by
  let μp := (volume (univ : Set Torus2)) ^ p.toReal⁻¹
  have hμp : μp ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  refine ⟨μp.toReal * max W 0, mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _), ?_⟩
  intro t ht
  have hc : Continuous (u t) :=
    hu.comp ((continuous_const (y := (⟨t, ht⟩ : Ioc 0 T))).prodMk continuous_id)
  rw [← Real.enorm_of_nonneg (Real.rpow_nonneg ht.1.le _), ← eLpNorm_const_smul]
  have hWeighted : Continuous (t ^ e • u t) := hc.const_smul (t ^ e)
  refine (eLpNorm_le_of_ae_bound (p := p) (C := max W 0) hWeighted.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)).trans_eq ?_
  · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact (hW t ht x).trans (le_max_left _ _)
  · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hμp]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem sameGauge_mixed_seed (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T e a κ : ℝ} (hT : T ∈ Ioc 0 1)
    (he : 0 ≤ e) (ha : κ / 2 ≤ a) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ψ : ℝ → Torus2 → E} (hψ : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => ψ z.1 z.2))
    {P : ℝ≥0∞} (hP : P ≠ ⊤) (hSlice : ∀ t ∈ Ioc 0 T,
      ENNReal.ofReal (t ^ (κ / 2)) * eLpNorm (ψ t) p volume ≤ P * ENNReal.ofReal (t ^ a)) :
    weightedDerivativeMixedNorm act B T ⊤ p (fun t => t ^ e) ψ 0 ≠ ⊤ := by
  refine ne_top_of_le_ne_top hP ((sameGauge_mixed_le_iff act B hT.1 hp ψ hψ).mpr ?_)
  intro t ht
  have ht₁ := ht.2.trans hT.2
  have ha₀ : 0 ≤ P.toReal * t ^ a := mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ht.1.le _)
  have h := hSlice t ht
  rw [← ENNReal.ofReal_toReal hP, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
  have hUnweighted := sameGauge_eLpNorm_unweight ht.1 ha₀ h
  rw [mul_assoc, ← Real.rpow_add ht.1] at hUnweighted
  refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr
    (Real.rpow_le_one ht.1.le ht₁ he))).trans (hUnweighted.trans ?_)
  have hPower : t ^ (a + -(κ / 2)) ≤ 1 := Real.rpow_le_one ht.1.le ht₁ (by linarith only [ha])
  exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right ENNReal.toReal_nonneg hPower)).trans
    (ENNReal.ofReal_toReal hP).le

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem sameGauge_mixed_absorb (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T e : ℝ} (hT : 0 < T) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u v : ℝ → Torus2 → E}
    (hψ : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => (u - v) z.1 z.2))
    (hv : Continuous (fun z : Ioc (0 : ℝ) T × Torus2 => v z.1 z.2))
    {R : ℝ≥0∞} (hR : R ≤ ENNReal.ofReal (1 / 2))
    (hSlice : ∀ t ∈ Ioc 0 T, ∀ {M : ℝ}, 0 ≤ M →
      (∀ s ∈ Ioo 0 t, ENNReal.ofReal (s ^ e) * eLpNorm (u s) p volume ≤ ENNReal.ofReal M) →
      ENNReal.ofReal (t ^ e) * eLpNorm ((u - v) t) p volume ≤ R * ENNReal.ofReal M) :
    let N := fun f => weightedDerivativeMixedNorm act B T ⊤ p (fun t => t ^ e) f 0
    N (u - v) ≠ ⊤ → N v ≠ ⊤ → N (u - v) ≤ 2 * R * N v := by
  intro N hDiffFin hVFin
  apply sameGauge_absorb hDiffFin hVFin hR
  apply (sameGauge_mixed_le_iff act B hT hp (u - v) hψ).mpr
  intro t ht
  let M := (N (u - v) + N v).toReal
  have hM : ENNReal.ofReal M = N (u - v) + N v :=
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨hDiffFin, hVFin⟩)
  rw [← hM]
  apply hSlice t ht ENNReal.toReal_nonneg
  intro s hs
  have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
  have hD := (sameGauge_mixed_le_iff act B (e := e) hT hp (u - v) hψ).mp le_rfl s hsT
  have hV := (sameGauge_mixed_le_iff act B (e := e) hT hp v hv).mp le_rfl s hsT
  rw [hM, show u s = (u - v) s + v s by funext x; exact (sub_add_cancel _ _).symm]
  refine (mul_le_mul' le_rfl (eLpNorm_add_le hp)).trans ?_
  rw [mul_add]
  exact add_le_add hD hV

/-- Internal. On each admissible prefix the curved heat difference in the
construction gauge has the order-one Gronwall loss (TeX L6357–6365). -/
theorem eventually_exists_roughCurvedSameGaugeComparison (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, 0 < κ → κ < 1 / 2 → ∀ {C : ℝ}, 0 ≤ C →
    ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ C' : ℝ, 0 < C' ∧
      ∀ {T : ℝ}, T ∈ Ioc (0 : ℝ) 1 →
      ∀ {Bs : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) Bs →
      ∀ {K : ℝ}, 1 ≤ K →
      gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤
        ENNReal.ofReal c₀ →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)},
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K →
      ∀ {B U L : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G},
      RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀ →
      ∀ t₀ ∈ Ioc (0 : ℝ) T, ∀ α ∈ Icc (0 : ℝ) (1 / 2), ∀ p : ℝ≥0∞, 1 ≤ p →
      ∀ {v₀ w₀ : TestDual (OneFormVal 𝔤)} {v w : ℝ → Torus2 → OneFormVal 𝔤},
      IsRoughAdjointOneFormAction S κ g₀ v₀ w₀ →
      IsCovHeatPropagationCurv S S.bracket κ t₀ Bs v₀ v →
      IsCovHeatPropagationCurv S S.bracket κ t₀ B w₀ w →
      let N := fun f => weightedDerivativeMixedNorm (oneFormAct S.bracket) B t₀ ⊤ p
        (fun s => s ^ (α / 2)) f 0
      let pull := fun s x => adjointOneFormOperator S (g s x)⁻¹ (w s x)
      N (pull - v) ≤ ENNReal.ofReal C' * gronwallPertLoss S C₀ T Bs 1 *
        ENNReal.ofReal (t₀ ^ ((1 - κ) / 2) * K) * N v := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), sameGauge_curvedDuhamelLp S]
    with C₀ hC₀ hEstimate
  intro κ hκ hκ' C hC
  obtain ⟨D, hDp, hEstimate⟩ := hEstimate hκ' hC
  let a := (1 - κ) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  let c₀ := (2 * (1 + D))⁻¹
  have hc₀ : 0 < c₀ := inv_pos.mpr (by positivity)
  have hc₁ : c₀ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨c₀, ⟨hc₀, hc₁⟩, 2 * D, by positivity, ?_⟩
  intro T hT Bs hBs K hK hSmall u₀ hDatum B U L g g₀ hWitness t₀ ht₀ α hα p hp
    v₀ w₀ v w hAct hv hw N pull
  have hKp := zero_lt_one.trans_le hK
  let Z (t : ℝ) := ENNReal.ofReal (t ^ a * K)
  let M₁ := gronwallPertLoss S C₀ T Bs 1
  let M₂ := gronwallPertLoss S C₀ T Bs 2
  have hM₁ : 1 ≤ M₁ := sameGauge_one_le_loss S hC₀ T Bs 1
  have hM₂ : 1 ≤ M₂ := sameGauge_one_le_loss S hC₀ T Bs 2
  have hZmono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : Z s ≤ Z t :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs hst ha.le) hKp.le)
  have hZ₁ (s : ℝ) (hs : s ∈ Ioc 0 T) : K * s ^ a ≤ 1 := by
    rw [mul_comm]
    apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    rw [ENNReal.ofReal_one]
    exact (hZmono hs.1.le hs.2).trans ((le_mul_of_one_le_left' hM₂).trans
      (hSmall.trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hc₁)))
  have hXfin := sameGauge_loss_finite (C₀ := C₀) S hT.1 hBs 1
  by_cases hVinf : N v = ⊤
  · rw [hVinf, ENNReal.mul_top]
    · exact le_top
    · exact mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        (zero_lt_one.trans_le hM₁).ne')
        (ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos ht₀.1 _) hKp)).ne'
  have hU := sameGauge_perturbation_le S hκ hκ' hT hKp.le hC hBs hWitness hDatum
    (hSmall.trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hc₁))
  obtain ⟨Cprefix, hCprefix, hPrefix⟩ :=
    sameGauge_witness_prefix S hC₀ hKp.le hC ht₀ hBs hWitness
  have hBprefix := S.isYMFlowOn_mono_chart hBs (Icc_subset_Icc_right ht₀.2)
  obtain ⟨q, hq⟩ := (existsUnique_isCovHeatKernelCurv S ht₀.1
    (S.isYMFlowOn_mono_chart hBprefix Ioc_subset_Icc_self)).1
  obtain ⟨_, _, _, _, hDuhamel⟩ := roughCurvedDifference_eq_duhamel S hκ hκ'
    (ht₀.2.trans hT.2) (mul_nonneg hCprefix hKp.le) hPrefix hBprefix hAct hv hw hq
  obtain ⟨hFlux, hLower⟩ := roughCurvedDifference_forcingRegularity S hPrefix hBprefix hw
  let ψ := pull - v
  have hClass := roughCurvedDifference_classical S hPrefix hBprefix hv hw
  have hψc : Continuous (fun z : Ioc (0 : ℝ) t₀ × Torus2 => ψ z.1 z.2) :=
    continuous_torusLift_slab hClass.1.continuousOn
  have hvc : Continuous (fun z : Ioc (0 : ℝ) t₀ × Torus2 => v z.1 z.2) :=
    continuous_torusLift_slab hv.1.1.continuousOn
  have hpc : Continuous (fun z : Ioc (0 : ℝ) t₀ × Torus2 => pull z.1 z.2) := by
    convert hψc.add hvc using 1
    ext z
    exact (sub_add_cancel _ _).symm
  have hLp (t : ℝ) (ht : t ∈ Ioc 0 t₀) (γ : ℝ) (hγ : γ ∈ Icc (0 : ℝ) (1 / 2))
      (M : ℝ) (hM : 0 ≤ M)
      (hBound : ∀ s ∈ Ioo 0 t, ENNReal.ofReal (s ^ (γ / 2)) * eLpNorm (pull s) p volume ≤
        ENNReal.ofReal M) :
      ENNReal.ofReal (t ^ (γ / 2)) * eLpNorm (ψ t) p volume ≤
        ENNReal.ofReal D * M₁ * Z t * ENNReal.ofReal M :=
    (hEstimate hKp.le (ht₀.2.trans hT.2) hBprefix hq
      (fun s hs => hZ₁ s (Ioc_subset_Ioc_right ht₀.2 hs))
      (fun s hs => hU s (Ioc_subset_Ioc_right ht₀.2 hs)) hFlux hLower
      (fun s hs x => (hDuhamel s hs x).2) t ht γ hγ hp hM hBound).trans
      (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (sameGauge_loss_mono S hC₀ ht₀.2 Bs))
        le_rfl) le_rfl)
  obtain ⟨W, hW⟩ := hw.2.2
  obtain ⟨M, hM, hSeedIn⟩ := sameGauge_exists_weighted_slice_bound (p := p) hpc
    (fun s hs x => by
      rw [show ‖pull s x‖ = ‖w s x‖ from adjointOneFormOperator_norm_eq S _ _]
      exact hW s hs x)
  have hSeed : N ψ ≠ ⊤ := by
    let P := ENNReal.ofReal D * M₁ * ENNReal.ofReal K * ENNReal.ofReal M
    have hP : P ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXfin) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
    apply sameGauge_mixed_seed _ B ⟨ht₀.1, ht₀.2.trans hT.2⟩
      (by linarith [hα.1]) (show κ / 2 ≤ a by dsimp [a]; linarith) hp hψc hP
    intro t ht
    refine (hLp t ht κ ⟨hκ.le, hκ'.le⟩ M hM (fun s hs =>
      hSeedIn s ⟨hs.1, hs.2.le.trans ht.2⟩)).trans_eq ?_
    dsimp only [P, Z]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le a)]
    ac_rfl
  let R := ENNReal.ofReal D * M₁ * Z t₀
  have hR : R ≤ ENNReal.ofReal (1 / 2) := by
    calc
      R ≤ ENNReal.ofReal D * (M₂ * Z T) := by
        dsimp only [R]
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul'
          (gronwallPertLoss_mono_k S C₀ T Bs (by decide)) (hZmono ht₀.1.le ht₀.2))
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal c₀ := mul_le_mul' le_rfl hSmall
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hDp.le]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [c₀]
        rw [← div_eq_mul_inv]
        apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + D))).2
        linarith
  have hStep (t : ℝ) (ht : t ∈ Ioc 0 t₀) {M : ℝ} (hM : 0 ≤ M)
      (hBound : ∀ s ∈ Ioo 0 t, ENNReal.ofReal (s ^ (α / 2)) * eLpNorm (pull s) p volume ≤
        ENNReal.ofReal M) :
      ENNReal.ofReal (t ^ (α / 2)) * eLpNorm (ψ t) p volume ≤ R * ENNReal.ofReal M :=
    (hLp t ht α hα M hM hBound).trans
      (mul_le_mul' (mul_le_mul' le_rfl (hZmono ht.1.le ht.2)) le_rfl)
  refine (sameGauge_mixed_absorb _ B ht₀.1 hp hψc hvc hR hStep hSeed hVinf).trans_eq ?_
  dsimp only [R, M₁, Z, a]
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  simp only [mul_assoc, N]

end YangMillsGlobal.Proofs

end
