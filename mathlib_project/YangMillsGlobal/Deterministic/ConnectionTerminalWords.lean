/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.ConnectionCorrection
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss

import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvedTerminalForcedWordEstimates
import YangMillsGlobal.Heat.HigherCurvatureKernelComparison
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.Heat.TerminalForcedWordEstimates
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantForcedHessian

/-! # Terminal words for the connection correction

Compare the forcing norms on nested slabs and bound the terminal covariant words of a
forced curved heat solution with zero initial trace (TeX L6849–6874).
-/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- Internal, TeX L6864–6867. Moving the lower endpoint earlier enlarges the
integration intervals and the nonnegative lag weights in the terminal forcing norm. -/
theorem terminalForcingNorm_antitone_left_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (G : ℝ → Torus2 → E) {a d b : ℝ} (had : a ≤ d) (k : ℕ) :
    terminalForcingNorm act B G d b k ≤ terminalForcingNorm act B G a b k := by
  let g (w : List (Fin 2)) (r : ℝ) :=
    ⨆ y : Torus2, ENNReal.ofReal ‖covariantDerivativeWord act (B r) (G r) w y‖
  let f (s : ℝ) (j : ℕ) (w : List (Fin 2)) (r : ℝ) :=
    ENNReal.ofReal ((r - s) ^ (((j : ℝ) + 1) / 2)) * g w r
  let cost (s : ℝ) (j : ℕ) (w : List (Fin 2)) :=
    (∫⁻ r in Ioo s b, (f s j w r) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
      (⨆ e : Ioc s b, ∫⁻ r in Ioo s (e : ℝ),
        ENNReal.ofReal (((e : ℝ) - r) ^ (-(1 / 2 : ℝ))) * f s j w r)
  have hWeight (j : ℕ) (w : List (Fin 2)) {r : ℝ} (hr : d ≤ r) : f d j w r ≤ f a j w r :=
    mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (sub_nonneg.mpr hr)
      (sub_le_sub_left had r) (by positivity))) le_rfl
  change (∫⁻ r in Ioo d b, g [] r) +
      (∑ j ∈ Finset.range k, ((covariantDerivativeWords j).map (cost d j)).sum) ≤
    (∫⁻ r in Ioo a b, g [] r) +
      (∑ j ∈ Finset.range k, ((covariantDerivativeWords j).map (cost a j)).sum)
  refine add_le_add (lintegral_mono_set (Ioo_subset_Ioo_left had)) ?_
  refine Finset.sum_le_sum fun j _ => List.sum_le_sum fun w _ => add_le_add ?_ ?_
  · refine ENNReal.rpow_le_rpow ((setLIntegral_mono' measurableSet_Ioo fun r hr =>
      ENNReal.rpow_le_rpow (hWeight j w hr.1.le) (by norm_num)).trans ?_) (by norm_num)
    exact lintegral_mono_set (Ioo_subset_Ioo_left had)
  · refine iSup_le fun e => ?_
    let e' : Ioc a b := ⟨e, had.trans_lt e.property.1, e.property.2⟩
    refine le_trans ?_ (le_iSup (fun z : Ioc a b => ∫⁻ r in Ioo a (z : ℝ),
      ENNReal.ofReal (((z : ℝ) - r) ^ (-(1 / 2 : ℝ))) * f a j w r) e')
    refine (setLIntegral_mono' measurableSet_Ioo fun r hr =>
      mul_le_mul' le_rfl (hWeight j w hr.1.le)).trans ?_
    exact lintegral_mono_set (Ioo_subset_Ioo_left had)

private theorem connectionTerminalJet_le_add
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔤} {u v : Torus2 → E}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj))
    (hv : ContDiff ℝ (⊤ : ℕ∞) (v ∘ torusProj)) (x : Torus2) (k : ℕ) :
    deterministicForceJetSize act A u x k ≤ deterministicForceJetSize act A (u - v) x k +
      deterministicForceJetSize act A v x k := by
  have hSmooth {f : Torus2 → E} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj))
      (w : List (Fin 2)) :
      ContDiff ℝ (⊤ : ℕ∞) (covariantDerivativeWord act A f w ∘ torusProj) := by
    induction w with
    | nil => exact hf
    | cons i w ih => exact contDiff_covD_comp_torusProj act hA (by simpa using ih) i
  have hSub (w : List (Fin 2)) : covariantDerivativeWord act A (u - v) w =
      covariantDerivativeWord act A u w - covariantDerivativeWord act A v w := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      simp only [covariantDerivativeWord, ih]
      rw [covD_sub_of_contDiff act A ((hSmooth hu w).of_le (by simp))
        ((hSmooth hv w).of_le (by simp))]
  unfold deterministicForceJetSize
  rw [← List.sum_map_add]
  refine List.sum_le_sum fun w _ => ?_
  rw [hSub, Pi.sub_apply]
  simpa only [add_comm] using norm_le_insert'
    (covariantDerivativeWord act A u w x) (covariantDerivativeWord act A v w x)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem connectionTerminalJet_ofReal_eq_sum
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (v : Torus2 → E)
    (x : Torus2) (k : ℕ) :
    ENNReal.ofReal (deterministicForceJetSize act A v x k) =
      ((covariantDerivativeWords k).map fun w =>
        ‖covariantDerivativeWord act A v w x‖ₑ).sum := by
  unfold deterministicForceJetSize
  induction covariantDerivativeWords k with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, ← ofReal_norm]
    have hnonneg : 0 ≤ (ws.map fun w => ‖covariantDerivativeWord act A v w x‖).sum :=
      List.sum_nonneg fun _ hz => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
        exact norm_nonneg _
    rw [ENNReal.ofReal_add (norm_nonneg _) hnonneg, ih]
    simp only [ofReal_norm]

private theorem connectionTerminalWord_restart_eq_integral (S : YMHSetting n 𝔤 V)
    {T a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : OperatorKernel (OneFormVal 𝔤)} (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ T) {g v : Torus2 → OneFormVal 𝔤}
    (hg : ContDiff ℝ (⊤ : ℕ∞) (g ∘ torusProj)) (hv : ∀ z, v z = ∫ y, q a y b z (g y))
    (w : List (Fin 2)) (x : Torus2) :
    covariantDerivativeWord (oneFormAct S.bracket) (B b) v w x =
      ∫ y, covariantDerivativeKernelWord (oneFormAct S.bracket) (B b) (q a y b) w x (g y) := by
  let act := oneFormAct S.bracket
  have hA := contDiff_torusLift_slice (f := B) hB.1 ⟨ha.trans hab, hb⟩
  have hqLift : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      q a (torusProj p.1) b (torusProj p.2)) :=
    hq.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun _ => ⟨ha, hab, hb⟩)
  rw [funext hv, covariantDerivativeWord_integral_of_joint_contDiff act hA
    (F := fun y z => q a y b z (g y)) (hqLift.clm_apply (hg.comp contDiff_fst)) w x]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  obtain ⟨ξ, rfl⟩ := torusProj_surjective y
  exact (covariantDerivativeKernelWord_apply_of_contDiff act hA
    (hqLift.comp (contDiff_const.prodMk contDiff_id)) w x (g (torusProj ξ))).symm

private theorem connectionTerminalWord_mixedKernelRow_eq
    (act : 𝔤 →ₗ[ℝ] OneFormVal 𝔤 →ₗ[ℝ] OneFormVal 𝔤)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (q : OperatorKernel (OneFormVal 𝔤))
    (T a b : ℝ) (y : Torus2) (w : List (Fin 2)) (x : Torus2) :
    mixedKernelRow act B q T (w.map some) [] 0 a y b x =
      covariantDerivativeKernelWord act (B b) (q a y b) w x := by
  change spaceTimeDerivativeWord (kernelTerminalAction act) B T (q a y) (w.map some) b x = _
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, spaceTimeDerivativeWord, covariantDerivativeKernelWord]
    rw [funext ih]
    rfl

/-- Internal, TeX L6849–6874. Restart the curved kernel at positive times,
apply the forced word estimate to the difference, and send the restart to zero. -/
theorem eventually_exists_connection_zeroTrace_terminal_words_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B u G : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      IsClassicalSolOn (fun t f x => covLapCurv S S.bracket (B t) f x + G t x)
        (Ioc 0 T) u →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => G q.1 (torusProj q.2))
        (Ioc 0 T ×ˢ univ) →
      Tendsto (fun t => ⨆ x : Torus2, ENNReal.ofReal ‖u t x‖)
        (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) →
      gronwallPertLoss S C₀ T B 2 < ⊤ →
      ∀ b ∈ Ioc 0 T, ∀ k : ℕ, k ≤ 2 → ∀ x : Torus2,
        ENNReal.ofReal (b ^ ((k : ℝ) / 2) *
          deterministicForceJetSize (oneFormAct S.bracket) (B b) (u b) x k) ≤
          ENNReal.ofReal K * gronwallPertLoss S C₀ T B 2 *
            terminalForcingNorm (oneFormAct S.bracket) B G 0 b 2 := by
  filter_upwards [exists_isCovHeatKernelCurv_terminalWord_gaussian S,
    eventually_exists_terminal_flatHeatRow_curvatureForced_covariantWord_le S S.bracket
      S.bracket_act S.inner_bracket_left] with C₀ hGaussian hForced
  obtain ⟨hC₀, c, hc, hGaussian⟩ := hGaussian
  choose C hC hForced using (fun j : Fin 3 => hForced j (by omega))
  let D := ∑ j : Fin 3, C j
  have hCD (j : Fin 3) : C j ≤ D :=
    Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ j)
  have hD := (hC 0).trans_le (hCD 0)
  refine ⟨2 * D, by positivity, ?_⟩
  intro T hT hT₁ B u G hB hu hG hTrace hLoss b hb k hk x
  obtain ⟨q, hq⟩ := (existsUnique_isCovHeatKernelCurv_of_liftedEvolution S hT hB).1
  obtain ⟨Q, _, hRow⟩ := hGaussian k
  let act := oneFormAct S.bracket
  let F (t : ℝ) := curvature S (B t)
  let L := gronwallPertLoss S C₀ T B 2
  let R := ENNReal.ofReal (2 * D) * L * terminalForcingNorm act B G 0 b 2
  let U (t : ℝ) := ⨆ y : Torus2, ‖u t y‖ₑ
  let p : ℝ := (k : ℝ) / 2
  let e : ℝ := -((k : ℝ) + 2) / 2
  -- The homogeneous restart has a uniform operator bound when a ≤ b / 2.
  let M := ENNReal.ofReal Q * L * ENNReal.ofReal ((b / 2) ^ e)
  let J := ENNReal.ofReal (b ^ p) * ((covariantDerivativeWords k).length : ℝ≥0∞) *
    M * volume (univ : Set Torus2)
  have hM : M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLoss.ne) ENNReal.ofReal_ne_top
  have hJ : J ≠ ⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.natCast_ne_top _)) hM) (measure_ne_top _ _)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have he : e ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  have hPoly : ∀ {a : ℝ}, 0 ≤ a →
      curvNorm S B F a b k ≤ curvNorm S B F 0 T 2 := fun ha =>
    (curvNorm_mono_interval S B F ha hb.2 k).trans (curvNorm_mono_k S B F 0 T hk)
  have hPow {A : ℝ≥0∞} (hA : A ≤ curvNorm S B F 0 T 2) :
      (1 + A) ^ k ≤ (1 + curvNorm S B F 0 T 2) ^ 2 :=
    (pow_le_pow_left' (add_le_add le_rfl hA) _).trans (pow_le_pow_right₀ le_self_add hk)
  have hTrace' : Tendsto U (𝓝[Ioc 0 (b / 2)] (0 : ℝ)) (𝓝 0) := by
    simpa only [U, ofReal_norm] using hTrace.mono_left
      (nhdsWithin_mono _ (Ioc_subset_Ioc_right ((half_lt_self hb.1).le.trans hb.2)))
  have hLeft : Tendsto (fun a : ℝ => ENNReal.ofReal ((b - a) ^ p *
      deterministicForceJetSize act (B b) (u b) x k)) (𝓝[Ioc 0 (b / 2)] 0)
      (𝓝 (ENNReal.ofReal (b ^ p * deterministicForceJetSize act (B b) (u b) x k))) := by
    have hlag : ContinuousAt (fun a : ℝ => b - a) 0 := continuousAt_const.sub continuousAt_id
    have hweight := hlag.rpow_const (p := p) (Or.inl (by simpa using hb.1.ne'))
    simpa only [sub_zero] using ENNReal.tendsto_ofReal
      (hweight.mul_const (deterministicForceJetSize act (B b) (u b) x k)).continuousWithinAt
  have hRight : Tendsto (fun a => R + J * U a) (𝓝[Ioc 0 (b / 2)] 0) (𝓝 R) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := R)).add (ENNReal.Tendsto.const_mul hTrace' (Or.inr hJ))
  have : NeBot (𝓝[Ioc 0 (b / 2)] (0 : ℝ)) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioc (half_pos hb.1).ne]
    exact left_mem_Icc.mpr (half_pos hb.1).le
  refine le_of_tendsto_of_tendsto hLeft hRight (Filter.Eventually.mono self_mem_nhdsWithin ?_)
  intro a ha
  have hab : a < b := ha.2.trans_lt (half_lt_self hb.1)
  have haT : a ∈ Ioo 0 T := ⟨ha.1, hab.trans_le hb.2⟩
  have hSub : Icc a b ⊆ Ioc 0 T := fun _ ht => ⟨ha.1.trans_le ht.1, ht.2.trans hb.2⟩
  have hSlab : IsYMFlowOn S (Icc a b) B :=
    ⟨hB.1.mono (prod_mono_left hSub), fun r hr => hB.2 r (interior_mono hSub hr)⟩
  have hInit := contDiff_torusLift_slice (f := u) hu.1 ⟨ha.1, haT.2.le⟩
  obtain ⟨v, hv, hvRep, _, _, hEq⟩ := exists_curvedHeatRestart_forced_sub S S.bracket
    ha.1 hab hb.2 hB hq ((hu.1.mono (prod_mono_left hSub)).of_le (by simp)) hInit
    (fun r hr => hu.2 r (interior_mono hSub (by rwa [interior_Icc])))
  -- Both representatives agree by their kernel formula and continuity at the initial slice.
  obtain ⟨v₀, hv₀, hv₀a, hv₀Rep⟩ := hq.2 a haT (u a) hInit
  have hvInit : v a = u a := by
    rw [← hv₀a]
    funext y
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    have hCont {f : ℝ → Torus2 → OneFormVal 𝔤}
        (hf : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
          (Icc a T ×ˢ univ)) : ContinuousOn (fun r => f r (torusProj ξ)) (Icc a T) :=
      hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hr => ⟨hr, mem_univ _⟩)
    have hAgree : EqOn (fun r => v r (torusProj ξ)) (fun r => v₀ r (torusProj ξ)) (Ioc a T) :=
      fun r hr => (hvRep r hr _).trans (hv₀Rep r hr _).symm
    exact hAgree.of_subset_closure (hCont hv.1) (hCont hv₀.1) Ioc_subset_Icc_self
      (by rw [closure_Ioc haT.2.ne]) (left_mem_Icc.mpr haT.2.le)
  let w := u - v
  have hw : IsClassicalSolOn (fun r f y => covLapCurv S S.bracket (B r) f y + G r y)
      (Icc a b) w := by
    refine ⟨(hu.1.mono (prod_mono_left hSub)).sub
      (hv.1.mono (prod_mono_left (Icc_subset_Icc_right hb.2))), ?_⟩
    rw [interior_Icc]
    exact hEq
  have hw₀ : w a = 0 := by simp [w, hvInit]
  have hGr := gronwallFactor_mono_interval hC₀ F ha.1.le hb.2
  have hBoundW : ENNReal.ofReal ((b - a) ^ p * deterministicForceJetSize act (B b) (w b) x k)
      ≤ R := by
    let j : Fin 3 := ⟨k, by omega⟩
    refine ((hForced j ha.1.le hab hSlab (hG.mono (prod_mono_left hSub)) hw hw₀ x).2).trans ?_
    have hPower : 1 + curvNorm S B F a b k ^ k ≤
        2 * (1 + curvNorm S B F 0 T 2) ^ 2 := by
      rw [two_mul]
      exact add_le_add (one_le_pow₀ le_self_add) ((pow_le_pow_left' le_add_self k).trans
        (hPow (hPoly ha.1.le)))
    have hForce := (terminalForcingNorm_antitone_left_internal act B G (b := b) ha.1.le k).trans
      (terminalForcingNorm_mono_right_internal act B G le_rfl hk)
    refine (mul_le_mul' (mul_le_mul' (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (hCD j)) hGr) hPower) hForce).trans_eq ?_
    dsimp only [R, L, F, gronwallPertLoss]
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    simp only [mul_assoc]
    rw [mul_left_comm (gronwallFactor C₀ (fun t => curvature S (B t)) 0 T) (2 : ℝ≥0∞),
      mul_left_comm (ENNReal.ofReal D) (2 : ℝ≥0∞)]
  have hLag : b - a ≤ 1 := (sub_le_self _ ha.1.le).trans (hb.2.trans hT₁)
  have hGauss (y : Torus2) : (b - a) ^ e * Real.exp (-(c * dist x y ^ 2 / (b - a))) ≤
      (b / 2) ^ e := by
    rw [← mul_one ((b / 2) ^ e)]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (half_pos hb.1) (by linarith [ha.2]) he)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg
        (mul_nonneg hc.le (sq_nonneg _)) (sub_nonneg.mpr hab.le)))) (Real.exp_pos _).le
      (Real.rpow_nonneg (half_pos hb.1).le _)
  have hVWord (l : List (Fin 2)) (hl : l ∈ covariantDerivativeWords k) :
      ‖covariantDerivativeWord act (B b) (v b) l x‖ₑ ≤
        M * U a * volume (univ : Set Torus2) := by
    rw [connectionTerminalWord_restart_eq_integral S hB hq ha.1 hab hb.2 hInit
      (hvRep b ⟨hab, hb.2⟩) l x]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const]
    refine lintegral_mono fun y => ?_
    let A := covariantDerivativeKernelWord act (B b) (q a y b) l x
    have hOp : ‖A (u a y)‖ₑ ≤ ‖A‖ₑ * ‖u a y‖ₑ := by
      simpa only [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg A)] using
        ENNReal.ofReal_le_ofReal (A.le_opNorm (u a y))
    have hKer := hRow hB hq ha.1 hab hb.2 hLag l (mem_covariantDerivativeWords_iff.mp hl) y x
    rw [connectionTerminalWord_mixedKernelRow_eq] at hKer
    simp only [mixedLagGaussianBound, Nat.max_zero, Nat.add_zero, Nat.cast_zero, neg_zero,
      zero_div, Real.rpow_zero, one_mul] at hKer
    rw [mul_assoc (ENNReal.ofReal Q)] at hKer
    have hKernelLoss : gronwallFactor C₀ F a b * (1 + curvNorm S B F 0 T k) ^ k ≤ L :=
      mul_le_mul' hGr (hPow (curvNorm_mono_k S B F 0 T hk))
    have hMaj : ‖A‖ₑ ≤ M := hKer.trans
      (mul_le_mul' (mul_le_mul' le_rfl hKernelLoss) (ENNReal.ofReal_le_ofReal (hGauss y)))
    exact hOp.trans (mul_le_mul' hMaj (le_iSup (fun y => ‖u a y‖ₑ) y))
  have hVJet : ENNReal.ofReal ((b - a) ^ p * deterministicForceJetSize act (B b) (v b) x k)
      ≤ J * U a := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hab.le) _),
      connectionTerminalJet_ofReal_eq_sum]
    calc
      _ ≤ ENNReal.ofReal (b ^ p) * ((covariantDerivativeWords k).map
          fun _ => M * U a * volume (univ : Set Torus2)).sum :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (sub_nonneg.mpr hab.le) (sub_le_self _ ha.1.le) hp))
          (List.sum_le_sum hVWord)
      _ = _ := by simp only [J, List.map_const', List.sum_replicate, nsmul_eq_mul]; ac_rfl
  have hBslice := contDiff_torusLift_slice (f := B) hB.1 hb
  have hUslice := contDiff_torusLift_slice (f := u) hu.1 hb
  have hVslice := contDiff_torusLift_slice (f := v) hv.1 ⟨hab.le, hb.2⟩
  have hJet : deterministicForceJetSize act (B b) (u b) x k ≤
      deterministicForceJetSize act (B b) (w b) x k +
        deterministicForceJetSize act (B b) (v b) x k :=
    connectionTerminalJet_le_add act hBslice hUslice hVslice x k
  have hNonneg (z : Torus2 → OneFormVal 𝔤) :
      0 ≤ (b - a) ^ p * deterministicForceJetSize act (B b) z x k := by
    apply mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab.le) _)
    exact List.sum_nonneg fun _ hz => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
      exact norm_nonneg _
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hJet
    (Real.rpow_nonneg (sub_nonneg.mpr hab.le) _))).trans ?_
  rw [mul_add, ENNReal.ofReal_add (hNonneg (w b)) (hNonneg (v b))]
  exact add_le_add hBoundW hVJet

end YangMillsGlobal.Proofs

end
