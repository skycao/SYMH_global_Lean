/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.ParabolicOrder
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.BackwardKernelEquation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Frozen.Local.SpaceTimeWords
import YangMillsGlobal.Heat.CurvatureGradientLocalization
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCurvatureKernelComparison
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.LocalTheory.CurvaturePointwise
import YangMillsGlobal.LocalTheory.TimeLetterElimination
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Bracket

/-! # Kernel space-time words

Terminal space-time-word Gaussians for the curvature heat kernel at every parabolic order.
Time-letter elimination on positive slabs includes the left derivative at the terminal face
(`Yang-Mills_Global.tex`, L3072–3098 and L8462–8498).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a positive slab, evaluation on a fixed vector commutes with each terminal letter,
including the within-derivative at the right endpoint. -/
private theorem terminalTime_apply (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {P : ℝ → Torus2 → E →L[ℝ] E} {a T : ℝ}
    (ha : 0 < a)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Ioc a T ×ˢ univ))
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => P p.1 (torusProj p.2))
      (Ioc a T ×ˢ univ)) (w : List (Option (Fin 2))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      spaceTimeDerivativeWord (kernelTerminalAction act) B T P w p.1 (torusProj p.2))
      (Ioc a T ×ˢ univ) ∧
    ∀ r ∈ Ioc a T, ∀ z : Torus2, ∀ u : E,
      spaceTimeDerivativeWord (kernelTerminalAction act) B T P w r z u =
        spaceTimeDerivativeWord act B T (fun q x => P q x u) w r z := by
  induction w with
  | nil => exact ⟨hP, fun _ _ _ _ => rfl⟩
  | cons l w ih =>
    let U := spaceTimeDerivativeWord (kernelTerminalAction act) B T P w
    rcases ih with ⟨hU, hEval⟩
    cases l with
    | some i =>
      constructor
      · have hpart : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
            torusPartial i (U p.1) (torusProj p.2)) (Ioc a T ×ˢ univ) := by
          apply contDiffOn_of_locally_contDiffOn
          intro p hp
          obtain ⟨b, hab, hbp⟩ := exists_between hp.1.1
          have hsub : Icc b T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc a T ×ˢ univ :=
            fun q hq => ⟨⟨hab.trans_le hq.1.1, hq.1.2⟩, hq.2⟩
          refine ⟨Ioi b ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hbp, mem_univ _⟩, ?_⟩
          exact (contDiffOn_torusPartial_lift (hbp.trans_le hp.1.2) (f := U)
            (by simpa using hU.mono hsub) i).mono
            (fun q hq => ⟨⟨hq.2.1.le, hq.1.1.2⟩, hq.1.2⟩)
        have hBi :=
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hB
        have hAi := act.toContinuousBilinearMap.contDiff.comp_contDiffOn hBi
        exact hpart.add (hAi.clm_comp hU)
      · intro r hr z u
        have he : (fun x => U r x u) = spaceTimeDerivativeWord act B T (fun q x => P q x u) w r :=
          funext fun x => hEval r hr x u
        have hslice := contDiff_torusLift_slice (f := U) hU hr
        obtain ⟨ξ, rfl⟩ := torusProj_surjective z
        let L := ContinuousLinearMap.apply ℝ E u
        have hdu := (hslice.differentiable (by simp) ξ).hasFDerivAt
        have hd := L.hasFDerivAt.comp ξ hdu
        change HasFDerivAt ((fun x => U r x u) ∘ torusProj) _ ξ at hd
        change (covD (kernelTerminalAction act) (B r) i (U r) (torusProj ξ)) u =
          covD act (B r) i _ (torusProj ξ)
        rw [← he]
        change torusPartial i (U r) (torusProj ξ) u + _ =
          torusPartial i (fun x => U r x u) (torusProj ξ) + _
        rw [torusPartial_torusProj hdu.differentiableAt, torusPartial_torusProj hd.differentiableAt,
          hd.fderiv]
        rfl
    | none =>
      let D := Ioc a T ×ˢ (univ : Set (Fin 2 → ℝ))
      let f (p : ℝ × (Fin 2 → ℝ)) := U p.1 (torusProj p.2)
      have hset (r : ℝ) (hr : r ∈ Ioc a T) : Ioc a T =ᶠ[𝓝 r] Ioc 0 T := by
        filter_upwards [Ioi_mem_nhds hr.1] with q hq
        exact propext ⟨fun h => ⟨ha.trans h.1, h.2⟩, fun h => ⟨hq, h.2⟩⟩
      have hI (r : ℝ) (hr : r ∈ Ioc a T) : r ∈ Ioc (0 : ℝ) T := ⟨ha.trans hr.1, hr.2⟩
      have hderiv (r : ℝ) (hr : r ∈ Ioc a T) (ξ : Fin 2 → ℝ) :
          HasDerivWithinAt (fun q => U q (torusProj ξ))
            (fderivWithin ℝ f D (r, ξ) (1, 0)) (Ioc a T) r := by
        have hline : HasDerivAt (fun q => (q, ξ)) (1, 0) r := by
          simpa using (hasFDerivAt_prodMk_left (𝕜 := ℝ) r ξ).hasDerivAt
        have hd := (hU.differentiableOn (by simp) (r, ξ) ⟨hr, mem_univ ξ⟩).hasFDerivWithinAt
        have hmaps : MapsTo (fun q => (q, ξ)) (Ioc a T) D := fun q hq => ⟨hq, mem_univ ξ⟩
        exact hd.comp_hasDerivWithinAt r hline.hasDerivWithinAt hmaps
      constructor
      · have hD := hU.fderivWithin (m := (⊤ : ℕ∞))
          ((uniqueDiffOn_Ioc a T).prod uniqueDiffOn_univ) (by simp)
        let direction : ℝ × (Fin 2 → ℝ) := (1, 0)
        let eval := ContinuousLinearMap.apply ℝ (E →L[ℝ] E) direction
        apply (eval.contDiff.comp_contDiffOn hD).congr
        rintro ⟨r, ξ⟩ hr
        exact ((hderiv r hr.1 ξ).congr_set (hset r hr.1)).derivWithin
          (uniqueDiffOn_Ioc 0 T r (hI r hr.1))
      · intro r hr z u
        obtain ⟨ξ, rfl⟩ := torusProj_surjective z
        have hd := hderiv r hr ξ
        have hu := (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp_hasDerivWithinAt r hd
        have he := hu.congr (fun q hq => (hEval q hq (torusProj ξ) u).symm)
          (hEval r hr (torusProj ξ) u).symm
        simp only [spaceTimeDerivativeWord]
        rw [((hd.congr_set (hset r hr)).derivWithin (uniqueDiffOn_Ioc 0 T r (hI r hr)))]
        exact ((he.congr_set (hset r hr)).derivWithin (uniqueDiffOn_Ioc 0 T r (hI r hr))).symm

/-- Bound the terminal curvature supremum by its time average using scalar heat domination. -/
private theorem terminalTime_curvatureSup (S : YMHSetting n 𝔤 V) {T t : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (ht : t ∈ Ioc (0 : ℝ) T) :
    ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (B t) x)) ≤
      ENNReal.ofReal t⁻¹ * curvNorm S B (fun r => curvature S (B r)) 0 T 0 := by
  let G r := curvature S (B r)
  let X (r : ℝ) := ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (G r x))
  have hmono (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) : X t ≤ X s := by
    rcases hs.2.eq_or_lt with rfl | hst
    · exact le_rfl
    by_cases hX : X s = ⊤
    · rw [hX]
      exact le_top
    have hcurv := isClassicalSolOn_curvature01 S hs.1 hst ht.2 hB
    obtain ⟨U, -, hU, hUc⟩ := kernel_bundle_classical hst.le hcurv
    have hBs (r : ℝ) (hr : r ∈ Ioo s t) : ContDiff ℝ 1 (B r ∘ torusProj) :=
      (contDiff_torusLift_slice (f := B) hB.1
        ⟨hs.1.trans hr.1, hr.2.le.trans ht.2⟩).of_le (by simp)
    let nrm : C(𝔤, ℝ) := ⟨fun v => ‖v‖, continuous_norm⟩
    have hheat (x : Torus2) := norm_le_flatHeatEvolution_of_isClassicalSolOn_covLap
      S.bracket S.inner_bracket_left hst.le hBs hUc x
    have hsp (x : Torus2) : nrm.comp (U s) x ≤ (X s).toReal := by
      change ‖U s x‖ ≤ (X s).toReal
      rw [congrFun (hU s ⟨le_rfl, hst.le⟩) x, ← twoFormNorm_curvature_eq_norm S (B s) x]
      exact (ENNReal.ofReal_le_iff_le_toReal hX).mp
        (le_iSup (fun z => ENNReal.ofReal (twoFormNorm (G s z))) x)
    refine iSup_le fun x => ?_
    have h := pointwise_flatHeat_mono (Real.toNNReal (t - s))
      (g := ContinuousMap.const Torus2 (X s).toReal) hsp x
    rw [flatHeatEvolution_const] at h
    rw [twoFormNorm_curvature_eq_norm]
    apply (ENNReal.ofReal_le_iff_le_toReal hX).mpr
    rw [← congrFun (hU t ⟨hst.le, le_rfl⟩) x]
    exact (hheat x).trans h
  change X t ≤ ENNReal.ofReal t⁻¹ * curvNorm S B G 0 T 0
  have havg : X t ≤ ENNReal.ofReal t⁻¹ * twoFormL1LinfNorm G 0 t := by
    change X t ≤ ENNReal.ofReal t⁻¹ * (∫⁻ s in Icc (0 : ℝ) t, X s)
    rw [ENNReal.ofReal_inv_of_pos ht.1, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht.1).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
    calc
      X t * ENNReal.ofReal t = ∫⁻ _ in Ioc (0 : ℝ) t, X t := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ ≤ ∫⁻ s in Ioc (0 : ℝ) t, X s := setLIntegral_mono' measurableSet_Ioc hmono
      _ ≤ ∫⁻ s in Icc (0 : ℝ) t, X s := lintegral_mono_set Ioc_subset_Icc_self
  exact havg.trans (mul_le_mul' le_rfl ((twoFormL1LinfNorm_mono le_rfl ht.2).trans
    (twoFormL1LinfNorm_le_curvNorm S B G 0 T 0)))

/-- Curvature words at time `t` are bounded at any positive scale `δ ≤ t`. -/
private theorem terminalTime_curvature (S : YMHSetting n 𝔤 V) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T t δ F : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B → t ≤ T → 0 < δ → δ ≤ t → 0 ≤ F →
      curvNorm S B (fun r => curvature S (B r)) 0 T k ≤ ENNReal.ofReal F →
      ∀ x : Torus2,
      ((covariantDerivativeWords k).map fun w =>
        ‖covariantDerivativeWord S.bracket (B t)
          (fun z => curvature S (B t) z 0 1) w x‖).sum ≤
        C * ((1 + F) * (Real.sqrt δ)⁻¹) ^ (k + 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_sum_norm_covariantDerivativeWord_curvature01_le
    (n := n) (𝔤 := 𝔤) (V := V) k
  let D := max 1 (4 * ‖S.bracket.toContinuousBilinearMap‖)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C * D ^ k * Real.sqrt 2 ^ (k + 2), by positivity, ?_⟩
  intro T t δ F B hB htT hd hdt hF hnorm x
  let a := t / 2
  let G r := curvature S (B r)
  let N := scalarTerminalWordCurvatureControl S S.bracket B a t k
  have ht := hd.trans_le hdt
  have ha : 0 < a := by dsimp [a]; positivity
  have hat : a < t := by dsimp [a]; linarith
  have hnorm' (l : ℕ) (hl : l ≤ k) : curvNorm S B G 0 T l ≤ ENNReal.ofReal F :=
    (curvNorm_mono_k S B G 0 T hl).trans hnorm
  have hM (z : Torus2) : ‖G a z 0 1‖ ≤ F * a⁻¹ := by
    have hz := (le_iSup (fun z => ENNReal.ofReal (twoFormNorm (G a z))) z).trans
      (terminalTime_curvatureSup S hB ⟨ha, hat.le.trans htT⟩)
    rw [twoFormNorm_curvature_eq_norm] at hz
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hF (inv_nonneg.mpr ha.le))).mp
    rw [ENNReal.ofReal_mul hF, mul_comm]
    exact hz.trans (mul_le_mul_of_nonneg_left (hnorm' 0 (Nat.zero_le _)) zero_le)
  have hN : N ≤ D * F := by
    have h := (ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn
      S S.bracket hB ha hat htT k).trans
      (mul_le_mul_of_nonneg_left ((curvNorm_mono_interval S B G ha.le htT (k - 1)).trans
        (hnorm' _ (Nat.sub_le _ _))) zero_le)
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD.le hF)).mp
    rw [ENNReal.ofReal_mul hD.le]
    exact h.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le)
  have hN₀ : 0 ≤ N := (exists_terminal_window_scalarWordCurvatureRate_le
    S S.bracket hB ha hat htT k).1
  have hGain : 1 + N ≤ D * (1 + F) := by
    rw [mul_add, mul_one]
    exact add_le_add (le_max_left _ _) hN
  have haInv : a⁻¹ = ((Real.sqrt a)⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt ha.le]
  have hRate : (Real.sqrt a)⁻¹ ≤ Real.sqrt 2 * (Real.sqrt δ)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hd), one_mul]
    exact (Real.sqrt_le_sqrt hdt).trans_eq (by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show 2 * a = t by dsimp [a]; ring])
  refine (hbound S hB ht htT hM x).trans ?_
  change C * (1 + N) ^ k * (F * a⁻¹) / Real.sqrt a ^ k ≤ _
  rw [div_eq_mul_inv, ← inv_pow, haInv]
  calc
    _ = C * (1 + N) ^ k * F * ((Real.sqrt a)⁻¹) ^ (k + 2) := by
      rw [pow_add]
      ring
    _ ≤ C * (D * (1 + F)) ^ k * (1 + F) ^ 2 *
        (Real.sqrt 2 * (Real.sqrt δ)⁻¹) ^ (k + 2) := by
      have hF₂ : F ≤ (1 + F) ^ 2 := by nlinarith
      gcongr
    _ = _ := by rw [pow_add ((1 + F) * _), mul_pow, mul_pow, mul_pow]; ring

private theorem terminalTime_order_cons (a : Option (Fin 2)) (w : List (Option (Fin 2))) :
    parabolicOrder (a :: w) = a.elim 2 (fun _ => 1) + parabolicOrder w := by
  simp [parabolicOrder]

private theorem terminalTime_order_zero_iff (w : List (Option (Fin 2))) :
    parabolicOrder w = 0 ↔ w = [] := by
  rcases w with _ | ⟨a, w⟩
  · simp [parabolicOrder]
  · rcases a with _ | i <;> simp [terminalTime_order_cons]

private theorem terminalTime_mem_words_iff : ∀ (m : ℕ) (w : List (Option (Fin 2))),
    w ∈ spaceTimeWords m ↔ parabolicOrder w = m
  | 0, w => by
      rw [terminalTime_order_zero_iff]
      simp [spaceTimeWords]
  | 1, w => by
      rcases w with _ | ⟨a, w⟩
      · simp [spaceTimeWords, parabolicOrder]
      · rcases a with _ | i
        · simp [spaceTimeWords, terminalTime_order_cons]
          omega
        · have h := terminalTime_order_zero_iff w
          fin_cases i <;> simp [spaceTimeWords, terminalTime_order_cons, h]
  | m + 2, w => by
      rcases w with _ | ⟨a, w⟩
      · simp [spaceTimeWords, parabolicOrder]
      · have h1 := terminalTime_mem_words_iff (m + 1) w
        have h0 := terminalTime_mem_words_iff m w
        rcases a with _ | i
        · simp [spaceTimeWords, terminalTime_order_cons, h0]
          omega
        · fin_cases i <;> simp [spaceTimeWords, terminalTime_order_cons, h1] <;> omega

omit [FiniteDimensional ℝ 𝔤] in
private theorem mixedKernelRow_terminal_eq (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K : OperatorKernel E) (T s t : ℝ) (y : Torus2)
    (w : List (Fin 2)) (x : Torus2) :
    mixedKernelRow act B K T (w.map some) [] 0 s y t x =
      covariantDerivativeKernelWord act (B t) (K s y t) w x := by
  change spaceTimeDerivativeWord (kernelTerminalAction act) B T (K s y) (w.map some) t x = _
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, spaceTimeDerivativeWord, covariantDerivativeKernelWord]
    rw [funext ih]
    rfl

/-- A single terminal time letter on a kernel row, applied to a vector, is the within-derivative
of the scalar column on the positive slab `(a, T]`, including the right endpoint. -/
theorem mixedKernelRow_terminalTime_apply_derivWithin (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {K : OperatorKernel E} {T s a t : ℝ}
    (ha : 0 < a) (ht : t ∈ Ioc a T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Ioc a T ×ˢ univ))
    (y : Torus2)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K s y p.1 (torusProj p.2)) (Ioc a T ×ˢ univ))
    (x : Torus2) (u : E) :
    mixedKernelRow act B K T [none] [] 0 s y t x u =
      derivWithin (fun r => K s y r x u) (Ioc 0 T) t := by
  change spaceTimeDerivativeWord (kernelTerminalAction act) B T (K s y) [none] t x u = _
  rw [(terminalTime_apply act ha hB hK [none]).2 t ht x u]
  rfl

/-- For `a < t < T` the terminal time letter is the ordinary time derivative of the column. -/
theorem mixedKernelRow_terminalTime_apply_deriv (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {K : OperatorKernel E} {T s a t : ℝ}
    (ha : 0 < a) (hat : a < t) (htT : t < T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Ioc a T ×ˢ univ))
    (y : Torus2)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K s y p.1 (torusProj p.2)) (Ioc a T ×ˢ univ))
    (x : Torus2) (u : E) :
    mixedKernelRow act B K T [none] [] 0 s y t x u = deriv (fun r => K s y r x u) t := by
  rw [mixedKernelRow_terminalTime_apply_derivWithin act ha ⟨hat, htT.le⟩ hB y hK x u]
  exact derivWithin_of_mem_nhds (Ioc_mem_nhds (ha.trans hat) htT)

/-- For the curvature heat kernel and `s < a < t < b ≤ T`, a terminal time letter on the kernel
row applied to `u` is the actual curvature-column derivative `covLapCurv` of the column. -/
theorem mixedKernelRow_terminalTime_apply_covLapCurv (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s a b t T : ℝ} (hs : 0 < s) (hsa : s < a) (hat : a < t) (htb : t < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a T ×ˢ univ))
    {K : OperatorKernel (OneFormVal E)} (hK : IsCovHeatKernelCurv S act T B K)
    (y x : Torus2) (u : OneFormVal E) :
    mixedKernelRow (oneFormAct act) B K T [none] [] 0 s y t x u =
      covLapCurv S act (B t) (fun z => K s y t z u) x := by
  have ha := hs.trans hsa
  have hP : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K s y p.1 (torusProj p.2)) (Ioc a T ×ˢ univ) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact hK.1.comp (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_fst.prodMk contDiff_snd))).contDiffOn
      (fun _ hr => ⟨hs, hsa.trans hr.1.1, hr.1.2⟩)
  have hv := isClassicalSolOn_isCovHeatKernelCurv_column S act hskew hs hsa (hat.trans htb) hb
    hB hK y u
  have hd := hv.2 t (by rw [interior_Icc]; exact ⟨hat, htb⟩) x
  rw [mixedKernelRow_terminalTime_apply_deriv (oneFormAct act) ha hat (htb.trans_le hb)
    (hB.mono (prod_mono_left Ioc_subset_Icc_self)) y hP x u]
  exact hd.deriv

/-- TeX L3072–3098 and L8462–8498. Eliminate terminal time letters with the curvature
potential and a curvature-scaled spatial rate, including the left derivative at the terminal face.
-/
theorem exists_isCovHeatKernelCurv_terminalSpaceTimeWord_gaussian (S : YMHSetting n 𝔤 V)
    :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
        {K : OperatorKernel (OneFormVal 𝔤)}, IsYMFlowOn S (Ioc 0 T) B →
        IsCovHeatKernelCurv S S.bracket T B K →
        0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (w : List (Option (Fin 2))), parabolicOrder w = j → ∀ y x : Torus2,
        ‖mixedKernelRow (oneFormAct S.bracket) B K T w [] 0 s y t x‖ₑ ≤
          mixedLagGaussianBound S B T C₀ C c s t j 0 y x := by
  classical
  filter_upwards [exists_isCovHeatKernelCurv_terminalWord_gaussian S] with C₀ hspatial
  obtain ⟨hC₀, c, hc, hspatial⟩ := hspatial
  refine ⟨hC₀, c, hc, ?_⟩
  choose Cs hCs hsp using hspatial
  intro j
  obtain ⟨Ce, hCe, helim⟩ :=
    exists_sum_norm_spaceTimeDerivativeWord_covLapCurv_le_of_scaled_at
      S S.bracket S.bracket_act j
  choose Cf hCf hcurv using terminalTime_curvature S
  let Kf := ∑ k ∈ Finset.range (j + 1), Cf k
  let A (k : ℕ) := ((covariantDerivativeWords k).length : ℝ) * Cs k
  let D := 1 + ∑ k ∈ Finset.range (j + 1), A k
  have hKf : 0 ≤ Kf := Finset.sum_nonneg fun k _ => (hCf k).le
  have hA (k : ℕ) : 0 ≤ A k := mul_nonneg (Nat.cast_nonneg _) (hCs k).le
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ => hA k)
  let C := Cs 0 + Ce * (1 + Kf) ^ j * D
  have hCs₀ := hCs 0
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro B T s t K hB hK hs hst ht hlag w hw y x
  have hmem := (terminalTime_mem_words_iff j w).mpr hw
  -- The empty word uses the spatial estimate even when the curvature norm is infinite.
  by_cases hj : j = 0
  · have hw' : w = [] := by simpa only [hj, spaceTimeWords, List.mem_singleton] using hmem
    subst w
    have hC' : Cs 0 ≤ C := le_add_of_nonneg_right (by positivity)
    refine (hsp 0 hB hK hs hst ht hlag [] rfl y x).trans ?_
    rw [hj]
    unfold mixedLagGaussianBound
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hC') le_rfl)
      le_rfl) le_rfl
  -- Write both Gaussian bounds at the same lag scale.
  let act := oneFormAct S.bracket
  let G r := curvature S (B r)
  let M := curvNorm S B G 0 T j
  let H := gronwallFactor C₀ G s t
  let L := (Real.sqrt (t - s))⁻¹
  let g := Real.exp (-(c * dist x y ^ 2 / (t - s)))
  have hδ := sub_pos.mpr hst
  have hL : 0 < L := inv_pos.mpr (Real.sqrt_pos.2 hδ)
  have hg : 0 < g := Real.exp_pos _
  have hpow (k : ℕ) : L ^ (k + 2) = (t - s) ^ (-((k : ℝ) + 2) / 2) := by
    dsimp only [L]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hδ.le, ← Real.rpow_mul_natCast hδ.le]
    congr 1
    push_cast
    ring
  have hgaussian (Q : ℝ) (k : ℕ) :
      mixedLagGaussianBound S B T C₀ Q c s t k 0 y x =
        ENNReal.ofReal Q * H * (1 + curvNorm S B G 0 T k) ^ k *
          ENNReal.ofReal (L ^ (k + 2) * g) := by
    simp only [mixedLagGaussianBound, max_zero, Nat.add_zero, Nat.cast_zero, neg_zero,
      zero_div, Real.rpow_zero, one_mul, ← hpow k, H, G, g]
  have hH₁ : 1 ≤ H := one_le_gronwallFactor hC₀ G s t
  have hHpos : 0 < H := zero_lt_one.trans_le hH₁
  have hfactor : ENNReal.ofReal (L ^ (j + 2) * g) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [hgaussian]
  change _ ≤ ENNReal.ofReal C * H * (1 + M) ^ j * ENNReal.ofReal (L ^ (j + 2) * g)
  by_cases hH : H = ⊤
  · have hMpos : (1 + M) ^ j ≠ 0 := (zero_lt_one.trans_le (one_le_pow₀ le_self_add)).ne'
    rw [hH, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne', ENNReal.top_mul hMpos,
      ENNReal.top_mul hfactor]
    exact le_top
  by_cases hM : M = ⊤
  · rw [hM, add_top, ENNReal.top_pow hj,
      ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hC).ne' hHpos.ne'),
      ENNReal.top_mul hfactor]
    exact le_top
  -- The remaining Gronwall and curvature factors are finite.
  let F := M.toReal
  let R := (1 + F) * L
  let W := H.toReal * (L ^ 2 * g)
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hF' : ENNReal.ofReal F = M := ENNReal.ofReal_toReal hM
  have hOF : ENNReal.ofReal (1 + F) = 1 + M := by
    rw [ENNReal.ofReal_add zero_le_one hF, ENNReal.ofReal_one, hF']
  have hR : 0 < R := by dsimp [R]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hscale (Q : ℝ) (hQ : 0 ≤ Q) (k : ℕ) :
      ENNReal.ofReal (Q * W * R ^ k) =
        ENNReal.ofReal Q * H * (1 + M) ^ k * ENNReal.ofReal (L ^ (k + 2) * g) := by
    have hreal : Q * W * R ^ k = Q * H.toReal * (1 + F) ^ k * (L ^ (k + 2) * g) := by
      dsimp only [W, R]
      rw [mul_pow, pow_add L]
      ring
    rw [hreal, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hQ, ENNReal.ofReal_toReal hH, ENNReal.ofReal_pow (by positivity), hOF]
  have hFwords (k : ℕ) (hk : k ≤ j) :=
    (hcurv k hB ht hδ (sub_le_self _ hs.le) hF
      (by rw [hF']; exact curvNorm_mono_k S B G 0 T hk) x).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun l _ => (hCf l).le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) (pow_nonneg hR.le (k + 2)))
  have hspatial (k : ℕ) (hk : k ≤ j) (q : List (Fin 2)) (hq : q.length = k) :
      ‖covariantDerivativeKernelWord act (B t) (K s y t) q x‖ ≤ Cs k * W * R ^ k := by
    have h := hsp k hB hK hs hst ht hlag q hq y x
    rw [mixedKernelRow_terminal_eq, ← ofReal_norm, hgaussian] at h
    have hmono : (1 + curvNorm S B G 0 T k) ^ k ≤ (1 + M) ^ k :=
      pow_le_pow_left' (add_le_add le_rfl (curvNorm_mono_k S B G 0 T hk)) k
    have hCsₖ := (hCs k).le
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [hscale (Cs k) (hCs k).le k]
    exact h.trans (mul_le_mul' (mul_le_mul' le_rfl hmono) le_rfl)
  -- Place the kernel column on a slab strictly after the source time.
  let a := (s + t) / 2
  have hsa : s < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have ha := hs.trans hsa
  have haT := hat.trans_le ht
  have hBslab := hB.1.mono (prod_mono_left
    (show Icc a T ⊆ Ioc 0 T from fun _ hr => ⟨ha.trans_le hr.1, hr.2⟩))
  have hBs := contDiff_torusLift_slice (f := B) hB.1 ⟨hs.trans hst, ht⟩
  have hP : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K s y p.1 (torusProj p.2)) (Ioc a T ×ˢ univ) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact hK.1.comp (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_fst.prodMk contDiff_snd))).contDiffOn
      (fun _ hr => ⟨hs, hsa.trans hr.1.1, hr.1.2⟩)
  have hPs := contDiff_torusLift_slice (f := K s y) hP ⟨hat, ht⟩
  change ‖spaceTimeDerivativeWord (kernelTerminalAction act) B T (K s y) w t x‖ₑ ≤ _
  rw [← hscale C hC.le j, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [(terminalTime_apply act ha
    (hBslab.mono (prod_mono_left Ioc_subset_Icc_self)) hP w).2 t ⟨hat, ht⟩ x u]
  let v r z := K s y r z u
  have hv := isClassicalSolOn_isCovHeatKernelCurv_column
    S S.bracket S.inner_bracket_left hs hsa haT le_rfl hBslab hK y u
  have hV (k : ℕ) (hk : k ≤ j) :
      ((covariantDerivativeWords k).map fun q =>
        ‖covariantDerivativeWord act (B t) (v t) q x‖).sum ≤ D * W * ‖u‖ * R ^ k := by
    have hterm (q : List (Fin 2)) (hq : q ∈ covariantDerivativeWords k) :
        ‖covariantDerivativeWord act (B t) (v t) q x‖ ≤ Cs k * W * R ^ k * ‖u‖ := by
      rw [← covariantDerivativeKernelWord_apply_of_contDiff act hBs hPs q x u]
      exact ((covariantDerivativeKernelWord act (B t) (K s y t) q x).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hspatial k hk q (mem_covariantDerivativeWords_iff.mp hq))
          (norm_nonneg _))
    calc
      _ ≤ ((covariantDerivativeWords k).map fun _ =>
          Cs k * W * R ^ k * ‖u‖).sum := List.sum_le_sum hterm
      _ = A k * W * ‖u‖ * R ^ k := by
        rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
        dsimp only [A]
        ring
      _ ≤ D * W * ‖u‖ * R ^ k := by
        have hAD : A k ≤ D :=
          (Finset.single_le_sum (fun l _ => hA l)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
            (le_add_of_nonneg_left zero_le_one)
        gcongr
  have hl := helim hB ha haT hv ⟨hat, ht⟩ x hKf (by positivity) hR hFwords hV
  let f (q : List (Option (Fin 2))) := ‖spaceTimeDerivativeWord act B T v q t x‖
  have hsingle : f w ≤ ((spaceTimeWords j).map f).sum := by
    refine List.single_le_sum (fun r hr => ?_) _ (List.mem_map_of_mem hmem)
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hr
    exact norm_nonneg _
  refine hsingle.trans (hl.trans ?_)
  calc
    _ = (Ce * (1 + Kf) ^ j * D) * W * R ^ j * ‖u‖ := by ring
    _ ≤ _ := by
      have hDC : Ce * (1 + Kf) ^ j * D ≤ C := le_add_of_nonneg_left hCs₀.le
      gcongr

end YangMillsGlobal.Proofs
