/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System

import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Deterministic.SystemPositiveSlab
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
import YangMillsGlobal.Heat.PositiveTimeEvolution

/-! # Continuation of the deterministic system

The common weighted prefix bound gives uniform first-jet restarts on a positive slab.
Uniqueness on the overlap extends the classical solution to the full horizon (L6921).
-/

public section

open Filter Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A common weighted jet bound controls the ordinary first-jet norm away from zero. -/
private theorem exists_uniform_firstJet_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {d T α : ℝ}
    (hd : 0 < d) (hdT : d < T) (hT₁ : T ≤ 1) (hα : α ∈ Icc 0 (1 / 2))
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) {M : ℝ≥0∞} (hM : M < ⊤) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {U a : ℝ}, U ≤ T → a ∈ Icc d U →
      ∀ {u : ℝ → Torus2 → E},
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
        (Ioc 0 U ×ˢ univ) →
      deterministicContinuityNorm act B U α u ≤ M →
      ∀ h : ContDiff ℝ 1 (u a ∘ torusProj), ‖torusFirstJet (u a) h‖ ≤ K := by
  have hslab : Icc d T ⊆ Ioc 0 T := fun _ ht => ⟨hd.trans_le ht.1, ht.2⟩
  obtain ⟨R, hR, hBg⟩ := exists_bound_torusLift_slab
    (hB.continuousOn.mono (prod_mono hslab Subset.rfl))
  let w := d ^ (3 / 4 : ℝ)
  let Q := M.toReal / w
  let L := act.toContinuousBilinearMap
  have hw : 0 < w := Real.rpow_pos_of_pos hd _
  have hQ : 0 ≤ Q := div_nonneg ENNReal.toReal_nonneg hw.le
  have hK : Q ≤ Q + ‖L‖ * R * Q := le_add_of_nonneg_right (by positivity)
  refine ⟨2 * (Q + ‖L‖ * R * Q), by positivity, ?_⟩
  intro U a hUT ha u hu huM h
  have haU : a ∈ Ioc 0 U := ⟨hd.trans_le ha.1, ha.2⟩
  have hcmp := (deterministicContinuityNorm_compare_pointwise_jets (a := α) act
    (haU.1.trans_le haU.2) (hB.mono (prod_mono (Ioc_subset_Ioc_right hUT) Subset.rfl)) hu).1
  have hjet (j : Fin 3) (hj : (j : ℕ) ≤ 1) (x : Torus2) :
      deterministicForceJetSize act (B a) (u a) x j ≤ Q := by
    let f (i : Fin 3) (t : ℝ) (y : Torus2) := ENNReal.ofReal
      (t ^ ((((i : ℕ) : ℝ) + α) / 2) * deterministicForceJetSize act (B t) (u t) y i)
    have hpoint : f j a x ≤ M :=
      (le_iSup_of_le j (le_iSup_of_le a (le_iSup_of_le haU (le_iSup (f j a) x)))).trans
        (hcmp.trans huM)
    have hreal := (ENNReal.ofReal_le_iff_le_toReal hM.ne).mp hpoint
    have hj' : ((j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hj
    have hlower : w ≤ a ^ ((((j : ℕ) : ℝ) + α) / 2) :=
      (Real.rpow_le_rpow_of_exponent_ge hd (hdT.le.trans hT₁) (by linarith [hα.2])).trans
        (Real.rpow_le_rpow hd.le ha.1 (div_nonneg (add_nonneg (by positivity) hα.1) zero_le_two))
    exact (le_div_iff₀ hw).mpr (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hlower (List.sum_nonneg (by
        intro r hr
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
        exact norm_nonneg _))).trans hreal)
  have hval (x : Torus2) : ‖u a x‖ ≤ Q := by
    simpa [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord] using
      hjet 0 (by decide) x
  have hcov (x : Torus2) (j : Fin 2) : ‖covD act (B a) j (u a) x‖ ≤ Q := by
    have hsum : ‖covD act (B a) 0 (u a) x‖ + ‖covD act (B a) 1 (u a) x‖ ≤ Q := by
      simpa [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord] using
        hjet 1 (by decide) x
    fin_cases j
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans hsum
    · exact (le_add_of_nonneg_left (norm_nonneg _)).trans hsum
  refine norm_torusFirstJet_le h (hQ.trans hK) (fun x => (hval x).trans hK) fun x j => ?_
  have hact : ‖act (B a x j) (u a x)‖ ≤ ‖L‖ * R * Q := by
    calc
      _ = ‖L (B a x j) (u a x)‖ := rfl
      _ ≤ ‖L‖ * ‖B a x j‖ * ‖u a x‖ := L.le_opNorm₂ _ _
      _ ≤ ‖L‖ * R * Q := by
        gcongr
        · exact (PiLp.norm_apply_le (B a x) j).trans (hBg a ⟨ha.1, ha.2.trans hUT⟩ x)
        · exact hval x
  rw [show torusPartial j (u a) x = covD act (B a) j (u a) x - act (B a x j) (u a x) by
    rw [covD, add_sub_cancel_right]]
  exact (norm_sub_le _ _).trans (add_le_add (hcov x j) hact)

/-- Finiteness persists when the added positive slab is smooth. -/
private theorem continuityNorm_lt_top_of_prefix
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {U b α : ℝ} (hU : 0 < U) (hUb : U < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 b ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 b ×ˢ univ)) (hfin : deterministicContinuityNorm act B U α u < ⊤) :
    deterministicContinuityNorm act B b α u < ⊤ := by
  let jet (j : Fin 3) (t : ℝ) (x : Torus2) :=
    t ^ ((((j : ℕ) : ℝ) + α) / 2) * deterministicForceJetSize act (B t) (u t) x j
  let P (s : ℝ) := ⨆ (j : Fin 3) (t ∈ Ioc 0 s) (x : Torus2), ENNReal.ofReal (jet j t x)
  have hsub : Ioc 0 U ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 b ×ˢ univ :=
    prod_mono (Ioc_subset_Ioc_right hUb.le) Subset.rfl
  have hP : P U < ⊤ := ((deterministicContinuityNorm_compare_pointwise_jets (a := α) act
    hU (hB.mono hsub) (hu.mono hsub)).1).trans_lt hfin
  have hslab : Icc U b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 b ×ˢ univ :=
    prod_mono (fun _ ht => ⟨hU.trans_le ht.1, ht.2⟩) Subset.rfl
  have hbounded (j : Fin 3) : ∃ R : ℝ, ∀ t ∈ Icc U b, ∀ x, jet j t x ≤ R := by
    have hc : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => jet j z.1 (torusProj z.2))
        (Icc U b ×ˢ univ) := by
      unfold jet deterministicForceJetSize
      refine (continuousOn_fst.rpow_const (s := Icc U b ×ˢ (univ : Set (Fin 2 → ℝ)))
        (fun z hz => Or.inl (hU.trans_le hz.1.1).ne')).mul ?_
      generalize covariantDerivativeWords (j : ℕ) = words
      induction words with
      | nil => exact continuousOn_const
      | cons w ws ih =>
        have hw := contDiffOn_covariantDerivativeWord act hUb (hB.mono hslab) (hu.mono hslab) w
        exact hw.continuousOn.norm.add ih
    obtain ⟨R, _, hR⟩ := exists_bound_torusLift_slab hc
    exact ⟨R, fun t ht x => (le_abs_self _).trans (hR t ht x)⟩
  have hPb : P b < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    unfold P
    refine iSup_ne_top fun j => ?_
    obtain ⟨R, hR⟩ := hbounded j
    refine (lt_of_le_of_lt ?_ (max_lt hP (ENNReal.ofReal_lt_top (r := R)))).ne
    refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
    by_cases htU : t ≤ U
    · have hpoint : ENNReal.ofReal (jet j t x) ≤ P U :=
        le_iSup_of_le j (le_iSup_of_le t (le_iSup_of_le (show t ∈ Ioc 0 U from
          ⟨ht.1, htU⟩) (le_iSup (fun y => ENNReal.ofReal (jet j t y)) x)))
      exact hpoint.trans (le_max_left _ _)
    · exact (ENNReal.ofReal_le_ofReal (hR t ⟨(le_of_not_ge htU), ht.2⟩ x)).trans
        (le_max_right _ _)
  exact (deterministicContinuityNorm_compare_pointwise_jets (a := α) act
    (hU.trans hUb) hB hu).2.trans_lt (ENNReal.mul_lt_top (by norm_num) hPb)

/-- Agreement on the two slabs gives one classical equation through the overlap. -/
private theorem isClassicalSolOn_of_agreeing_slabs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a U b : ℝ}
    (haU : a < U)
    {L L₁ L₂ : ℝ → (Torus2 → E) → Torus2 → E} {u u₁ u₂ : ℝ → Torus2 → E}
    (h₁ : IsClassicalSolOn L₁ (Ioc 0 U) u₁) (h₂ : IsClassicalSolOn L₂ (Ioc a b) u₂)
    (hu₁ : EqOn u u₁ (Ioc 0 U)) (hu₂ : EqOn u u₂ (Ioc a b))
    (hL₁ : EqOn L L₁ (Ioc 0 U)) (hL₂ : EqOn L L₂ (Ioc a b)) :
    IsClassicalSolOn L (Ioc 0 b) u := by
  constructor
  · apply contDiffOn_of_locally_contDiffOn
    intro z hz
    by_cases hzU : z.1 < U
    · refine ⟨Iio U ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hzU, mem_univ _⟩, ?_⟩
      exact h₁.1.congr_mono
        (fun y hy => congrFun (hu₁ ⟨hy.1.1.1, hy.2.1.le⟩) (torusProj y.2))
        (fun y hy => ⟨⟨hy.1.1.1, hy.2.1.le⟩, hy.1.2⟩)
    · have haz : a < z.1 := haU.trans_le (le_of_not_gt hzU)
      refine ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨haz, mem_univ _⟩, ?_⟩
      exact h₂.1.congr_mono (fun y hy => congrFun (hu₂ ⟨hy.2.1, hy.1.1.2⟩) (torusProj y.2))
        (fun y hy => ⟨⟨hy.2.1, hy.1.1.2⟩, hy.1.2⟩)
  · intro t ht x
    rw [interior_Ioc] at ht
    by_cases htU : t < U
    · have ht₁ : t ∈ Ioo 0 U := ⟨ht.1, htU⟩
      rw [hL₁ (Ioo_subset_Ioc_self ht₁), hu₁ (Ioo_subset_Ioc_self ht₁)]
      refine (h₁.2 t (by simpa only [interior_Ioc] using ht₁) x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht₁.1 ht₁.2] with s hs
      exact congrFun (hu₁ (Ioo_subset_Ioc_self hs)) x
    · have ht₂ : t ∈ Ioo a b := ⟨haU.trans_le (le_of_not_gt htU), ht.2⟩
      rw [hL₂ (Ioo_subset_Ioc_self ht₂), hu₂ (Ioo_subset_Ioc_self ht₂)]
      refine (h₂.2 t (by simpa only [interior_Ioc] using ht₂) x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht₂.1 ht₂.2] with s hs
      exact congrFun (hu₂ (Ioo_subset_Ioc_self hs)) x

/-- Internal (L6921). Continue with the same background if every finite classical prefix
has a common weighted bound. The initial short prefix is supplied by construction. -/
theorem exists_deterministicSystemSol_of_prefix_jet_bound (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {H₀ : TestDual V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hB : IsDeterministicBackground S κ T B₀ B)
    (hstart : ∃ U ∈ Ioc 0 T,
      ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
        IsDeterministicSystemSol S U B C H H₀ ∧ C 0 = 0 ∧
        deterministicContinuityNorm (oneFormAct S.bracket) B U 0 C < ⊤ ∧
        deterministicContinuityNorm (higgsAct S) B U κ H < ⊤)
    {M : ℝ≥0∞} (hM : M < ⊤)
    (hbound : ∀ U ∈ Ioc 0 T,
      ∀ {C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V},
      IsDeterministicSystemSol S U B C H H₀ →
      deterministicContinuityNorm (oneFormAct S.bracket) B U 0 C < ⊤ →
      deterministicContinuityNorm (higgsAct S) B U κ H < ⊤ →
      deterministicContinuityNorm (oneFormAct S.bracket) B U 0 C +
        deterministicContinuityNorm (higgsAct S) B U κ H ≤ M) :
    ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
      IsDeterministicSystemSol S T B C H H₀ ∧ C 0 = 0 ∧
      deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C +
        deterministicContinuityNorm (higgsAct S) B T κ H ≤ M := by
  classical
  let prefixes : Set ℝ := {U | U ∈ Ioc 0 T ∧
    ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
      IsDeterministicSystemSol S U B C H H₀ ∧ C 0 = 0 ∧
      deterministicContinuityNorm (oneFormAct S.bracket) B U 0 C < ⊤ ∧
      deterministicContinuityNorm (higgsAct S) B U κ H < ⊤}
  obtain ⟨U₀, hU₀, hstart₀⟩ := hstart
  have hmem₀ : U₀ ∈ prefixes := ⟨hU₀, hstart₀⟩
  have hbounded : BddAbove prefixes := ⟨T, fun _ h => h.1.2⟩
  have hTmem : T ∈ prefixes := by
    by_contra hmissing
    let d := U₀ / 2
    have hd : 0 < d := half_pos hU₀.1
    have hdU₀ : d < U₀ := half_lt_self hU₀.1
    have hdT := hdU₀.trans_le hU₀.2
    have hBs := hB.1.2.1.1
    have hBslab : Icc d T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
      prod_mono (fun _ h => ⟨hd.trans_le h.1, h.2⟩) Subset.rfl
    obtain ⟨KC, hKC, boundC⟩ := exists_uniform_firstJet_bound (oneFormAct S.bracket)
      hd hdT hT₁ (α := 0) ⟨le_rfl, by norm_num⟩ hBs hM
    obtain ⟨KH, hKH, boundH⟩ := exists_uniform_firstJet_bound (higgsAct S)
      hd hdT hT₁ ⟨hκ.le, hκ'.le⟩ hBs hM
    obtain ⟨ε, hε, restart⟩ := exists_deterministicSystemSol_restart_window S hd hdT hT₁
      (hBs.mono hBslab) (KC + KH) (add_nonneg hKC hKH)
    -- Choose the restart slice strictly inside the existing prefix.
    let Umax := sSup prefixes
    have hnear : max d (Umax - ε / 2) < Umax :=
      max_lt (hdU₀.trans_le (le_csSup hbounded hmem₀)) (by linarith)
    obtain ⟨U, hprefix, hnearU⟩ := exists_lt_of_lt_csSup ⟨U₀, hmem₀⟩ hnear
    have hUUmax := le_csSup hbounded hprefix
    have hUT : U < T := hprefix.1.2.lt_of_ne (fun heq => hmissing (heq ▸ hprefix))
    obtain ⟨hU, C, H, hsol, hC₀, hCfin, hHfin⟩ := hprefix
    obtain ⟨a, hneara, haU⟩ := exists_between hnearU
    have hda : d < a := (le_max_left _ _).trans_lt hneara
    have haε : Umax < a + ε := by
      have h := (le_max_right d (Umax - ε / 2)).trans_lt hneara
      linarith
    have h0a := hd.trans hda
    have haU' : a ∈ Ioc 0 U := ⟨h0a, haU.le⟩
    let b := min T (a + ε)
    have hbT : b ≤ T := min_le_left _ _
    have hUb : U < b := lt_min hUT (hUUmax.trans_lt haε)
    have hB_U := (isDeterministicBackground_mono_horizon hB hU.1 hU.2).1.2.1
    obtain ⟨_, hC, hH, htraceC, htraceH⟩ :=
      (isDeterministicSystemSol_iff_isExpanded S hB_U).mp hsol
    have hsC : ContDiff ℝ 1 (C a ∘ torusProj) :=
      (contDiff_torusLift_slice hC.1 haU').of_le (by simp)
    have hsH : ContDiff ℝ 1 (H a ∘ torusProj) :=
      (contDiff_torusLift_slice hH.1 haU').of_le (by simp)
    have hsum := hbound U hU hsol hCfin hHfin
    have hjet := add_le_add
      (boundC hU.2 ⟨hda.le, haU.le⟩ hC.1 ((self_le_add_right _ _).trans hsum) hsC)
      (boundH hU.2 ⟨hda.le, haU.le⟩ hH.1 ((self_le_add_left _ _).trans hsum) hsH)
    obtain ⟨C', H', hC', hH', JC', JH', hJ', hleft⟩ := restart a
      ⟨hda.le, haU.trans hUT⟩ (torusFirstJet (C a) hsC) (torusFirstJet (H a) hsH) hjet
    change IsClassicalSolOn _ (Ioc a b) C' at hC'
    change IsClassicalSolOn _ (Ioc a b) H' at hH'
    have hsub : Icc a U ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 U ×ˢ univ :=
      prod_mono (fun _ ht => ⟨h0a.trans_le ht.1, ht.2⟩) Subset.rfl
    obtain ⟨JC, hJC⟩ := exists_torusC1Path_of_contDiffOn haU (hC.1.mono hsub)
    obtain ⟨JH, hJH⟩ := exists_torusC1Path_of_contDiffOn haU (hH.1.mono hsub)
    let incl : C(Icc a U, Icc a b) :=
      ⟨Set.inclusion (Icc_subset_Icc_right hUb.le), continuous_inclusion _⟩
    have hinit : C a = C' a ∧ H a = H' a := by
      let t : Icc a b := ⟨a, le_rfl, (haU.trans hUb).le⟩
      obtain ⟨hc, hh⟩ := hJ' t
      obtain ⟨hjc, hjh⟩ := hleft t rfl
      have hc' := congrArg (fun J : torusC1Submodule (OneFormVal 𝔤) => ⇑J.1.1) hjc
      have hh' := congrArg (fun J : torusC1Submodule V => ⇑J.1.1) hjh
      exact ⟨(hc.trans hc').symm, (hh.trans hh').symm⟩
    have hsub₁ : Ioc a U ⊆ Ioc 0 U := Ioc_subset_Ioc_left h0a.le
    have hsub₂ : Ioc a U ⊆ Ioc a b := Ioc_subset_Ioc_right hUb.le
    have hagree := deterministicSystem_eqOn_of_eq_left S haU
      (hB_U.1.mono hsub)
      ⟨hC.1.mono (prod_mono hsub₁ Subset.rfl), fun t ht => hC.2 t (interior_mono hsub₁ ht)⟩
      ⟨hH.1.mono (prod_mono hsub₁ Subset.rfl), fun t ht => hH.2 t (interior_mono hsub₁ ht)⟩
      ⟨hC'.1.mono (prod_mono hsub₂ Subset.rfl),
        fun t ht => hC'.2 t (interior_mono hsub₂ ht)⟩
      ⟨hH'.1.mono (prod_mono hsub₂ Subset.rfl),
        fun t ht => hH'.2 t (interior_mono hsub₂ ht)⟩
      ⟨JC, JC'.comp incl, JH, JH'.comp incl,
        fun t => ⟨hJC t, (hJ' (incl t)).1, hJH t, (hJ' (incl t)).2⟩⟩ hinit
    let Cg : ℝ → Torus2 → OneFormVal 𝔤 := fun t => if t ≤ a then C t else C' t
    let Hg : ℝ → Torus2 → V := fun t => if t ≤ a then H t else H' t
    have hg₁ (t : ℝ) (ht : t ∈ Ioc 0 U) : Cg t = C t ∧ Hg t = H t := by
      by_cases hta : t ≤ a
      · simp [Cg, Hg, hta]
      · have h := hagree t ⟨(le_of_not_ge hta), ht.2⟩
        simp [Cg, Hg, hta, ← h.1, ← h.2]
    have hg₂ (t : ℝ) (ht : t ∈ Ioc a b) : Cg t = C' t ∧ Hg t = H' t := by
      simp [Cg, Hg, ht.1.not_ge]
    have hCg := isClassicalSolOn_of_agreeing_slabs haU hC hC'
      (fun t ht => (hg₁ t ht).1) (fun t ht => (hg₂ t ht).1)
      (L := fun t ψ x => covLapCurv S S.bracket (B t) ψ x +
        deterministicConnectionForce S (B t) ψ (Hg t) x)
      (fun t ht => by simp only [(hg₁ t ht).2]) (fun t ht => by simp only [(hg₂ t ht).2])
    have hHg := isClassicalSolOn_of_agreeing_slabs haU hH hH'
      (fun t ht => (hg₁ t ht).2) (fun t ht => (hg₂ t ht).2)
      (L := fun t φ x => covLap (higgsAct S) (B t) φ x +
        deterministicHiggsForce S (B t) (Cg t) φ x)
      (fun t ht => by simp only [(hg₁ t ht).1]) (fun t ht => by simp only [(hg₂ t ht).1])
    have h0b := hU.1.trans hUb
    have hfilter : 𝓝[Ioc 0 b] (0 : ℝ) = 𝓝[Ioc 0 U] (0 : ℝ) := by
      rw [nhdsWithin_Ioc_eq_nhdsGT h0b, nhdsWithin_Ioc_eq_nhdsGT hU.1]
    have hBg := (isDeterministicBackground_mono_horizon hB h0b hbT).1.2.1
    have hnew : IsDeterministicSystemSol S b B Cg Hg H₀ := by
      apply (isDeterministicSystemSol_iff_isExpanded S hBg).mpr
      refine ⟨h0b, hCg, hHg, ?_, ?_⟩
      · unfold HasUniformZeroInitialTrace at htraceC ⊢
        rw [hfilter]
        refine htraceC.congr' ?_
        filter_upwards [eventually_mem_nhdsWithin (s := Ioc 0 U)] with t ht
        rw [(hg₁ t ht).1]
      · intro φ
        have hh := htraceH φ
        rw [hfilter]
        refine hh.congr' ?_
        filter_upwards [eventually_mem_nhdsWithin (s := Ioc 0 U)] with t ht
        rw [(hg₁ t ht).2]
    have hnewC : Cg 0 = 0 := by simp [Cg, h0a.le, hC₀]
    have hCgfin := continuityNorm_lt_top_of_prefix (oneFormAct S.bracket) hU.1 hUb hBg.1 hCg.1
      (α := 0) (by rwa [deterministicContinuityNorm_congr_of_eqOn _ _ _
        (fun t ht => (hg₁ t ht).1)])
    have hHgfin := continuityNorm_lt_top_of_prefix (higgsAct S) hU.1 hUb hBg.1 hHg.1
      (α := κ) (by rwa [deterministicContinuityNorm_congr_of_eqOn _ _ _
        (fun t ht => (hg₁ t ht).2)])
    have hbmem : b ∈ prefixes := ⟨⟨h0b, hbT⟩, Cg, Hg, hnew, hnewC, hCgfin, hHgfin⟩
    -- A restart uncapped by T would give a prefix past the supremum.
    have hbUmax := le_csSup hbounded hbmem
    have hTε : T ≤ a + ε := by
      by_contra h
      change min T (a + ε) ≤ Umax at hbUmax
      rw [min_eq_right (le_of_not_ge h)] at hbUmax
      exact (not_le_of_gt haε) hbUmax
    exact hmissing (by simpa only [b, min_eq_left hTε] using hbmem)
  obtain ⟨_, C, H, hsol, hC₀, hCfin, hHfin⟩ := hTmem
  exact ⟨C, H, hsol, hC₀, hbound T ⟨hT, le_rfl⟩ hsol hCfin hHfin⟩

end YangMillsGlobal.Proofs

end
