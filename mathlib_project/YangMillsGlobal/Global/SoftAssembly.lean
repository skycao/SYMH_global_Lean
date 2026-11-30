/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNorm
public import YangMillsGlobal.Frozen.Main.IsGlobalSYMHSol
public import YangMillsGlobal.Global.ModifiedContracts
public import YangMillsGlobal.Global.ModifiedRandomStart
public import YangMillsGlobal.Global.StoppedPasting

import YangMillsGlobal.Global.DeterministicTimeMoments
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Assembly of the stopped global solution

The stopped slab construction supplies the global solution predicate in both
main theorems. At a deterministic time after a restart, the slab selected by
that construction also gives a gauge-norm bound in terms of the original durations.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem tendstoNegHolderUniformlyOn_congr_limit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ} {I : Set ℝ}
    {F : ℕ → ℝ → TestDual E} {u v : ℝ → TestDual E}
    (h : TendstoNegHolderUniformlyOn α I F u atTop) (he : EqOn u v I) :
    TendstoNegHolderUniformlyOn α I F v atTop := by
  unfold TendstoNegHolderUniformlyOn at h ⊢
  apply h.congr'
  exact Eventually.of_forall fun i => iSup_congr fun t =>
    iSup_congr fun ht => congrArg (fun z => negHolderNorm α (F i t - z)) (he ht)

/-- The approximation condition depends only on the limit paths on the actual slab. -/
theorem IsSYMHLimitOn.congr_limit {S : YMHSetting n 𝔤 V} {κ T : ℝ} {ρ : ℝ → ℝ}
    {Ap : TestDual (OneFormVal 𝔤)} {Φp : TestDual V} {w : ℝ → TestDual (NoiseSpace 𝔤 V)}
    {A A' : ℝ → TestDual (OneFormVal 𝔤)} {Φ Φ' : ℝ → TestDual V}
    (h : IsSYMHLimitOn S κ ρ T Ap Φp w A Φ)
    (hA : EqOn A A' (Ioc 0 T)) (hΦ : EqOn Φ Φ' (Ioc 0 T)) :
    IsSYMHLimitOn S κ ρ T Ap Φp w A' Φ' := by
  intro B hB q hq p hp
  obtain ⟨hforce, hsol⟩ := h B hB q hq p hp
  refine ⟨hforce, fun ξ ζ hξ => ?_⟩
  obtain ⟨hex, hlim⟩ := hsol ξ ζ hξ
  refine ⟨hex, fun Aε Φε hε a φ hrep => ?_⟩
  obtain ⟨hAlim, hΦlim⟩ := hlim Aε Φε hε a φ hrep
  exact ⟨tendstoNegHolderUniformlyOn_congr_limit hAlim hA,
    tendstoNegHolderUniformlyOn_congr_limit hΦlim hΦ⟩

/-- Continuity and boundedness on the left-open physical-time interval of a slab.
The restart certificate supplies its right limit at the left endpoint. -/
structure RegularNegHolderSlab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α a b : ℝ) (u : ℝ → TestDual E) : Prop where
  left_continuous : ∀ t ∈ Ioc a b, u t ∈ negHolderSpace α ∧
    Tendsto (fun s => negHolderNorm α (u s - u t)) (𝓝[<] t) (𝓝 0)
  right_continuous : ∀ t ∈ Ioo a b,
    Tendsto (fun s => negHolderNorm α (u s - u t)) (𝓝[>] t) (𝓝 0)
  bounded : ∃ C : ℝ≥0, ∀ t ∈ Ioc a b, negHolderNorm α (u t) ≤ C

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- Paste both components, repair the exceptional paths on the complete filtration,
and transfer the local limit and gauge certificates to the pasted paths. -/
theorem exists_isGlobalSYMHSol_of_regularStoppedSlabs
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (ρ : ℝ → ℝ)
    (hcomplete : ∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s)
    (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V)
    (hA₀ : A₀ ∈ negHolderSpace (-κ)) (hΦ₀ : Φ₀ ∈ negHolderSpace (-κ))
    (τ : ℕ → Ω → WithTop ℝ≥0) (hτ : ∀ m, IsStoppingTime 𝓕 (τ m))
    (hzero : ∀ ω, τ 0 ω = 0)
    (slabA : ∀ m t, stoppedSlab (τ m) (τ (m + 1)) t → TestDual (OneFormVal 𝔤))
    (slabΦ : ∀ m t, stoppedSlab (τ m) (τ (m + 1)) t → TestDual V)
    (vA : Ω → ℕ → ℝ → TestDual (OneFormVal 𝔤)) (vΦ : Ω → ℕ → ℝ → TestDual V)
    (hadA : ∀ (m : ℕ) (t : ℝ≥0) (φ : testFunctions),
      Measurable[(𝓕 t).comap (Subtype.val : stoppedSlab (τ m) (τ (m + 1)) t → Ω),
        borel (OneFormVal 𝔤)] (fun ω => slabA m t ω φ))
    (hadΦ : ∀ (m : ℕ) (t : ℝ≥0) (φ : testFunctions),
      Measurable[(𝓕 t).comap (Subtype.val : stoppedSlab (τ m) (τ (m + 1)) t → Ω), borel V]
        (fun ω => slabΦ m t ω φ))
    (hpaths : ∀ᵐ ω ∂P, ∃ e : ℕ → ℝ≥0,
      StrictMono e ∧ e 0 = 0 ∧ (∀ r : ℝ≥0, ∃ m, r ≤ e m) ∧
      (∀ m, τ m ω = (e m : WithTop ℝ≥0)) ∧
      (∀ m (t : ℝ≥0) (ht : ω ∈ stoppedSlab (τ m) (τ (m + 1)) t),
        slabA m t ⟨ω, ht⟩ = vA ω m t ∧ slabΦ m t ⟨ω, ht⟩ = vΦ ω m t) ∧
      (∀ m, RegularNegHolderSlab (-κ) (e m) (e (m + 1)) (vA ω m) ∧
        RegularNegHolderSlab (-κ) (e m) (e (m + 1)) (vΦ ω m)) ∧
      ∀ m, ∃ (g : Torus2 → S.G) (Ap : TestDual (OneFormVal 𝔤)) (Φp : TestDual V),
        IsGaugeActionConn S κ g (glueStoppedSlabs τ (fun _ => A₀) slabA 0 (e m) ω) Ap ∧
        IsGaugeActionHiggs S κ g (glueStoppedSlabs τ (fun _ => Φ₀) slabΦ 0 (e m) ω) Φp ∧
        InitialClass S κ ((e (m + 1) : ℝ) - e m) Ap Φp ∧
        IsRightLimitNegHolder (-κ) (vA ω m) (e m) Ap ∧
        IsRightLimitNegHolder (-κ) (vΦ ω m) (e m) Φp ∧
        IsSYMHLimitOn S κ ρ ((e (m + 1) : ℝ) - e m) Ap Φp (shiftNoise W (τ m) ω)
          (fun t => vA ω m ((e m : ℝ) + t)) (fun t => vΦ ω m ((e m : ℝ) + t))) :
    ∃ (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V),
      (A =ᵐ[P] fun ω t => glueStoppedSlabs τ (fun _ => A₀) slabA 0 t.toNNReal ω) ∧
      (Φ =ᵐ[P] fun ω t => glueStoppedSlabs τ (fun _ => Φ₀) slabΦ 0 t.toNNReal ω) ∧
      IsGlobalSYMHSol S κ ρ 𝓕 P W A₀ Φ₀ A Φ τ := by
  obtain ⟨A, hAg, hAz, hAad, hAreg, hAbdd⟩ :=
    exists_tested_adapted_stoppedPasting (slab := slabA) (neg_neg_of_pos hκ)
      hcomplete hτ A₀ hA₀ vA hadA (by
        filter_upwards [hpaths] with ω hω
        obtain ⟨e, he, he₀, hcof, heq, hv, hreg, hcert⟩ := hω
        exact ⟨e, he, he₀, hcof, heq, fun m t ht => (hv m t ht).1,
          fun m => (hreg m).1.left_continuous, fun m => (hreg m).1.right_continuous,
          fun m => by
            obtain ⟨_, Ap, _, _, _, _, hAr, _, _⟩ := hcert m
            exact ⟨Ap, hAr⟩,
          fun m => (hreg m).1.bounded⟩)
  obtain ⟨Φ, hΦg, hΦz, hΦad, hΦreg, hΦbdd⟩ :=
    exists_tested_adapted_stoppedPasting (slab := slabΦ) (neg_neg_of_pos hκ)
      hcomplete hτ Φ₀ hΦ₀ vΦ hadΦ (by
        filter_upwards [hpaths] with ω hω
        obtain ⟨e, he, he₀, hcof, heq, hv, hreg, hcert⟩ := hω
        exact ⟨e, he, he₀, hcof, heq, fun m t ht => (hv m t ht).2,
          fun m => (hreg m).2.left_continuous, fun m => (hreg m).2.right_continuous,
          fun m => by
            obtain ⟨_, _, Φp, _, _, _, _, hΦr, _⟩ := hcert m
            exact ⟨Φp, hΦr⟩,
          fun m => (hreg m).2.bounded⟩)
  refine ⟨A, Φ, hAg, hΦg, fun t φ => ⟨hAad t φ, hΦad t φ⟩, hτ, hzero, ?_,
    fun ω => ⟨hAz ω, hΦz ω⟩, fun ω t ht => ⟨(hAreg ω).1 t ht, (hΦreg ω).1 t ht⟩,
    fun ω t ht => ⟨(hAreg ω).2 t ht, (hΦreg ω).2 t ht⟩, hAbdd.and hΦbdd, ?_⟩
  · filter_upwards [hpaths] with ω hω
    obtain ⟨e, he, _, hcof, heq, _⟩ := hω
    refine ⟨fun m => ?_, fun t => ?_⟩
    · rw [heq m, heq (m + 1)]
      exact ⟨WithTop.coe_ne_top, WithTop.coe_lt_coe.mpr (he (Nat.lt_succ_self m))⟩
    · obtain ⟨m, hm⟩ := hcof t
      exact ⟨m, by rw [heq m, WithTop.coe_le_coe]; exact hm⟩
  · filter_upwards [hpaths, hAg, hΦg] with ω hω hAe hΦe
    obtain ⟨e, he, _, _, heq, hv, _, hcert⟩ := hω
    intro m s s' hs hs'
    have h₁ : e m = s := WithTop.coe_injective ((heq m).symm.trans hs)
    have h₂ : e (m + 1) = s' := WithTop.coe_injective ((heq (m + 1)).symm.trans hs')
    subst s
    subst s'
    rw [hAe, hΦe]
    obtain ⟨g, Ap, Φp, hgA, hgΦ, hinit, hAr, hΦr, hlim⟩ := hcert m
    have hvA i t ht := (hv i t ht).1
    have hvΦ i t ht := (hv i t ht).2
    refine ⟨g, Ap, Φp, ?_, ?_, hinit,
      glueStoppedSlabs_toNNReal_rightLimit_at_start he heq hvA hAr,
      glueStoppedSlabs_toNNReal_rightLimit_at_start he heq hvΦ hΦr,
      hlim.congr_limit ?_ ?_⟩
    · simpa only [Real.toNNReal_coe] using hgA
    · simpa only [Real.toNNReal_coe] using hgΦ
    all_goals
      intro t ht
      have ht' : (e m : ℝ) + t ∈ Ioc (e m : ℝ) (e (m + 1)) :=
        ⟨lt_add_of_pos_right _ ht.1, (le_sub_iff_add_le'.mp ht.2)⟩
      first
      | exact (glueStoppedSlabs_toNNReal_eq_of_mem_Ioc he heq hvA ht').symm
      | exact (glueStoppedSlabs_toNNReal_eq_of_mem_Ioc he heq hvΦ ht').symm

namespace Modified

open scoped BigOperators ENNReal

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ}
  {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)} {b₀ : RestartState S ϰ a ε δ γ₀}
  {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}


omit mΩ in
private theorem shiftedWindow_crossing_measurable {M : MeasurableSpace Ω}
    {τ : ℕ → Ω → ℝ} (hτ : ∀ m, Measurable[M] (τ (m + 1))) (t : ℝ) :
    Measurable[M] (crossingIndex τ t) := by
  classical
  let A (m : ℕ) := {x : Ω | 1 ≤ m ∧ t ≤ ∑ j ∈ Finset.range m, τ (j + 1) x}
  have hA (m : ℕ) : MeasurableSet[M] (A m) :=
    (measurableSet_le (measurable_const (a := (1 : ℕ))) (measurable_const (a := m))).inter
      (measurableSet_le measurable_const
        (Finset.measurable_sum _ fun j _ => hτ j))
  have hNone : MeasurableSet[M] {x : Ω | ¬ ∃ m, x ∈ A m} := by
    convert (MeasurableSet.iUnion hA).compl using 1
    ext x
    exact mem_iUnion.not.symm
  apply @measurable_to_countable' ℕ Ω _ _ M
  intro m
  have hpre : crossingIndex τ t ⁻¹' {m} =
      (A m ∩ ⋂ j : {j : ℕ // j < m}, (A j)ᶜ) ∪
        ({x : Ω | m = 0} ∩ {x : Ω | ¬ ∃ j, x ∈ A j}) := by
    ext x
    change crossingIndex τ t x = m ↔ _
    have hindex : crossingIndex τ t x = sInf {j | x ∈ A j} := rfl
    rw [hindex]
    by_cases hx : (∃ j, x ∈ A j)
    · have hne : {j | x ∈ A j}.Nonempty := hx
      simp only [mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq,
        hx, not_true_eq_false, and_false, or_false]
      refine ⟨fun h => ⟨h ▸ Nat.sInf_mem hne, fun j hj =>
        (not_lt_of_ge (show m ≤ (j : ℕ) from h.symm.trans_le (Nat.sInf_le hj))) j.2⟩,
        fun h => ?_⟩
      exact le_antisymm (Nat.sInf_le h.1)
        (le_of_not_gt fun hj => h.2 ⟨_, hj⟩ (Nat.sInf_mem hne))
    · have he : {j | x ∈ A j} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun j hj => hx ⟨j, hj⟩
      rw [he, Nat.sInf_empty]
      simp [show ∀ j, x ∉ A j from fun j hj => hx ⟨j, hj⟩, eq_comm]
  rw [hpre]
  exact ((hA m).inter (MeasurableSet.iInter fun j : {j : ℕ // j < m} => (hA j.val).compl)).union
    ((measurableSet_eq_fun (measurable_const (a := m)) (measurable_const (a := 0))).inter hNone)

omit mΩ in
private theorem shiftedWindow_measurable_at_index {H : MeasurableSpace Ω}
    {E : Type*} [MeasurableSpace E] {M : Ω → ℕ} (hM : Measurable[H] M) {X : ℕ → Ω → E}
    (hX : ∀ j, Measurable[H] (X j)) :
    Measurable[H] (fun x => X (M x) x) := by
  intro s hs
  rw [show (fun x => X (M x) x) ⁻¹' s = ⋃ j, M ⁻¹' {j} ∩ X j ⁻¹' s by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, hj, h⟩ => hj.symm ▸ h⟩]
  exact MeasurableSet.iUnion fun j => (hM (measurableSet_singleton j)).inter (hX j hs)

/-- Shifted short-window pathwise gauge bound. The clock and the source crossing
are the actual modified ones. The only path estimates supplied internally are the
gluing identity and the already selected-slab norm estimate. -/
theorem actual_run_shifted_shortWindow_gaugeInvNorm_rpow_le_internal
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    {L₀ : ℝ} {CU : ℝ → ℝ} (hUniform : UniformAt D k R P W L₀ CU)
    {X : Ω → ℝ → TestDual (OneFormVal 𝔤) × TestDual V}
    (hGlue : ∀ᵐ x ∂P, ∀ m (t : ℝ),
      t ∈ Ioc (R.tReal m x) (R.tReal (m + 1) x) →
      X x t = let u := D.base.path (R.runInput W m x)
        (u.A (t - R.tReal m x), u.H (t - R.tReal m x)))
    {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hrow : ∀ m : ℕ, ∀ᵐ x ∂P,
      let u := D.base.path (R.runInput W m x)
      let τ := R.τ D W (m + 1) x
      ∀ s ∈ Ioc (0 : ℝ) τ,
        gaugeInvNorm S (kappaOf ϰ) (u.A s) (u.H s) ≤
          ENNReal.ofReal (C * τ⁻¹ ^ (4 : ℕ)))
    (t : ℝ) (ht : 3 * δ < t) :
    let τ (m : ℕ) := R.τ D W (m + 1)
    let J (x : Ω) := R.crossing D W (t - 3 * δ) x + 1
    let Z (x : Ω) := ⨆ n : ℕ,
      ({y | R.tReal (J y + n + 1) y ≤ R.tReal (J y) y + 10 * δ} : Set Ω).indicator
        (fun y => ENNReal.ofReal ((τ (J y + n) y)⁻¹ ^ (4 * p))) x
    Measurable[mΩ] Z ∧ ∀ᵐ x ∂P,
      (0 < t - R.tReal (J x) x ∧ t - R.tReal (J x) x ≤ 5 * δ) ∧
      gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2 ^ p ≤ (ENNReal.ofReal C) ^ p * Z x := by
  intro τ J Z
  have hτmeas (m : ℕ) : Measurable[mΩ] (τ m) := by
    dsimp only [τ, ModifiedRun.τ]
    exact ((hRun.2.2.2.1 m).2.2.2.1.coe_nnreal_real).mono (R.G.le (m + 1)) le_rfl
  have hRealTime (m : ℕ) : Measurable[mΩ] (R.tReal m) := by
    have heq : R.tReal m = fun y => ∑ j ∈ Finset.range m, τ j y := by
      funext y
      simpa only [τ] using realClock_sum hRun m y
    rw [heq]
    exact Finset.measurable_sum _ fun j _ => hτmeas j
  have hCrossMeas : Measurable[mΩ] (fun y => R.crossing D W (t - 3 * δ) y) := by
    change Measurable[mΩ] (crossingIndex (R.τ D W) (t - 3 * δ))
    apply shiftedWindow_crossing_measurable
    intro m
    simpa only [τ] using hτmeas m
  have hJmeas : Measurable[mΩ] J := by
    dsimp only [J, ModifiedRun.crossing]
    exact hCrossMeas.add_const 1
  have hJReal : Measurable[mΩ] (fun y => R.tReal (J y) y) :=
    shiftedWindow_measurable_at_index hJmeas hRealTime
  have hJEnd (n : ℕ) : Measurable[mΩ] (fun y => R.tReal (J y + n + 1) y) := by
    have hIndex : Measurable[mΩ] (fun y => J y + n + 1) :=
      (hJmeas.add_const n).add_const 1
    exact shiftedWindow_measurable_at_index hIndex hRealTime
  have hJτ (n : ℕ) : Measurable[mΩ] (fun y => τ (J y + n) y) :=
    shiftedWindow_measurable_at_index (hJmeas.add_const n) hτmeas
  have hCut (n : ℕ) :
      MeasurableSet[mΩ] {y : Ω | R.tReal (J y + n + 1) y ≤ R.tReal (J y) y + 10 * δ} :=
    measurableSet_le (hJEnd n) (hJReal.add_const (10 * δ))
  have hVal (n : ℕ) :
      Measurable[mΩ] (fun y => ENNReal.ofReal ((τ (J y + n) y)⁻¹ ^ (4 * p))) :=
    ((hJτ n).inv.pow_const (4 * p)).ennreal_ofReal
  have hZ : Measurable[mΩ] Z := by
    dsimp only [Z]
    exact Measurable.iSup fun n => (hVal n).indicator (hCut n)
  refine ⟨hZ, ?_⟩
  have hSteps := ae_all_iff.mpr hRun.2.2.2.2
  have hAll := ae_all_iff.mpr hrow
  filter_upwards [hSteps, hAll, hUniform.1, hGlue] with x hxStep hxRow hxDiv hxGlue
  let e (m : ℕ) : ℝ≥0 := ∑ j ∈ Finset.range m, R.τNN D W (j + 1) x
  have hzero : e 0 = 0 := by simp [e]
  have hT (m : ℕ) : R.t m x = (e m : WithTop ℝ≥0) := clock_sum hRun m x
  have he : StrictMono e := by
    apply strictMono_nat_of_lt_succ
    intro m
    dsimp only [e]
    rw [Finset.sum_range_succ]
    exact lt_add_of_pos_right _ (hxStep m).1
  have hcof (r : ℝ≥0) : ∃ m, r ≤ e m := by
    have hneigh : Ioi (r : WithTop ℝ≥0) ∈ 𝓝 (⊤ : WithTop ℝ≥0) :=
      Ioi_mem_nhds (WithTop.coe_lt_top r)
    obtain ⟨m, hm⟩ := (hxDiv.eventually hneigh).exists
    change (r : WithTop ℝ≥0) < R.t m x at hm
    rw [hT m] at hm
    exact ⟨m, (WithTop.coe_lt_coe.mp hm).le⟩
  have hReal (m : ℕ) : (e m : ℝ) = R.tReal m x := by
    rw [realClock_sum hRun m x]
    simp only [e, NNReal.coe_sum, ModifiedRun.τ]
  have hGap (m : ℕ) : (e (m + 1) : ℝ) - (e m : ℝ) = τ m x := by
    simp only [e, τ, Finset.sum_range_succ, NNReal.coe_add, ModifiedRun.τ,
      add_sub_cancel_left]
  have hCap (m : ℕ) : (e (m + 1) : ℝ) - (e m : ℝ) ≤ δ := by
    rw [hGap]
    have hBound := (forecast_cap_le_min_internal S (r := rOf ϰ) (γ₀ := γ₀) hε hδ.le
      (R.state m x).val.1.Aplus (R.state m x).val.1.Hplus
      (R.state m x).val.2).trans (min_le_right _ _)
    exact (NNReal.coe_le_coe.mpr (hxStep m).2.1).trans hBound
  obtain ⟨hCross, hMin, _, _, _, hElapsed⟩ :=
    stoppedFirstCrossingRestart_elapsed_mem_Icc he.monotone hzero hcof
      (T := R.t) hT hδ ht hCap
  let s := (t - 3 * δ).toNNReal
  have hsPos : 0 < s := Real.toNNReal_pos.mpr (sub_pos.mpr ht)
  have hsReal : (s : ℝ) = t - 3 * δ := Real.coe_toNNReal _ (sub_nonneg.mpr ht.le)
  have hCrossing : R.crossing D W (t - 3 * δ) x = Nat.find hCross := by
    have hCrossing' : R.crossing D W (s : ℝ) x = Nat.find hCross := by
      rw [crossing_eq_clock hRun hsPos x]
      exact hMin.symm
    exact (congrArg (fun u : ℝ => R.crossing D W u x) hsReal).symm.trans hCrossing'
  have hJ : J x = Nat.find hCross + 1 := by
    dsimp only [J]
    rw [hCrossing]
  have hElapsedJ : t - (e (J x) : ℝ) ∈ Ioc 0 (5 * δ) := by
    simpa only [hJ] using hElapsed
  have hElapsedReal : t - R.tReal (J x) x ∈ Ioc 0 (5 * δ) := by
    simpa only [hReal] using hElapsedJ
  obtain ⟨m, hJm, hWindow, hEnd⟩ :=
    exists_stoppedEndpoint_Ioc_of_mem_shortWindow he hzero hcof hCap (J x) hElapsedJ
  have hLoc : t ∈ Ioc (e m : ℝ) (e (m + 1)) := by
    have hPhysicalTime : (e (J x) : ℝ) + (t - (e (J x) : ℝ)) = t := by linarith
    rwa [hPhysicalTime] at hWindow
  have hTime : t - (e m : ℝ) ∈ Ioc 0 (τ m x) := by
    rw [← hGap m]
    exact ⟨sub_pos.mpr hLoc.1, sub_le_sub_right hLoc.2 _⟩
  have hEnd10 : (e (m + 1) : ℝ) ≤ (e (J x) : ℝ) + 10 * δ := by
    linarith only [hEnd, hδ]
  let n : ℕ := m - J x
  have hJn : J x + n = m := Nat.add_sub_of_le hJm
  have hMember :
      x ∈ {y : Ω | R.tReal (J y + n + 1) y ≤ R.tReal (J y) y + 10 * δ} := by
    change R.tReal (J x + n + 1) x ≤ R.tReal (J x) x + 10 * δ
    rw [hJn, ← hReal (m + 1), ← hReal (J x)]
    exact hEnd10
  have hEv : X x t = let u := D.base.path (R.runInput W m x)
      (u.A (t - (e m : ℝ)), u.H (t - (e m : ℝ))) := by
    rw [hReal m]
    exact hxGlue m t (by simpa only [hReal] using hLoc)
  have hNorm : gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2 ≤
      ENNReal.ofReal (C * (τ m x)⁻¹ ^ (4 : ℕ)) := by
    rw [hEv]
    exact hxRow m _ hTime
  have hNonneg : 0 ≤ (τ m x)⁻¹ := inv_nonneg.mpr (NNReal.coe_nonneg _)
  have hTerm : (ENNReal.ofReal (C * (τ m x)⁻¹ ^ (4 : ℕ))) ^ p =
      (ENNReal.ofReal C) ^ p * ENNReal.ofReal ((τ m x)⁻¹ ^ (4 * p)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC (pow_nonneg hNonneg _)) hp,
      ENNReal.ofReal_rpow_of_nonneg hC hp, Real.mul_rpow hC (pow_nonneg hNonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNonneg]
    norm_num
  have hSup : ENNReal.ofReal ((τ m x)⁻¹ ^ (4 * p)) ≤ Z x := by
    dsimp only [Z]
    refine le_iSup_of_le n ?_
    rw [Set.indicator_of_mem hMember, hJn]
  refine ⟨⟨hElapsedReal.1, hElapsedReal.2⟩, ?_⟩
  refine ((ENNReal.rpow_le_rpow hNorm hp).trans_eq hTerm).trans ?_
  apply mul_le_mul_right
  exact hSup

private theorem shifted_realClock_sum_internal
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (J : Ω → ℕ) (r : ℕ) (x : Ω) :
    R.tReal (J x + r + 1) x - R.tReal (J x) x =
      ∑ i : Fin (r + 1), R.τ D W (J x + i.val + 1) x := by
  rw [realClock_sum hRun (J x + r + 1) x, realClock_sum hRun (J x) x]
  rw [show J x + r + 1 = J x + (r + 1) by omega,
    Finset.sum_range_add (fun j => R.τ D W (j + 1) x),
    Fin.sum_univ_eq_sum_range (fun j => R.τ D W (J x + j + 1) x)]
  exact add_sub_cancel_left _ _

private theorem shifted_level_measurable_internal {m : ℕ}
    (h : Measurable[R.G m] (R.state m)) : Measurable[R.G m, borel ℝ] (R.L m) := by
  let : MeasurableSpace (OneFormVal 𝔤) := borel _
  let : MeasurableSpace V := borel _
  let coords (b : RestartState S ϰ a ε δ γ₀) :=
    (b.val.2, b.val.1.Aplus, b.val.1.Hplus,
      (fun φ : testFunctions => b.val.1.Aminus φ),
      (fun φ : testFunctions => b.val.1.Hminus φ))
  have hc : Measurable coords := Measurable.of_comap_le le_rfl
  exact (measurable_of_countable (f := fun j : ℕ => (j : ℝ))).comp
    (measurable_fst.comp (hc.comp h))

/-- The source crossing successor is a discrete stopping index. On the null set where the
clock never reaches `s`, `crossingIndex` takes its frozen value zero; completeness puts that
exception in the initial sigma algebra, making each finite stopping cell measurable. -/
private theorem actual_crossing_successor_isStoppingTime_internal
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    {L₀ : ℝ} {CU : ℝ → ℝ}
    (hUniform : UniformAt D k R P W L₀ CU)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    {s : ℝ} (hs : 0 < s) :
    IsStoppingTime R.G (fun x => ((R.crossing D W s x + 1 : ℕ) : WithTop ℕ)) := by
  let sNN : ℝ≥0 := s.toNNReal
  have hsNN : 0 < sNN := Real.toNNReal_pos.mpr hs
  have hsReal : (sNN : ℝ) = s := Real.coe_toNNReal _ hs.le
  let NoHit : Set Ω := {x | ¬ ∃ m : ℕ, (sNN : WithTop ℝ≥0) ≤ R.t m x}
  have hCof : ∀ᵐ x ∂P, ∃ m : ℕ, (sNN : WithTop ℝ≥0) ≤ R.t m x := by
    have hIoi : Ioi (sNN : WithTop ℝ≥0) ∈ 𝓝 (⊤ : WithTop ℝ≥0) :=
      Ioi_mem_nhds (WithTop.coe_lt_top sNN)
    filter_upwards [hUniform.1] with x hx
    obtain ⟨m, hm⟩ := (hx.eventually hIoi).exists
    exact ⟨m, hm.le⟩
  have hNoHitNull : P NoHit = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hCof] with x hx
    simpa [NoHit] using hx
  have hGzero : R.G 0 = 𝓕 0 := by
    change (R.stop 0).measurableSpace = 𝓕 0
    have hσ := isStoppingTime_const 𝓕 0
    rw [← IsStoppingTime.measurableSpace_const 𝓕 0]
    exact le_antisymm
      ((R.stop 0).measurableSpace_mono hσ (le_of_eq hRun.1))
      (hσ.measurableSpace_mono (R.stop 0) (le_of_eq hRun.1.symm))
  have hNoHitMeas (m : ℕ) : MeasurableSet[R.G (m + 1)] NoHit := by
    have hF0G : 𝓕 0 ≤ R.G (m + 1) := by
      rw [← hGzero]
      exact R.G.mono (Nat.zero_le (m + 1))
    exact hF0G NoHit (hNull NoHit hNoHitNull)
  intro m
  cases m with
  | zero =>
      change MeasurableSet[R.G 0]
        {x | ((R.crossing D W s x + 1 : ℕ) : WithTop ℕ) ≤ 0}
      have hEmpty :
          {x | ((R.crossing D W s x + 1 : ℕ) : WithTop ℕ) ≤ 0} = ∅ := by
        ext x
        simp
      rw [hEmpty]
      exact @MeasurableSet.empty Ω (R.G 0)
  | succ m =>
      change MeasurableSet[R.G (m + 1)]
        {x | ((R.crossing D W s x + 1 : ℕ) : WithTop ℕ) ≤ ((m + 1 : ℕ) : WithTop ℕ)}
      let Hit (x : Ω) := (sNN : WithTop ℝ≥0) ≤ R.t m x
      have hTimeMeas : Measurable[R.G m] (R.t m) := by
        change Measurable[(R.stop m).measurableSpace] (R.t m)
        exact (R.stop m).measurable
      have hHitMeas : MeasurableSet[R.G m] {x | Hit x} :=
        measurableSet_le measurable_const hTimeMeas
      have hCell :
          {x | ((R.crossing D W s x + 1 : ℕ) : WithTop ℕ) ≤ ((m + 1 : ℕ) : WithTop ℕ)} =
            {x | Hit x} ∪ NoHit := by
        ext x
        have hCross0 := crossing_eq_clock hRun hsNN x
        have hCross : R.crossing D W s x =
            sInf {j | (sNN : WithTop ℝ≥0) ≤ R.t j x} := by
          rw [← hsReal]
          exact hCross0
        change WithTop.some (R.crossing D W s x + 1) ≤ WithTop.some (m + 1) ↔
          (Hit x ∨ x ∈ NoHit)
        rw [WithTop.coe_le_coe, Nat.add_le_add_iff_right]
        let A : Set ℕ := {j | (sNN : WithTop ℝ≥0) ≤ R.t j x}
        have hCrossA : R.crossing D W s x = sInf A := by
          simpa [A] using hCross
        by_cases hA : A.Nonempty
        · have hMem : R.crossing D W s x ∈ A := by
            rw [hCrossA]
            exact Nat.sInf_mem hA
          constructor
          · intro hle
            left
            exact hMem.trans (R.mono hle x)
          · intro h
            rcases h with h | h
            · rw [hCrossA]
              exact Nat.sInf_le (by simpa [A, Hit] using h)
            · change ¬ ∃ j, (sNN : WithTop ℝ≥0) ≤ R.t j x at h
              exact False.elim (h ⟨R.crossing D W s x, hMem⟩)
        · have hAempty : A = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => hA ⟨j, hj⟩
          have hNo : x ∈ NoHit := by
            change ¬ ∃ j, (sNN : WithTop ℝ≥0) ≤ R.t j x
            rintro ⟨j, hj⟩
            exact hA ⟨j, by simpa [A] using hj⟩
          rw [hCrossA, hAempty, Nat.sInf_empty]
          simp [hNo]
      rw [hCell]
      have hHitNext : MeasurableSet[R.G (m + 1)] {x | Hit x} :=
        R.G.mono (Nat.le_succ m) _ hHitMeas
      exact hHitNext.union (hNoHitMeas m)

private theorem shifted_stoppingIndex_measurable_internal {J : Ω → ℕ}
    (hJ : IsStoppingTime R.G (fun x => (J x : WithTop ℕ))) : Measurable[mΩ] J := by
  classical
  apply @measurable_to_countable' ℕ Ω _ _ mΩ
  intro m
  apply R.G.le m
  convert hJ.measurableSet_eq m using 1
  ext x
  change J x = m ↔ WithTop.some (J x) = WithTop.some m
  exact WithTop.coe_inj.symm

/-- Integrated shifted-window estimate in terms of the actual crossing-successor
energy and level moments. Its numeric coefficient is fixed before the data. -/
theorem lintegral_actual_run_shifted_shortWindow_gaugeInvNorm_crossingMoments_internal
    [IsProbabilityMeasure P]
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    {C p : ℝ} (hδ : 0 < δ) (hp : 1 ≤ p) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (t : ℝ) (ht : 3 * δ < t)
    {L₀ : ℝ} {CU : ℝ → ℝ} (hUniform : UniformAt D k R P W L₀ CU)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    {Cinv : ℝ → ℝ → ℝ}
    (hRandomStartRow : ∀ q ≥ (1 : ℝ), 0 < Cinv δ q ∧
      ∀ (I : Ω → ℕ) (hI : IsStoppingTime R.G (fun x => (I x : WithTop ℕ))),
        (∀ᵐ x ∂P, 1 ≤ I x) →
        ∀ᵐ x ∂P,
          (⨆ r : ℕ, condLExp (stoppingTime_atModifiedIndex hI).measurableSpace P
            (fun y => ENNReal.ofReal
              (R.τ D W (I y + r + 1) y ^ (-q))) x) ≤
            ENNReal.ofReal (Cinv δ q) *
              (R.XENN k (I x) x ^ (4 * q) +
                ENNReal.ofReal (R.L (I x) x) ^ (4 * q)))
    {X : Ω → ℝ → TestDual (OneFormVal 𝔤) × TestDual V}
    (hGlue : ∀ᵐ x ∂P, ∀ m (t : ℝ),
      t ∈ Ioc (R.tReal m x) (R.tReal (m + 1) x) →
      X x t = let u := D.base.path (R.runInput W m x)
        (u.A (t - R.tReal m x), u.H (t - R.tReal m x)))
    (hrow : ∀ m : ℕ, ∀ᵐ x ∂P,
      let u := D.base.path (R.runInput W m x)
      let τ := R.τ D W (m + 1) x
      ∀ s ∈ Ioc (0 : ℝ) τ,
        gaugeInvNorm S (kappaOf ϰ) (u.A s) (u.H s) ≤
          ENNReal.ofReal (C * τ⁻¹ ^ (4 : ℕ))) :
    let J : Ω → ℕ := fun x => R.crossing D W (t - 3 * δ) x + 1
    let K : ℝ := C ^ p *
      (∑' r : ℕ, (10 * δ / ((r : ℝ) + 1)) ^ (8 * p)) *
        (Cinv δ (16 * p) + Cinv δ (8 * p))
    (∫⁻ x, gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2 ^ p ∂P) ≤
      ENNReal.ofReal K *
        ((∫⁻ x, R.XENN k (J x) x ^ (64 * p) ∂P) +
          (∫⁻ x, ENNReal.ofReal (R.L (J x) x) ^ (64 * p) ∂P)) +
        ENNReal.ofReal K := by
  classical
  intro J K
  have hp₀ : 0 ≤ p := by linarith
  have hJ : IsStoppingTime R.G (fun x => (J x : WithTop ℕ)) :=
    actual_crossing_successor_isStoppingTime_internal hRun.1 hUniform hNull (sub_pos.mpr ht)
  have hJmeas := shifted_stoppingIndex_measurable_internal hJ
  have hJpos : ∀ᵐ x ∂P, 1 ≤ J x := ae_of_all _ fun x => Nat.succ_pos _
  let hStop := stoppingTime_atModifiedIndex hJ
  have hG : hStop.measurableSpace ≤ mΩ := hStop.measurableSpace_le
  let τ (r : ℕ) (x : Ω) := R.τ D W (J x + r + 1) x
  let Z (x : Ω) := ⨆ r : ℕ,
    ({y | (∑ i : Fin (r + 1), τ i.val y) ≤ 10 * δ} : Set Ω).indicator
      (fun y => ENNReal.ofReal ((τ r y)⁻¹ ^ (4 * p))) x
  let F (x : Ω) := gaugeInvNorm S (kappaOf ϰ) (X x t).1 (X x t).2 ^ p
  let E (x : Ω) := R.XENN k (J x) x ^ (64 * p)
  let L (x : Ω) := ENNReal.ofReal (R.L (J x) x) ^ (64 * p)
  let Q (q : ℝ) (x : Ω) := ENNReal.ofReal (Cinv δ q) *
    (R.XENN k (J x) x ^ (4 * q) + ENNReal.ofReal (R.L (J x) x) ^ (4 * q))
  let A : ℝ := ∑' r : ℕ, (10 * δ / ((r : ℝ) + 1)) ^ (8 * p)
  let H : ℝ := A * (Cinv δ (16 * p) + Cinv δ (8 * p))
  have hτpos : ∀ᵐ x ∂P, ∀ r, 0 < τ r x := by
    filter_upwards [ae_all_iff.mpr hRun.1.2.2.2.2] with x hx
    exact fun r => NNReal.coe_pos.mpr (hx (J x + r)).1
  have hτmeas (r : ℕ) : Measurable[mΩ, borel ℝ] (τ r) := by
    refine shiftedWindow_measurable_at_index hJmeas
      (X := fun j x => R.τ D W (j + r + 1) x) ?_
    intro j
    exact ((hRun.1.2.2.2.1 (j + r)).2.2.2.1.coe_nnreal_real).mono
      (R.G.le (j + r + 1)) le_rfl
  have hEndpoint (r : ℕ) :
      {y | R.tReal (J y + r + 1) y ≤ R.tReal (J y) y + 10 * δ} =
        {y | (∑ i : Fin (r + 1), τ i.val y) ≤ 10 * δ} := by
    ext y
    simp only [mem_ofPred_eq]
    change _ ↔ (∑ i : Fin (r + 1), R.τ D W (J y + i.val + 1) y) ≤ _
    rw [← shifted_realClock_sum_internal hRun.1 J r y]
    exact sub_le_iff_le_add'.symm
  have hPath := actual_run_shifted_shortWindow_gaugeInvNorm_rpow_le_internal
    hRun.1 hUniform hGlue hC hp₀ hε hδ hrow t ht
  let ZEnd (x : Ω) := ⨆ r : ℕ,
    ({y | R.tReal (J y + r + 1) y ≤ R.tReal (J y) y + 10 * δ} : Set Ω).indicator
      (fun y => ENNReal.ofReal ((τ r y)⁻¹ ^ (4 * p))) x
  have hZEnd : ZEnd = Z := by
    funext x
    dsimp only [ZEnd, Z]
    apply iSup_congr
    intro r
    rw [hEndpoint]
  have hZmeas : Measurable[mΩ] Z := by
    rw [← hZEnd]
    exact hPath.1
  have hPathZ : F ≤ᵐ[P] fun x => (ENNReal.ofReal C) ^ p * Z x := by
    rw [← hZEnd]
    filter_upwards [hPath.2] with x hx
    exact hx.2
  have hMom (q : ℝ) (hq : 1 ≤ q) (r : ℕ) :
      condLExp hStop.measurableSpace P
        (fun x => ENNReal.ofReal ((τ r x)⁻¹ ^ q)) ≤ᵐ[P] Q q := by
    have hRow := (hRandomStartRow q hq).2 J hJ hJpos
    have he : (fun x => ENNReal.ofReal ((τ r x)⁻¹ ^ q)) =
        (fun x => ENNReal.ofReal (τ r x ^ (-q))) := by
      funext x
      have hnonneg : 0 ≤ τ r x := NNReal.coe_nonneg _
      rw [Real.inv_rpow hnonneg, Real.rpow_neg hnonneg]
    rw [he]
    filter_upwards [hRow] with x hx
    exact (le_iSup (fun r => condLExp hStop.measurableSpace P
      (fun y => ENNReal.ofReal (τ r y ^ (-q))) x) r).trans hx
  have hShort : condLExp hStop.measurableSpace P Z ≤ᵐ[P] fun x =>
      ENNReal.ofReal A * (Q (16 * p) x + Q (8 * p) x) := by
    simpa only [A, Z, show 4 * (4 * p) = 16 * p by ring,
      show 2 * (4 * p) = 8 * p by ring] using
      (YangMillsGlobal.condLExp_iSup_inverse_time_steps_le
        (P := P) hStop.measurableSpace
        (show 0 < 10 * δ by positivity) (p := 4 * p) (by linarith)
        τ hτpos hτmeas (fun r => by
          simpa only [show 4 * (4 * p) = 16 * p by ring] using hMom (16 * p) (by linarith) r)
        (fun r => by
          simpa only [show 2 * (4 * p) = 8 * p by ring] using hMom (8 * p) (by linarith) r))
  have hA : 0 ≤ A := tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  have hC16 := (hRandomStartRow (16 * p) (by linarith)).1.le
  have hC8 := (hRandomStartRow (8 * p) (by linarith)).1.le
  have hLift (x : Ω) : Q (16 * p) x + Q (8 * p) x ≤
      ENNReal.ofReal (Cinv δ (16 * p) + Cinv δ (8 * p)) * (E x + L x) := by
    have hX : (1 : ℝ≥0∞) ≤ R.XENN k (J x) x :=
      (by norm_num : (1 : ℝ≥0∞) ≤ 10).trans
        (show 10 ≤ R.XENN k (J x) x from le_add_self)
    have hL : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (R.L (J x) x) := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      change (1 : ℝ) ≤ ((R.state (J x) x).val.2 : ℝ)
      exact_mod_cast (R.state (J x) x).property.1
    have hexp : 4 * (8 * p) ≤ 64 * p := by linarith
    have h₂ : Q (8 * p) x ≤ ENNReal.ofReal (Cinv δ (8 * p)) * (E x + L x) :=
      mul_le_mul_right (add_le_add (ENNReal.rpow_le_rpow_of_exponent_le hX hexp)
        (ENNReal.rpow_le_rpow_of_exponent_le hL hexp)) _
    have h₁ : Q (16 * p) x = ENNReal.ofReal (Cinv δ (16 * p)) * (E x + L x) := by
      simp only [Q, E, L, show 4 * (16 * p) = 64 * p by ring]
    rw [h₁, ENNReal.ofReal_add hC16 hC8, add_mul]
    exact add_le_add le_rfl h₂
  have hE : Measurable[mΩ] E := shiftedWindow_measurable_at_index hJmeas fun m => by
    have hm := ((hRun.2.2.1 m).2).mono (R.G.le m) le_rfl
    exact (ENNReal.continuous_rpow_const (y := 64 * p)).measurable.comp hm
  have hL : Measurable[mΩ] L := shiftedWindow_measurable_at_index hJmeas fun m => by
    have hm := (shifted_level_measurable_internal (hRun.1.2.2.2.1 m).1).mono
      (R.G.le m) le_rfl
    exact (ENNReal.continuous_rpow_const (y := 64 * p)).measurable.comp hm.ennreal_ofReal
  have hCond : condLExp hStop.measurableSpace P Z ≤ᵐ[P]
      fun x => ENNReal.ofReal H * (E x + L x) := by
    filter_upwards [hShort] with x hx
    exact hx.trans (by
      rw [show ENNReal.ofReal H = ENNReal.ofReal A *
        ENNReal.ofReal (Cinv δ (16 * p) + Cinv δ (8 * p)) from ENNReal.ofReal_mul hA,
        mul_assoc]
      exact mul_le_mul_right (hLift x) _)
  have hK : (ENNReal.ofReal C) ^ p * ENNReal.ofReal H = ENNReal.ofReal K := by
    rw [ENNReal.ofReal_rpow_of_nonneg hC hp₀, ← ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
    congr 1
    dsimp only [K, H, A]
    ring
  calc
    ∫⁻ x, F x ∂P ≤ ∫⁻ x, (ENNReal.ofReal C) ^ p * Z x ∂P := lintegral_mono_ae hPathZ
    _ = (ENNReal.ofReal C) ^ p * ∫⁻ x, condLExp hStop.measurableSpace P Z x ∂P := by
      let : IsFiniteMeasure (P.trim hG) := isFiniteMeasure_trim hG
      rw [lintegral_const_mul _ hZmeas, lintegral_condLExp hG]
    _ ≤ (ENNReal.ofReal C) ^ p * ∫⁻ x, ENNReal.ofReal H * (E x + L x) ∂P :=
      mul_le_mul_right (lintegral_mono_ae hCond) _
    _ = ENNReal.ofReal K * ((∫⁻ x, E x ∂P) + (∫⁻ x, L x ∂P)) := by
      change _ * (∫⁻ x, ENNReal.ofReal H * (E + L) x ∂P) = _
      rw [lintegral_const_mul _ (hE.add hL)]
      change _ * (_ * ∫⁻ x, E x + L x ∂P) = _
      rw [lintegral_add_left hE L, ← mul_assoc, hK]
    _ ≤ _ := le_self_add

end Modified

end YangMillsGlobal
