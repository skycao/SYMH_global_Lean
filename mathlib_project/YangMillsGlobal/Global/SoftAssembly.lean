module

public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNorm
public import YangMillsGlobal.Frozen.Main.IsGlobalSYMHSol
public import YangMillsGlobal.Global.ModifiedContracts
public import YangMillsGlobal.Global.StoppedPasting

import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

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

open scoped ENNReal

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
    {M : Ω → ℕ} (hM : Measurable[H] M) {X : ℕ → Ω → ℝ}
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

end Modified

end YangMillsGlobal
