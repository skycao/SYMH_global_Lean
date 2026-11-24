module

public import YangMillsGlobal.Frozen.Main.IsGlobalSYMHSol
public import YangMillsGlobal.Global.StoppedPasting

/-! # Assembly of the stopped global solution

The same stopped slab construction supplies the global solution predicate in both
main theorems. Only the local approximation and restart certificates enter here.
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

end YangMillsGlobal
