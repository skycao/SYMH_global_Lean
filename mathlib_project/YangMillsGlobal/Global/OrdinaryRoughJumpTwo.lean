/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryRoughJump
import YangMillsGlobal.Deterministic.SystemShortTimeRegularity
import YangMillsGlobal.Frozen.Section5.DeterministicSystemExistence
import YangMillsGlobal.Frozen.Section5.DeterministicSystemUniqueness
import YangMillsGlobal.Gauge.HiggsActionLimit
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import YangMillsGlobal.InvNorm.RelativeGaugeTemporal
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The deterministic jump budget at the ordinary forecast -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; C7). The initial-class bounds imply the deterministic curvature weights. -/
private theorem roughJump_deterministicBackground_internal (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn}
    (hB : IsInitialClassFlow S κ T A₀ B) : IsDeterministicBackground S κ T A₀ B := by
  obtain ⟨hFlow, ⟨M, hM⟩, N, hN⟩ := hB
  refine ⟨hFlow, ?_, ?_⟩
  · refine lt_of_le_of_lt (iSup₂_le fun t ht => iSup_le fun x => ?_)
      (ENNReal.ofReal_lt_top (r := M))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [twoFormNorm_curvature_eq_norm] using hM t ht x
  · apply ENNReal.sum_lt_top.mpr
    intro i _
    refine lt_of_le_of_lt (iSup₂_le fun t ht => iSup_le fun x => ?_)
      (ENNReal.ofReal_lt_top (r := N))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
      show 1 + κ / 2 = (2 + κ) / 2 by ring]
    apply ENNReal.ofReal_le_ofReal
    have h := hN t ht x
    rw [Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01] at h
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le
      (covariantGradient S.bracket (B t) (fun y => curvature S (B t) y 0 1) x) i)
      (Real.rpow_nonneg ht.1.le _)).trans h

/-- Internal (#100; C7). The order-ten loss and squared rough Higgs loss fit in the
same order-100 factor. -/
private theorem roughJump_loss_coupling_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ T : ℝ} (hC₀ : 0 ≤ C₀) (B : ℝ → Torus2 → Conn) :
    let J := 1 + curvNorm S B (fun t => curvature S (B t)) 0 T 0
    let M := gronwallPertLoss S C₀ T B 10
    1 ≤ M ∧ M * J ^ 2 ≤ lossFactor S C₀ ϰ T B := by
  intro J M
  let F := fun t => curvature S (B t)
  let P := 1 + curvNorm S B F 0 T 2
  let Q := 1 + curvNorm S B F 0 T 100 + ENNReal.ofReal (T ^ ((1 - roughDataWeightOf ϰ) / 2)) *
    curvNorm S B (fun t x i j => (t ^ (-(1 - roughDataWeightOf ϰ) / 2)) • F t x i j) 0 T 1
  have hP : 1 ≤ P := le_self_add
  have hQ : 1 ≤ Q := le_self_add.trans le_self_add
  have hJP : J ≤ P := add_le_add_right (curvNorm_mono_k S B F 0 T (by decide)) _
  have hPQ : P ≤ Q :=
    (add_le_add_right (curvNorm_mono_k S B F 0 T (by decide)) _).trans le_self_add
  change 1 ≤ gronwallFactor C₀ F 0 T * P ^ 10 ∧
    (gronwallFactor C₀ F 0 T * P ^ 10) * J ^ 2 ≤ gronwallFactor C₀ F 0 T * Q ^ 100
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_gronwallFactor hC₀ F 0 T) (one_le_pow₀ hP), ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_right
  calc
    _ ≤ Q ^ 10 * Q ^ 2 := mul_le_mul' (pow_le_pow_left' hPQ _) (pow_le_pow_left' (hJP.trans hPQ) _)
    _ = Q ^ 12 := (pow_add Q 10 2).symm
    _ ≤ _ := pow_le_pow_right₀ hQ (by decide)

/-- Internal (#100; C7). A positive power absorbs any fixed coefficient on a small horizon. -/
private theorem roughJump_small_power_internal {C e c : ℝ} (hC : 0 < C) (he : 0 < e)
    (hc : 0 < c) :
    ∃ ε > (0 : ℝ), ∀ {T : ℝ}, 0 < T → T ≤ ε → C * T ^ e ≤ c := by
  have hRatio : 0 < c / C := div_pos hc hC
  refine ⟨(c / C) ^ e⁻¹, Real.rpow_pos_of_pos hRatio _, ?_⟩
  intro T hT hTε
  have h := Real.rpow_le_rpow hT.le hTε he.le
  rw [Real.rpow_inv_rpow hRatio.le he.ne'] at h
  exact (mul_le_mul_of_nonneg_left h hC.le).trans_eq (mul_div_cancel₀ _ hC.ne')

/-- Internal (#100; C7). The cap bounds the regular Higgs component and the index. -/
private theorem roughJump_cap_data_internal (S : YMHSetting n 𝔤 V)
    {ϰ a ε δ γ₀ T : ℝ} {L : ℕ} {z : Split 𝔤 V}
    (hε : 0 ≤ ε) (hγ : 0 < γ₀) (hT : 0 < T)
    (hCap : T ≤ (capOf S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus L : ℝ))
    (hAdm : IsLAdmissible S ϰ a ε δ γ₀ L z) :
    T ≤ ε ∧ (L : ℝ) ≤ T⁻¹ ∧
      eLpNorm z.Hplus (ENNReal.ofReal (rOf ϰ)) volume ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) := by
  let H := min (timeScale1 S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus) (timeScale2 S ε z.Aplus)
  have hTH : T ≤ (min H (ENNReal.ofReal ((L : ℝ)⁻¹))).toReal := by
    simpa only [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg, H] using hCap
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hAdm.1
  have hL₀ := zero_lt_one.trans_le hL
  have h₁ := AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus
  refine ⟨hTH.trans (AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ L hε _ _), ?_, ?_⟩
  · have h := hTH.trans (AdmissibleRestart.toReal_min_ofReal_inv_le_inv H hL₀.le)
    rw [← one_div] at h ⊢
    exact (le_div_iff₀ hT).2 (by simpa only [mul_comm] using (le_div_iff₀ hL₀).1 h)
  · refine AdmissibleRestart.eLpNorm_le_of_le_timeScale1 S (ε₀ := ε) (δ := δ) (A := z.Aplus)
      hγ hT (hTH.trans ?_)
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₁)
      ((min_le_left _ _).trans (min_le_left _ _))

/-- Internal (#100; C7). The positive-slab gauge action agrees with the prepared flow. -/
private theorem roughJump_matrixGauge_eq_internal (S : YMHSetting n 𝔤 V)
    {B A : Torus2 → Conn} {g : Torus2 → S.G} (hg : IsSmoothGauge S g)
    (h : IsSmoothGaugeActionConn S g⁻¹ B A) :
    S.matrixGaugeActionConn g A = B := by
  have heq : A = S.matrixGaugeActionConn g⁻¹ B := by
    funext y
    refine PiLp.ext fun j => S.ι_injective ?_
    exact (h.2 y j).trans (S.isSmoothGaugeActionConn_matrixGaugeActionConn _ h.1 B |>.2 y j).symm
  rw [heq]
  exact S.matrixGaugeActionConn_inv (S.isSmoothGauge_inv hg) B

/-- Internal (#100; C7). Covariant scalar norms depend on the positive slab of the connection. -/
private theorem roughJump_covHolderNorm_congr_internal (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B B' : ℝ → Torus2 → Conn} (h : EqOn B B' (Ioc 0 T)) (u : TestDual V) :
    covHolderNorm (higgsAct S) κ (-κ) T B u = covHolderNorm (higgsAct S) κ (-κ) T B' u := by
  have hle (B₁ B₂ : ℝ → Torus2 → Conn) (he : EqOn B₁ B₂ (Ioc 0 T)) :
      covHolderNorm (higgsAct S) κ (-κ) T B₂ u ≤ covHolderNorm (higgsAct S) κ (-κ) T B₁ u := by
    unfold covHolderNorm
    refine le_iInf fun v => le_iInf fun hv => ?_
    have hv' : IsCovHeatPropagation (higgsAct S) κ T B₂ u v :=
      ⟨⟨hv.1.1, fun t ht x => by
        change HasDerivAt _ (covLap (higgsAct S) (B₂ t) (v t) x) t
        rw [← he (interior_subset ht)]
        exact hv.1.2 t ht x⟩, hv.2⟩
    refine iInf_le_of_le v (iInf_le_of_le hv' ?_)
    unfold covHolderNormOf
    apply le_of_eq
    congr 1
    exact iSup_congr fun t => iSup_congr fun ht => by simp only [he ht]
  exact le_antisymm (hle B' B h.symm) (hle B B' h)

/-- Internal (#100; C7). The curvature norm depends on the positive slab of the connection. -/
private theorem roughJump_curvNorm_congr_internal (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B B' : ℝ → Torus2 → Conn} (h : EqOn B B' (Ioc 0 T)) (k : ℕ) :
    curvNorm S B (fun t => curvature S (B t)) 0 T k =
      curvNorm S B' (fun t => curvature S (B' t)) 0 T k := by
  have hSup (t : ℝ) (ht : t ∈ Ioc 0 T) (w : List (Fin 2)) (c : ℝ) :
      weightedTwoFormSup S B (fun t => curvature S (B t)) w c 0 t =
        weightedTwoFormSup S B' (fun t => curvature S (B' t)) w c 0 t := by
    have hw (x : Torus2) : twoFormDerivativeWord S B (fun t => curvature S (B t)) w t x =
        twoFormDerivativeWord S B' (fun t => curvature S (B' t)) w t x := by
      funext i j
      change covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z i j) w x =
        covariantDerivativeWord S.bracket (B' t) (fun z => curvature S (B' t) z i j) w x
      rw [h ht]
    simp only [weightedTwoFormSup, hw]
  rw [curvNorm_eq_Ioc, curvNorm_eq_Ioc]
  refine Finset.sum_congr rfl fun j _ => congrArg List.sum (List.map_congr_left fun w _ => ?_)
  refine congrArg₂ (· + ·) (congrArg (fun a : ℝ≥0∞ => a ^ (1 / 2 : ℝ)) ?_) ?_
  · exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [hSup t ht]
  · exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => hSup t ht w _

/-- Internal (#100; C7). The rough Higgs transfer preserves the index and the curvature factor
of the actual preparation. -/
private theorem roughJump_prepared_higgs_internal (S : YMHSetting n 𝔤 V)
    {ϰ : ℝ} (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
      ∀ {T C₀ a Krough ε δ γ₀ P : ℝ} {L : ℕ} {z : Split 𝔤 V} {d : Prepared S}
        {U v : ℝ → Torus2 → Conn},
      T ∈ Ioc 0 1 → 0 ≤ P →
      T ≤ (capOf S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus L : ℝ) →
      IsLAdmissible S ϰ a ε δ γ₀ L z → IsPrepared S ϰ (Real.toNNReal T) z d →
      RoughAdmissibleWitness S (kappaOf ϰ) C₀ T (T ^ (-2 * a)) Krough
        d.Bplus z.Aminus d.B U v d.g (d.g 0) →
      (∀ r ∈ Ioc 0 T, ∀ x, r ^ (kappaOf ϰ / 2) * ‖U r x‖ ≤ P ∧
        ∀ i j : Fin 2, r ^ ((1 + kappaOf ϰ) / 2) *
          ‖covD S.bracket (d.Bplus r) i (fun y => U r y j) x‖ ≤ P) →
      (1 + (curvNorm S (d.Bplus) (fun r => curvature S (d.Bplus r)) 0 T 1).toReal) *
          (P * T ^ ((1 - kappaOf ϰ) / 2)) ≤ c →
      let N := curvNorm S d.B (fun r => curvature S (d.B r)) 0 T 0
      N ≠ ⊤ →
      covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) T d.B d.Hrough ≤
        ENNReal.ofReal (D * (1 + N.toReal) * (L : ℝ) ^ a) := by
  let κ := kappaOf ϰ
  obtain ⟨D, c, hD, hc, hTransfer⟩ := exists_covHolderNorm_gaugeHiggs_le_on_rough_flow S hκ hκ'
  refine ⟨D, c, hD, hc, ?_⟩
  intro T C₀ a Krough ε δ γ₀ P L z d U v hT hP hCap hAdm hd hW hJets hSmall N hN
  unfold IsPrepared at hd
  rw [show (Real.toNNReal T : ℝ) = T from Real.coe_toNNReal _ hT.1.le] at hd
  obtain ⟨_, _, _, _, hBs, _, _, hAct, hI, hg, hgSmooth, hgC, _⟩ := hd
  obtain ⟨_, _, _, hgs, hDeriv, _, hU, hInv, _⟩ := hW
  let Bg : ℝ → Torus2 → Conn := fun r => S.matrixGaugeActionConn (d.g r) (d.Bplus r + U r)
  have hEq : EqOn Bg d.B (Ioc 0 T) :=
    fun r hr => roughJump_matrixGauge_eq_internal S (hgSmooth r hr) (hInv r hr)
  have hI' : IsInitialClassFlow S κ T d.A₀ Bg := by
    obtain ⟨⟨ht, hFlow, W, hW, hW₀, hRep⟩, ⟨M, hM⟩, D', hD'⟩ := hI
    have hFlow' : IsYMFlowOn S (Ioc 0 T) Bg := by
      apply IsYMFlowOn.of_locally_eqOn
      intro r _
      exact ⟨univ, isOpen_univ, mem_univ r, d.B, by simpa only [inter_univ],
        by simpa only [inter_univ] using hEq⟩
    exact ⟨⟨ht, hFlow', W, hW, hW₀, fun r hr => hEq hr ▸ hRep r hr⟩,
      ⟨M, fun r hr => hEq hr ▸ hM r hr⟩, D', fun r hr => hEq hr ▸ hD' r hr⟩
  have hWin : IsYMFlowOn S (Icc 0 T) d.Bplus :=
    ⟨hBs.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun r hr => hBs.1.2 r (interior_mono Icc_subset_Ici_self hr)⟩
  have hTH : T ≤ (min (min (timeScale1 S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus)
      (timeScale2 S ε z.Aplus)) (ENNReal.ofReal ((L : ℝ)⁻¹))).toReal := by
    simpa only [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg] using hCap
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hAdm.1
  have hL₀ := zero_lt_one.trans_le hL
  have hLp : (L : ℝ≥0∞) ^ a = ENNReal.ofReal ((L : ℝ) ^ a) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_rpow_of_pos (p := a) hL₀
  have hGlobal := hAdm.2.2.2.2.trans_eq hLp
  have hMem := mem_negHolderSpace_of_globalCovHolderNorm_ne_top S
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hGlobal)
  let M := covHolderNorm (higgsAct S) κ (-κ) T d.Bplus z.Hminus
  have hM : M ≤ ENNReal.ofReal ((L : ℝ) ^ a) :=
    (covHolderNorm_le_globalCovHolderNorm_of_restartHorizon S hBs hTH z.Hminus).trans hGlobal
  have hNe := roughJump_curvNorm_congr_internal S hEq 0
  have hUnweight {r e m : ℝ} (hr : 0 < r) (h : r ^ e * m ≤ P) : m ≤ P * r ^ (-e) := by
    rw [Real.rpow_neg hr.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hr _), mul_comm]
    exact h
  obtain ⟨H, hAction, _, hBound⟩ := hTransfer hT.1 hT.2 hWin hU hg hgs
    (hgC 0 ⟨le_rfl, hT.1.le⟩) hDeriv hI' (hNe.trans_ne hN) hMem
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM) hP
    (fun r hr x => hUnweight hr.1 (hJets r hr x).1)
    (fun r hr x j => hUnweight hr.1 ((hJets r hr x).2 j j)) hSmall
  have hUnique := (existsUnique_isGaugeActionHiggs_of_multiplier S
    (hg 0 ⟨le_rfl, hT.1.le⟩) hMem).unique hAct hAction
  rw [← hUnique, hNe] at hBound
  rw [← roughJump_covHolderNorm_congr_internal S hEq]
  refine hBound.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hM)
    (by positivity)

/-- Internal (#100; C7). Any of the first three curvature norms is bounded by a positive
order of the Gronwall loss. -/
private theorem roughJump_curv_succ_le_gronwall_internal (S : YMHSetting n 𝔤 V)
    {C₀ T : ℝ} (hC₀ : 0 ≤ C₀) (B : ℝ → Torus2 → Conn) {k m : ℕ}
    (hk : k ≤ 2) (hm : 1 ≤ m) :
    1 + curvNorm S B (fun t => curvature S (B t)) 0 T k ≤ gronwallPertLoss S C₀ T B m := by
  let F := fun t => curvature S (B t)
  let Q := 1 + curvNorm S B F 0 T 2
  have hQ : 1 ≤ Q := le_self_add
  calc
    _ ≤ Q := add_le_add_right (curvNorm_mono_k S B F 0 T hk) _
    _ ≤ Q ^ m := by simpa only [pow_one] using pow_le_pow_right₀ hQ hm
    _ ≤ _ := le_mul_of_one_le_left' (one_le_gronwallFactor hC₀ F 0 T)

/-- Internal (#100; C7). The order-ten loss pays for the regular and rough connection
contributions with a common cap power. -/
private theorem roughJump_connection_norm_budget_internal
    {D T r κ γ₀ α A : ℝ} (hD : 0 ≤ D) (hT : 0 < T) (hA : 0 ≤ A)
    {M J R H : ℝ≥0∞} (hM : M ≤ ENNReal.ofReal (T ^ (-α)))
    (hMJ : M * J ^ 2 ≤ ENNReal.ofReal (T ^ (-α)))
    (hH : H ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)))
    (hR : R ≤ ENNReal.ofReal (D * A) * J) :
    M * (ENNReal.ofReal (T ^ (1 / 2 - 2 / r)) * H ^ 2 +
        ENNReal.ofReal (T ^ (1 / 2 - κ)) * R ^ 2) ≤
      ENNReal.ofReal (T ^ (-α) * (T ^ (1 / 2 - 2 / r - 2 / γ₀) +
        D ^ 2 * T ^ (1 / 2 - κ) * A ^ 2)) := by
  have hHterm :
      ENNReal.ofReal (T ^ (1 / 2 - 2 / r)) * H ^ 2 ≤
        ENNReal.ofReal (T ^ (1 / 2 - 2 / r - 2 / γ₀)) := by
    refine (mul_le_mul_right (pow_le_pow_left' hH 2) _).trans_eq ?_
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hT.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _),
      ← Real.rpow_mul_natCast hT.le, ← Real.rpow_add hT]
    congr 2
    ring
  have hRterm : M * (ENNReal.ofReal (T ^ (1 / 2 - κ)) * R ^ 2) ≤
      ENNReal.ofReal (T ^ (-α)) * ENNReal.ofReal (D ^ 2 * T ^ (1 / 2 - κ) * A ^ 2) := by
    refine (mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hR 2) _) _).trans ?_
    rw [mul_pow, ← ENNReal.ofReal_pow (mul_nonneg hD hA)]
    calc
      _ = (M * J ^ 2) * (ENNReal.ofReal (T ^ (1 / 2 - κ)) * ENNReal.ofReal ((D * A) ^ 2)) := by
        ac_rfl
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _),
          show T ^ (1 / 2 - κ) * (D * A) ^ 2 = D ^ 2 * T ^ (1 / 2 - κ) * A ^ 2 by ring]
        exact mul_le_mul_left hMJ _
  rw [mul_add, ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _),
    ENNReal.ofReal_add (Real.rpow_nonneg hT.le _) (by positivity), mul_add]
  exact add_le_add (mul_le_mul' hM hHterm) hRterm

/-- Internal (#100; C7). Squaring the endpoint norm yields the two powers in the forecast. -/
private theorem roughJump_square_budget_internal
    {K D T r κ γ₀ α A y : ℝ} (hT : 0 < T) (_hK : 0 ≤ K) (_hD : 0 ≤ D)
    (_hA : 0 ≤ A) (hy : 0 ≤ y)
    (h : y ≤ K * (T ^ (-α) * (T ^ (1 / 2 - 2 / r - 2 / γ₀) +
      D ^ 2 * T ^ (1 / 2 - κ) * A ^ 2))) :
    y ^ 2 ≤ (2 * K ^ 2 * (1 + D ^ 4)) * T ^ (-2 * α) *
      (T ^ (1 - 4 / r - 4 / γ₀) + T ^ (1 - 2 * κ) * A ^ 4) := by
  let f := T ^ (1 / 2 - 2 / r - 2 / γ₀)
  let g := T ^ (1 / 2 - κ) * A ^ 2
  have hf : 0 ≤ f := Real.rpow_nonneg hT.le _
  have hg : 0 ≤ g := mul_nonneg (Real.rpow_nonneg hT.le _) (sq_nonneg _)
  have hsum : (f + D ^ 2 * g) ^ 2 ≤ 2 * (1 + D ^ 4) * (f ^ 2 + g ^ 2) := by
    nlinarith only [sq_nonneg (f - D ^ 2 * g), mul_nonneg (sq_nonneg (D ^ 2)) (sq_nonneg f),
      sq_nonneg g]
  have hsplit :
      (K * (T ^ (-α) * (f + D ^ 2 * g))) ^ 2 =
        K ^ 2 * T ^ (-2 * α) * (f + D ^ 2 * g) ^ 2 := by
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hT.le,
      show -α * (2 : ℕ) = -2 * α by push_cast; ring]
    ring
  have hf₂ : f ^ 2 = T ^ (1 - 4 / r - 4 / γ₀) := by
    dsimp only [f]
    rw [← Real.rpow_mul_natCast hT.le]
    congr 1
    push_cast
    ring
  have hg₂ : g ^ 2 = T ^ (1 - 2 * κ) * A ^ 4 := by
    dsimp only [g]
    rw [mul_pow, ← Real.rpow_mul_natCast hT.le,
      show (1 / 2 - κ) * (2 : ℕ) = 1 - 2 * κ by push_cast; ring, ← pow_mul]
  have h' : y ≤ K * (T ^ (-α) * (f + D ^ 2 * g)) := by
    convert h using 1
    dsimp only [f, g]
    ring
  calc
    _ ≤ (K * (T ^ (-α) * (f + D ^ 2 * g))) ^ 2 := pow_le_pow_left₀ hy h' _
    _ = K ^ 2 * T ^ (-2 * α) * (f + D ^ 2 * g) ^ 2 := hsplit
    _ ≤ K ^ 2 * T ^ (-2 * α) * (2 * (1 + D ^ 4) * (f ^ 2 + g ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [hf₂, hg₂]; ring

/-- Internal (#100; C7). The exponents for the rough transfer and deterministic smallness. -/
private theorem roughJump_forecast_parameters_internal :
    ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, 0 < γ₀ ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      0 < ϰ ∧ kappaOf ϰ < 1 / 8 ∧ 0 < deltaLossOf ϰ ∧ deltaLossOf ϰ < a ∧
      4 * a + deltaLossOf ϰ / 4 < (1 - kappaOf ϰ) / 2 ∧
      a + deltaLossOf ϰ < γ₀⁻¹ ∧
      0 < 1 / 2 - (rOf ϰ)⁻¹ - γ₀⁻¹ - deltaLossOf ϰ ∧
      0 < (1 - kappaOf ϰ) / 2 - γ₀⁻¹ - deltaLossOf ϰ := by
  filter_upwards [self_mem_nhdsWithin (s := Ioi (2 : ℝ))] with γ hγ
  have hγ₂ : 2 < γ := hγ
  have hγ₀ : 0 < γ := by linarith
  have hi : 0 < γ⁻¹ := inv_pos.mpr hγ₀
  have hi' : γ⁻¹ < 1 / 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ₂
  refine ⟨hγ₀, ?_⟩
  have ha₁ : ∀ᶠ a : ℝ in 𝓝[>] 0, a < min (1 / 32) (γ⁻¹ / 3) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by norm_num) (by positivity)))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), ha₁] with a ha₀ ha₁
  have ha : 0 < a := ha₀
  obtain ⟨ha₁, ha₂⟩ := lt_min_iff.mp ha₁
  refine ⟨ha, ?_⟩
  have hsmall : ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ϰ < min a ((1 / 2 - γ⁻¹) / 4) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min ha (by linarith)))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hsmall] with ϰ hϰ₀ hsmall
  have hϰ : 0 < ϰ := hϰ₀
  obtain ⟨hϰ₁, hϰ₂⟩ := lt_min_iff.mp hsmall
  have hp (m : ℕ) (hm : m ≠ 0) : ϰ ^ m ≤ ϰ :=
    pow_le_of_le_one hϰ.le (by linarith) hm
  have hκ : kappaOf ϰ ≤ ϰ := hp 64 (by decide)
  have hα : deltaLossOf ϰ ≤ ϰ := hp 256 (by decide)
  have hr : (rOf ϰ)⁻¹ ≤ ϰ := by
    unfold rOf
    rw [zpow_neg, inv_inv]
    exact hp 128 (by decide)
  exact ⟨hϰ, by linarith, pow_pos hϰ _, hα.trans_lt hϰ₁,
    by linarith, by linarith, by linarith, by linarith⟩

/-- Internal (#100; C7). The squared connection jump of the prepared deterministic solution. -/
@[expose] def ordinaryForecast_connectionJump_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ∀ Krough > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ ε ∈ Ioc 0 ε₀, ∀ δcap > (0 : ℝ),
        ∀ (T : ℝ) (z : Split 𝔤 V) (L : ℕ) (d : Prepared S) (Bext : ℝ → Torus2 → Conn),
        let κ := kappaOf ϰ
        let α := deltaLossOf ϰ
        let r := rOf ϰ
        T ∈ Ioc 0 (1 / 128) →
        T ≤ (capOf S ε δcap r γ₀ z.Aplus z.Hplus L : ℝ) →
        IsLAdmissible S ϰ a ε δcap γ₀ L z →
        IsCapPreparation S C₀ ϰ (Real.toNNReal T) z d Bext →
        HasIterationWitness S C₀ ϰ a Krough T z d →
        IsHiggsDataSplit r d.H₀ (fun y => S.ρ (d.g 0 y) (z.Hplus y)) d.Hrough →
        (⨆ y, ‖d.C T y‖) ^ 2 ≤ C * T ^ (-2 * α) *
          (T ^ (1 - 4 / r - 4 / γ₀) + T ^ (1 - 2 * κ) * (L : ℝ) ^ (4 * a))

/-- Internal (#100; C7). Use the deterministic solution estimates on the chosen preparation. -/
theorem ordinaryForecast_connectionJump_internal_thm (S : YMHSetting n 𝔤 V) :
    ordinaryForecast_connectionJump_internal S := by
  unfold ordinaryForecast_connectionJump_internal
  filter_upwards [exists_deterministicSystemSol_with_estimates S,
    eventually_ge_atTop (max 0 (108 * ‖S.bracket.toContinuousBilinearMap‖))] with C₀ hExist hC₀
  have hC₀₀ := (le_max_left _ _).trans hC₀
  have hC₀b := (le_max_right _ _).trans hC₀
  filter_upwards [roughJump_forecast_parameters_internal] with γ₀ hγ
  obtain ⟨hγ, hA⟩ := hγ
  filter_upwards [hA] with a ha'
  obtain ⟨ha, hParams⟩ := ha'
  filter_upwards [hParams, hExist, deterministicSystemSol_eqOn_of_continuityNorm_lt_top S]
    with ϰ hParams hExist hUnique
  obtain ⟨hϰ, hκ₈, hα, hαa, hGap, hHGap, hsGap, hrGap⟩ := hParams
  let κ := kappaOf ϰ
  let α := deltaLossOf ϰ
  let r := rOf ϰ
  have hκ : 0 < κ := pow_pos hϰ _
  have hκ₂ : κ < 1 / 2 := lt_trans hκ₈ (by norm_num)
  obtain ⟨c₁, hc₁, K, hK, hSolve⟩ := hExist
  intro Krough hKrough
  obtain ⟨D, c, hD, hc, hHiggs⟩ := roughJump_prepared_higgs_internal S hκ hκ₂
  obtain ⟨εJ, hεJ, J, hJ, hJets⟩ :=
    roughJump_witness_jets_internal S hϰ hκ₈ ha hGap hKrough hC₀b
  obtain ⟨εG, hεG, hGrowth⟩ :=
    IsSmoothYMFlowFrom.exists_gronwallPertLoss_toReal_le_rpow_neg_of_le_restartHorizon
      S hC₀₀ (show 0 < α / 4 from div_pos hα (by norm_num))
  obtain ⟨εH, hεH, hSmallH⟩ := roughJump_small_power_internal hD (sub_pos.mpr hHGap) zero_lt_one
  have hGGap : 0 < (1 - κ) / 2 - a - α / 2 := by
    dsimp only [κ, α]
    linarith only [hGap, hαa, ha]
  obtain ⟨εP, hεP, hSmallP⟩ := roughJump_small_power_internal hJ hGGap hc
  obtain ⟨εS, hεS, hSmallS⟩ := AdmissibleRestart.exists_higgs_smallness_threshold hc₁.1 hsGap hrGap
  let ε₀ := min (min εJ εG) (min (min εH εP) (min εS (1 / 2)))
  refine ⟨ε₀, lt_min (lt_min hεJ hεG) (lt_min (lt_min hεH hεP) (lt_min hεS (by norm_num))),
    2 * K ^ 2 * (1 + D ^ 4), by positivity, ?_⟩
  intro ε hε δ _hδ T z L d Bext κ' α' r' hT hCap hAdm hPrep hWitness hSplit
  simp only [mem_Ioc, le_min_iff, ε₀] at hε
  obtain ⟨hε₀, ⟨hεJ', hεG'⟩, ⟨hεH', hεP'⟩, hεS', hεhalf⟩ := hε
  obtain ⟨hd, _, _, hLoss⟩ := hPrep
  have hcoe : (Real.toNNReal T : ℝ) = T := Real.coe_toNNReal _ hT.1.le
  rw [hcoe] at hLoss
  have hT₁ : T ∈ Ioc 0 1 := ⟨hT.1, hT.2.trans (by norm_num)⟩
  obtain ⟨hTε, hLinv, hReg⟩ := roughJump_cap_data_internal S hε₀.le hγ hT.1 hCap hAdm
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hAdm.1
  have hLp₀ : 0 ≤ (L : ℝ) ^ a := Real.rpow_nonneg (zero_le_one.trans hL) _
  have hPow (e : ℝ) : 0 ≤ T ^ e := Real.rpow_nonneg hT.1.le e
  have hLp : (L : ℝ) ^ a ≤ T ^ (-a) := by
    rw [Real.rpow_neg_eq_inv_rpow]
    exact Real.rpow_le_rpow (zero_le_one.trans hL) hLinv ha.le
  obtain ⟨U, v, hW, _⟩ := hWitness
  have hd' := hd
  unfold IsPrepared at hd'
  rw [hcoe] at hd'
  obtain ⟨_, _, _, _, hBs, _, _, _, hIni, hGauge, _, _, hSol, hCfin, hHfin, _⟩ := hd'
  have hJets' := hJets ⟨hε₀, hεJ'⟩ hT₁ hCap hAdm hBs hW
  let P := J * (L : ℝ) ^ a * T ^ (-(α / 4))
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg hJ.le hLp₀) (hPow _)
  have hTH : T ≤ (min (min (timeScale1 S ε δ r γ₀ z.Aplus z.Hplus)
      (timeScale2 S ε z.Aplus)) (ENNReal.ofReal ((L : ℝ)⁻¹))).toReal := by
    simpa only [capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg, r, r'] using hCap
  let B := d.B
  let Bs := d.Bplus
  let F := fun s => curvature S (B s)
  let Fs := fun s => curvature S (Bs s)
  let N := curvNorm S B F 0 T 0
  let M := gronwallPertLoss S C₀ T B 10
  let Mₛ := gronwallPertLoss S C₀ T Bs 2
  let Nₛ := curvNorm S Bs Fs 0 T 1
  have hM : M ≤ ENNReal.ofReal (T ^ (-α)) :=
    (AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B).trans hLoss
  have hNₛ : 1 + Nₛ ≤ Mₛ :=
    roughJump_curv_succ_le_gronwall_internal S hC₀₀ Bs (by decide) (by decide)
  have hN : 1 + N ≤ M :=
    roughJump_curv_succ_le_gronwall_internal S hC₀₀ B (by decide) (by decide)
  have hNfin : N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_add_self.trans hN).trans hM)
  have hNreal : 1 + N.toReal ≤ T ^ (-α) := by
    simpa only [ENNReal.toReal_add ENNReal.one_ne_top hNfin, ENNReal.toReal_one] using
      ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hT.1.le _) (hN.trans hM)
  have hBwin : IsYMFlowOn S (Icc 0 T) Bs :=
    ⟨hBs.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hBs.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  have hMsFin : Mₛ ≠ ⊤ := gronwallPertLoss_ne_top_of_isYMFlowOn S hT.1 hBwin
  have hNsFin : Nₛ ≠ ⊤ := ne_top_of_le_ne_top hMsFin (le_add_self.trans hNₛ)
  have hSmooth : 1 + Nₛ.toReal ≤ T ^ (-(α / 4)) := by
    have h := (ENNReal.toReal_mono hMsFin hNₛ).trans
      (hGrowth hBs hε₀ hεG' hεhalf hT.1 hTH)
    simpa only [ENNReal.toReal_add ENNReal.one_ne_top hNsFin, ENNReal.toReal_one] using h
  have hSmall : (1 + Nₛ.toReal) * (P * T ^ ((1 - κ) / 2)) ≤ c := by
    calc
      _ ≤ T ^ (-(α / 4)) * ((J * T ^ (-a) * T ^ (-(α / 4))) * T ^ ((1 - κ) / 2)) := by
        dsimp only [P]
        exact mul_le_mul hSmooth (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLp hJ.le) (hPow _)) (hPow _))
          (mul_nonneg hP (hPow _)) (hPow _)
      _ = J * T ^ ((1 - κ) / 2 - a - α / 2) := by
        rw [show (1 - κ) / 2 - a - α / 2 = -(α / 4) + -a + -(α / 4) + (1 - κ) / 2 by ring]
        simp only [Real.rpow_add hT.1]
        ring
      _ ≤ c := hSmallP hT.1 (hTε.trans hεP')
  have hBound := hHiggs hT₁ hP hCap hAdm hd hW hJets' hSmall hNfin
  let R := covHolderNorm (higgsAct S) κ (-κ) T B d.Hrough
  let f := fun y => S.ρ (d.g 0 y) (z.Hplus y)
  let H := eLpNorm f (ENNReal.ofReal r) volume
  have hH : H ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) := by
    let Hc : C(Torus2, V) :=
      ⟨z.Hplus, continuous_of_continuous_comp_torusProj hAdm.2.2.1.continuous⟩
    exact (eLpNorm_rho_apply_comp_of_isHolderGauge S (hGauge 0 ⟨le_rfl, hT.1.le⟩)
      Hc (ENNReal.ofReal r) volume).le.trans hReg
  have hR : R ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) := by
    refine hBound.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ D * T ^ (-α) * T ^ (-a) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hNreal hD.le) hLp
          hLp₀ (mul_nonneg hD.le (hPow _))
      _ = (D * T ^ (γ₀⁻¹ - (a + α))) * T ^ (-γ₀⁻¹) := by
        rw [mul_assoc, ← Real.rpow_add hT.1, mul_assoc, ← Real.rpow_add hT.1]
        congr 2
        ring
      _ ≤ _ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hSmallH hT.1 (hTε.trans hεH'))
            (Real.rpow_nonneg hT.1.le _)
  have hSmallSol : deterministicSmallness S C₀ κ r T B f d.Hrough ≤ ENNReal.ofReal c₁ := by
    simpa only [deterministicSmallness, one_div] using
      hSmallS hT.1 (hTε.trans hεS') hM hH hR
  have hBG := roughJump_deterministicBackground_internal S hIni
  obtain ⟨C, Hnew, hSol', _, _, hCEst, hHEst, _⟩ :=
    hSolve hT₁.1 hT₁.2 hBG hSplit hSmallSol
  have hR' : R ≤ ENNReal.ofReal (D * (L : ℝ) ^ a) * (1 + N) := by
    refine hBound.trans_eq ?_
    rw [mul_right_comm D, ENNReal.ofReal_mul (mul_nonneg hD.le hLp₀),
      ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hNfin]
  have hMJ := (roughJump_loss_coupling_internal S (ϰ := ϰ) (T := T) hC₀₀ B).2.trans hLoss
  have hBudget := roughJump_connection_norm_budget_internal (r := r) (κ := κ)
    hD.le hT.1 hLp₀ hM hMJ hH hR'
  have hC' : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C ≤
      ENNReal.ofReal K * ENNReal.ofReal (T ^ (-α) * (T ^ (1 / 2 - 2 / r - 2 / γ₀) +
        D ^ 2 * T ^ (1 / 2 - κ) * ((L : ℝ) ^ a) ^ 2)) := by
    refine hCEst.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right hBudget _
  have hC'fin := lt_of_le_of_lt hC' (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hCurv1 : 1 + curvNorm S B F 0 T 1 < ⊤ :=
    lt_of_le_of_lt ((roughJump_curv_succ_le_gronwall_internal S hC₀₀ B (by decide)
      (by decide : 1 ≤ 10)).trans hM) ENNReal.ofReal_lt_top
  have hH'fin : deterministicContinuityNorm (higgsAct S) B T κ Hnew < ⊤ := by
    refine lt_of_le_of_lt hHEst (ENNReal.mul_lt_top ?_ ?_)
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hCurv1)
    · exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hH.trans_lt ENNReal.ofReal_lt_top),
          hR.trans_lt ENNReal.ofReal_lt_top⟩
  have ht : T ∈ Ioc 0 T := ⟨hT.1, le_rfl⟩
  have hEq := (hUnique hT₁.1 hT₁.2 hBG hSol hSol' hCfin hC'fin hHfin hH'fin T ht).1
  have hEndpoint (x : Torus2) :
      ‖d.C T x‖ ≤ K * (T ^ (-α) * (T ^ (1 / 2 - 2 / r - 2 / γ₀) +
        D ^ 2 * T ^ (1 / 2 - κ) * ((L : ℝ) ^ a) ^ 2)) := by
    have h := Proofs.shortTime_weightedForceJet_le_of_continuityNorm (oneFormAct S.bracket) hT.1
      hIni.1.2.1.1 hSol'.2.1.1 hC'fin T ht x 0
    have hCpoint :
        ‖C T x‖ ≤ (deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C).toReal := by
      simpa [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord] using h
    rw [hEq]
    apply hCpoint.trans
    rw [← ENNReal.ofReal_mul hK.le] at hC'
    refine ENNReal.toReal_le_of_le_ofReal ?_ hC'
    exact mul_nonneg hK.le (mul_nonneg (hPow _)
      (add_nonneg (hPow _) (mul_nonneg (mul_nonneg (sq_nonneg _) (hPow _)) (sq_nonneg _))))
  have hSup := ciSup_le hEndpoint
  have hSquare := roughJump_square_budget_internal hT.1 hK.le hD.le
    hLp₀ (Real.iSup_nonneg fun x => norm_nonneg (d.C T x))
    hSup
  rwa [← Real.rpow_mul_natCast (zero_le_one.trans hL),
    show a * (4 : ℕ) = 4 * a by push_cast; ring] at hSquare

end YangMillsGlobal

end
