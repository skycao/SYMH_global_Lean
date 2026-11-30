/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol

import YangMillsGlobal.Deterministic.SystemPositiveSlab
import YangMillsGlobal.Deterministic.SystemUniqueness

/-!
# Provider for the frozen anchor `deterministicSystemSol_eqOn_of_continuityNorm_lt_top_v1`

The weighted first-jet contraction gives equality on a short prefix for the §5 system
(L6706–6711 and L6828–6835 of `Yang-Mills_Global.tex`). Positive-slab uniqueness then
propagates equality from the right endpoint of the prefix through T (A-026, R-041, #103).

Registered provider of the SEALED anchor: the frozen anchor's proof is this theorem. As for
every provider, no module other than the frozen anchor imports this module; consumers use the
sealed export `YangMillsGlobal.deterministicSystemSol_eqOn_of_continuityNorm_lt_top`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs.Section5

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem deterministicSystemSol_eqOn_of_continuityNorm_lt_top (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsDeterministicBackground S κ T B₀ B →
      ∀ {H₀ : TestDual V} {C C' : ℝ → Torus2 → OneFormVal 𝔤} {H H' : ℝ → Torus2 → V},
      IsDeterministicSystemSol S T B C H H₀ → IsDeterministicSystemSol S T B C' H' H₀ →
      deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ →
      deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C' < ⊤ →
      deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ →
      deterministicContinuityNorm (higgsAct S) B T κ H' < ⊤ →
      ∀ t ∈ Ioc 0 T, C t = C' t ∧ H t = H' t := by
  have hSmall : ∀ᶠ ϰ : ℝ in 𝓝 (0 : ℝ), kappaOf ϰ < 1 / 2 := by
    have hCont : ContinuousAt kappaOf 0 := by
      unfold kappaOf
      fun_prop
    exact hCont.tendsto (Iio_mem_nhds (by norm_num [kappaOf]))
  filter_upwards [self_mem_nhdsWithin, hSmall.filter_mono nhdsWithin_le_nhds] with ϰ hϰ hκ
  dsimp only
  intro T hT hT₁ B₀ B hB H₀ C C' H H' hSol hSol' hC hC' hH hH'
  have hκpos : 0 < kappaOf ϰ := pow_pos (show 0 < ϰ from hϰ) _
  obtain ⟨t₀, ht₀, hPrefix⟩ := exists_deterministicSystem_eqOn_short_prefix S hκpos hκ hT hT₁
    hB hSol hSol' hC hC' hH hH'
  have hFlow := hB.1.2.1
  obtain ⟨_, hCe, hHe, _, _⟩ := (isDeterministicSystemSol_iff_isExpanded S hFlow).mp hSol
  obtain ⟨_, hCe', hHe', _, _⟩ := (isDeterministicSystemSol_iff_isExpanded S hFlow).mp hSol'
  have hslab : Icc t₀ T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ ht => ⟨ht₀.1.trans_le ht.1, ht.2⟩) Subset.rfl
  have hsub : Ioc t₀ T ⊆ Ioc 0 T := Ioc_subset_Ioc_left ht₀.1.le
  have hprod := prod_mono hsub (Subset.rfl : (univ : Set (Fin 2 → ℝ)) ⊆ univ)
  have hInterior := interior_mono hsub
  obtain ⟨JC, hJC⟩ := exists_torusC1Path_of_contDiffOn ht₀.2 (hCe.1.mono hslab)
  obtain ⟨JC', hJC'⟩ := exists_torusC1Path_of_contDiffOn ht₀.2 (hCe'.1.mono hslab)
  obtain ⟨JH, hJH⟩ := exists_torusC1Path_of_contDiffOn ht₀.2 (hHe.1.mono hslab)
  obtain ⟨JH', hJH'⟩ := exists_torusC1Path_of_contDiffOn ht₀.2 (hHe'.1.mono hslab)
  have hSlab := deterministicSystem_eqOn_of_eq_left S ht₀.2 (hFlow.1.mono hslab)
    ⟨hCe.1.mono hprod, fun t ht => hCe.2 t (hInterior ht)⟩
    ⟨hHe.1.mono hprod, fun t ht => hHe.2 t (hInterior ht)⟩
    ⟨hCe'.1.mono hprod, fun t ht => hCe'.2 t (hInterior ht)⟩
    ⟨hHe'.1.mono hprod, fun t ht => hHe'.2 t (hInterior ht)⟩
    ⟨JC, JC', JH, JH', fun t => ⟨hJC t, hJC' t, hJH t, hJH' t⟩⟩ (hPrefix t₀ ⟨ht₀.1, le_rfl⟩)
  intro t ht
  by_cases h : t ≤ t₀
  · exact hPrefix t ⟨ht.1, h⟩
  · exact hSlab t ⟨(lt_of_not_ge h).le, ht.2⟩

end YangMillsGlobal.Proofs.Section5

end
