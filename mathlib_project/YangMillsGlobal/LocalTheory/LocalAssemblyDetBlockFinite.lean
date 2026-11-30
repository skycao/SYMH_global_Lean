/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.LocalPropMain
public import YangMillsGlobal.LocalTheory.LocalMap

import Mathlib.Tactic.Linarith
import YangMillsGlobal.LocalTheory.LocalFixedPoint
import YangMillsGlobal.LocalTheory.LocalMainAllPairs

/-! # Finiteness of deterministic blocks in the local assembly -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#105; final assembly of `main:thm-covariant-local`, L1795–1814). The deterministic
block size of the supplied deterministic pair is finite, as step 3a requires. -/
theorem localAssembly_detBlockSize_lt_top (S : YMHSetting n 𝔤 V) :
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
    ∀ χ ∈ dyadicCutoffClass, ∃ τ ∈ Ioc (0 : ℝ) (1 / 128),
      ∀ {T : ℝ} {A₀ : TestDual Conn} {H₀ : TestDual V}
        {B C : ℝ → Torus2 → Conn} {H v : ℝ → Torus2 → V}
        {q : Kernel Conn} {p : Kernel V},
        0 < T → T ≤ τ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernel (higgsAct S) T B p →
        IsHiggsDataSplit (rOf ϰ) H₀ 0 H₀ →
        covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) T B H₀ ≤
          ENNReal.ofReal (T ^ (-γ₀⁻¹)) →
        IsDeterministicSystemSol S T B C H H₀ →
        deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ →
        deterministicContinuityNorm (higgsAct S) B T (kappaOf ϰ) H < ⊤ →
        IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v →
        detBlockSize S B T ϰ (deterministicConnBlocks S B q χ C H)
          (deterministicHiggsBlocks S B p χ C H v) < ⊤ := by
  filter_upwards [localFixedPoint_deterministic_witness S, eventually_ge_atTop (0 : ℝ)]
    with C₀ hWitness hC₀
  filter_upwards [hWitness] with γ₀ hWitness
  filter_upwards [hWitness, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)]
    with ϰ hWitness hϰ
  intro χ hχ
  obtain ⟨τ, hτ, K, _, hWitness⟩ := hWitness χ hχ
  refine ⟨τ, hτ, ?_⟩
  intro T A₀ H₀ B C H v q p hT hTτ hB hLoss hq hp hSplit hData hSol hC hH hv
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκle : kappaOf ϰ ≤ ϰ :=
    pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide)
  have hσ : roughDataWeightOf ϰ < 1 / 2 := by
    have hϰ' : ϰ < 1 / 4 := hϰ.2
    rw [roughDataWeightOf]
    linarith
  have hT₁ : T ≤ 1 := hTτ.trans (hτ.2.trans (by norm_num))
  have hSize :
      max (eLpNorm (0 : Torus2 → V) (ENNReal.ofReal (rOf ϰ)) volume)
          (covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) T B H₀) ≤
        ENNReal.ofReal (T ^ (-γ₀⁻¹)) := by
    simpa using hData
  obtain ⟨Cw, Hw, hSolw, hCw, hHw, _, hDet⟩ :=
    hWitness hT hTτ hB hLoss hq hp hSplit hSize
  have hPair := deterministicSystemSol_eqOn_of_lossBound S hC₀ hκ hσ hT hT₁ hB hLoss
    hSol hSolw hC hCw hH hHw
  rw [detBlockSize_congr_Ioc S q p χ v hPair]
  exact (hDet v hv).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.add_lt_top.mpr ⟨(le_max_left _ _).trans_lt (hSize.trans_lt ENNReal.ofReal_lt_top),
      hData.trans_lt ENNReal.ofReal_lt_top⟩))

end YangMillsGlobal.Proofs

end
