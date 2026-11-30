/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `gronwall_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import YangMillsGlobal.Proofs.Prelim.Gronwall

/-! # Integral Gronwall inequality -/

public section

namespace YangMillsGlobal

open MeasureTheory Set
open scoped ENNReal

/-- Source: `Yang-Mills_Global.tex`, Lemma `lemma:gronwall` (lines 3551–3561). -/
theorem gronwall (T : ℝ) (f a b : ℝ → ℝ)
    (hf_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ f s)
    (ha_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ a s)
    (hb_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ b s)
    (ha : MemLp a 1 (volume.restrict (Icc 0 T)))
    (hf : MemLp f ∞ (volume.restrict (Icc 0 T)))
    (hb : MemLp b ∞ (volume.restrict (Icc 0 T)))
    (h : ∀ t ∈ Icc 0 T,
      eLpNorm f ∞ (volume.restrict (Icc 0 t)) ≤
        eLpNorm (a * f) 1 (volume.restrict (Icc 0 t)) + eLpNorm b ∞ (volume.restrict (Icc 0 t))) :
    ∀ t ∈ Icc 0 T,
      eLpNorm f ∞ (volume.restrict (Icc 0 t)) ≤
        eLpNorm b ∞ (volume.restrict (Icc 0 t)) *
          EReal.exp (eLpNorm a 1 (volume.restrict (Icc 0 t))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.gronwall T f a b hf_nonneg ha_nonneg hb_nonneg ha hf hb h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
