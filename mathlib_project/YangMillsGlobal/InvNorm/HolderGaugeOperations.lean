/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import YangMillsGlobal.Frozen.Analysis.HolderNormLtOne
public import YangMillsGlobal.Frozen.Gauge.IsHolderGauge
public import YangMillsGlobal.InvNorm.RelativeGaugeDeTurck
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.Lemmas
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Lipschitz
import YangMillsGlobal.Gauge.MatrixRepresentation

/-! # Operations and smooth references for little Hölder gauges -/

public section

section HolderInverse

open Filter
open scoped ENNReal NNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

/-- Transposition preserves the entrywise matrix Hölder norm, including
the norm of differences between approximating gauge matrices. -/
theorem holderNormLtOne_matrix_transpose {n : ℕ} {α : ℝ} (f : Torus2 → GaugeMatrixSpace n) :
    holderNormLtOne α (fun x => (f x).transpose) = holderNormLtOne α f := by
  have hd (x y : Torus2) : edist (f x).transpose (f y).transpose = edist (f x) (f y) := by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← Matrix.transpose_sub,
      Matrix.norm_transpose]
  have hn (x : Torus2) : ‖(f x).transpose‖ₑ = ‖f x‖ₑ := by
    change (‖(f x).transpose‖₊ : ℝ≥0∞) = (‖f x‖₊ : ℝ≥0∞)
    rw [ENNReal.coe_inj]
    apply NNReal.eq
    exact Matrix.norm_transpose _
  have hH (C : ℝ≥0) : HolderWith C α.toNNReal (fun x => (f x).transpose) ↔
      HolderWith C α.toNNReal f := by
    constructor <;> intro h x y <;> simpa only [hd] using h x y
  simp only [holderNormLtOne, hn, eHolderNorm, hH]

namespace YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- Inversion preserves the frozen little Hölder gauge class, using the same
smooth approximants inverted pointwise. -/
theorem isHolderGauge_inv {α : ℝ} {g : Torus2 → S.G} (hg : IsHolderGauge S α g) :
    IsHolderGauge S α g⁻¹ := by
  obtain ⟨hα, hα₁, hfin, gseq, hsmooth, hlim⟩ := hg
  have hinv : holderNormLtOne α (gaugeMatrix S g⁻¹) = holderNormLtOne α (gaugeMatrix S g) := by
    rw [show gaugeMatrix S g⁻¹ = fun x => (gaugeMatrix S g x).transpose from
      funext (S.gaugeMatrix_inv_eq_transpose g)]
    exact holderNormLtOne_matrix_transpose _
  refine ⟨hα, hα₁, (by rw [hinv]; exact hfin), (fun k => (gseq k)⁻¹),
    fun k => S.isSmoothGauge_inv (hsmooth k), ?_⟩
  convert hlim using 1
  funext k
  have heq : gaugeMatrix S g⁻¹ - gaugeMatrix S (gseq k)⁻¹ =
        fun x => ((gaugeMatrix S g - gaugeMatrix S (gseq k)) x).transpose := by
    funext x
    simp only [Pi.sub_apply, S.gaugeMatrix_inv_eq_transpose, Matrix.transpose_sub]
  rw [heq, holderNormLtOne_matrix_transpose]

end YMHSetting

end YangMillsGlobal

end HolderInverse

section HolderProduct

open Filter
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A continuous bilinear map acts on torus Hölder fields with its operator
bound for the full norm. -/
theorem holderNormLtOne_clm_apply_le {α : ℝ} (hα : 0 < α ∧ α < 1)
    (B : E →L[ℝ] F →L[ℝ] H) (f : Torus2 → E) (g : Torus2 → F)
    (hf : holderNormLtOne α f < ⊤) (hg : holderNormLtOne α g < ⊤) :
    holderNormLtOne α (fun x => B (f x) (g x)) ≤
      ‖B‖ₑ * (holderNormLtOne α f * holderNormLtOne α g) := by
  let Sf := ⨆ x : Torus2, ‖f x‖ₑ
  let Sg := ⨆ x : Torus2, ‖g x‖ₑ
  let Mf := eHolderNorm α.toNNReal f
  let Mg := eHolderNorm α.toNNReal g
  simp only [holderNormLtOne, ite_eq_left hα] at hf hg ⊢
  change Sf + Mf < ⊤ at hf
  change Sg + Mg < ⊤ at hg
  have hSf : (Sf.toNNReal : ℝ≥0∞) = Sf := ENNReal.coe_toNNReal (ENNReal.add_ne_top.mp hf.ne).1
  have hSg : (Sg.toNNReal : ℝ≥0∞) = Sg := ENNReal.coe_toNNReal (ENNReal.add_ne_top.mp hg.ne).1
  have hMf : MemHolder α.toNNReal f := eHolderNorm_ne_top.mp (ENNReal.add_ne_top.mp hf.ne).2
  have hMg : MemHolder α.toNNReal g := eHolderNorm_ne_top.mp (ENNReal.add_ne_top.mp hg.ne).2
  have hfco (x : Torus2) : ‖f x‖ₑ ≤ Sf := le_iSup (fun y : Torus2 => ‖f y‖ₑ) x
  have hgco (x : Torus2) : ‖g x‖ₑ ≤ Sg := le_iSup (fun y : Torus2 => ‖g y‖ₑ) x
  have hOp (u : E) (v : F) : ‖B u v‖ₑ ≤ ‖B‖ₑ * ‖u‖ₑ * ‖v‖ₑ :=
    ((B u).le_opENorm v).trans (mul_le_mul_left (B.le_opENorm u) _)
  have hValue : (⨆ x : Torus2, ‖B (f x) (g x)‖ₑ) ≤ ‖B‖ₑ * (Sf * Sg) := by
    apply iSup_le
    intro x
    rw [← mul_assoc]
    exact (hOp _ _).trans (mul_le_mul' (mul_le_mul_right (hfco x) _) (hgco x))
  have hHold : HolderWith
      (‖B‖₊ * (Sf.toNNReal * nnHolderNorm α.toNNReal g + nnHolderNorm α.toNNReal f * Sg.toNNReal))
      α.toNNReal (fun x => B (f x) (g x)) := by
    intro x y
    let d := edist x y ^ (α.toNNReal : ℝ)
    have hs : B (f x) (g x) - B (f y) (g y) =
        B (f x) (g x - g y) + B (f x - f y) (g y) := by
      simp only [map_sub, sub_apply]
      abel
    have hfx := hMf.holderWith x y
    have hgx := hMg.holderWith x y
    rw [edist_eq_enorm_sub (f x) (f y)] at hfx
    rw [edist_eq_enorm_sub (g x) (g y)] at hgx
    change ‖f x - f y‖ₑ ≤ (nnHolderNorm α.toNNReal f : ℝ≥0∞) * d at hfx
    change ‖g x - g y‖ₑ ≤ (nnHolderNorm α.toNNReal g : ℝ≥0∞) * d at hgx
    rw [edist_eq_enorm_sub, hs, ENNReal.coe_mul, ENNReal.coe_add,
      ENNReal.coe_mul, ENNReal.coe_mul, hSf, hSg,
      hMf.coe_nnHolderNorm_eq_eHolderNorm, hMg.coe_nnHolderNorm_eq_eHolderNorm]
    have hxF : ‖f x - f y‖ₑ ≤ Mf * d := by
      simpa only [hMf.coe_nnHolderNorm_eq_eHolderNorm] using hfx
    have hxG : ‖g x - g y‖ₑ ≤ Mg * d := by
      simpa only [hMg.coe_nnHolderNorm_eq_eHolderNorm] using hgx
    calc
      _ ≤ ‖B (f x) (g x - g y)‖ₑ + ‖B (f x - f y) (g y)‖ₑ := enorm_add_le _ _
      _ ≤ (‖B‖ₑ * Sf * (Mg * d)) + (‖B‖ₑ * (Mf * d) * Sg) :=
        add_le_add ((hOp _ _).trans (mul_le_mul' (mul_le_mul_right (hfco x) _) hxG))
          ((hOp _ _).trans (mul_le_mul' (mul_le_mul_right hxF _) (hgco y)))
      _ = ‖B‖ₑ * (Sf * Mg + Mf * Sg) * d := by rw [mul_add, add_mul]; ac_rfl
  have hSemi : eHolderNorm α.toNNReal (fun x => B (f x) (g x)) ≤ ‖B‖ₑ * (Sf * Mg + Mf * Sg) := by
    have hB : (‖B‖₊ : ℝ≥0∞) = ‖B‖ₑ := rfl
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, hSf, hSg,
      hB, Mf, Mg,
      hMf.coe_nnHolderNorm_eq_eHolderNorm, hMg.coe_nnHolderNorm_eq_eHolderNorm] using
      hHold.eHolderNorm_le
  apply (add_le_add hValue hSemi).trans
  rw [← mul_add]
  apply mul_le_mul_right
  rw [add_mul, mul_add, mul_add]
  calc
    _ = (Sf * Sg + Sf * Mg) + Mf * Sg := by ac_rfl
    _ ≤ (Sf * Sg + Sf * Mg) + (Mf * Sg + Mf * Mg) := add_le_add le_rfl le_self_add

omit [NormedSpace ℝ E] in
theorem holderNormLtOne_add_le [NormedSpace ℝ E] {α : ℝ} (hα : 0 < α ∧ α < 1)
    (f g : Torus2 → E) :
    holderNormLtOne α (f + g) ≤ holderNormLtOne α f + holderNormLtOne α g := by
  simp only [holderNormLtOne, ite_eq_left hα]
  have hSup : (⨆ x : Torus2, ‖(f + g) x‖ₑ) ≤
      (⨆ x : Torus2, ‖f x‖ₑ) + (⨆ x : Torus2, ‖g x‖ₑ) := by
    apply iSup_le
    intro x
    exact (enorm_add_le (f x) (g x)).trans
      (add_le_add (le_iSup (fun y : Torus2 => ‖f y‖ₑ) x)
        (le_iSup (fun y : Torus2 => ‖g y‖ₑ) x))
  exact (add_le_add hSup eHolderNorm_add_le).trans_eq (by ac_rfl)

theorem holderNormLtOne_neg {α : ℝ} (hα : 0 < α ∧ α < 1) (f : Torus2 → E) :
    holderNormLtOne α (-f) = holderNormLtOne α f := by
  have hSem : eHolderNorm α.toNNReal (-f) = eHolderNorm α.toNNReal f := by
    simpa only [neg_smul, one_smul, nnnorm_neg, nnnorm_one, ENNReal.coe_one, one_mul] using
      (eHolderNorm_smul (r := α.toNNReal) (f := f) (-1 : ℝ))
  simp only [holderNormLtOne, ite_eq_left hα, Pi.neg_apply, enorm_neg, hSem]

/-- Bilinear products converge in the same Hölder norm when both factors do,
with uniform eventual bounds supplied by convergence itself. -/
theorem tendsto_holderNormLtOne_clm_apply_sub {α : ℝ} (hα : 0 < α ∧ α < 1)
    (B : E →L[ℝ] F →L[ℝ] H) {f : Torus2 → E} {g : Torus2 → F}
    (hf : holderNormLtOne α f < ⊤) (hg : holderNormLtOne α g < ⊤)
    {fSeq : ℕ → Torus2 → E} {gSeq : ℕ → Torus2 → F}
    (hF : Tendsto (fun n => holderNormLtOne α (f - fSeq n)) atTop (𝓝 0))
    (hG : Tendsto (fun n => holderNormLtOne α (g - gSeq n)) atTop (𝓝 0)) :
    Tendsto (fun n => holderNormLtOne α
      (fun x => B (f x) (g x) - B (fSeq n x) (gSeq n x))) atTop (𝓝 0) := by
  let K₁ := ‖B‖ₑ * holderNormLtOne α f
  let K₂ := ‖B‖ₑ * (holderNormLtOne α g + 1)
  have hK₁ : K₁ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hf.ne
  have hK₂ : K₂ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.mpr ⟨hg.ne, ENNReal.one_ne_top⟩)
  have hLim₁ : Tendsto (fun n => K₁ * holderNormLtOne α (g - gSeq n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hG (Or.inr hK₁)
  have hLim₂ : Tendsto (fun n => K₂ * holderNormLtOne α (f - fSeq n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hF (Or.inr hK₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hLim₁.add hLim₂)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hF 1 one_pos,
    ENNReal.tendsto_nhds_zero.mp hG 1 one_pos] with n hnF hnG
  have hgN : holderNormLtOne α (gSeq n) ≤ holderNormLtOne α g + 1 := by
    have hEq : gSeq n = g + -(g - gSeq n) := by abel
    rw [hEq]
    calc
      _ ≤ holderNormLtOne α g + holderNormLtOne α (-(g - gSeq n)) :=
        holderNormLtOne_add_le hα _ _
      _ ≤ _ := by rw [holderNormLtOne_neg hα]; exact add_le_add le_rfl hnG
  have hgn : holderNormLtOne α (gSeq n) < ⊤ :=
    hgN.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hg.ne, ENNReal.one_ne_top⟩))
  let P (x : Torus2) := B (f x) ((g - gSeq n) x)
  let Q (x : Torus2) := B ((f - fSeq n) x) (gSeq n x)
  have hEq : (fun x => B (f x) (g x) - B (fSeq n x) (gSeq n x)) = P + Q := by
    funext x
    simp only [P, Q, Pi.add_apply, Pi.sub_apply, map_sub, sub_apply]
    abel
  rw [hEq]
  apply (holderNormLtOne_add_le hα P Q).trans
  apply add_le_add
  · simpa only [K₁, P, mul_assoc] using
      holderNormLtOne_clm_apply_le hα B f (g - gSeq n) hf (hnG.trans_lt ENNReal.one_lt_top)
  · calc
      _ ≤ ‖B‖ₑ * (holderNormLtOne α (f - fSeq n) * holderNormLtOne α (gSeq n)) :=
        holderNormLtOne_clm_apply_le hα B (f - fSeq n) (gSeq n)
          (hnF.trans_lt ENNReal.one_lt_top) hgn
      _ ≤ ‖B‖ₑ *
          (holderNormLtOne α (f - fSeq n) * (holderNormLtOne α g + 1)) :=
        mul_le_mul_right (mul_le_mul_right hgN (holderNormLtOne α (f - fSeq n))) ‖B‖ₑ
      _ = K₂ * holderNormLtOne α (f - fSeq n) := by dsimp only [K₂]; ac_rfl

namespace YMHSetting

open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- Products of little Hölder gauges are again in the frozen gauge class,
witnessed by the pointwise products of their original smooth approximants. -/
theorem isHolderGauge_mul {α : ℝ} {g h : Torus2 → S.G}
    (hg : IsHolderGauge S α g) (hh : IsHolderGauge S α h) :
    IsHolderGauge S α (g * h) := by
  obtain ⟨hα, hα₁, hgf, gs, hgs, hgLim⟩ := hg
  obtain ⟨-, -, hhf, hs, hhs, hhLim⟩ := hh
  have hα' : 0 < α ∧ α < 1 := ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hα, hα₁⟩
  let B := gaugeMatrixMulCLM (n := n)
  have hProd : gaugeMatrix S (g * h) = fun x => B (gaugeMatrix S g x) (gaugeMatrix S h x) := by
    funext x
    rw [S.gaugeMatrix_mul, show B = gaugeMatrixMulCLM (n := n) from rfl,
      gaugeMatrixMulCLM_apply]
  refine ⟨hα, hα₁, ?_, fun k => gs k * hs k,
    fun k => S.isSmoothGauge_mul (hgs k) (hhs k), ?_⟩
  · rw [hProd]
    apply (holderNormLtOne_clm_apply_le hα' B _ _ hgf hhf).trans_lt
    exact lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hgf.ne hhf.ne))
  · rw [hProd]
    have hLim := tendsto_holderNormLtOne_clm_apply_sub hα' B hgf hhf hgLim hhLim
    refine hLim.congr fun k => ?_
    apply congrArg (holderNormLtOne α)
    funext x
    simp only [Pi.sub_apply, S.gaugeMatrix_mul, B, gaugeMatrixMulCLM_apply]

end YMHSetting
end YangMillsGlobal

end HolderProduct

section SmoothReference

open Filter
open scoped ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal.YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- Every frozen little Hölder gauge admits a smooth reference gauge whose
relative matrix stays within any chosen chart ball around the identity. -/
theorem exists_smoothGauge_reference_ball {α r : ℝ} (hr : 0 < r)
    {g : Torus2 → S.G} (hg : IsHolderGauge S α g) :
    ∃ h : Torus2 → S.G, IsSmoothGauge S h ∧
      ∀ x, ‖gaugeMatrix S (g * h⁻¹) x - (1 : GaugeMatrixSpace n)‖ < r := by
  obtain ⟨hα, hα₁, -, gs, hgs, hlim⟩ := hg
  have hα' : 0 < α ∧ α < 1 := ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hα, hα₁⟩
  let L := ‖gaugeMatrixMulCLM (n := n)‖
  have hL : 0 ≤ L := norm_nonneg (gaugeMatrixMulCLM (n := n))
  have hDen : 0 < 1 + L := by linarith
  let δ := r / (1 + L)
  have hδ : 0 < δ := div_pos hr hDen
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.mp hlim (ENNReal.ofReal δ)
    (by simpa using hδ)).exists
  refine ⟨gs k, hgs k, fun x => ?_⟩
  let G : Torus2 → GaugeMatrixSpace n := gaugeMatrix S g - gaugeMatrix S (gs k)
  have hk' : holderNormLtOne α G ≤ ENNReal.ofReal δ := hk
  have hPt : ‖G x‖ ≤ δ := by
    have hSup : ‖G x‖ₑ ≤ holderNormLtOne α G := by
      rw [holderNormLtOne, ite_eq_left hα']
      exact (le_iSup (fun y : Torus2 => ‖G y‖ₑ) x).trans le_self_add
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hSup.trans hk')
    simpa only [ENNReal.toReal_ofReal hδ.le, toReal_enorm] using h
  let K := S.matrixOf ((gs k x)⁻¹)
  have hInv : S.matrixOf (gs k x) * K = 1 := by
    change S.matrixOf (gs k x) * S.matrixOf ((gs k x)⁻¹) = 1
    rw [← S.matrixOf_mul, mul_inv_cancel, S.matrixOf_one]
  have heq : gaugeMatrix S (g * (gs k)⁻¹) x - (1 : GaugeMatrixSpace n) = G x * K := by
    change S.matrixOf (g x * (gs k x)⁻¹) - 1 =
      (S.matrixOf (g x) - S.matrixOf (gs k x)) * K
    rw [S.matrixOf_mul, sub_mul, hInv]
  have hK : ‖K‖ ≤ 1 := by
    apply (Matrix.norm_le_iff zero_le_one).2
    intro i j
    exact entry_norm_bound_of_unitary (((gs k x)⁻¹ : S.G).1.2) i j
  have hProd : ‖G x * K‖ ≤ L * ‖G x‖ * ‖K‖ := by
    rw [← gaugeMatrixMulCLM_apply]
    exact (gaugeMatrixMulCLM (n := n)).le_opNorm₂ _ _
  calc
    _ = ‖G x * K‖ := congrArg norm heq
    _ ≤ L * ‖G x‖ * ‖K‖ := hProd
    _ ≤ L * δ * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPt hL) hK (norm_nonneg _) (mul_nonneg hL hδ.le)
    _ < (1 + L) * δ := by
      rw [mul_one]
      exact mul_lt_mul_of_pos_right (by linarith) hδ
    _ = r := by dsimp only [δ]; field_simp [hDen.ne']

end YangMillsGlobal.YMHSetting

end SmoothReference

section LocalComposition

open Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

/-- A Lipschitz map on a neighborhood of zero preserves the Hölder norm
bound for fields taking values in that neighborhood, if it fixes zero. -/
theorem holderNormLtOne_comp_le_of_lipschitzOnWith_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {α : ℝ} (hα : 0 < α ∧ α < 1) {L : ℝ≥0}
    {U : Set E} (h0 : (0 : E) ∈ U) {g : E → F}
    (hg : LipschitzOnWith L g U) (hg0 : g 0 = 0)
    (f : Torus2 → E) (hfU : MapsTo f univ U)
    (hf : MemHolder (Real.toNNReal α) f) :
    holderNormLtOne α (g ∘ f) ≤ (L : ℝ≥0∞) * holderNormLtOne α f := by
  rw [holderNormLtOne, ite_eq_left hα, holderNormLtOne, ite_eq_left hα, mul_add]
  apply add_le_add
  · refine iSup_le fun x => ?_
    have h := hg (hfU (mem_univ x)) h0
    rw [edist_eq_enorm_sub, edist_eq_enorm_sub, hg0, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_right (le_iSup (fun y => ‖f y‖ₑ) x) _)
  · have hHolder : HolderWith (L * nnHolderNorm (Real.toNNReal α) f)
        (Real.toNNReal α) (g ∘ f) := by
      intro x y
      calc
        edist (g (f x)) (g (f y)) ≤ (L : ℝ≥0∞) * edist (f x) (f y) :=
          hg (hfU (mem_univ x)) (hfU (mem_univ y))
        _ ≤ (L : ℝ≥0∞) *
            ((nnHolderNorm (Real.toNNReal α) f : ℝ≥0∞) *
              edist x y ^ (Real.toNNReal α : ℝ)) :=
          mul_le_mul_right (hf.holderWith x y) _
        _ = (↑(L * nnHolderNorm (Real.toNNReal α) f) : ℝ≥0∞) *
            edist x y ^ (Real.toNNReal α : ℝ) := by rw [ENNReal.coe_mul, mul_assoc]
    exact hHolder.eHolderNorm_le.trans
      (by rw [ENNReal.coe_mul]; exact mul_le_mul_right coe_nnHolderNorm_le_eHolderNorm _)

end YangMillsGlobal

end LocalComposition

end
