/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs

import YangMillsGlobal.Stochastic.CutoffDerivativeEntryAlgebra
import YangMillsGlobal.Stochastic.CutoffDerivativeFirstContractionsSix
import YangMillsGlobal.Stochastic.CutoffDerivativeWickThree
import YangMillsGlobal.Stochastic.CutoffLinearMultiplier
import YangMillsGlobal.LocalTheory.SolutionNorms
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Moment and convergence assembly for the six cutoff derivative entries -/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe u

private theorem control_degree_mono {Ω F : Type*} [MeasurableSpace Ω] [Sub F]
    {P : Measure Ω} {X : Ω → ℕ → F} {N : F → ℝ≥0∞} {d e : ℕ} {M : ℝ}
    (h : Control P X N d M) (hde : d ≤ e) (hM : 0 ≤ M) : Control P X N e M := by
  refine ⟨⟨h.1.1, fun p hp => (h.1.2 p hp).trans ?_⟩, h.2⟩
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hM
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hde) (by norm_num)

private theorem control_constant_mono {Ω F : Type*} [MeasurableSpace Ω] [Sub F]
    {P : Measure Ω} {X : Ω → ℕ → F} {N : F → ℝ≥0∞} {d : ℕ} {M M' : ℝ}
    (h : Control P X N d M) (hM : M ≤ M') : Control P X N d M' :=
  ⟨⟨h.1.1, fun p hp => (h.1.2 p hp).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg (by linarith) _)))⟩, h.2⟩

private theorem control_of_sum_bounds {Ω F G J : Type*} [MeasurableSpace Ω] [Sub F] [Sub G]
    [Fintype J] {P : Measure Ω} {X : J → Ω → ℕ → F} {Z : Ω → ℕ → G}
    {N : F → ℝ≥0∞} {N' : G → ℝ≥0∞} {d : ℕ} {M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hX : ∀ j, Control P (X j) N d M)
    (hMeas : ∀ m, AEMeasurable (fun ω => N' (Z ω m)) P)
    (hValue : ∀ᵐ ω ∂P, ∀ m, N' (Z ω m) ≤ ENNReal.ofReal K * ∑ j, N (X j ω m))
    (hDiff : ∀ᵐ ω ∂P, ∀ m n, N' (Z ω m - Z ω n) ≤
      ENNReal.ofReal K * ∑ j, N (X j ω m - X j ω n)) :
    Control P Z N' d ((Fintype.card J : ℝ) * K * M) := by
  classical
  let U (j : J) (ω : Ω) := ⨆ m, N (X j ω m)
  have hU : ∀ j, AEMeasurable (U j) P := fun j => (hX j).1.1
  have hSum : AEMeasurable (∑ j, U j) P :=
    Finset.univ.aemeasurable_sum fun j _ => hU j
  have hSup : AEMeasurable (fun ω => ⨆ m, N' (Z ω m)) P := .iSup hMeas
  refine ⟨⟨hSup, fun p hp => ?_⟩, hMeas, ?_⟩
  · have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 (by linarith)
    calc
      _ ≤ eLpNorm (fun ω => ENNReal.ofReal K * (∑ j, U j) ω) (ENNReal.ofReal p) P := by
        apply eLpNorm_mono_enorm_ae hSup.aestronglyMeasurable
        filter_upwards [hValue] with ω hω
        simp only [enorm_eq_self, Finset.sum_apply]
        exact iSup_le fun m => (hω m).trans
          (mul_le_mul_right (Finset.sum_le_sum fun j _ => le_iSup (fun m => N (X j ω m)) m) _)
      _ = ENNReal.ofReal K * eLpNorm (∑ j, U j) (ENNReal.ofReal p) P :=
        eLpNorm_const_mul_ennreal hSum.aestronglyMeasurable
      _ ≤ ENNReal.ofReal K *
          ∑ j : J, ENNReal.ofReal (M * p ^ ((d : ℝ) / 2)) := by
        exact mul_le_mul_right ((eLpNorm_sum_le hp₁).trans
          (Finset.sum_le_sum fun j _ => (hX j).1.2 p hp)) _
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hM
          (Real.rpow_nonneg (by linarith) _)), ← ENNReal.ofReal_mul hK]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1
        ring
  · filter_upwards [hDiff, ae_all_iff.2 (fun j => (hX j).2.2)] with ω hω hLim
    have hSumLim :
        Tendsto (fun mn : ℕ × ℕ => ∑ j, N (X j ω mn.1 - X j ω mn.2)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hLim j)
    have hMul := (ENNReal.continuous_const_mul (a := ENNReal.ofReal K)
      ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hSumLim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, mul_zero] using hMul) (fun _ => zero_le)
      (fun mn => hω mn.1 mn.2)

private theorem timeReg_project_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {K T a : ℝ} (hK : 0 < K) (hL : ‖L‖ ≤ K) (ha : a < 0)
    (r : ℝ≥0∞) (f : ℝ → Torus2 → E) :
    timeRegLrENorm T a r (fun t x => L (f t x)) ≤
      ENNReal.ofReal K * timeRegLrENorm T a r f := by
  classical
  unfold timeRegLrENorm
  rw [ite_eq_left ha, ite_eq_left ha]
  by_cases hf : AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Ioc 0 T)).prod volume) ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T)
  · have hLf : AEStronglyMeasurable (Function.uncurry (fun t x => L (f t x)))
          ((volume.restrict (Ioc 0 T)).prod volume) ∧
        ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => L (f s x)) (Ioc 0 T) :=
      ⟨L.continuous.comp_aestronglyMeasurable hf.1, hf.2.mono fun _ hx => L.integrable_comp hx⟩
    rw [ite_eq_left hf, ite_eq_left hLf]
    let G (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, f s x
    let H (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, L (f s x)
    have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : H t =ᵐ[volume] fun x => L (G t x) := by
      filter_upwards [hf.2] with x hx
      exact L.intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
          (hx.mono_set (Ioc_subset_Ioc_right ht.2)))
    have hLp (g : Torus2 → E) :
        eLpNorm (fun x => L (g x)) r volume ≤ ENNReal.ofReal K * eLpNorm g r volume := by
      by_cases hg : AEStronglyMeasurable g volume
      · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (L.continuous.comp_aestronglyMeasurable hg)
          (.of_forall fun x => (L.le_opNorm (g x)).trans
            (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) r
      · rw [eLpNorm_of_not_aestronglyMeasurable hg,
          ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']
        exact le_top
    change timeHolderLrENorm T (1 + a) r H ≤ ENNReal.ofReal K * timeHolderLrENorm T (1 + a) r G
    simp only [timeHolderLrENorm, mul_add, ENNReal.mul_iSup]
    refine add_le_add (iSup₂_le fun t ht => ?_) (iSup₂_le fun s hs => iSup₂_le fun t ht => ?_)
    · rw [eLpNorm_congr_ae (heq t ht)]
      exact le_iSup₂_of_le t ht (hLp (G t))
    · have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
      have hd : H t - H s =ᵐ[volume] fun x => L ((G t - G s) x) := by
        filter_upwards [heq t ht', heq s hs] with x hx hy
        simp only [Pi.sub_apply, map_sub, hx, hy]
      rw [eLpNorm_congr_ae hd]
      refine le_iSup₂_of_le s hs (le_iSup₂_of_le t ht ?_)
      simpa only [div_eq_mul_inv, mul_assoc] using
        mul_le_mul_left (hLp (G t - G s)) (ENNReal.ofReal ((t - s) ^ (1 + a)))⁻¹
  · rw [ite_eq_right hf, ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']
    exact le_top

private theorem timeReg_finset_sum_le {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T a : ℝ} {r : ℝ≥0∞} (hr : 1 ≤ r) (s : Finset J) (f : J → ℝ → Torus2 → F) :
    timeRegLrENorm T a r (∑ j ∈ s, f j) ≤ ∑ j ∈ s, timeRegLrENorm T a r (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (timeRegLrENorm_smul T a r (0 : ℝ) (0 : ℝ → Torus2 → F)).le
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (timeRegLrENorm_add_le T a hr _ _).trans (add_le_add_right ih _)

private theorem timeReg_aemeasurable_of_joint {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {P : Measure Ω} [IsProbabilityMeasure P]
    {T a : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) (ha : -1 < a) (ha₀ : a < 0)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (hrt : r ≠ ⊤)
    {G : ((ℝ × Torus2) × Ω) → F} (hG : StronglyMeasurable G) :
    AEMeasurable (fun ω => timeRegLrENorm T a r (fun t x => G ((t, x), ω))) P := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let good : Set (Ω × Torus2) := {p | Integrable (fun t => G ((t, p.2), p.1)) μ}
  have hgood : MeasurableSet good := by
    apply measurableSet_integrable (f := fun p : Ω × Torus2 => fun t : ℝ => G ((t, p.2), p.1))
    exact hG.comp_measurable ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_fst))
  -- Zeroing the nonintegrable sections permits the joint-version measurability theorem.
  -- The original norm is recovered on its measurable guard and equals ⊤ elsewhere.
  let H : (ℝ × Torus2) × Ω → F :=
    {p | (p.2, p.1.2) ∈ good}.indicator G
  have hHg (t : ℝ) (x : Torus2) (ω : Ω) (hx : (ω, x) ∈ good) :
      H ((t, x), ω) = G ((t, x), ω) :=
    Set.indicator_of_mem (s := {p : (ℝ × Torus2) × Ω | (p.2, p.1.2) ∈ good}) hx G
  have hH : StronglyMeasurable H := hG.indicator
    (hgood.preimage (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hInt (x : Torus2) (ω : Ω) : IntervalIntegrable (fun t => H ((t, x), ω)) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
    by_cases hx : (ω, x) ∈ good
    · rw [show (fun t => H ((t, x), ω)) = (fun t => G ((t, x), ω)) from
        funext fun t => hHg t x ω hx]
      exact hx
    · rw [show (fun t => H ((t, x), ω)) = 0 from
        funext fun _ => Set.indicator_of_notMem
          (s := {p : (ℝ × Torus2) × Ω | (p.2, p.1.2) ∈ good}) hx G]
      exact integrable_zero _ _ _
  let A : Set Ω := {ω | ∀ᵐ x ∂(volume : Measure Torus2), (ω, x) ∈ good}
  have hA : MeasurableSet A := by
    simp only [A, ae_iff]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left hgood.compl) measurable_const
  have hN := (aestronglyMeasurable_timeRegLrENorm_of_joint (P := P) hT hT₁ ha ha₀ hr hrt
    (Q := fun t x ω => H ((t, x), ω)) hH.measurable
    (fun x => .of_forall fun ω => hInt x ω)).aemeasurable
  let G' := A.piecewise (hN.mk _) (fun _ => (⊤ : ℝ≥0∞))
  have hG' : Measurable G' := Measurable.piecewise hA hN.measurable_mk measurable_const
  refine hG'.aemeasurable.congr ?_
  filter_upwards [hN.ae_eq_mk] with ω hωN
  change A.piecewise (hN.mk _) (fun _ => (⊤ : ℝ≥0∞)) ω = _
  by_cases hω : ω ∈ A
  · rw [Set.piecewise_eq_of_mem A _ _ hω, ← hωN]
    symm
    apply timeRegLrENorm_congr_slab_ae ha₀
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (hG.comp_measurable (measurable_prodMk_right (y := ω))).measurable
      (hH.comp_measurable (measurable_prodMk_right (y := ω))).measurable)).2
    have hgoodω : ∀ᵐ x ∂(volume : Measure Torus2), (ω, x) ∈ good := hω
    exact .of_forall fun t => hgoodω.mono fun x hx => (hHg t x ω hx).symm
  · rw [Set.piecewise_eq_of_notMem A _ _ hω, timeRegLrENorm, ite_eq_left ha₀,
      ite_eq_right (fun h => hω h.2)]

section Entries

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type u} [MeasurableSpace Ω]

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Z" => ℝ × Torus2

private noncomputable def entryQ (S : YMHSetting n 𝔤 V) (i : Fin 3) (k : Fin 2) :
    Y →ₗ[ℝ] Y →ₗ[ℝ] Y :=
  ![derivativeConnQ S k, derivativeHiggsCurrentQ S k, derivativeMixedQ S k] i

private theorem entryQ_equivariant (S : YMHSetting n 𝔤 V) (i : Fin 3) (k : Fin 2) :
    IsYEquivariant S (entryQ S i k) := by
  obtain ⟨hc, hh, hm⟩ := derivativeQ_equivariant S k
  fin_cases i
  · exact hc
  · exact hh
  · exact hm

private theorem entryQ_trace (S : YMHSetting n 𝔤 V) (i : Fin 3) (k : Fin 2) :
    ∑ a, entryQ S i k (stdOrthonormalBasis ℝ Y a) (stdOrthonormalBasis ℝ Y a) = 0 := by
  obtain ⟨hc, hh, hm⟩ := derivativeQ_trace S k (stdOrthonormalBasis ℝ Y)
  fin_cases i
  · exact hc
  · exact hh
  · exact hm

private noncomputable def entryConnProjection (S : YMHSetting n 𝔤 V) (i : Fin 3) (l : Fin 2) :
    Y₂ →ₗ[ℝ] Conn :=
  ![derivativeBracketProjection S l, derivativeBracketProjection S l,
    (WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm.toLinearMap.comp
      ((LinearMap.single ℝ (fun _ : Fin 2 => 𝔤) l).comp (derivativeMixedProjection S))] i

private noncomputable def entryHiggsProjection (S : YMHSetting n 𝔤 V) (i : Fin 3) (l : Fin 2) :
    Y₂ →ₗ[ℝ] V :=
  ![derivativeActionProjection S l, derivativeActionProjection S l,
    (derivativeActionProjection S l).comp (TensorProduct.comm ℝ Y Y).toLinearMap] i

private noncomputable def entryConn (I : Inputs S χ Ω) (ϰ : ℝ) (i : Fin 3) (ω : Ω) (m : ℕ) :
    ℝ → Torus2 → Conn :=
  let d := (I.D ϰ ω m).derivative
  ![d.connBracket, d.higgsCurrentBracket, d.mixedCurrent] i

private noncomputable def entryHiggs (I : Inputs S χ Ω) (ϰ : ℝ) (i : Fin 3) (ω : Ω) (m : ℕ) :
    ℝ → Torus2 → V :=
  let d := (I.D ϰ ω m).derivative
  ![d.connHiggs, d.higgsCurrentHiggs, d.divConnMixed] i

private noncomputable def entryDiagonal (I : Inputs S χ Ω) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (m : ℕ) (u : Y) : Y₂ :=
  let ε := ((2 : ℝ) ^ m)⁻¹
  (if k = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0) • derivativeDiagonal Q u

private noncomputable def entryTensor (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  derivativeTriple I ϰ Q k l m ω ω ω t x - entryDiagonal I Q k l m (I.L ω m t x)

private theorem entryTensor_eq_wick_add (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) :
    entryTensor I ϰ Q k l ω m t x = derivativeWickCubic I ϰ Q k l ω m t x +
      contraction12 I ϰ Q k l ω m t x + contraction13 I ϰ Q k l ω m t x +
      renorm23 I ϰ Q k l ω m t x := by
  rw [entryTensor, derivativeTriple_wick_decomposition]
  unfold renorm23 entryDiagonal derivativeDiagonal
  abel_nf

private theorem entryTensor_sum (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (l : Fin 2) (ω : Ω) (m : ℕ)
    (t : ℝ) (x : Torus2) :
    let ε := ((2 : ℝ) ^ m)⁻¹
    (∑ k, entryTensor I ϰ (Q k) k l ω m t x) =
      (∑ k, derivativeTriple I ϰ (Q k) k l m ω ω ω t x) -
        ((sigmaSq I.ρ ε + cRho I.ρ ε) / 4) • derivativeDiagonal (Q l) (I.L ω m t x) := by
  simp only [entryTensor, Finset.sum_sub_distrib, entryDiagonal, ite_smul, zero_smul]
  congr 1
  simpa only [ite_true] using (Finset.sum_eq_single_of_mem l (Finset.mem_univ l)
    (f := fun k => if k = l then
      ((sigmaSq I.ρ ((2 : ℝ) ^ m)⁻¹ + cRho I.ρ ((2 : ℝ) ^ m)⁻¹) / 4) •
        derivativeDiagonal (Q k) (I.L ω m t x) else 0)
    (fun k _ hk => ite_eq_right hk))

private theorem entry_projection_eq (I : Inputs S χ Ω) (ϰ : ℝ) (ω : Ω) (m : ℕ)
    (t : ℝ) (x : Torus2) (hθ : thetaOf ϰ ≤ 1 / 2)
    (hd : ∀ (j : ℕ) (l : Fin 2), DifferentiableAt ℝ (fun r : ℝ =>
      (I.D ϰ ω m).ansatz.linear j t (x + Pi.single l (r : AddCircle (2 * Real.pi)))) 0)
    (hi : ∀ (i : Fin 3) (j : ℕ) (k : Fin 2), IntegrableOn (fun z : Z =>
      dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) t x z.1 z.2
        (entryQ S i k (I.L ω m z.1 z.2) (covD (yAct S) (I.B z.1) k (I.L ω m z.1) z.2)))
        (Ioo 0 t ×ˢ univ)) :
    ∀ i : Fin 3,
      entryConn I ϰ i ω m t x = ∑ l, ∑ k,
        entryConnProjection S i l (entryTensor I ϰ (entryQ S i k) k l ω m t x) ∧
      entryHiggs I ϰ i ω m t x = ∑ l, ∑ k,
        entryHiggsProjection S i l (entryTensor I ϰ (entryQ S i k) k l ω m t x) := by
  have h := derivativeEntry_decomposition I ϰ ω m t x hθ hd (by
    intro Q hQ j k
    simp only [mem_insert_iff, mem_singleton_iff] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact hi 0 j k
    · exact hi 1 j k
    · exact hi 2 j k)
  let ε := ((2 : ℝ) ^ m)⁻¹
  let b := sigmaSq I.ρ ε + cRho I.ρ ε
  obtain ⟨hc, hh, hm, hch, hhh, hdiv⟩ := h
  obtain ⟨bc, bh, bm, bch, bhh, bdiv⟩ := derivativeEntry_counterterms S b (I.L ω m t x)
  dsimp only [b, ε] at bc bh bm bch bhh bdiv
  intro i
  fin_cases i
  · constructor
    · change (I.D ϰ ω m).derivative.connBracket t x = ∑ l, ∑ k,
        derivativeBracketProjection S l (entryTensor I ϰ (derivativeConnQ S k) k l ω m t x)
      simp only [← map_sum, entryTensor_sum]
      simp only [map_sub, Finset.sum_sub_distrib]
      simpa only [sub_eq_add_neg, bc] using hc
    · change (I.D ϰ ω m).derivative.connHiggs t x = ∑ l, ∑ k,
        derivativeActionProjection S l (entryTensor I ϰ (derivativeConnQ S k) k l ω m t x)
      simp only [← map_sum, entryTensor_sum]
      simp only [map_sub, Finset.sum_sub_distrib]
      simpa only [sub_eq_add_neg, bch, add_zero] using hch
  · constructor
    · change (I.D ϰ ω m).derivative.higgsCurrentBracket t x = ∑ l, ∑ k,
        derivativeBracketProjection S l (entryTensor I ϰ (derivativeHiggsCurrentQ S k) k l ω m t x)
      simp only [← map_sum, entryTensor_sum]
      simp only [map_sub, Finset.sum_sub_distrib]
      simpa only [sub_eq_add_neg, bh, add_zero] using hh
    · change (I.D ϰ ω m).derivative.higgsCurrentHiggs t x = ∑ l, ∑ k,
        derivativeActionProjection S l (entryTensor I ϰ (derivativeHiggsCurrentQ S k) k l ω m t x)
      simp only [← map_sum, entryTensor_sum]
      simp only [map_sub, Finset.sum_sub_distrib]
      simpa only [sub_eq_add_neg, bhh] using hhh
  · constructor
    · apply PiLp.ext
      intro i
      let f (l : Fin 2) := derivativeMixedProjection S
        (∑ k, entryTensor I ϰ (derivativeMixedQ S k) k l ω m t x)
      change (I.D ϰ ω m).derivative.mixedCurrent t x i =
        (WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)) (∑ l, ∑ k,
          entryConnProjection S 2 l (entryTensor I ϰ (derivativeMixedQ S k) k l ω m t x)) i
      have he : (WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)) (∑ l, ∑ k,
          entryConnProjection S 2 l (entryTensor I ϰ (derivativeMixedQ S k) k l ω m t x)) i =
          f i := by
        simp only [← map_sum, map_sum (WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)), Finset.sum_apply]
        rw [Finset.sum_eq_single i]
        · simp [entryConnProjection, f]
        · intro l _ hl
          simp [entryConnProjection, Ne.symm hl]
        · simp
      rw [he]
      simp only [f, entryTensor_sum]
      rw [map_sub]
      simpa only [sub_eq_add_neg, bm i] using hm i
    · change (I.D ϰ ω m).derivative.divConnMixed t x = ∑ l, ∑ k,
        ((derivativeActionProjection S l).comp (TensorProduct.comm ℝ Y Y).toLinearMap)
          (entryTensor I ϰ (derivativeMixedQ S k) k l ω m t x)
      simp only [← map_sum, entryTensor_sum]
      simp only [map_sub, Finset.sum_sub_distrib, LinearMap.comp_apply, LinearEquiv.coe_coe]
      simpa only [sub_eq_add_neg, bdiv, add_zero] using hdiv

private theorem exists_joint_entryTensor (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) (hθ : thetaOf ϰ ≤ 1 / 2)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m : ℕ) {X V' : Z × Ω → Y}
    (hX : StronglyMeasurable X) (hV : StronglyMeasurable V')
    (hXV : ∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
      X (z, ω) = I.L ω m z.1 z.2 ∧
      V' (z, ω) = covD (yAct S) (I.B z.1) k (I.L ω m z.1) z.2) :
    ∃ G : Z × Ω → Y₂, StronglyMeasurable G ∧
      ∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
        G (z, ω) = entryTensor I ϰ Q k l ω m z.1 z.2 := by
  classical
  let d (j : ℕ) := (2 : ℝ) ^ j
  let R := {v : ℕ × ℕ // lowDyadicScale I.T ≤ d v.1 ∧ lowDyadicScale I.T ≤ d v.2 ∧
    ¬ d v.1 ≤ (d v.2) ^ (1 - thetaOf ϰ) ∧ ¬ d v.2 ≤ (d v.1) ^ (1 - thetaOf ϰ)}
  let s : Finset R := ((Finset.range (2 * (m + 1) + 1)) ×ˢ Finset.range (m + 2)).preimage
    Subtype.val Subtype.val_injective.injOn
  choose L D hL hD hDe using fun j : ℕ =>
    exists_joint_cutoffDerivativeLinearBand I hχ hT₀ hκ hκ₁ hI m j l
  let K (j : ℕ) := cutoffDerivativeSourceKernel I (j + 3) j none
  let F (j : ℕ) (w : Z × Ω) (v : Z) := K j w.1 v (Q (X (v, w.2)) (V' (v, w.2)))
  have hF (j : ℕ) : StronglyMeasurable (Function.uncurry (F j)) := by
    have hKernel := stronglyMeasurable_cutoffDerivativeSourceKernel I hχ hI (j + 3) j none
    have hK := hKernel.comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd :
        Measurable (fun p : (Z × Ω) × Z => (p.1.1, p.2)))
    have hg : Measurable (fun p : (Z × Ω) × Z => (p.2, p.1.2)) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    exact (continuous_fst.clm_apply continuous_snd : Continuous
      (fun p : (Y →L[ℝ] Y) × Y => p.1 p.2)).comp_stronglyMeasurable
      (hK.prodMk (Q.toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
        ((hX.comp_measurable hg).prodMk (hV.comp_measurable hg))))
  let B (v : R) (w : Z × Ω) := (∫ z, F v.1.1 w z ∂(volume : Measure Z)) ⊗ₜ[ℝ] D v.1.2 w
  have hB (v : R) : StronglyMeasurable (B v) :=
    (TensorProduct.mk ℝ Y Y).toContinuousBilinearMap.continuous₂.comp_stronglyMeasurable
      ((hF v.1.1).integral_prod_right.prodMk (hD v.1.2))
  have hDiag : StronglyMeasurable (fun w => entryDiagonal I Q k l m (X w)) := by
    have h' : StronglyMeasurable (fun w => derivativeDiagonal Q (X w)) :=
      Finset.univ.stronglyMeasurable_fun_sum fun a _ => by
        let e := stdOrthonormalBasis ℝ Y a
        let L := (((TensorProduct.mk ℝ Y Y).flip e).comp (Q.flip e)).toContinuousLinearMap
        exact L.continuous.comp_stronglyMeasurable hX
    exact h'.const_smul (𝕜 := ℝ) _
  refine ⟨fun w => (∑ v ∈ s, B v w) - entryDiagonal I Q k l m (X w),
    (s.stronglyMeasurable_fun_sum fun v _ => hB v).sub hDiag, ?_⟩
  filter_upwards [hXV, ae_all_iff.2 hDe] with ω hω hDω
  intro z hz
  rw [(hω z hz).1, entryTensor, derivativeTriple_eq_finsetSum I ϰ hθ]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  let A := Ioo 0 z.1 ×ˢ (univ : Set Torus2)
  let f (p : Z) := dyadicKernel (yKernel I.q I.p) χ (d v.1.1) z.1 z.2 p.1 p.2
    (Q (I.L ω m p.1 p.2) (covD (yAct S) (I.B p.1) k (I.L ω m p.1) p.2))
  have he : F v.1.1 (z, ω) = A.indicator f := by
    funext p
    by_cases hp : p ∈ A
    · have hp' : (z, p) ∈ {w : Z × Z | 0 < w.2.1 ∧ w.2.1 < w.1.1 ∧ w.1.1 ≤ I.T} :=
        ⟨hp.1.1, hp.1.2, hz.2⟩
      have hpT : p.1 ∈ Ioc 0 I.T := ⟨hp.1.1, hp.1.2.le.trans hz.2⟩
      simp only [F, K, cutoffDerivativeSourceKernel, indicator_of_mem hp',
        Option.elim_none, indicator_of_mem hp, f]
      rw [cutoffDerivativeWordKernel_empty_eq_dyadic I hχ hI.2.2.2.1 le_rfl,
        (hω p hpT).1, (hω p hpT).2]
    · have hp' : (z, p) ∉ {w : Z × Z | 0 < w.2.1 ∧ w.2.1 < w.1.1 ∧ w.1.1 ≤ I.T} :=
        fun h => hp ⟨⟨h.1, h.2.1⟩, mem_univ _⟩
      simp only [F, K, cutoffDerivativeSourceKernel, indicator_of_notMem hp',
        zero_apply, indicator_of_notMem hp]
  change (∫ p, F v.1.1 (z, ω) p ∂(volume : Measure Z)) ⊗ₜ[ℝ] D v.1.2 (z, ω) = _
  rw [(hDω v.1.2 z hz).2, he, integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
  rfl

private theorem liftSmooth_entry_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T t : ℝ} {f : ℝ → Torus2 → F} (hf : LiftSmooth T f) (ht : t ∈ Ioc 0 T)
    (x : Torus2) (l : Fin 2) :
    DifferentiableAt ℝ (fun r : ℝ => f t (x + Pi.single l (r : AddCircle (2 * Real.pi)))) 0 := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let L (r : ℝ) := (t, ξ + r • Pi.single l (1 : ℝ))
  have hL : Differentiable ℝ L := by dsimp [L]; fun_prop
  have he (r : ℝ) : torusProj (L r).2 =
      torusProj ξ + Pi.single l (r : AddCircle (2 * Real.pi)) := by
    ext i
    by_cases hi : i = l
    · subst i
      simp [L, torusProj]
    · simp [L, torusProj, hi]
  have hz : L 0 = (t, ξ) := by simp [L]
  have h := (hf.differentiableOn (by simp) (L 0)
      (show L 0 ∈ Ioc 0 T ×ˢ univ from ⟨ht, mem_univ _⟩)).hasFDerivWithinAt
  have h' := (h.comp_hasFDerivAt 0 (hL 0).hasFDerivAt
    (.of_forall fun r => (show L r ∈ Ioc 0 T ×ˢ univ from ⟨ht, mem_univ _⟩))).differentiableAt
  simpa only [Function.comp_def, he] using h'

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem ae_entry_memLp_sections {P : Measure Ω} [SFinite P]
    {μ : Measure Z} [SFinite μ] {G : Z × Ω → Y}
    (hm : StronglyMeasurable G) (h : MemLp G 6 (μ.prod P)) :
    ∀ᵐ ω ∂P, MemLp (fun z => G (z, ω)) 6 μ := by
  have hi := (integrable_norm_rpow_iff (p := 6) hm.aestronglyMeasurable
    (by norm_num) (by simp)).2 h
  filter_upwards [hi.prod_left_ae] with ω hω
  exact (integrable_norm_rpow_iff (p := 6)
    (hm.comp_measurable (measurable_prodMk_right (y := ω))).aestronglyMeasurable
    (by norm_num) (by simp)).1 hω

private theorem entry_source_integrable {μ : Measure Z} [IsFiniteMeasure μ]
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) {A : Z → Y →L[ℝ] Y} (hA : StronglyMeasurable A)
    {K : ℝ} (hK : ∀ z, ‖A z‖ ≤ K) {X V' : Z → Y} (hX : MemLp X 6 μ) (hV : MemLp V' 6 μ) :
    Integrable (fun z => A z (Q (X z) (V' z))) μ := by
  let L := (TensorProduct.lift Q).toContinuousLinearMap
  have hT : Integrable (fun z => X z ⊗ₜ[ℝ] V' z) μ := by
    rw [← memLp_one_iff_integrable]
    exact MemLp.of_bilin (TensorProduct.tmul ℝ) 1
      (hX.mono_exponent (show (2 : ℝ≥0∞) ≤ 6 by norm_num))
      (hV.mono_exponent (show (2 : ℝ≥0∞) ≤ 6 by norm_num))
      TensorProduct.continuous_tmul (.of_forall fun _ => by simp)
  have h : Integrable (fun z => Q (X z) (V' z)) μ := by
    simpa [L] using L.integrable_comp hT
  exact (h.norm.const_mul K).mono'
    ((continuous_fst.clm_apply continuous_snd : Continuous (fun p : (Y →L[ℝ] Y) × Y =>
      p.1 p.2)).comp_aestronglyMeasurable (hA.aestronglyMeasurable.prodMk h.aestronglyMeasurable))
    (.of_forall fun z => (A z).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (hK z) (norm_nonneg _)))

private theorem entry_admissible_mono (I : Inputs S χ Ω) {C₀ ϰ T₀ T₁ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (h : T₀ ≤ T₁) : I.Admissible C₀ ϰ T₁ :=
  ⟨hI.1, hI.2.1, ⟨hI.2.2.1.1, hI.2.2.1.2.trans h⟩, hI.2.2.2⟩

private theorem entry_projection_aemeasurable {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (I : Inputs S χ Ω) [IsProbabilityMeasure I.P] (ϰ : ℝ)
    (hT : 0 < I.T) (hT₁ : I.T ≤ 1) (hθ : 0 < thetaOf ϰ) (hθ₁ : thetaOf ϰ < 1)
    (hr : 1 ≤ ENNReal.ofReal (rOf ϰ)) (L : Fin 2 → Y₂ →L[ℝ] F)
    (X : Ω → ℕ → ℝ → Torus2 → F) (Q : Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (m : ℕ)
    (he : ∀ᵐ ω ∂I.P, ∀ t ∈ Ioc 0 I.T, ∀ x,
      X ω m t x = ∑ l, ∑ k, L l (entryTensor I ϰ (Q k) k l ω m t x))
    (hG : ∀ k l, ∃ G : Z × Ω → Y₂, StronglyMeasurable G ∧
      ∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
        G (z, ω) = entryTensor I ϰ (Q k) k l ω m z.1 z.2) :
    AEMeasurable (fun ω => timeNorm I ϰ (-thetaOf ϰ) (X ω m)) I.P := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : SecondCountableTopology F :=
    (Module.finBasis ℝ F).equivFunL.toHomeomorph.secondCountableTopology
  choose G hGm hGe using hG
  let H (z : Z × Ω) : F := ∑ l, ∑ k, L l (G k l z)
  have hH : StronglyMeasurable H :=
    Finset.univ.stronglyMeasurable_fun_sum fun l _ =>
      Finset.univ.stronglyMeasurable_fun_sum fun k _ =>
        (L l).continuous.comp_stronglyMeasurable (hGm k l)
  have ha : -thetaOf ϰ < 0 := neg_lt_zero.mpr hθ
  have hm := timeReg_aemeasurable_of_joint (P := I.P) hT hT₁ (by linarith) ha hr
    ENNReal.ofReal_ne_top hH
  refine hm.congr ?_
  filter_upwards [he, ae_all_iff.2 (fun k => ae_all_iff.2 (hGe k))] with ω hω hGω
  apply timeRegLrENorm_congr_of_neg _ ha
  intro t ht
  funext x
  rw [hω t ht x]
  simp only [H, hGω _ _ (t, x) ht]

private noncomputable def entryPiece (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (a : Fin 4) :
    Ω → ℕ → ℝ → Torus2 → Y₂ :=
  ![derivativeWickCubic I ϰ Q k l, contraction12 I ϰ Q k l,
    contraction13 I ϰ Q k l, renorm23 I ϰ Q k l] a

private theorem entryTensor_eq_sum (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) :
    entryTensor I ϰ Q k l ω m t x = ∑ a : Fin 4, entryPiece I ϰ Q k l a ω m t x := by
  rw [entryTensor_eq_wick_add]
  simp [entryPiece, Fin.sum_univ_succ, add_assoc]

private theorem entry_piece_uniform (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hQ : IsYEquivariant S Q)
    (hTrace : ∑ a, Q (stdOrthonormalBasis ℝ Y a) (stdOrthonormalBasis ℝ Y a) = 0)
    (h23 : UniformBound.{u} S χ (fun I ϰ C =>
      ∀ k l : Fin 2, Control I.P (renorm23 I ϰ Q k l)
        (timeNorm I ϰ (-thetaOf ϰ)) 1 (rawScale I.T ϰ C 3))) :
    UniformBound.{u} S χ (fun I ϰ C =>
      ∀ (k l : Fin 2) (a : Fin 4), Control I.P (entryPiece I ϰ Q k l a)
        (timeNorm I ϰ (-thetaOf ϰ)) 3 (rawScale I.T ϰ C 3)) := by
  unfold UniformBound at *
  filter_upwards [cutoffDerivativeWick_control S hχ Q hQ hTrace,
    cutoffDerivativeContractions12and13_control S hχ Q hQ hTrace, h23] with C₀ hw hf hl
  filter_upwards [hw, hf, hl] with ϰ hw hf hl
  obtain ⟨Tw, hTw, Cw, hCw, hw⟩ := hw
  obtain ⟨Tf, hTf, Cf, hCf, hf⟩ := hf
  obtain ⟨Tl, hTl, Cl, hCl, hl⟩ := hl
  let T₀ := min Tw (min Tf Tl)
  let C := max Cw (max Cf Cl)
  have hC : 0 < C := hCw.trans_le (le_max_left _ _)
  refine ⟨T₀, ⟨lt_min hTw.1 (lt_min hTf.1 hTl.1), (min_le_left _ _).trans hTw.2⟩, C, hC, ?_⟩
  intro Ω _ I hI k l a
  have hT : 0 < I.T := hI.2.2.1.1
  have hM : 0 ≤ rawScale I.T ϰ C 3 := by unfold rawScale; positivity
  have hScale {B : ℝ} (h : B ≤ C) : rawScale I.T ϰ B 3 ≤ rawScale I.T ϰ C 3 :=
    mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hT.le _)
  have hw' := hw I (entry_admissible_mono I hI (min_le_left _ _)) k l
  have hf' := hf I (entry_admissible_mono I hI
    ((min_le_right _ _).trans (min_le_left _ _))) k l
  have hl' := hl I (entry_admissible_mono I hI
    ((min_le_right _ _).trans (min_le_right _ _))) k l
  have hwick : (fun ω m =>
      (fun t x => derivativeTriple I ϰ Q k l m ω ω ω t x) -
        contraction12 I ϰ Q k l ω m - contraction13 I ϰ Q k l ω m -
        contraction23 I ϰ Q k l ω m) = derivativeWickCubic I ϰ Q k l := by
    funext ω m t x
    simp only [Pi.sub_apply, Pi.add_apply, derivativeWickCubic, sub_sub]
  rw [hwick] at hw'
  fin_cases a
  · exact control_constant_mono hw' (hScale (le_max_left _ _))
  · exact control_degree_mono (control_constant_mono hf'.1
      (hScale ((le_max_left _ _).trans (le_max_right _ _)))) (by decide) hM
  · exact control_degree_mono (control_constant_mono hf'.2
      (hScale ((le_max_left _ _).trans (le_max_right _ _)))) (by decide) hM
  · exact control_degree_mono (control_constant_mono hl'
      (hScale ((le_max_right _ _).trans (le_max_right _ _)))) (by decide) hM

private theorem entry_projected_control {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (I : Inputs S χ Ω) (ϰ : ℝ) (ha : -thetaOf ϰ < 0)
    (hr : 1 ≤ ENNReal.ofReal (rOf ϰ)) (L : Fin 2 → Y₂ →L[ℝ] F)
    (X : Ω → ℕ → ℝ → Torus2 → F) (Q : Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 < K) (hL : ∀ l, ‖L l‖ ≤ K)
    (he : ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T → ∀ x,
      X ω m t x = ∑ l, ∑ k, L l (entryTensor I ϰ (Q k) k l ω m t x))
    (hMeas : ∀ m, AEMeasurable (fun ω => timeNorm I ϰ (-thetaOf ϰ) (X ω m)) I.P)
    (hX : ∀ (k l : Fin 2) (a : Fin 4), Control I.P (entryPiece I ϰ (Q k) k l a)
      (timeNorm I ϰ (-thetaOf ϰ)) 3 M) :
    Control I.P X (timeNorm I ϰ (-thetaOf ϰ)) 3 (16 * K * M) := by
  let J := Fin 2 × Fin 2 × Fin 4
  let B (j : J) := entryPiece I ϰ (Q j.2.1) j.2.1 j.1 j.2.2
  let N := timeNorm I ϰ (-thetaOf ϰ) (F := Y₂)
  let N' := timeNorm I ϰ (-thetaOf ϰ) (F := F)
  let project (j : J) (f : ℝ → Torus2 → Y₂) : ℝ → Torus2 → F := fun t x => L j.1 (f t x)
  have hSum (f : J → ℝ → Torus2 → Y₂) :
      N' (∑ j, project j (f j)) ≤ ENNReal.ofReal K * ∑ j, N (f j) := by
    rw [Finset.mul_sum]
    exact (timeReg_finset_sum_le hr Finset.univ (fun j => project j (f j))).trans
      (Finset.sum_le_sum fun j _ => timeReg_project_le (L j.1) hK (hL j.1) ha _ (f j))
  have hEq : ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T →
      X ω m t = (∑ j, project j (B j ω m)) t := by
    filter_upwards [he] with ω hω m t ht
    funext x
    rw [hω m t ht x]
    change _ = ∑ j : Fin 2 × Fin 2 × Fin 4, project j (B j ω m) t x
    simp only [project, B, Fintype.sum_prod_type, entryTensor_eq_sum, map_sum]
  have hCard : (Fintype.card J : ℝ) = 16 := by norm_num [J]
  rw [← hCard]
  refine control_of_sum_bounds (X := B) hM hK.le (fun j => hX j.2.1 j.1 j.2.2) hMeas ?_ ?_
  · filter_upwards [hEq] with ω hω m
    exact (timeRegLrENorm_congr_of_neg _ ha (hω m)).le.trans (hSum fun j => B j ω m)
  · filter_upwards [hEq] with ω hω m m'
    have hDiff : ∀ t ∈ Ioc 0 I.T, (X ω m - X ω m') t =
        (∑ j, project j (B j ω m - B j ω m')) t := by
      intro t ht
      rw [Pi.sub_apply, hω m t ht, hω m' t ht]
      funext x
      simp only [Finset.sum_apply, project, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
    exact (timeRegLrENorm_congr_of_neg _ ha hDiff).le.trans (hSum fun j => B j ω m - B j ω m')

/-- Internal (#106; conditional on Job 13). Assemble the six frozen derivative entries, given the
fixed Job 13 conclusion `h23` for the renormalized last contraction. Not the fixed Job 14
theorem `cutoffDerivativeEntries_control`. -/
theorem cutoffDerivativeEntries_control_of_contraction23 (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass)
    (h23 : ∀ (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y), IsYEquivariant S Q →
      (∑ a, Q (stdOrthonormalBasis ℝ Y a) (stdOrthonormalBasis ℝ Y a) = 0) →
      UniformBound.{u} S χ (fun I ϰ C =>
        ∀ k l : Fin 2, Control I.P (renorm23 I ϰ Q k l)
          (timeNorm I ϰ (-thetaOf ϰ)) 1 (rawScale I.T ϰ C 3))) :
    UniformBound.{u} S χ (fun I ϰ C =>
      ∀ i : Fin 3,
        Control I.P (fun ω m =>
          let d := (I.D ϰ ω m).derivative
          (![d.connBracket, d.higgsCurrentBracket, d.mixedCurrent] : Fin 3 → ℝ → Torus2 → Conn) i)
          (timeNorm I ϰ (-thetaOf ϰ)) 3 (rawScale I.T ϰ C 3) ∧
        Control I.P (fun ω m =>
          let d := (I.D ϰ ω m).derivative
          (![d.connHiggs, d.higgsCurrentHiggs, d.divConnMixed] : Fin 3 → ℝ → Torus2 → V) i)
          (timeNorm I ϰ (-thetaOf ϰ)) 3 (rawScale I.T ϰ C 3)) := by
  classical
  let A := Fin 3 × Fin 2
  let a₀ : A := (0, 0)
  have hA : (Finset.univ : Finset A).Nonempty := ⟨a₀, Finset.mem_univ _⟩
  let Lc (i : Fin 3) (l : Fin 2) := (entryConnProjection S i l).toContinuousLinearMap
  let Lh (i : Fin 3) (l : Fin 2) := (entryHiggsProjection S i l).toContinuousLinearMap
  let B (v : A) := max ‖Lc v.1 v.2‖ ‖Lh v.1 v.2‖
  let K := Finset.univ.sup' hA B + 1
  have hBK (v : A) : B v ≤ K :=
    (Finset.le_sup' B (Finset.mem_univ v)).trans (by dsimp [K]; linarith)
  have hK : 0 < K := by
    have h := (norm_nonneg (Lc a₀.1 a₀.2)).trans
      ((le_max_left _ _).trans (Finset.le_sup' B (Finset.mem_univ a₀)))
    dsimp only [K]
    linarith
  have hPieces (v : A) := entry_piece_uniform S _hχ (entryQ S v.1 v.2)
    (entryQ_equivariant S v.1 v.2) (entryQ_trace S v.1 v.2)
    (h23 _ (entryQ_equivariant S v.1 v.2) (entryQ_trace S v.1 v.2))
  unfold UniformBound at hPieces ⊢
  filter_upwards [eventually_all.2 hPieces,
    eventually_exists_cutoffDerivative_jointLinear_memLp_six S _hχ,
    eventually_exists_cutoffDerivative_dyadicOperator S _hχ] with C₀ hP hJoint hOp
  filter_upwards [eventually_all.2 hP, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    with ϰ hP hϰ
  choose T hT C hC hP using hP
  obtain ⟨_, _, hOp⟩ := hOp
  let T₀ := Finset.univ.inf' hA T
  let C₁ := Finset.univ.sup' hA C
  have hTle (v : A) : T₀ ≤ T v := Finset.inf'_le T (Finset.mem_univ v)
  have hCle (v : A) : C v ≤ C₁ := Finset.le_sup' C (Finset.mem_univ v)
  have hT₀ : T₀ ∈ Ioc (0 : ℝ) (1 / 128) :=
    ⟨(Finset.lt_inf'_iff hA).2 (fun v _ => (hT v).1), (hTle a₀).trans (hT a₀).2⟩
  have hC₁ : 0 < C₁ := (hC a₀).trans_le (hCle a₀)
  refine ⟨T₀, hT₀, 16 * K * C₁, by positivity, ?_⟩
  intro Ω _ I hI i
  let : IsProbabilityMeasure I.P := hI.1
  have hTpos := hI.2.2.1.1
  have hT₁ : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.2.trans (by norm_num))
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ < 1 :=
    (pow_le_of_le_one hϰ.1.le hϰ₁ (by decide)).trans_lt (hϰ.2.trans (by norm_num))
  have hθ : 0 < thetaOf ϰ := pow_pos hϰ.1 _
  have hθ₁ : thetaOf ϰ ≤ 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le hϰ₁ (by decide)).trans hϰ.2.le
  have ha : -thetaOf ϰ < 0 := neg_lt_zero.mpr hθ
  have hr : 1 ≤ ENNReal.ofReal (rOf ϰ) := by
    apply ENNReal.one_le_ofReal.2
    exact one_le_zpow_of_nonpos₀ hϰ.1 hϰ₁ (by norm_num)
  let slab := Ioc (0 : ℝ) I.T ×ˢ (univ : Set Torus2)
  let ν := (volume : Measure Z).restrict slab
  choose U D hU hD hU₆ hD₆ hUD using fun (m : ℕ) (k : Fin 2) =>
    hJoint I hT₀.2 hκ hκ₁ hI m k
  have hUD' (m : ℕ) (k : Fin 2) : ∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T →
      U m k (z, ω) = I.L ω m z.1 z.2 ∧
      D m k (z, ω) = covD (yAct S) (I.B z.1) k (I.L ω m z.1) z.2 :=
    (hUD m k).mono fun _ h z hz => h z ⟨hz, mem_univ _⟩
  have hSections (m : ℕ) (k : Fin 2) := (ae_entry_memLp_sections (μ := ν) (hU m k) (hU₆ m k)).and
    (ae_entry_memLp_sections (μ := ν) (hD m k) (hD₆ m k))
  obtain ⟨_, _, hSmooth⟩ := ae_cutoffLinearRealizations I _hχ hT₀.2 hκ hκ₁ hI
  have hEq : ∀ᵐ ω ∂I.P, ∀ m t, t ∈ Ioc 0 I.T → ∀ x,
      entryConn I ϰ i ω m t x = ∑ l, ∑ k, Lc i l (entryTensor I ϰ (entryQ S i k) k l ω m t x) ∧
      entryHiggs I ϰ i ω m t x = ∑ l, ∑ k, Lh i l (entryTensor I ϰ (entryQ S i k) k l ω m t x) := by
    filter_upwards [hSmooth, ae_all_iff.2 (fun m => ae_all_iff.2 (hUD' m)),
      ae_all_iff.2 (fun m => ae_all_iff.2 (hSections m))] with ω hω hUDω hInt m t ht x
    refine entry_projection_eq I ϰ ω m t x hθ₁
      (fun j l => liftSmooth_entry_line (hω m j).1 ht x l) ?_ i
    intro i' j k
    let s := Ioo 0 t ×ˢ (univ : Set Torus2)
    let μ := (volume : Measure Z).restrict s
    have hs : MeasurableSet s := measurableSet_Ioo.prod MeasurableSet.univ
    have hsub : s ⊆ slab := fun z hz => ⟨⟨hz.1.1, hz.1.2.le.trans ht.2⟩, hz.2⟩
    have hμ : μ ≤ ν := Measure.restrict_mono hsub le_rfl
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 t)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ofReal_lt_top⟩
    let : IsFiniteMeasure μ := by
      dsimp only [μ, s]
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      infer_instance
    obtain ⟨J, hJ, hJb, hJe⟩ := hOp I hT₀.2 hI j ht x
    refine (entry_source_integrable (entryQ S i' k) hJ hJb
      ((hInt m k).1.mono_measure hμ) ((hInt m k).2.mono_measure hμ)).congr ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Z)) hs] with z hz
    rw [hJe z hz, (hUDω m k z (hsub hz).1).1, (hUDω m k z (hsub hz).1).2]
  have hEc := hEq.mono fun _ h m t ht x => (h m t ht x).1
  have hEh := hEq.mono fun _ h m t ht x => (h m t ht x).2
  have hG (m : ℕ) (k l : Fin 2) := exists_joint_entryTensor I _hχ hT₀.2 hκ hκ₁ hI hθ₁
    (entryQ S i k) k l m (hU m k) (hD m k) (hUD' m k)
  have hMc (m : ℕ) := entry_projection_aemeasurable I ϰ hTpos hT₁ hθ
    (hθ₁.trans_lt (by norm_num)) hr (Lc i) (entryConn I ϰ i) (entryQ S i) m
    (hEc.mono fun _ h t ht x => h m t ht x) (hG m)
  have hMh (m : ℕ) := entry_projection_aemeasurable I ϰ hTpos hT₁ hθ
    (hθ₁.trans_lt (by norm_num)) hr (Lh i) (entryHiggs I ϰ i) (entryQ S i) m
    (hEh.mono fun _ h t ht x => h m t ht x) (hG m)
  let M := rawScale I.T ϰ C₁ 3
  have hM : 0 ≤ M := by dsimp only [M, rawScale]; positivity
  have hControl (k l : Fin 2) (a : Fin 4) :
      Control I.P (entryPiece I ϰ (entryQ S i k) k l a) (timeNorm I ϰ (-thetaOf ϰ)) 3 M :=
    control_constant_mono (hP (i, k) I (entry_admissible_mono I hI (hTle (i, k))) k l a)
      (mul_le_mul_of_nonneg_right (hCle (i, k)) (Real.rpow_nonneg hTpos.le _))
  have hScale : 16 * K * M = rawScale I.T ϰ (16 * K * C₁) 3 := by
    simp only [M, rawScale, mul_assoc]
  rw [← hScale]
  exact ⟨entry_projected_control I ϰ ha hr (Lc i) _ _ hM hK
      (fun l => (le_max_left _ _).trans (hBK (i, l))) hEc hMc hControl,
    entry_projected_control I ϰ ha hr (Lh i) _ _ hM hK
      (fun l => (le_max_right _ _).trans (hBK (i, l))) hEh hMh hControl⟩

end Entries

end YangMillsGlobal.Proofs.CutoffEnhancement
