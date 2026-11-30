/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.NlNorm
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Renorm.CasimirGG
public import YangMillsGlobal.Frozen.Renorm.CasimirGV
public import YangMillsGlobal.Frozen.Renorm.CasimirVG
public import YangMillsGlobal.Frozen.Renorm.CRho
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.SigmaSq
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section8.EquivariantTensorProjections
public import YangMillsGlobal.Frozen.Section8.TensorNlSeminorm
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize

import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Frozen.Section8.ParacontrolledEstimate
import YangMillsGlobal.LocalTheory.ParacontrolledMap
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.YMFlow.Bracket

/-!
# Paracontrolled forcing

Projection of the tensor estimate and orthonormal basis contractions for the counterterms in
`Yang-Mills_Global.tex` L10078–10117 and L10487–10565.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## Job B. Projections of the A-028 tensor estimate -/

/-- Internal (B0) (L10078–10082, R-035): every equivariant tensor projection is controlled by the
tensor seminorm of the chosen basis, with a constant depending only on the basis and the projection.
-/
theorem exists_nlNorm_projection_le_tensorNlSeminorm (S : YMHSetting n 𝔤 V) {ι : Type*}
    (b : Module.Basis ι ℝ (equivariantTensorProjections S))
    (L : (NoiseSpace 𝔤 V ⊗[ℝ] NoiseSpace 𝔤 V) →ₗ[ℝ] NoiseSpace 𝔤 V)
    (hL : L ∈ equivariantTensorProjections S) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (B : ℝ → Torus2 → OneFormVal 𝔤)
        (K : ℝ → Torus2 → ℝ → Torus2 → NoiseSpace 𝔤 V →L[ℝ] NoiseSpace 𝔤 V)
        (χ : ℝ → ℝ) (T α ν : ℝ) (f : ℝ → Torus2 → NoiseSpace 𝔤 V ⊗[ℝ] NoiseSpace 𝔤 V),
        nlNorm (yAct S) B K χ T α ν (fun t x => L (f t x)) ≤
          ENNReal.ofReal C * tensorNlSeminorm S B K χ T α ν b f := by
  classical
  let finiteIndex : Finite ι := Module.Finite.finite_basis b
  let fintypeIndex : Fintype ι := Fintype.ofFinite ι
  let c := b.repr ⟨L, hL⟩
  refine ⟨∑ j, |c j|, Finset.sum_nonneg (fun j _ => abs_nonneg (c j)), ?_⟩
  intro B K χ T α ν f
  have hrepr : ∑ j, c j • (b j).val = L := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg (equivariantTensorProjections S).subtype (b.sum_repr ⟨L, hL⟩)
  let φ : ι → ℝ → Torus2 → NoiseSpace 𝔤 V := fun j t x => (b j).val (f t x)
  have hfun : (∑ j, c j • φ j) = (fun t x => L (f t x)) := by
    funext t x
    simpa only [Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply, φ]
      using LinearMap.congr_fun hrepr (f t x)
  rw [← hfun]
  refine (nlNorm_le_iff K χ α ν _).2 fun k hk => ?_
  calc
    _ ≤ ∑ j, nlBlockNorm (yAct S) B K χ T α ν ((2 : ℝ) ^ k) (c j • φ j) :=
      nlBlockNorm_sum_le K χ α ν _ _ _
    _ ≤ ∑ j, ENNReal.ofReal |c j| * tensorNlSeminorm S B K χ T α ν b f := by
      simp only [nlBlockNorm_smul, Real.enorm_eq_ofReal_abs]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_right ?_ _
      exact ((nlNorm_le_iff K χ α ν (φ j)).1 le_rfl k hk).trans
        (le_iSup (fun j => nlNorm (yAct S) B K χ T α ν (φ j)) j)
    _ = _ := by
      rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg (c j))]

/-- Internal (B0') (L10098–10117, the projected form of `local:eq-paracontrolled-main-estimate`):
the A-028 estimate composed with one equivariant projection `L`. The left side is `L` applied to the
A-028 tensor, written with the counterterm already projected. -/
theorem paracontrolled_estimate_projected (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧
      ∀ c : ℝ, 0 < c →
      ∀ Q : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V, IsYEquivariant S Q →
      ∀ L : (NoiseSpace 𝔤 V ⊗[ℝ] NoiseSpace 𝔤 V) →ₗ[ℝ] NoiseSpace 𝔤 V,
        L ∈ equivariantTensorProjections S →
        ∃ C : ℝ, 0 < C ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
            {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
            {ρ : ℝ → ℝ} (m : ℕ) (input : EnhancedAnsatz 𝔤 V)
            {W : ℕ → ℝ → Torus2 → NoiseSpace 𝔤 V},
            ρ ∈ mollifierClass →
            0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernelCurv S S.bracket T B q →
            IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
              ∀ t ∈ Ioc (0 : ℝ) T, t < c / ((2 : ℝ) ^ j) ^ 2 → W j t = 0) →
            ∀ i l : Fin 2,
              let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
              let KF := yKernel q p
              let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
              let θ := thetaOf ϰ
              let g := D.ansatz.linear
              let cap := (Finset.range (m + 2)).filter fun k => lowDyadicScale T ≤ (2 : ℝ) ^ k
              let F : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x => ∑ k ∈ cap,
                ∑ l' ∈ (Finset.range (k + 1)).filter (fun l' =>
                    lowDyadicScale T ≤ (2 : ℝ) ^ l' ∧ (2 : ℝ) ^ l' ≤ ((2 : ℝ) ^ k) ^ (1 - θ)),
                  Q (W l' t x) (covD (yAct S) (B t) i (g k t) x)
              let Wsum : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x =>
                ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, W j t x
              let Res := {v : ℕ × ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧
                lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
                ¬ (2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ) ∧
                ¬ (2 : ℝ) ^ v.2 ≤ ((2 : ℝ) ^ v.1) ^ (1 - θ)}
              let e := stdOrthonormalBasis ℝ (NoiseSpace 𝔤 V)
              let f : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x =>
                L (∑' v : Res, dyadicDuhamel KF χ ((2 : ℝ) ^ v.1.1) F t x ⊗ₜ[ℝ]
                    covD (yAct S) (B t) l (g v.1.2 t) x) -
                  (if i = l then (sigmaSq ρ ε + cRho ρ ε) / 4 else 0) •
                    ∑ a, L (Q (Wsum t x) (e a) ⊗ₜ[ℝ] e a)
              nlNorm (yAct S) B KF χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) f ≤
                ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
                  solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W *
                  (enhancedDataSize S B ϰ T D) ^ 2 := by
  let b := Module.Free.chooseBasis ℝ (equivariantTensorProjections S)
  filter_upwards [paracontrolled_estimate S b] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro χ hχ
  obtain ⟨T₀, hT₀, hT₀', hT⟩ := hϰ χ hχ
  refine ⟨T₀, hT₀, hT₀', ?_⟩
  intro c hc Q hQ L hL
  obtain ⟨C, hC, hestimate⟩ := hT c hc Q hQ
  obtain ⟨P, hP, hproject⟩ := exists_nlNorm_projection_le_tensorNlSeminorm S b L hL
  refine ⟨P * C + 1, by positivity, ?_⟩
  intro T A₀ B q p' p ρ m input W hρ ht ht' hflow hloss hq hp' hp hW i l
  have h := hestimate m input hρ ht ht' hflow hloss hq hp' hp hW i l
  dsimp only at h ⊢
  have hbound := (hproject B _ χ T _ _ _).trans (mul_le_mul_right h (ENNReal.ofReal P))
  simp only [map_sub, map_smul, map_sum] at hbound
  have hcoeff : ENNReal.ofReal P * ENNReal.ofReal C ≤ ENNReal.ofReal (P * C + 1) := by
    rw [← ENNReal.ofReal_mul hP]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  refine hbound.trans ?_
  simpa only [mul_assoc] using
    mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hcoeff _) _) _

/-! ### Cross-covariances of an orthonormal basis of `𝒴 = 𝔤² ⊕ V` -/


section ComponentCovariance

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V]

private noncomputable def noiseOneFormComponent (j : Fin 2) : NoiseSpace 𝔤 V →ₗ[ℝ] 𝔤 :=
  (PiLp.projₗ 2 (fun _ : Fin 2 => 𝔤) j).comp
    (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V).toLinearMap

private noncomputable def noiseHiggsComponent : NoiseSpace 𝔤 V →ₗ[ℝ] V :=
  (WithLp.sndL 2 ℝ (OneFormVal 𝔤) V).toLinearMap

private theorem inner_noiseHiggsComponent (v : V) (x : NoiseSpace 𝔤 V) :
    inner ℝ v (noiseHiggsComponent x) = inner ℝ x (WithLp.toLp 2 (0, v)) := by
  change inner ℝ v x.snd = inner ℝ x (WithLp.toLp 2 (0, v))
  rw [real_inner_comm _ x, WithLp.prod_inner_apply]
  simp

private theorem sum_bilinear_components_of_orthonormal_basis {E F H Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [AddCommGroup Z] [Module ℝ Z]
    {ι μ : Type*} [Fintype ι] [Fintype μ]
    (e : OrthonormalBasis ι ℝ E) (v : OrthonormalBasis μ ℝ H)
    (p : E →ₗ[ℝ] F) (q : E →ₗ[ℝ] H) (lift : H → E)
    (hinner : ∀ z x, inner ℝ z (q x) = inner ℝ x (lift z)) (β : F →ₗ[ℝ] H →ₗ[ℝ] Z) :
    ∑ a, β (p (e a)) (q (e a)) = ∑ b, β (p (lift (v b))) (v b) := by
  calc
    _ = ∑ a, ∑ b, inner ℝ (e a) (lift (v b)) • β (p (e a)) (v b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← v.sum_repr' (q (e a))]
      simp only [map_sum, map_smul, hinner]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      conv_rhs => rw [← e.sum_repr' (lift (v b))]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Internal (Bx1) (L9255, L10107–10113 "else 0"): the 𝔤–V cross covariance of any orthonormal
basis of `𝒴` vanishes. -/
theorem sum_bilinear_fst_snd_eq_zero {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (NoiseSpace 𝔤 V)) {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (β : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] Z) (j : Fin 2) :
    ∑ a, β ((e a).fst j) (e a).snd = 0 := by
  let finiteNoise : FiniteDimensional ℝ (NoiseSpace 𝔤 V) := Module.Finite.of_basis e.toBasis
  let finiteHiggs : FiniteDimensional ℝ V :=
    Module.Finite.of_surjective (noiseHiggsComponent (𝔤 := 𝔤))
      (fun v => ⟨WithLp.toLp 2 (0, v), rfl⟩)
  have h := sum_bilinear_components_of_orthonormal_basis e (stdOrthonormalBasis ℝ V)
    (noiseOneFormComponent j) noiseHiggsComponent (fun v => WithLp.toLp 2 (0, v))
    inner_noiseHiggsComponent β
  change (∑ a, β ((e a).fst j) (e a).snd) =
    ∑ b, β 0 (stdOrthonormalBasis ℝ V b) at h
  simpa only [map_zero, LinearMap.zero_apply, Finset.sum_const_zero] using h

/-- Internal (Bx2): the V–𝔤 cross covariance vanishes (second order of the factors). -/
theorem sum_bilinear_snd_fst_eq_zero {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (NoiseSpace 𝔤 V)) {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (β : V →ₗ[ℝ] 𝔤 →ₗ[ℝ] Z) (j : Fin 2) :
    ∑ a, β (e a).snd ((e a).fst j) = 0 := by
  exact sum_bilinear_fst_snd_eq_zero e β.flip j

/-- Internal (Bx3): the covariance of two 𝔤 components is `δ^{jk}` times the covariance of 𝔤. -/
theorem sum_bilinear_fst_fst {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : OrthonormalBasis ι ℝ (NoiseSpace 𝔤 V)) (u : OrthonormalBasis ι' ℝ 𝔤)
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (β : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] Z) (j k : Fin 2) :
    ∑ a, β ((e a).fst j) ((e a).fst k) = if j = k then ∑ b, β (u b) (u b) else 0 := by
  classical
  have h := sum_bilinear_components_of_orthonormal_basis e u
    (noiseOneFormComponent j) (noiseOneFormComponent k)
    (fun z => WithLp.toLp 2 (PiLp.single 2 k z, 0))
    (fun z x => by
      change inner ℝ z (x.fst k) = inner ℝ x (WithLp.toLp 2 (PiLp.single 2 k z, 0))
      rw [real_inner_comm _ x, WithLp.prod_inner_apply]
      simp only [inner_zero_left, add_zero, PiLp.inner_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro a _ hak
        simp [hak]
      · simp) β
  change (∑ a, β ((e a).fst j) ((e a).fst k)) =
    ∑ b, β ((PiLp.single 2 k (u b) : OneFormVal 𝔤) j) (u b) at h
  rw [h]
  by_cases hjk : j = k
  · subst j
    simp
  · simp [hjk]

/-- Internal (Bx4): the covariance of the V components is the covariance of V. -/
theorem sum_bilinear_snd_snd {ι μ : Type*} [Fintype ι] [Fintype μ]
    (e : OrthonormalBasis ι ℝ (NoiseSpace 𝔤 V)) (v : OrthonormalBasis μ ℝ V)
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (β : V →ₗ[ℝ] V →ₗ[ℝ] Z) :
    ∑ a, β (e a).snd (e a).snd = ∑ m, β (v m) (v m) := by
  exact sum_bilinear_components_of_orthonormal_basis e v noiseHiggsComponent noiseHiggsComponent
    (fun z => WithLp.toLp 2 (0, z)) inner_noiseHiggsComponent β

end ComponentCovariance

/-! ### Renormalisation agreement, term by term (L10521–10565) -/

/-- Internal (Bk1) (L10515–10537, term `local:eq-paracontrolled-specific-1`, white part): with
`Q_l(w, y)_a = 2[w_l, y_a] − δ_{al} Σ_k [w_k, y_k]` (`local:eq-Xwhiteop-K` in derivative direction
`l`) and the `𝐋_b` contraction in output direction `l`
(`2[u_l, v_i] − 2δ_{il} Σ_k [u_k, v_k] + 2[u_i, v_l]`, `local:eq-Lie-bracket-term`), the projected
A-028 counterterm `Σ_l ¼ Σ_a 𝐋_l(Q_l(w, e_a) ⊗ e_a)` is `−Cov^𝔤_𝔤(w_i)`. -/
theorem paracontrolled_specific_one_counterterm (S : YMHSetting n 𝔤 V) {ι ι' : Type*}
    [Fintype ι] [Fintype ι'] (e : OrthonormalBasis ι ℝ (NoiseSpace 𝔤 V))
    (u : OrthonormalBasis ι' ℝ 𝔤) (w : NoiseSpace 𝔤 V) (i : Fin 2) :
    let Qwh : Fin 2 → NoiseSpace 𝔤 V → Fin 2 → 𝔤 := fun l y a =>
      (2 : ℝ) • S.bracket (w.fst l) (y.fst a) -
        if a = l then ∑ k : Fin 2, S.bracket (w.fst k) (y.fst k) else 0
    ∑ l : Fin 2, (1 / 4 : ℝ) • ∑ a,
        ((2 : ℝ) • S.bracket (Qwh l (e a) l) ((e a).fst i) -
          (if i = l then (2 : ℝ) • ∑ k : Fin 2, S.bracket (Qwh l (e a) k) ((e a).fst k)
            else 0) +
          (2 : ℝ) • S.bracket (Qwh l (e a) i) ((e a).fst l)) =
      -casimirGG S u (w.fst i) := by
  intro Qwh
  have hCov (x : 𝔤) (j k : Fin 2) :
      ∑ a, S.bracket (S.bracket x ((e a).fst j)) ((e a).fst k) =
        if j = k then casimirGG S u x else 0 := by
    have h := sum_bilinear_fst_fst e u (S.bracket.compl₁₂ (S.bracket x) LinearMap.id) j k
    simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply] at h
    rw [h]
    congr 1
    simp only [casimirGG, LinearMap.sum_apply, LinearMap.comp_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [S.bracket_swap (u b) (S.bracket x (u b)), S.bracket_swap (u b) x, map_neg, neg_neg]
  have hQ (l j k : Fin 2) :
      ∑ a, S.bracket (Qwh l (e a) j) ((e a).fst k) =
        (2 : ℝ) • (if j = k then casimirGG S u (w.fst l) else 0) -
          (if j = l then casimirGG S u (w.fst k) else 0) := by
    by_cases hjl : j = l
    · subst j
      simp only [Qwh, ↓reduceIte, map_sub, LinearMap.sub_apply, map_smul,
        LinearMap.smul_apply, map_sum, LinearMap.sum_apply, Finset.sum_sub_distrib,
        ← Finset.smul_sum, hCov]
      rw [Finset.sum_comm]
      simp only [hCov, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp only [Qwh, ite_eq_right hjl, sub_zero, map_smul, LinearMap.smul_apply,
        ← Finset.smul_sum, hCov]
  have htrace (l : Fin 2) :
      ∑ a, ∑ k : Fin 2, S.bracket (Qwh l (e a) k) ((e a).fst k) =
        (3 : ℝ) • casimirGG S u (w.fst l) := by
    rw [Finset.sum_comm]
    simp only [hQ, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Finset.sum_ite_eq', Finset.mem_univ]
    module
  have hterm (l : Fin 2) :
      ∑ a, ((2 : ℝ) • S.bracket (Qwh l (e a) l) ((e a).fst i) -
        (if i = l then (2 : ℝ) • ∑ k : Fin 2, S.bracket (Qwh l (e a) k) ((e a).fst k)
          else 0) +
        (2 : ℝ) • S.bracket (Qwh l (e a) i) ((e a).fst l)) =
        (-2 : ℝ) • casimirGG S u (w.fst i) := by
    by_cases hil : i = l
    · subst i
      simp only [↓reduceIte, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.smul_sum, hQ, htrace]
      module
    · simp only [ite_eq_right hil, ite_eq_right (Ne.symm hil), ↓reduceIte, sub_zero, smul_zero,
        Finset.sum_add_distrib, ← Finset.smul_sum, hQ]
      module
  simp only [hterm]
  have hkronecker := sum_kronecker_paracontrolled_specific_one
    (casimirGG S u) 1 (fun l => w.fst l) i
  simp only [one_smul] at hkronecker
  rw [← hkronecker]
  fin_cases i <;> simp [Fin.sum_univ_two] <;> module

/-- Internal (Bk2) (L10540–10549, term `local:eq-paracontrolled-specific-2`): with
`Q_k(w, y) = 2ρ_*(w_k) y_V` (`local:eq-phixop-K`) and `𝐋_k(u ⊗ v) = 2𝐁(u_V ⊗ v_V)`, the projected
counterterm is `−Cov^𝔤_V(w_k)`. -/
theorem paracontrolled_specific_two_counterterm (S : YMHSetting n 𝔤 V) {ι μ : Type*}
    [Fintype ι] [Fintype μ] (e : OrthonormalBasis ι ℝ (NoiseSpace 𝔤 V))
    (v : OrthonormalBasis μ ℝ V) (w : NoiseSpace 𝔤 V) (k : Fin 2) :
    (1 / 4 : ℝ) • ∑ a, (2 : ℝ) • bil S (((2 : ℝ) • S.ρStar (w.fst k) (e a).snd) ⊗ₜ[ℝ] (e a).snd) =
      -casimirGV S v (w.fst k) := by
  let β := (TensorProduct.curry (bil S)).compl₁₂ (higgsAct S (w.fst k)) LinearMap.id
  have h := sum_bilinear_snd_snd e v β
  change (∑ a, bil S (S.ρStar (w.fst k) (e a).snd ⊗ₜ[ℝ] (e a).snd)) =
    ∑ m, bil S (S.ρStar (w.fst k) (v m) ⊗ₜ[ℝ] v m) at h
  simp only [← TensorProduct.smul_tmul', map_smul, ← Finset.smul_sum, smul_smul]
  norm_num
  rw [h, sum_bil_rhoStar_tmul_eq_neg_casimirGV]

/-- Internal (Bk3) (L10551–10565, term `local:eq-paracontrolled-specific-3`, black part): with
`Q_l(w, y) = 𝐁(w_V ⊗ y_V)` in slot `l` (`local:eq-Xblackop-K`) and `𝐋_l(u ⊗ v) = 2ρ_*(u_l) v_V`, the
projected counterterm `Σ_l ¼ Σ_a 𝐋_l(Q_l(w, e_a) ⊗ e_a)` is `−Cov^V_𝔤(w_V)`. -/
theorem paracontrolled_specific_three_counterterm (S : YMHSetting n 𝔤 V) {ι ι' : Type*}
    [Fintype ι] [Fintype ι'] (e : OrthonormalBasis ι ℝ (NoiseSpace 𝔤 V))
    (u : OrthonormalBasis ι' ℝ 𝔤) (w : NoiseSpace 𝔤 V) :
    ∑ _l : Fin 2, (1 / 4 : ℝ) • ∑ a, (2 : ℝ) • S.ρStar (bil S (w.snd ⊗ₜ[ℝ] (e a).snd)) (e a).snd =
      -casimirVG S u w.snd := by
  let β := (higgsAct S).compl₁₂ (TensorProduct.curry (bil S) w.snd) LinearMap.id
  have h := sum_bilinear_snd_snd e (stdOrthonormalBasis ℝ V) β
  change (∑ a, S.ρStar (bil S (w.snd ⊗ₜ[ℝ] (e a).snd)) (e a).snd) =
    ∑ b, S.ρStar (bil S (w.snd ⊗ₜ[ℝ] (stdOrthonormalBasis ℝ V b)))
      (stdOrthonormalBasis ℝ V b) at h
  rw [← sum_rhoStar_bil_tmul_swap_eq_neg_casimirVG S u (stdOrthonormalBasis ℝ V)]
  simp only [Fin.sum_univ_two, ← Finset.smul_sum, h, smul_smul]
  module

/-- Internal (Bz1) (L10515–10522, zero cross covariance): the black part of term 1 produces no
counterterm. -/
theorem paracontrolled_specific_one_black_counterterm_eq_zero (S : YMHSetting n 𝔤 V)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (NoiseSpace 𝔤 V)) (w : NoiseSpace 𝔤 V)
    (j : Fin 2) :
    ∑ a, S.bracket (bil S (w.snd ⊗ₜ[ℝ] (e a).snd)) ((e a).fst j) = 0 := by
  exact sum_bilinear_snd_fst_eq_zero e
    (S.bracket.compl₁₂ (TensorProduct.curry (bil S) w.snd) LinearMap.id) j

/-- Internal (Bz2) (L10551–10557, zero cross covariance): the white part of term 3 produces no
counterterm. -/
theorem paracontrolled_specific_three_white_counterterm_eq_zero (S : YMHSetting n 𝔤 V)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (NoiseSpace 𝔤 V)) (w : NoiseSpace 𝔤 V)
    (k l : Fin 2) :
    ∑ a, S.ρStar (S.bracket (w.fst l) ((e a).fst k)) (e a).snd = 0 := by
  exact sum_bilinear_fst_snd_eq_zero e
    ((higgsAct S).compl₁₂ (S.bracket (w.fst l)) LinearMap.id) k

/-- Internal (Bz3) (L10567–10568, zero cross covariance): term 4 produces no counterterm. -/
theorem paracontrolled_specific_four_counterterm_eq_zero (S : YMHSetting n 𝔤 V)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (NoiseSpace 𝔤 V)) (w : NoiseSpace 𝔤 V)
    (j l : Fin 2) :
    ∑ a, S.ρStar ((e a).fst j) (S.ρStar (w.fst l) (e a).snd) = 0 := by
  exact sum_bilinear_fst_snd_eq_zero e
    ((higgsAct S).compl₁₂ LinearMap.id (higgsAct S (w.fst l))) j

end YangMillsGlobal.Proofs

end
