/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.LocalTheory.ParacontrolledForcing

import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.ParacontrolledTensors
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.Prelim.CovarianceIdentities
import YangMillsGlobal.Proofs.Section8.TrichotomyTwo

/-!
# Projected paracontrolled estimates

The four terms of `local:cor-paracontrolled-specific` (TeX L10487–10565), with the
right-hand side of the abstract tensor estimate A-028.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)
local notation "Bilin" => Y →ₗ[ℝ] Y →ₗ[ℝ] Y

/-- Internal. Assemble Lie-valued bilinear maps into the one-form component. -/
@[expose] noncomputable def specificOneForm (f : Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] 𝔤) : Bilin :=
  (LinearMap.mk₂ ℝ (fun u v i => f i u v)
    (by intros; funext i; simp)
    (by intros; funext i; simp)
    (by intros; funext i; simp)
    (by intros; funext i; simp)).compr₂
    ((yInl : OneFormVal 𝔤 →L[ℝ] Y).toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm.toLinearMap)

/-- Internal. Embed a Higgs-valued bilinear map into the noise space. -/
@[expose] noncomputable def specificHiggs (f : Y →ₗ[ℝ] Y →ₗ[ℝ] V) : Bilin :=
  LinearMap.mk₂ ℝ (fun u v => yInr (f u v))
    (by intros; simp only [map_add, LinearMap.add_apply])
    (by intros; simp only [map_smul, LinearMap.smul_apply])
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul])

/-- Internal. Project a noise value onto one Lie-algebra component. -/
@[expose] noncomputable def specificLieSlot (i : Fin 2) : Y →ₗ[ℝ] 𝔤 :=
  (PiLp.projₗ 2 (fun _ : Fin 2 => 𝔤) i).comp
    (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V).toLinearMap

/-- Internal. Project a noise value onto its Higgs component. -/
@[expose] noncomputable def specificHiggsSlot : Y →ₗ[ℝ] V :=
  (WithLp.sndL 2 ℝ (OneFormVal 𝔤) V).toLinearMap

/-- Internal. Take the Lie bracket of the selected components of two noise values. -/
@[expose] noncomputable def specificBracket (S : YMHSetting n 𝔤 V) (i j : Fin 2) :
    Y →ₗ[ℝ] Y →ₗ[ℝ] 𝔤 :=
  S.bracket.compl₁₂ (specificLieSlot i) (specificLieSlot j)

/-- Internal. Apply the pairing `bil` to the Higgs components of two noise values. -/
@[expose] noncomputable def specificBil (S : YMHSetting n 𝔤 V) : Y →ₗ[ℝ] Y →ₗ[ℝ] 𝔤 :=
  (TensorProduct.curry (bil S)).compl₁₂ specificHiggsSlot specificHiggsSlot

/-- Internal. Act by a selected Lie component on the Higgs component. -/
@[expose] noncomputable def specificRho (S : YMHSetting n 𝔤 V) (i : Fin 2) :
    Y →ₗ[ℝ] Y →ₗ[ℝ] V :=
  (higgsAct S).compl₁₂ (specificLieSlot i) specificHiggsSlot

/-- Internal. The Lie-bracket map for the white forcing term in direction `j`. -/
@[expose] noncomputable def specificWhite (S : YMHSetting n 𝔤 V) (j : Fin 2) : Bilin :=
  specificOneForm fun i =>
    (2 : ℝ) • specificBracket S j i -
      if i = j then ∑ k, specificBracket S k k else 0

/-- Internal. The Higgs pairing map for the black forcing term in direction `j`. -/
@[expose] noncomputable def specificBlack (S : YMHSetting n 𝔤 V) (j : Fin 2) : Bilin :=
  specificOneForm fun i => if i = j then specificBil S else 0

/-- Internal. The representation map for the Higgs forcing term in direction `j`. -/
@[expose] noncomputable def specificPhi (S : YMHSetting n 𝔤 V) (j : Fin 2) : Bilin :=
  specificHiggs ((2 : ℝ) • specificRho S j)

/-- Internal. The Lie-bracket map for the first paracontrolled output. -/
@[expose] noncomputable def specificOutputOne (S : YMHSetting n 𝔤 V) (j : Fin 2) : Bilin :=
  specificOneForm fun i =>
    (2 : ℝ) • specificBracket S j i -
      (if i = j then (2 : ℝ) • ∑ k, specificBracket S k k else 0) +
      (2 : ℝ) • specificBracket S i j

/-- Internal. The Higgs pairing map for the second paracontrolled output. -/
@[expose] noncomputable def specificOutputTwo (S : YMHSetting n 𝔤 V) (j : Fin 2) : Bilin :=
  specificOneForm fun i => if i = j then (2 : ℝ) • specificBil S else 0

/-- Internal. The representation map for the third paracontrolled output. -/
@[expose] noncomputable def specificOutputThree (S : YMHSetting n 𝔤 V) (j : Fin 2) : Bilin :=
  specificHiggs ((2 : ℝ) • specificRho S j)

/-- Internal. The negated, flipped representation map for the fourth paracontrolled output. -/
@[expose] noncomputable def specificOutputFour (S : YMHSetting n 𝔤 V) (j : Fin 2) : Bilin :=
  specificHiggs (-((2 : ℝ) • (specificRho S j).flip))

/-- Internal. Evaluate the Lie bracket map on the selected Lie components. -/
theorem specificBracket_apply (S : YMHSetting n 𝔤 V) (i j : Fin 2) (u v : Y) :
    specificBracket S i j u v = S.bracket (u.fst i) (v.fst j) := rfl

/-- Internal. Evaluate the pairing on the tensor of the Higgs components. -/
theorem specificBil_apply (S : YMHSetting n 𝔤 V) (u v : Y) :
    specificBil S u v = bil S (u.snd ⊗ₜ[ℝ] v.snd) := rfl

/-- Internal. Evaluate the representation map on the Lie and Higgs components. -/
theorem specificRho_apply (S : YMHSetting n 𝔤 V) (i : Fin 2) (u v : Y) :
    specificRho S i u v = S.ρStar (u.fst i) v.snd := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal. Evaluate the assembled one-form map in the noise space. -/
theorem specificOneForm_apply (f : Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] 𝔤) (u v : Y) :
    specificOneForm f u v = yInl (WithLp.toLp 2 (fun i => f i u v)) := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal. Evaluate the embedded Higgs map in the noise space. -/
theorem specificHiggs_apply (f : Y →ₗ[ℝ] Y →ₗ[ℝ] V) (u v : Y) :
    specificHiggs f u v = yInr (f u v) := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal. Every Lie component of the embedded Higgs map vanishes. -/
theorem specificHiggs_fst (f : Y →ₗ[ℝ] Y →ₗ[ℝ] V) (u v : Y) (i : Fin 2) :
    (specificHiggs f u v).fst i = 0 := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal. The Higgs component of the embedded map recovers the original value. -/
theorem specificHiggs_snd (f : Y →ₗ[ℝ] Y →ₗ[ℝ] V) (u v : Y) :
    (specificHiggs f u v).snd = f u v := rfl

private theorem specific_rep_iff (S : YMHSetting n 𝔤 V) (g : S.G) (e : 𝔤 ≃ₗᵢ[ℝ] 𝔤)
    (he : ∀ X, S.ι (e X) = (g.1 : Matrix (Fin n) (Fin n) ℝ) * S.ι X * (g⁻¹).1)
    (u u' : Y) :
    IsYRepRelated S g u u' ↔
      (∀ j, u'.fst j = e (u.fst j)) ∧ u'.snd = S.ρ g u.snd := by
  refine and_congr (forall_congr' fun j => ?_) Iff.rfl
  change S.ι (u'.fst j) = (g.1 : Matrix (Fin n) (Fin n) ℝ) * S.ι (u.fst j) * (g⁻¹).1 ↔ _
  rw [← he, S.ι_injective.eq_iff]

/-- Internal. The three forcing maps and four output maps are equivariant. -/
theorem specific_equivariant (S : YMHSetting n 𝔤 V) :
    (∀ j, IsYEquivariant S (specificWhite S j)) ∧
    (∀ j, IsYEquivariant S (specificBlack S j)) ∧
    (∀ j, IsYEquivariant S (specificPhi S j)) ∧
    (∀ j, IsYEquivariant S (specificOutputOne S j)) ∧
    (∀ j, IsYEquivariant S (specificOutputTwo S j)) ∧
    (∀ j, IsYEquivariant S (specificOutputThree S j)) ∧
    (∀ j, IsYEquivariant S (specificOutputFour S j)) := by
  have h (F : Fin 2 → Bilin) (j : Fin 2)
      (hF : F = specificWhite S ∨ F = specificBlack S ∨ F = specificPhi S ∨
        F = specificOutputOne S ∨ F = specificOutputTwo S ∨ F = specificOutputThree S ∨
        F = specificOutputFour S) : IsYEquivariant S (F j) := by
    intro g u u' v v' hu hv
    obtain ⟨e, he⟩ := S.exists_conjLinearIsometryEquiv g
    let hr := specific_rep_iff S g e he
    obtain ⟨hu₁, hu₂⟩ := (hr u u').mp hu
    obtain ⟨hv₁, hv₂⟩ := (hr v v').mp hv
    apply (hr _ _).mpr
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [specificWhite, specificBlack, specificPhi, specificOutputOne, specificOutputTwo,
        specificOutputThree, specificOutputFour, specificOneForm_apply, specificHiggs_fst,
        specificHiggs_snd,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
        LinearMap.flip_apply, yInl,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.inl_apply,
        WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp,
        specificBracket_apply, specificRho_apply, hu₁, hu₂, hv₁, hv₂,
        S.bracket_conj g e he, S.ρStar_conj_apply g e he,
        map_zero, map_add, map_sub, map_smul, map_neg, and_true, implies_true]
      try
        intro i
        by_cases hi : i = j <;>
          simp only [hi, ↓reduceIte, LinearMap.zero_apply, LinearMap.smul_apply,
            LinearMap.sum_apply, specificBracket_apply, specificBil_apply, hu₁, hu₂, hv₁, hv₂,
            S.bracket_conj g e he, S.bil_conj_tmul g e he, map_zero, map_smul, map_sum]
  exact ⟨fun j => h _ j (by simp), fun j => h _ j (by simp), fun j => h _ j (by simp),
    fun j => h _ j (by simp), fun j => h _ j (by simp), fun j => h _ j (by simp),
    fun j => h _ j (by simp)⟩

private theorem specific_input_integrable (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T ϰ : ℝ} (hT : 0 < T)
    (hη : -2 < -1 + reg1Of ϰ - kappaOf ϰ) (J : ℕ) (Q : Bilin) (i : Fin 2)
    (W g : ℕ → ℝ → Torus2 → Y)
    (h : solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W = 0 ∨
      modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) g = 0 ∨
      (solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W < ⊤ ∧
        modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) g < ⊤)) :
    Integrable (Function.uncurry (xStructureLowSource S B T (thetaOf ϰ) J Q i W g))
      (schauderCylinder T) := by
  unfold xStructureLowSource
  refine integrable_finsetSum _ fun k hk => integrable_finsetSum _ fun j hj => ?_
  have hW := (solNorm_le_iff (act := yAct S) (B := B) (T := T)
    (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W).mp le_rfl j (Finset.mem_filter.mp hj).2.1
  have hg := (modSolNorm_le_iff (act := yAct S) (B := B) (T := T) ϰ (-kappaOf ϰ) g).mp
    le_rfl k (Finset.mem_filter.mp hk).2
  have hM : 0 < d j := by positivity
  have hN : 0 < d k := by positivity
  have htime : ∀ᵐ z ∂schauderCylinder T, z.1 ∈ Ioc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  rcases h with hW₀ | hg₀ | ⟨hWf, hgf⟩
  · apply (integrable_zero _ _ _).congr
    filter_upwards [htime] with z hz
    have hw := (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B hM (W j)
      (le_antisymm (hW.trans_eq hW₀) zero_le) z.1 hz).1
    simp [hw]
  · apply (integrable_zero _ _ _).congr
    filter_upwards [htime] with z hz
    have hs : solBlockNorm (yAct S) B T (-kappaOf ϰ) 0 (d k) (g k) ≤
        modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) (d k) (g k) := le_self_add
    have hd := (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B hN (g k)
      (le_antisymm (hs.trans (hg.trans_eq hg₀)) zero_le) z.1 hz).2 i
    simp [hd]
  · exact (Section8.trichotomy_two_integrable_inputs S Q ϰ hT hη hM hN B (W j) (g k) i
      (hW.trans_lt hWf) (hg.trans_lt hgf)).2.1

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem specific_duhamel_sum {ι : Type*} [Fintype ι] (K : OperatorKernel Y)
    (χ : ℝ → ℝ) {T N : ℝ} (hRows : DyadicRowsPreserveL1 K χ T N)
    (F : ι → ℝ → Torus2 → Y) (hF : ∀ i, Integrable (Function.uncurry (F i)) (schauderCylinder T))
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    dyadicDuhamel K χ N (∑ i, F i) t x = ∑ i, dyadicDuhamel K χ N (F i) t x := by
  simp only [dyadicDuhamel, Finset.sum_apply, map_sum]
  exact integral_finsetSum _ fun i _ => hRows (F i) (hF i) t ht x

private noncomputable def specificProjected (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K : OperatorKernel Y) (χ : ℝ → ℝ) (T θ : ℝ)
    (J : ℕ) (Q P : Bilin) (i l : Fin 2) (cst : ℝ) (W g : ℕ → ℝ → Torus2 → Y) :
    ℝ → Torus2 → Y :=
  fun t x => TensorProduct.lift P (paracontrolledResonantTensor T θ
      (fun k => dyadicDuhamel K χ (d k) (xStructureLowSource S B T θ J Q i W g))
      (fun k t x => covD (yAct S) (B t) l (g k t) x) t x) -
    (if i = l then cst / 4 else 0) • ∑ a,
      P (Q (xStructureReconstruct T W t x) (stdOrthonormalBasis ℝ Y a))
        (stdOrthonormalBasis ℝ Y a)

private theorem specific_norm_cases {a Z X : ℝ≥0∞} (ha : a ≠ 0)
    (h : a * Z * X ^ 2 < ⊤) : Z = 0 ∨ X = 0 ∨ (Z < ⊤ ∧ X < ⊤) := by
  by_cases hZ : Z = 0
  · exact Or.inl hZ
  by_cases hX : X = 0
  · exact Or.inr (Or.inl hX)
  refine Or.inr (Or.inr ⟨?_, ?_⟩)
  · by_contra! hz
    rw [top_le_iff.mp hz, ENNReal.mul_top ha, ENNReal.top_mul (pow_ne_zero _ hX)] at h
    exact lt_irrefl _ h
  · by_contra! hx
    rw [top_le_iff.mp hx, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0),
      ENNReal.mul_top (mul_ne_zero ha hZ)] at h
    exact lt_irrefl _ h

private theorem specific_estimate_sum (S : YMHSetting n 𝔤 V) {ι : Type*} [Fintype ι]
    (Q : ι → Bilin) (i : ι → Fin 2) (P : Fin 2 → Bilin)
    (hQ : ∀ a, IsYEquivariant S (Q a)) (hP : ∀ l, IsYEquivariant S (P l)) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧
      ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V}
          {ρ : ℝ → ℝ} (m : ℕ) (input : EnhancedAnsatz 𝔤 V)
          {W : ℕ → ℝ → Torus2 → Y},
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
          (∀ j, lowDyadicScale T ≤ d j →
            ∀ t ∈ Ioc (0 : ℝ) T, t < c / (d j) ^ 2 → W j t = 0) →
          let ε : ℝ := (d m)⁻¹
          let K := yKernel q p
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let cst := sigmaSq ρ ε + cRho ρ ε
          let R := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
            solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W *
            enhancedDataSize S B ϰ T D ^ 2
          ∀ term : ℝ → Torus2 → Y,
          (R < ⊤ → thetaOf ϰ ≤ 1 / 2 →
            (∀ j, DyadicRowsPreserveL1 K χ T (d j)) →
            (∀ a, Integrable (Function.uncurry (xStructureLowSource S B T (thetaOf ϰ)
              (m + 1) (Q a) (i a) W D.ansatz.linear)) (schauderCylinder T)) →
            ∀ t ∈ Ioc (0 : ℝ) T, ∀ x,
              term t x = ∑ a : ι × Fin 2, specificProjected S B K χ T (thetaOf ϰ)
                (m + 1) (Q a.1) (P a.2) (i a.1) a.2 cst W D.ansatz.linear t x) →
          nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) term ≤
            ENNReal.ofReal C * R := by
  classical
  filter_upwards [paracontrolled_estimate_projected S,
    section7_dyadic_rows_preserveL1_of_finite_loss S] with C₀ hC₀ hRows
  filter_upwards [hC₀, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ hsmall
  intro χ hχ
  obtain ⟨T₀, hT₀, hTmax, hC⟩ := hϰ χ hχ
  refine ⟨T₀, hT₀, hTmax, fun c hc => ?_⟩
  have hproj (l : Fin 2) : TensorProduct.lift (P l) ∈ equivariantTensorProjections S := by
    change IsYEquivariant S (TensorProduct.curry (TensorProduct.lift (P l)))
    intro g u u' v v' hu hv
    simpa only [TensorProduct.curry_apply, TensorProduct.lift.tmul] using hP l g u u' v v' hu hv
  choose C hpos hbound using fun a : ι × Fin 2 =>
    hC c hc (Q a.1) (hQ a.1) _ (hproj a.2)
  have hnonneg (a : ι × Fin 2) : 0 ≤ C a := (hpos a).le
  have hCsum : 0 < (∑ a, C a) + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun a _ => hnonneg a)) zero_lt_one
  refine ⟨(∑ a, C a) + 1, hCsum, ?_⟩
  intro T A₀ B q p' p ρ m input W hρ hT hT' hflow hloss hq hp' hp hW ε K D cst R term hterm
  by_cases hR : R = ⊤
  · rw [hR, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCsum).ne']
    exact le_top
  have hR' := lt_top_iff_ne_top.mpr hR
  have hκ : kappaOf ϰ < 1 := by
    exact pow_lt_one₀ hsmall.1.le (by linarith [hsmall.2]) (by decide)
  have hη : -2 < -1 + reg1Of ϰ - kappaOf ϰ := by
    linarith [show 0 ≤ reg1Of ϰ from pow_nonneg hsmall.1.le _]
  have hθ : thetaOf ϰ ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hsmall.1.le (by linarith [hsmall.2])
      (by decide : 1 ≤ (16 : ℕ))).trans (by simpa using hsmall.2.le)
  have hg := (enhancedDataSize_linear_and_para_le S B ϰ T D 0 0).1
  have hcases := specific_norm_cases (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne' hR'
  have hInt (a : ι) := specific_input_integrable S B hT hη (m + 1) (Q a) (i a)
    W D.ansatz.linear (hcases.imp_right fun h => h.imp
      (fun he => le_antisymm (hg.trans_eq he) zero_le)
      (fun hf => ⟨hf.1, hg.trans_lt hf.2⟩))
  have hrow (j : ℕ) : DyadicRowsPreserveL1 K χ T (d j) :=
    hRows ϰ χ hχ hT (hT'.trans hTmax) (by positivity) hflow.2.1 hp
      (Or.inl ⟨q, hq, rfl⟩) (hloss.trans_lt ENNReal.ofReal_lt_top)
  let f (a : ι × Fin 2) :=
    specificProjected S B K χ T (thetaOf ϰ) (m + 1) (Q a.1) (P a.2) (i a.1)
      a.2 cst W D.ansatz.linear
  have hEq : Function.uncurry term =ᵐ[schauderCylinder T] Function.uncurry (∑ a, f a) := by
    have htime : ∀ᵐ z ∂schauderCylinder T, z.1 ∈ Ioc (0 : ℝ) T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [htime] with z hz
    simpa only [Function.uncurry, Finset.sum_apply] using hterm hR' hθ hrow hInt z.1 hz z.2
  have hf (a : ι × Fin 2) :
      nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) (f a) ≤ ENNReal.ofReal (C a) * R := by
    have h := hbound a m input hρ hT hT' hflow hloss hq hp' hp hW (i a.1) a.2
    unfold f specificProjected paracontrolledResonantTensor xStructureLowSource
    simpa only [R, K, D, cst, ε, mul_assoc, TensorProduct.lift.tmul, Nat.add_assoc,
      xStructureReconstruct, ParacontrolledResonantPairs] using h
  apply (nlNorm_le_iff K χ _ _ _).mpr
  intro j hj
  rw [nlBlockNorm_congr_ae_cylinder _ _ K χ _ _ _ hEq]
  calc
    _ ≤ ∑ a, nlBlockNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) (d j) (f a) :=
      nlBlockNorm_sum_le K χ _ _ _ _ _
    _ ≤ ∑ a, ENNReal.ofReal (C a) * R := Finset.sum_le_sum fun a _ =>
      ((nlNorm_le_iff K χ _ _ (f a)).mp (hf a) j hj)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => hnonneg a)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)) _

private theorem specific_tsum_eq_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [T2Space E] {T θ : ℝ} {J : ℕ} (hθ : θ ≤ 1 / 2)
    (f : ParacontrolledResonantPairs T θ → E) (hf : ∀ v, J < v.1.2 → f v = 0) :
    ∑' v, f v = ∑ v ∈ paracontrolledResonantFinset T θ J, f v := by
  classical
  refine tsum_eq_sum fun v hv => hf v ?_
  by_contra! h
  have h' := (paracontrolled_resonant_cap hθ v).1 h
  exact hv (by
    simp [paracontrolledResonantFinset, Nat.lt_succ_of_le h, Nat.lt_succ_of_le h'])

private theorem specific_dg_cap (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (ϰ T : ℝ) (K₀ : OperatorKernel Y) (χ ρ : ℝ → ℝ) (m : ℕ) (input : EnhancedAnsatz 𝔤 V)
    (j : ℕ) (hj : m + 1 < j) (l : Fin 2) (t : ℝ) (x : Torus2) :
    covD (yAct S) (B t) l ((makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear j t) x = 0 := by
  rw [(makeEnhancedData_linear_cap S B ϰ T K₀ χ ρ m input).1]
  simp [xStructureCappedBlocks, hj.not_ge, covD, torusPartial]

private theorem specific_sum_pointwise (S : YMHSetting n 𝔤 V) {ι : Type*} [Fintype ι]
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K : OperatorKernel Y) (χ : ℝ → ℝ) (T θ : ℝ)
    (J : ℕ) (Q : ι → Bilin) (i : ι → Fin 2) (P : Fin 2 → Bilin) (cst : ℝ)
    (W g : ℕ → ℝ → Torus2 → Y) (t : ℝ) (x : Torus2)
    (hθ : θ ≤ 1 / 2)
    (hcap : ∀ k, J < k → ∀ l, covD (yAct S) (B t) l (g k t) x = 0) :
    let dg := fun l k => covD (yAct S) (B t) l (g k t) x
    let U := xStructureReconstruct T W t x
    let e := stdOrthonormalBasis ℝ Y
    let X := fun k => ∑ a, dyadicDuhamel K χ (d k)
      (xStructureLowSource S B T θ J (Q a) (i a) W g) t x
    (∑ a : ι × Fin 2, specificProjected S B K χ T θ J (Q a.1) (P a.2) (i a.1) a.2 cst W g t x) =
      (∑' v : ParacontrolledResonantPairs T θ, ∑ l, P l (X v.1.1) (dg l v.1.2)) -
        cst • ∑ a, (1 / 4 : ℝ) • ∑ b, P (i a) (Q a U (e b)) (e b) := by
  classical
  intro dg U e X
  let F := fun a => xStructureLowSource S B T θ J (Q a) (i a) W g
  let s := paracontrolledResonantFinset T θ J
  have htensor (a : ι) (l : Fin 2) :
      paracontrolledResonantTensor T θ (fun k => dyadicDuhamel K χ (d k)
        (xStructureLowSource S B T θ J (Q a) (i a) W g))
        (fun k t x => covD (yAct S) (B t) l (g k t) x) t x =
        ∑ v ∈ s, dyadicDuhamel K χ (d v.1.1) (F a) t x ⊗ₜ[ℝ] dg l v.1.2 :=
    specific_tsum_eq_sum hθ _ fun v hv => by
      change _ ⊗ₜ[ℝ] dg l v.1.2 = _
      simp [dg, hcap _ hv]
  have hright :
      (∑' v : ParacontrolledResonantPairs T θ, ∑ l, P l (X v.1.1) (dg l v.1.2)) =
        ∑ v ∈ s, ∑ l, P l (X v.1.1) (dg l v.1.2) :=
    specific_tsum_eq_sum hθ _ fun v hv => by simp [dg, hcap _ hv]
  rw [hright, Fintype.sum_prod_type]
  simp only [specificProjected, htensor, map_sum, TensorProduct.lift.tmul, Finset.sum_sub_distrib]
  congr 1
  · change (∑ a, ∑ l, ∑ v ∈ s, P l (dyadicDuhamel K χ (d v.1.1) (F a) t x) (dg l v.1.2)) = _
    simp only [X, map_sum, LinearMap.sum_apply]
    let term (a : ι) (l : Fin 2) (v : ParacontrolledResonantPairs T θ) :=
      P l (dyadicDuhamel K χ (d v.1.1) (F a) t x) (dg l v.1.2)
    change (∑ a, ∑ l, ∑ v ∈ s, term a l v) = ∑ v ∈ s, ∑ l, ∑ a, term a l v
    calc
      _ = ∑ a, ∑ v ∈ s, ∑ l, term a l v :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ v ∈ s, ∑ a, ∑ l, term a l v := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change (∑ l, (if i a = l then cst / 4 else 0) •
      ∑ b, P l (Q a U (e b)) (e b)) = _
    have hc (l : Fin 2) :
        (if i a = l then cst / 4 else 0) • (∑ b, P l (Q a U (e b)) (e b)) =
          if l = i a then cst • ((1 / 4 : ℝ) • ∑ b, P l (Q a U (e b)) (e b)) else 0 := by
      by_cases h : l = i a
      · subst l
        simp [smul_smul, div_eq_mul_inv]
      · simp [h, Ne.symm h]
    simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem specific_ext {u v : Y} (h₁ : ∀ i, specificLieSlot i u = specificLieSlot i v)
    (h₂ : specificHiggsSlot u = specificHiggsSlot v) : u = v := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).injective
  exact Prod.ext (PiLp.ext h₁) h₂

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem specific_slot_one (u : OneFormVal 𝔤) (i : Fin 2) :
    specificLieSlot (V := V) i (yInl u) = u i := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem specific_slot_zero (u : OneFormVal 𝔤) :
    specificHiggsSlot (yInl (V := V) u) = 0 := rfl

/-- Internal. Select the black map for `true` and the white map for `false`. -/
@[expose] noncomputable def specificWB (S : YMHSetting n 𝔤 V) (a : Bool × Fin 2) : Bilin :=
  if a.1 then specificBlack S a.2 else specificWhite S a.2

/-- Internal. The selected white or black forcing map is equivariant. -/
theorem specificWB_equivariant (S : YMHSetting n 𝔤 V) (a : Bool × Fin 2) :
    IsYEquivariant S (specificWB S a) := by
  cases h : a.1
  · simpa [specificWB, h] using (specific_equivariant S).1 a.2
  · simpa [specificWB, h] using (specific_equivariant S).2.1 a.2

private theorem specificWhite_sum (S : YMHSetting n 𝔤 V) (w : Y) (v : Fin 2 → Y) :
    (∑ j, specificWhite S j w (v j)) = yInl (WithLp.toLp 2 fun a =>
      ∑ j, ((2 : ℝ) • S.bracket (w.fst j) ((v j).fst a) -
        S.bracket (w.fst j) ((v a).fst j))) := by
  apply specific_ext
  · intro a
    simp only [specificWhite, specificOneForm_apply, map_sum, specific_slot_one,
      LinearMap.sub_apply, LinearMap.smul_apply, specificBracket_apply,
      Finset.sum_sub_distrib]
    congr 1
    have h (j : Fin 2) :
        ((if a = j then ∑ k, specificBracket S k k else 0) w) (v j) =
          if j = a then ∑ k, S.bracket (w.fst k) ((v a).fst k) else 0 := by
      by_cases hj : j = a
      · subst j
        simp only [↓reduceIte, LinearMap.sum_apply, specificBracket_apply]
      · simp only [ite_eq_right hj, ite_eq_right (Ne.symm hj), LinearMap.zero_apply]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [specificWhite, specificOneForm_apply, map_sum, specific_slot_zero,
      Finset.sum_const_zero]

private theorem specificBlack_sum (S : YMHSetting n 𝔤 V) (w : Y) (v : Fin 2 → Y) :
    (∑ j, specificBlack S j w (v j)) = yInl (WithLp.toLp 2 fun a =>
      bil S (w.snd ⊗ₜ[ℝ] (v a).snd)) := by
  apply specific_ext
  · intro a
    simp only [specificBlack, specificOneForm_apply, map_sum, specific_slot_one]
    have h (j : Fin 2) :
        ((if a = j then specificBil S else 0) w) (v j) =
          if j = a then bil S (w.snd ⊗ₜ[ℝ] (v a).snd) else 0 := by
      by_cases hj : j = a
      · subst j
        simp only [↓reduceIte, specificBil_apply]
      · simp only [ite_eq_right hj, ite_eq_right (Ne.symm hj), LinearMap.zero_apply]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [specificBlack, specificOneForm_apply, map_sum, specific_slot_zero,
      Finset.sum_const_zero]

private theorem specificOutputOne_sum (S : YMHSetting n 𝔤 V) (u : Y) (v : Fin 2 → Y) :
    (∑ l, specificOutputOne S l u (v l)) = yInl (WithLp.toLp 2 fun i =>
      ∑ j, ((2 : ℝ) • S.bracket (u.fst j) ((v j).fst i - (v i).fst j) +
        (2 : ℝ) • S.bracket (u.fst i) ((v j).fst j))) := by
  apply specific_ext
  · intro i
    simp only [specificOutputOne, specificOneForm_apply, map_sum, specific_slot_one,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      specificBracket_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, map_sub, smul_sub]
    congr 2
    have h (l : Fin 2) :
        ((if i = l then (2 : ℝ) • ∑ k, specificBracket S k k else 0) u) (v l) =
          if l = i then ∑ k, (2 : ℝ) • S.bracket (u.fst k) ((v i).fst k) else 0 := by
      by_cases hl : l = i
      · subst l
        simp only [↓reduceIte, LinearMap.smul_apply, LinearMap.sum_apply,
          specificBracket_apply, Finset.smul_sum]
      · simp only [ite_eq_right hl, ite_eq_right (Ne.symm hl), LinearMap.zero_apply]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [specificOutputOne, specificOneForm_apply, map_sum, specific_slot_zero,
      Finset.sum_const_zero]

private theorem specificWhite_component (S : YMHSetting n 𝔤 V) (l a : Fin 2) (w y : Y) :
    (specificWhite S l w y).fst a = (2 : ℝ) • S.bracket (w.fst l) (y.fst a) -
      if a = l then ∑ k, S.bracket (w.fst k) (y.fst k) else 0 := by
  by_cases h : a = l <;>
    simp [specificWhite, specificOneForm_apply, yInl, specificBracket_apply, h]

private theorem specificBlack_component (S : YMHSetting n 𝔤 V) (l a : Fin 2) (w y : Y) :
    (specificBlack S l w y).fst a = if a = l then bil S (w.snd ⊗ₜ[ℝ] y.snd) else 0 := by
  by_cases h : a = l <;>
    simp [specificBlack, specificOneForm_apply, yInl, specificBil_apply, h]

private theorem specificOutputOne_component (S : YMHSetting n 𝔤 V) (l a : Fin 2) (u v : Y) :
    specificLieSlot a (specificOutputOne S l u v) =
      (2 : ℝ) • S.bracket (u.fst l) (v.fst a) -
        (if a = l then (2 : ℝ) • ∑ k, S.bracket (u.fst k) (v.fst k) else 0) +
        (2 : ℝ) • S.bracket (u.fst a) (v.fst l) := by
  by_cases h : a = l <;>
    simp [specificOutputOne, specificOneForm_apply, specific_slot_one, specificBracket_apply, h]

private theorem specific_one_covariance (S : YMHSetting n 𝔤 V) (w : Y) :
    let e := stdOrthonormalBasis ℝ Y
    (∑ a : Bool × Fin 2, (1 / 4 : ℝ) • ∑ b,
        specificOutputOne S a.2 (specificWB S a w (e b)) (e b)) =
      -(yInl (WithLp.toLp 2 (fun i => casimirGG S (stdOrthonormalBasis ℝ 𝔤) (w.fst i)))) := by
  intro e
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  apply specific_ext
  · intro i
    simp only [specificWB, Bool.false_eq_true, ite_false, ite_true, map_add, map_sum, map_smul,
      map_neg, specific_slot_one, specificOutputOne_component]
    rw [show (∑ l : Fin 2, (1 / 4 : ℝ) • ∑ b,
        ((2 : ℝ) • S.bracket ((specificWhite S l w (e b)).fst l) ((e b).fst i) -
          (if i = l then (2 : ℝ) • ∑ k, S.bracket ((specificWhite S l w (e b)).fst k) ((e b).fst k)
            else 0) +
          (2 : ℝ) • S.bracket ((specificWhite S l w (e b)).fst i) ((e b).fst l))) =
        -casimirGG S (stdOrthonormalBasis ℝ 𝔤) (w.fst i) from by
      simp only [specificWhite_component]
      exact paracontrolled_specific_one_counterterm S e (stdOrthonormalBasis ℝ 𝔤) w i]
    apply add_eq_right.mpr
    apply Finset.sum_eq_zero
    intro l _
    have hz := paracontrolled_specific_one_black_counterterm_eq_zero S e w
    have htrace : (∑ b, ∑ k : Fin 2, S.bracket ((specificBlack S l w (e b)).fst k)
        ((e b).fst k)) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = l <;> simp [specificBlack_component, hk, hz]
    by_cases h : i = l
    · subst i
      simp only [↓reduceIte, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.smul_sum, htrace]
      simp [specificBlack_component, hz]
    · simp [specificBlack_component, h, hz, ← Finset.smul_sum]
  · simp only [map_add, map_sum, map_smul, map_neg, specificOutputOne, specificOneForm_apply,
      specific_slot_zero, Finset.sum_const_zero, smul_zero, add_zero, neg_zero]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem specific_inl_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 2 → 𝔤) :
    (∑ a ∈ s, (yInl (V := V) (WithLp.toLp 2 (f a)))) =
      yInl (WithLp.toLp 2 (fun i => ∑ a ∈ s, f a i)) := by
  apply specific_ext
  · intro i
    simp only [map_sum, specific_slot_one]
  · simp only [map_sum, specific_slot_zero, Finset.sum_const_zero]

/-- Internal (B1), `local:eq-paracontrolled-specific-1` (L10490–10492) with A-028's right-hand side:
`‖𝐋_b(𝒳(W⋄), ∇Ψ⋆) + (σ² + C_ρ) Cov^𝔤_𝔤(W)‖_{𝒩^{−1+ϱ₂,−λ}}`, where
`𝒳 = 𝒳^w + 𝒳^b`, `𝒳^w_K = 𝒟^F_K([W_j ⊲ (2∇^jΨ − ∇Ψ_j)])`, `𝒳^b_K = 𝒟^F_K(𝐁(φ_W ⊲ ∇φ_lin))`. -/
theorem paracontrolled_specific_one (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧
      ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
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
          let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
          let KF := yKernel q p
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let θ := thetaOf ϰ
          let g := D.ansatz.linear
          let cap := (Finset.range (m + 2)).filter fun k => lowDyadicScale T ≤ (2 : ℝ) ^ k
          let low := fun k : ℕ => (Finset.range (k + 1)).filter (fun l' =>
            lowDyadicScale T ≤ (2 : ℝ) ^ l' ∧ (2 : ℝ) ^ l' ≤ ((2 : ℝ) ^ k) ^ (1 - θ))
          let dg := fun (i : Fin 2) (k : ℕ) (t : ℝ) (x : Torus2) =>
            covD (yAct S) (B t) i (g k t) x
          let Wsum : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x =>
            ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, W j t x
          let Res := {v : ℕ × ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧
            lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
            ¬ (2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ) ∧
            ¬ (2 : ℝ) ^ v.2 ≤ ((2 : ℝ) ^ v.1) ^ (1 - θ)}
          let cst := sigmaSq ρ ε + cRho ρ ε
          let Fwh : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x => ∑ k ∈ cap, ∑ l' ∈ low k,
            yInl (WithLp.toLp 2 (fun a : Fin 2 => ∑ j : Fin 2,
              ((2 : ℝ) • S.bracket ((W l' t x).fst j) ((dg j k t x).fst a) -
                S.bracket ((W l' t x).fst j) ((dg a k t x).fst j))) : OneFormVal 𝔤)
          let Fbl : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x => ∑ k ∈ cap, ∑ l' ∈ low k,
            yInl (WithLp.toLp 2 (fun a : Fin 2 =>
              bil S ((W l' t x).snd ⊗ₜ[ℝ] (dg a k t x).snd)) : OneFormVal 𝔤)
          let X := fun (K : ℕ) (t : ℝ) (x : Torus2) =>
            dyadicDuhamel KF χ ((2 : ℝ) ^ K) Fwh t x + dyadicDuhamel KF χ ((2 : ℝ) ^ K) Fbl t x
          let term : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x =>
            yInl (WithLp.toLp 2 (fun i : Fin 2 =>
              (∑' v : Res, ∑ j : Fin 2,
                ((2 : ℝ) • S.bracket ((X v.1.1 t x).fst j)
                    ((dg j v.1.2 t x).fst i - (dg i v.1.2 t x).fst j) +
                  (2 : ℝ) • S.bracket ((X v.1.1 t x).fst i) ((dg j v.1.2 t x).fst j))) +
              cst • casimirGG S (stdOrthonormalBasis ℝ 𝔤) ((Wsum t x).fst i)) : OneFormVal 𝔤)
          nlNorm (yAct S) B KF χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) term ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
              solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W *
              (enhancedDataSize S B ϰ T D) ^ 2 := by
  classical
  filter_upwards [specific_estimate_sum S (specificWB S) Prod.snd (specificOutputOne S)
    (specificWB_equivariant S) (specific_equivariant S).2.2.2.1] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro χ hχ
  obtain ⟨T₀, hT₀, hTmax, hT⟩ := hϰ χ hχ
  refine ⟨T₀, hT₀, hTmax, fun c hc => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hT c hc
  refine ⟨C, hC, ?_⟩
  intro T A₀ B q p' p ρ m input W hρ ht ht' hflow hloss hq hp' hp hW
    ε KF D θ g cap low dg Wsum Res cst Fwh Fbl X term
  simp only [mul_assoc] at hbound ⊢
  refine hbound m input hρ ht ht' hflow hloss hq hp' hp hW term ?_
  intro _ hθ hRows hInt t htime x
  let F (a : Bool × Fin 2) := xStructureLowSource S B T θ (m + 1) (specificWB S a) a.2 W g
  have hFwh : (∑ j : Fin 2, F (false, j)) = Fwh := by
    funext s y
    simp only [Finset.sum_apply, F, xStructureLowSource, specificWB, Bool.false_eq_true, ite_false]
    change (∑ j : Fin 2, ∑ k ∈ cap, ∑ l ∈ low k, specificWhite S j (W l s y) (dg j k s y)) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => specificWhite_sum S (W l s y) (fun j => dg j k s y)
  have hFbl : (∑ j : Fin 2, F (true, j)) = Fbl := by
    funext s y
    simp only [Finset.sum_apply, F, xStructureLowSource, specificWB, ite_true]
    change (∑ j : Fin 2, ∑ k ∈ cap, ∑ l ∈ low k, specificBlack S j (W l s y) (dg j k s y)) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => specificBlack_sum S (W l s y) (fun j => dg j k s y)
  have hX (k : ℕ) : (∑ a, dyadicDuhamel KF χ (d k) (F a) t x) = X k t x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [add_comm]
    change _ = dyadicDuhamel KF χ (d k) Fwh t x + dyadicDuhamel KF χ (d k) Fbl t x
    rw [← hFwh, ← hFbl,
      specific_duhamel_sum KF χ (hRows k) (fun j => F (false, j))
        (fun j => hInt (false, j)) htime x,
      specific_duhamel_sum KF χ (hRows k) (fun j => F (true, j)) (fun j => hInt (true, j)) htime x]
  have hcap (k : ℕ) (hk : m + 1 < k) (l : Fin 2) : dg l k t x = 0 :=
    specific_dg_cap S B ϰ T _ χ ρ m input k hk l t x
  rw [specific_sum_pointwise S B KF χ T θ (m + 1) (specificWB S) Prod.snd
    (specificOutputOne S) cst W g t x hθ hcap]
  change term t x = (∑' v : Res, ∑ l,
    specificOutputOne S l (∑ a, dyadicDuhamel KF χ (d v.1.1) (F a) t x) (dg l v.1.2 t x)) -
    cst • (∑ a : Bool × Fin 2, (1 / 4 : ℝ) • ∑ b,
      specificOutputOne S a.2 (specificWB S a (Wsum t x) (stdOrthonormalBasis ℝ Y b))
        (stdOrthonormalBasis ℝ Y b))
  rw [specific_one_covariance S (Wsum t x), smul_neg, sub_neg_eq_add]
  simp_rw [hX, specificOutputOne_sum]
  let f (v : Res) (i : Fin 2) := ∑ j : Fin 2,
    ((2 : ℝ) • S.bracket ((X v.1.1 t x).fst j)
        ((dg j v.1.2 t x).fst i - (dg i v.1.2 t x).fst j) +
      (2 : ℝ) • S.bracket ((X v.1.1 t x).fst i) ((dg j v.1.2 t x).fst j))
  let s := paracontrolledResonantFinset T θ (m + 1)
  have hf (v : Res) (hv : m + 1 < v.1.2) (i : Fin 2) : f v i = 0 := by
    simp [f, hcap _ hv]
  change term t x = (∑' v : Res, yInl (WithLp.toLp 2 (f v))) + _
  rw [specific_tsum_eq_sum (J := m + 1) hθ _ (fun v hv => by
    rw [show f v = 0 from funext (hf v hv)]
    exact map_zero _), specific_inl_sum]
  apply specific_ext
  · intro i
    simp only [term, map_add, map_smul, specific_slot_one]
    rw [specific_tsum_eq_sum hθ (fun v => f v i) (fun v hv => hf v hv i)]
  · simp only [term, map_add, map_smul, specific_slot_zero, smul_zero, add_zero]

private theorem specificPhi_sum (S : YMHSetting n 𝔤 V) (w : Y) (v : Fin 2 → Y) :
    (∑ j, specificPhi S j w (v j)) =
      yInr ((2 : ℝ) • ∑ j, S.ρStar (w.fst j) (v j).snd) := by
  simp only [specificPhi, specificHiggs_apply, LinearMap.smul_apply, specificRho_apply]
  rw [← map_sum, ← Finset.smul_sum]

private theorem specificOutputTwo_component (S : YMHSetting n 𝔤 V) (l a : Fin 2) (u v : Y) :
    specificLieSlot a (specificOutputTwo S l u v) =
      if a = l then (2 : ℝ) • bil S (u.snd ⊗ₜ[ℝ] v.snd) else 0 := by
  by_cases h : a = l <;>
    simp [specificOutputTwo, specificOneForm_apply, specific_slot_one, specificBil_apply, h]

private theorem specificOutputTwo_sum (S : YMHSetting n 𝔤 V) (u : Y) (v : Fin 2 → Y) :
    (∑ l, specificOutputTwo S l u (v l)) =
      yInl (WithLp.toLp 2 fun a => (2 : ℝ) • bil S (u.snd ⊗ₜ[ℝ] (v a).snd)) := by
  apply specific_ext
  · intro a
    simp only [map_sum, specificOutputTwo_component, specific_slot_one, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  · simp only [specificOutputTwo, specificOneForm_apply, map_sum, specific_slot_zero,
      Finset.sum_const_zero]

private theorem specific_two_covariance (S : YMHSetting n 𝔤 V) (w : Y) :
    let e := stdOrthonormalBasis ℝ Y
    (∑ l : Fin 2, (1 / 4 : ℝ) • ∑ b, specificOutputTwo S l (specificPhi S l w (e b)) (e b)) =
      -(yInl (WithLp.toLp 2 (fun i => casimirGV S (stdOrthonormalBasis ℝ V) (w.fst i)))) := by
  intro e
  apply specific_ext
  · intro i
    simp only [map_sum, map_smul, map_neg, specific_slot_one, specificOutputTwo_component]
    have h (l : Fin 2) :
        (1 / 4 : ℝ) • (∑ b,
          if i = l then (2 : ℝ) • bil S ((specificPhi S l w (e b)).snd ⊗ₜ[ℝ] (e b).snd)
          else 0) =
        if i = l then -casimirGV S (stdOrthonormalBasis ℝ V) (w.fst i) else 0 := by
      by_cases hl : i = l
      · subst l
        simpa only [↓reduceIte, specificPhi, specificHiggs_snd, LinearMap.smul_apply,
          specificRho_apply] using
          paracontrolled_specific_two_counterterm S e (stdOrthonormalBasis ℝ V) w i
      · simp [hl]
    simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · simp only [map_sum, map_smul, map_neg, specificOutputTwo, specificOneForm_apply,
      specific_slot_zero, smul_zero, Finset.sum_const_zero, neg_zero]

/-- Internal (B2), `local:eq-paracontrolled-specific-2` (L10493–10495) with A-028's right-hand side:
`‖2𝐁(φ_X(W⋄) ⊜ ∇φ_lin⋆) + (σ² + C_ρ) Cov^𝔤_V(W)‖`, `φ_{X,K} = 2𝒟_K(W^j ⊲ ∇_j φ_lin)`. -/
theorem paracontrolled_specific_two (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧
      ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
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
          let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
          let KF := yKernel q p
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let θ := thetaOf ϰ
          let g := D.ansatz.linear
          let cap := (Finset.range (m + 2)).filter fun k => lowDyadicScale T ≤ (2 : ℝ) ^ k
          let low := fun k : ℕ => (Finset.range (k + 1)).filter (fun l' =>
            lowDyadicScale T ≤ (2 : ℝ) ^ l' ∧ (2 : ℝ) ^ l' ≤ ((2 : ℝ) ^ k) ^ (1 - θ))
          let dg := fun (i : Fin 2) (k : ℕ) (t : ℝ) (x : Torus2) =>
            covD (yAct S) (B t) i (g k t) x
          let Wsum : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x =>
            ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, W j t x
          let Res := {v : ℕ × ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧
            lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
            ¬ (2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ) ∧
            ¬ (2 : ℝ) ^ v.2 ≤ ((2 : ℝ) ^ v.1) ^ (1 - θ)}
          let cst := sigmaSq ρ ε + cRho ρ ε
          let Fφ : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x => ∑ k ∈ cap, ∑ l' ∈ low k,
            yInr ((2 : ℝ) • ∑ j : Fin 2, S.ρStar ((W l' t x).fst j) (dg j k t x).snd)
          let Xφ := fun (K : ℕ) (t : ℝ) (x : Torus2) => dyadicDuhamel KF χ ((2 : ℝ) ^ K) Fφ t x
          let term : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x =>
            yInl (WithLp.toLp 2 (fun k : Fin 2 =>
              (2 : ℝ) • (∑' v : Res, bil S ((Xφ v.1.1 t x).snd ⊗ₜ[ℝ] (dg k v.1.2 t x).snd)) +
              cst • casimirGV S (stdOrthonormalBasis ℝ V) ((Wsum t x).fst k)) : OneFormVal 𝔤)
          nlNorm (yAct S) B KF χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) term ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
              solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W *
              (enhancedDataSize S B ϰ T D) ^ 2 := by
  classical
  filter_upwards [specific_estimate_sum S (specificPhi S) id (specificOutputTwo S)
    (specific_equivariant S).2.2.1 (specific_equivariant S).2.2.2.2.1] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro χ hχ
  obtain ⟨T₀, hT₀, hTmax, hT⟩ := hϰ χ hχ
  refine ⟨T₀, hT₀, hTmax, fun c hc => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hT c hc
  refine ⟨C, hC, ?_⟩
  intro T A₀ B q p' p ρ m input W hρ ht ht' hflow hloss hq hp' hp hW
    ε KF D θ g cap low dg Wsum Res cst Fφ Xφ term
  simp only [mul_assoc] at hbound ⊢
  refine hbound m input hρ ht ht' hflow hloss hq hp' hp hW term ?_
  intro _ hθ hRows hInt t htime x
  let F (j : Fin 2) := xStructureLowSource S B T θ (m + 1) (specificPhi S j) j W g
  have hF : (∑ j, F j) = Fφ := by
    funext s y
    simp only [Finset.sum_apply, F, xStructureLowSource]
    change (∑ j : Fin 2, ∑ k ∈ cap, ∑ l ∈ low k, specificPhi S j (W l s y) (dg j k s y)) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => specificPhi_sum S (W l s y) (fun j => dg j k s y)
  have hX (k : ℕ) : (∑ j, dyadicDuhamel KF χ (d k) (F j) t x) = Xφ k t x := by
    rw [← specific_duhamel_sum KF χ (hRows k) F hInt htime x, hF]
  have hcap (k : ℕ) (hk : m + 1 < k) (l : Fin 2) : dg l k t x = 0 :=
    specific_dg_cap S B ϰ T _ χ ρ m input k hk l t x
  rw [specific_sum_pointwise S B KF χ T θ (m + 1) (specificPhi S) id
    (specificOutputTwo S) cst W g t x hθ hcap]
  change term t x = (∑' v : Res, ∑ l,
    specificOutputTwo S l (∑ j, dyadicDuhamel KF χ (d v.1.1) (F j) t x) (dg l v.1.2 t x)) -
    cst • (∑ l : Fin 2, (1 / 4 : ℝ) • ∑ b,
      specificOutputTwo S l (specificPhi S l (Wsum t x) (stdOrthonormalBasis ℝ Y b))
        (stdOrthonormalBasis ℝ Y b))
  rw [specific_two_covariance S (Wsum t x), smul_neg, sub_neg_eq_add]
  simp_rw [hX, specificOutputTwo_sum]
  let f (v : Res) (i : Fin 2) := bil S ((Xφ v.1.1 t x).snd ⊗ₜ[ℝ] (dg i v.1.2 t x).snd)
  have hf (v : Res) (hv : m + 1 < v.1.2) (i : Fin 2) : f v i = 0 := by
    simp [f, hcap _ hv]
  change term t x = (∑' v : Res, yInl (WithLp.toLp 2 (fun i => (2 : ℝ) • f v i))) + _
  rw [specific_tsum_eq_sum (J := m + 1) hθ _ (fun v hv => by
    rw [show (fun i => (2 : ℝ) • f v i) = 0 from funext (fun i => by simp [hf v hv i])]
    exact map_zero _), specific_inl_sum]
  apply specific_ext
  · intro i
    simp only [term, map_add, map_smul, specific_slot_one]
    rw [specific_tsum_eq_sum hθ (fun v => f v i) (fun v hv => hf v hv i), Finset.smul_sum]
  · simp only [term, map_add, map_smul, specific_slot_zero, smul_zero, add_zero]

/-- Internal. Evaluate the third output map as an embedded Higgs value. -/
theorem specificOutputThree_apply (S : YMHSetting n 𝔤 V) (l : Fin 2) (u v : Y) :
    specificOutputThree S l u v = yInr ((2 : ℝ) • S.ρStar (u.fst l) v.snd) := rfl

private theorem specificOutputThree_sum (S : YMHSetting n 𝔤 V) (u : Y) (v : Fin 2 → Y) :
    (∑ l, specificOutputThree S l u (v l)) =
      yInr ((2 : ℝ) • ∑ l, S.ρStar (u.fst l) (v l).snd) := by
  simp only [specificOutputThree_apply]
  rw [← map_sum, ← Finset.smul_sum]

private theorem specific_three_covariance (S : YMHSetting n 𝔤 V) (w : Y) :
    let e := stdOrthonormalBasis ℝ Y
    (∑ a : Bool × Fin 2, (1 / 4 : ℝ) • ∑ b,
        specificOutputThree S a.2 (specificWB S a w (e b)) (e b)) =
      -yInr (casimirVG S (stdOrthonormalBasis ℝ 𝔤) w.snd) := by
  intro e
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [specificWB, Bool.false_eq_true, ite_false, ite_true, specificOutputThree_apply,
    ← map_sum (yInr (𝔤 := 𝔤)), ← map_smul (yInr (𝔤 := 𝔤)), ← map_add (yInr (𝔤 := 𝔤)),
    ← map_neg (yInr (𝔤 := 𝔤))]
  congr 1
  rw [show (∑ l : Fin 2, (1 / 4 : ℝ) • ∑ b,
      (2 : ℝ) • S.ρStar ((specificBlack S l w (e b)).fst l) (e b).snd) =
        -casimirVG S (stdOrthonormalBasis ℝ 𝔤) w.snd from by
    simpa only [specificBlack_component, ↓reduceIte] using
      paracontrolled_specific_three_counterterm S e (stdOrthonormalBasis ℝ 𝔤) w]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro l _
  have hz := paracontrolled_specific_three_white_counterterm_eq_zero S e w
  simp only [specificWhite_component, ↓reduceIte, map_sub, sub_apply,
    map_smul, smul_apply, map_sum, sum_apply, ← Finset.smul_sum, Finset.sum_sub_distrib,
    hz, smul_zero, zero_sub]
  rw [Finset.sum_comm]
  simp [hz]

/-- Internal (B3), `local:eq-paracontrolled-specific-3` (L10496–10498) with A-028's right-hand side:
`‖2𝒳^j(W⋄) ⊜ ∇_jφ_lin⋆ + (σ² + C_ρ) Cov^V_𝔤(φ_W)‖`, `𝒳 = 𝒳^w + 𝒳^b` as in B1. -/
theorem paracontrolled_specific_three (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧
      ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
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
          let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
          let KF := yKernel q p
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let θ := thetaOf ϰ
          let g := D.ansatz.linear
          let cap := (Finset.range (m + 2)).filter fun k => lowDyadicScale T ≤ (2 : ℝ) ^ k
          let low := fun k : ℕ => (Finset.range (k + 1)).filter (fun l' =>
            lowDyadicScale T ≤ (2 : ℝ) ^ l' ∧ (2 : ℝ) ^ l' ≤ ((2 : ℝ) ^ k) ^ (1 - θ))
          let dg := fun (i : Fin 2) (k : ℕ) (t : ℝ) (x : Torus2) =>
            covD (yAct S) (B t) i (g k t) x
          let Wsum : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x =>
            ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, W j t x
          let Res := {v : ℕ × ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧
            lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
            ¬ (2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ) ∧
            ¬ (2 : ℝ) ^ v.2 ≤ ((2 : ℝ) ^ v.1) ^ (1 - θ)}
          let cst := sigmaSq ρ ε + cRho ρ ε
          let Fwh : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x => ∑ k ∈ cap, ∑ l' ∈ low k,
            yInl (WithLp.toLp 2 (fun a : Fin 2 => ∑ j : Fin 2,
              ((2 : ℝ) • S.bracket ((W l' t x).fst j) ((dg j k t x).fst a) -
                S.bracket ((W l' t x).fst j) ((dg a k t x).fst j))) : OneFormVal 𝔤)
          let Fbl : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x => ∑ k ∈ cap, ∑ l' ∈ low k,
            yInl (WithLp.toLp 2 (fun a : Fin 2 =>
              bil S ((W l' t x).snd ⊗ₜ[ℝ] (dg a k t x).snd)) : OneFormVal 𝔤)
          let X := fun (K : ℕ) (t : ℝ) (x : Torus2) =>
            dyadicDuhamel KF χ ((2 : ℝ) ^ K) Fwh t x + dyadicDuhamel KF χ ((2 : ℝ) ^ K) Fbl t x
          let term : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x =>
            yInr ((2 : ℝ) • (∑' v : Res, ∑ j : Fin 2,
                S.ρStar ((X v.1.1 t x).fst j) (dg j v.1.2 t x).snd) +
              cst • casimirVG S (stdOrthonormalBasis ℝ 𝔤) (Wsum t x).snd)
          nlNorm (yAct S) B KF χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) term ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
              solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W *
              (enhancedDataSize S B ϰ T D) ^ 2 := by
  classical
  filter_upwards [specific_estimate_sum S (specificWB S) Prod.snd (specificOutputThree S)
    (specificWB_equivariant S) (specific_equivariant S).2.2.2.2.2.1] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro χ hχ
  obtain ⟨T₀, hT₀, hTmax, hT⟩ := hϰ χ hχ
  refine ⟨T₀, hT₀, hTmax, fun c hc => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hT c hc
  refine ⟨C, hC, ?_⟩
  intro T A₀ B q p' p ρ m input W hρ ht ht' hflow hloss hq hp' hp hW
    ε KF D θ g cap low dg Wsum Res cst Fwh Fbl X term
  simp only [mul_assoc] at hbound ⊢
  refine hbound m input hρ ht ht' hflow hloss hq hp' hp hW term ?_
  intro _ hθ hRows hInt t htime x
  let F (a : Bool × Fin 2) := xStructureLowSource S B T θ (m + 1) (specificWB S a) a.2 W g
  have hFwh : (∑ j : Fin 2, F (false, j)) = Fwh := by
    funext s y
    simp only [Finset.sum_apply, F, xStructureLowSource, specificWB, Bool.false_eq_true, ite_false]
    change (∑ j : Fin 2, ∑ k ∈ cap, ∑ l ∈ low k, specificWhite S j (W l s y) (dg j k s y)) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => specificWhite_sum S (W l s y) (fun j => dg j k s y)
  have hFbl : (∑ j : Fin 2, F (true, j)) = Fbl := by
    funext s y
    simp only [Finset.sum_apply, F, xStructureLowSource, specificWB, ite_true]
    change (∑ j : Fin 2, ∑ k ∈ cap, ∑ l ∈ low k, specificBlack S j (W l s y) (dg j k s y)) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => specificBlack_sum S (W l s y) (fun j => dg j k s y)
  have hX (k : ℕ) : (∑ a, dyadicDuhamel KF χ (d k) (F a) t x) = X k t x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [add_comm]
    change _ = dyadicDuhamel KF χ (d k) Fwh t x + dyadicDuhamel KF χ (d k) Fbl t x
    rw [← hFwh, ← hFbl,
      specific_duhamel_sum KF χ (hRows k) (fun j => F (false, j))
        (fun j => hInt (false, j)) htime x,
      specific_duhamel_sum KF χ (hRows k) (fun j => F (true, j)) (fun j => hInt (true, j)) htime x]
  have hcap (k : ℕ) (hk : m + 1 < k) (l : Fin 2) : dg l k t x = 0 :=
    specific_dg_cap S B ϰ T _ χ ρ m input k hk l t x
  rw [specific_sum_pointwise S B KF χ T θ (m + 1) (specificWB S) Prod.snd
    (specificOutputThree S) cst W g t x hθ hcap]
  change term t x = (∑' v : Res, ∑ l,
    specificOutputThree S l (∑ a, dyadicDuhamel KF χ (d v.1.1) (F a) t x) (dg l v.1.2 t x)) -
    cst • (∑ a : Bool × Fin 2, (1 / 4 : ℝ) • ∑ b,
      specificOutputThree S a.2 (specificWB S a (Wsum t x) (stdOrthonormalBasis ℝ Y b))
        (stdOrthonormalBasis ℝ Y b))
  rw [specific_three_covariance S (Wsum t x), smul_neg, sub_neg_eq_add]
  simp_rw [hX, specificOutputThree_sum]
  let f (v : Res) := ∑ j : Fin 2, S.ρStar ((X v.1.1 t x).fst j) (dg j v.1.2 t x).snd
  have hf (v : Res) (hv : m + 1 < v.1.2) : f v = 0 := by simp [f, hcap _ hv]
  change yInr ((2 : ℝ) • (∑' v : Res, f v) + _) =
    (∑' v : Res, yInr (𝔤 := 𝔤) ((2 : ℝ) • f v)) + _
  rw [specific_tsum_eq_sum hθ f hf,
    specific_tsum_eq_sum (J := m + 1) hθ _ (fun v hv => by simp [hf v hv]), ← map_sum,
    ← Finset.smul_sum, ← map_smul (yInr (𝔤 := 𝔤)), ← map_add (yInr (𝔤 := 𝔤))]

/-- Internal. Evaluate the fourth output map as a negated, embedded Higgs value. -/
theorem specificOutputFour_apply (S : YMHSetting n 𝔤 V) (l : Fin 2) (u v : Y) :
    specificOutputFour S l u v = yInr (-((2 : ℝ) • S.ρStar (v.fst l) u.snd)) := rfl

private theorem specificOutputFour_sum (S : YMHSetting n 𝔤 V) (u : Y) (v : Fin 2 → Y) :
    (∑ l, specificOutputFour S l u (v l)) =
      yInr (-((2 : ℝ) • ∑ l, S.ρStar ((v l).fst l) u.snd)) := by
  simp only [specificOutputFour_apply]
  rw [← map_sum, Finset.sum_neg_distrib, ← Finset.smul_sum]

private theorem specific_four_covariance (S : YMHSetting n 𝔤 V) (w : Y) :
    let e := stdOrthonormalBasis ℝ Y
    (∑ l : Fin 2, (1 / 4 : ℝ) • ∑ b, specificOutputFour S l (specificPhi S l w (e b)) (e b)) =
      0 := by
  intro e
  have hz := paracontrolled_specific_four_counterterm_eq_zero S e w
  apply Finset.sum_eq_zero
  intro l _
  simp only [specificOutputFour_apply, specificPhi, specificHiggs_snd, LinearMap.smul_apply,
    specificRho_apply, map_smul, ← map_sum (yInr (𝔤 := 𝔤)), Finset.sum_neg_distrib,
    ← Finset.smul_sum, hz, smul_zero, neg_zero, map_zero]

/-- Internal (B4), `local:eq-paracontrolled-specific-4` (L10499–10500) with A-028's right-hand side:
`‖−2(∇_jΨ^j⋆) ⊜ φ_X(W⋄)‖`; no counterterm (Bz3). -/
theorem paracontrolled_specific_four (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧
      ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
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
          let KF := yKernel q p
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let θ := thetaOf ϰ
          let g := D.ansatz.linear
          let cap := (Finset.range (m + 2)).filter fun k => lowDyadicScale T ≤ (2 : ℝ) ^ k
          let low := fun k : ℕ => (Finset.range (k + 1)).filter (fun l' =>
            lowDyadicScale T ≤ (2 : ℝ) ^ l' ∧ (2 : ℝ) ^ l' ≤ ((2 : ℝ) ^ k) ^ (1 - θ))
          let dg := fun (i : Fin 2) (k : ℕ) (t : ℝ) (x : Torus2) =>
            covD (yAct S) (B t) i (g k t) x
          let Res := {v : ℕ × ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧
            lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
            ¬ (2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ) ∧
            ¬ (2 : ℝ) ^ v.2 ≤ ((2 : ℝ) ^ v.1) ^ (1 - θ)}
          let Fφ : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x => ∑ k ∈ cap, ∑ l' ∈ low k,
            yInr ((2 : ℝ) • ∑ j : Fin 2, S.ρStar ((W l' t x).fst j) (dg j k t x).snd)
          let Xφ := fun (K : ℕ) (t : ℝ) (x : Torus2) => dyadicDuhamel KF χ ((2 : ℝ) ^ K) Fφ t x
          let term : ℝ → Torus2 → NoiseSpace 𝔤 V := fun t x =>
            yInr (-((2 : ℝ) • ∑' v : Res, ∑ j : Fin 2,
              S.ρStar ((dg j v.1.2 t x).fst j) (Xφ v.1.1 t x).snd))
          nlNorm (yAct S) B KF χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) term ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
              solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W *
              (enhancedDataSize S B ϰ T D) ^ 2 := by
  classical
  filter_upwards [specific_estimate_sum S (specificPhi S) id (specificOutputFour S)
    (specific_equivariant S).2.2.1 (specific_equivariant S).2.2.2.2.2.2] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro χ hχ
  obtain ⟨T₀, hT₀, hTmax, hT⟩ := hϰ χ hχ
  refine ⟨T₀, hT₀, hTmax, fun c hc => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hT c hc
  refine ⟨C, hC, ?_⟩
  intro T A₀ B q p' p ρ m input W hρ ht ht' hflow hloss hq hp' hp hW
    KF D θ g cap low dg Res Fφ Xφ term
  simp only [mul_assoc] at hbound ⊢
  refine hbound m input hρ ht ht' hflow hloss hq hp' hp hW term ?_
  intro _ hθ hRows hInt t htime x
  let F (j : Fin 2) := xStructureLowSource S B T θ (m + 1) (specificPhi S j) j W g
  have hF : (∑ j, F j) = Fφ := by
    funext s y
    simp only [Finset.sum_apply, F, xStructureLowSource]
    change (∑ j : Fin 2, ∑ k ∈ cap, ∑ l ∈ low k, specificPhi S j (W l s y) (dg j k s y)) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => specificPhi_sum S (W l s y) (fun j => dg j k s y)
  have hX (k : ℕ) : (∑ j, dyadicDuhamel KF χ (d k) (F j) t x) = Xφ k t x := by
    rw [← specific_duhamel_sum KF χ (hRows k) F hInt htime x, hF]
  have hcap (k : ℕ) (hk : m + 1 < k) (l : Fin 2) : dg l k t x = 0 :=
    specific_dg_cap S B ϰ T _ χ ρ m input k hk l t x
  let cst := sigmaSq ρ ((d m)⁻¹) + cRho ρ ((d m)⁻¹)
  rw [specific_sum_pointwise S B KF χ T θ (m + 1) (specificPhi S) id
    (specificOutputFour S) cst W g t x hθ hcap]
  change term t x = (∑' v : Res, ∑ l,
    specificOutputFour S l (∑ j, dyadicDuhamel KF χ (d v.1.1) (F j) t x) (dg l v.1.2 t x)) -
    cst • (∑ l : Fin 2, (1 / 4 : ℝ) • ∑ b,
      specificOutputFour S l
        (specificPhi S l (xStructureReconstruct T W t x) (stdOrthonormalBasis ℝ Y b))
        (stdOrthonormalBasis ℝ Y b))
  rw [specific_four_covariance, smul_zero, sub_zero]
  simp_rw [hX, specificOutputFour_sum]
  let f (v : Res) := ∑ j : Fin 2, S.ρStar ((dg j v.1.2 t x).fst j) (Xφ v.1.1 t x).snd
  have hf (v : Res) (hv : m + 1 < v.1.2) : f v = 0 := by simp [f, hcap _ hv]
  change yInr (-((2 : ℝ) • ∑' v : Res, f v)) = ∑' v : Res, yInr (𝔤 := 𝔤) (-(2 • f v))
  rw [specific_tsum_eq_sum hθ f hf,
    specific_tsum_eq_sum (J := m + 1) hθ _ (fun v hv => by simp [hf v hv]), ← map_sum,
    Finset.sum_neg_distrib, ← Finset.smul_sum]

end YangMillsGlobal.Proofs

end
